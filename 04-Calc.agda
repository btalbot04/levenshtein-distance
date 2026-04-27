------------------------------------------------------------------------
-- Calculating the Levenshtein distance
--
-- The time has come to effectively compute the Levenshtein distance.
--
-- We first look at the structure of the computation and build the
-- appropriate memo structure for it. We then implement `compute`
-- which is eventually instantiated to two different computations.
------------------------------------------------------------------------

module 04-Calc where

open import 01-Data
open import 02-Edit as Edit
open import 03-Dist as Dist

open import Data.Product.Base as Prod using (∃; _×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)

open import Function.Base using (_∘_; _$_)
open import Function.Strict using (_!|>_)

open import Level using (Level; _⊔_)

open import Relation.Binary.Definitions using (DecidableEquality)

------------------------------------------------------------------------
-- Calculating the Levenshtein distance

-- We have seen in 03-Dist how we can take a step when computing the
-- Levenshtein distance: if we know the distance between
--   1. (sx <: x || xs) and (sy <: y || ys))
--   2. (sx <: x || xs) and (sy || y :> ys))
--   3. (sx || x :> xs) and (sy <: y || ys))
-- then we can compute the distance between
-- (sx || x :> xs) and (sy || y :> ys)

-- Writing a function repeatedly applying this step to the result of
-- recursive calls is however not practical: each step would induce
-- three separate recursive calls, themselves causing three further
-- recursive calls each, etc.
-- This would lead to an exponential blowup and we would not get our
-- answers without wasting an awful lot of time and computing.

-- Luckily for us, these exponentially-many sub-computations are heavily
-- overlapping. We can see this using a geometric intuition:
-- a split (sx || xs) can be understood as a point somewhere inside the
-- (sx <>> xs) segment (the point at index (length< sx)) and the same is
-- true of the split (sy || ys).
--
-- Correspondly we can draw the rectangle defined by placing (sx <>> xs)
-- and (sy <>> ys) orthogonally. Let us consider the concrete example
-- with 'banana' and 'canada' (sneakily using the unicode character V̈ as
-- a "vertical :>")

--       'b' :> 'a' :> 'n' :> 'a' :> 'n' :> 'a' :> [>]
--  'c'
--   V̈
--  'a'                 X   →  2
--   V̈                  ↓   ↘
--  'n'                 3      1
--   V̈
--  'a'
--   V̈
--  'd'
--   V̈
--   a
--   V̈
--  [>]

-- The position marked `X` corresponds to the splits
--    ([<] :< 'b' :< 'a' || 'n' :> 'a' :> 'n' :> 'a' :> [>])
--    ([<] :< 'c' || 'a' :> 'n' :> 'a' :> 'd' :> 'a' :> [>])
--
-- If we apply `step` to compute the distance at that point, we see that
-- we need to compute the distances at 1 (skipping over both 'n' and 'a'
-- along ↘), 2 (skipping over 'n' in 'banana' along →) and 3 (skipping
-- over 'a' in 'canada' along ↓).

-- Now, if we apply `step` to compute the value in `2` we will need to,
-- among other things, also compute the value at `1` as it's
-- directly below '2' and is reached by skipping over 'a' in 'canada'.
--
-- And applying step to compute the value in `3` requires us to,
-- among other things, also compute the value at `1` at it's
-- directly to the right of `3` and is reached by skipping over 'n'
-- in 'banana'.

-- Indeed moving along ↘ reaches the same destination as moving along
-- either of (→ and then ↓) on the one hand and (↓ and then →) on the
-- other.

-- This is why the Levenshtein distance is typically implemented using
-- *dynamic programming*: instead of constantly recomputing the same
-- distances over and over again, we memoise the intermediate results
-- so as to avoid repeating the work.
-- The rectangle above has a size quadratic in the size of its input
-- and so it will take at most a quadratic amount of time to fill it
-- up. Much better than exponential!


-- Now, how do we represent such a matrix in Agda? Well, it turns out
-- that we don't even need to carry the whole matrix around!
-- Given the observations above, we can see that given a line in the
-- matrix, we can compute the line above it by filling it up right-to-left.
-- We know the rightmost value is given by fromEmpty and we know that
-- we can compute dₙₖ provided we know dₙ₍ₖ₊₁₎, d₍ₙ₊₁₎ₖ, and d₍ₙ₊₁₎₍ₖ₊₁₎.

--  dₙ₁    →    dₙ₂    →  ...   dₙₖ    →  ... fromEmpty
--  ↓      ↘    ↓      ↘  ...   ↓      ↘
-- d₍ₙ₊₁₎₁     d₍ₙ₊₁₎₂    ...  d₍ₙ₊₁₎ₖ    ... d₍ₙ₊₁₎ₘ

-- Correspondingly, at every step of the way we are only interested in
-- the stuff that's to our right and directly below us.

------------------------------------------------------------------------
-- REPRESENTING A LINE

-- As we said above, to compute a new line, we will assume we have
--    1. the line below us filled in
--    2. everything to our right on the current line already filled in
-- and that should be enough to allow us to slowly fill up the current
-- line.

variable
  p : Level
  P : A → Set p

-- Correspondingly, we first define a predicate lifting talking about
-- all of the splits to our right.

data Allʳ {p} {A : Set a} :
  ∀ {xs : [> A ]} (P : Split xs → Set p) → -- given a predicate `P` on splits
  Split xs →                               -- and a split `spl`
  -- we describe what it means for all of the splits to the right of `spl`
  -- to satisfy the predicate `P`.
  Set (a ⊔ Level.suc p)
  where
  -- If we have reached the right end
  [>]  : ∀ {P}
       → P (sx || [>])          -- P holds all the way to the right
       → Allʳ P (sx || [>])

  -- If we are considering a split somewhere in the middle
  _:>_ : ∀ {P}
       → P (sx || x :> xs)      -- P holds at the current split
       → Allʳ P (sx <: x || xs) -- P holds everywhere strictly to its right
       → Allʳ P (sx || x :> xs)


-- CURRENTR (1 MARK)
-- Prove that if `P` holds everywhere to the right of `spl`,
-- in particular `P` holds of `spl`.
currentʳ : Allʳ P spl → P spl
currentʳ ([>]  x) = x
currentʳ (x :> _) = x

-- We can build a similar predicate lifting stating that a predicate
-- holds of all of the splits to the left of a given split.

data Allˡ {p} {A : Set a} :
  ∀ {xs : [> A ]} (P : Split xs → Set p) →
  Split xs → Set (a ⊔ Level.suc p)
  where
  [<]  : ∀ {P}
       → P ([<] || xs)           -- P holds all the way to the left
       → Allˡ P ([<] || xs)
  _<:_ : ∀ {P}
       → Allˡ P (sx || x :> xs)  -- P holds everywhere to the left of the current split
       → P (sx <: x || xs)       -- P holds at the current split
       → Allˡ P (sx <: x || xs)

-- CURRENTL (1 MARK)
-- Prove that if `P` holds everywhere to the left of `spl`,
-- in particular `P` holds of `spl`.
currentˡ : Allˡ P spl → P spl
currentˡ ([<]  x) = x
currentˡ (_ <: x) = x

-- We can now state what it means for a predicate to be true of
-- an entire line... while focusing on a given split. This has
-- the advantage of giving us constant time access to the proof
-- that `P` holds at the current split!

All : ∀ {p} {A : Set a} {xs : [> A ]}
  (P : Split xs → Set p) →
  Split xs → Set (a ⊔ Level.suc p)
-- If the split is already all the way to the right, then we
-- only need to require that P holds everywhere to its left
All P (sx || [>])     = Allˡ P (sx || [>])
-- If the split is somewhere in the middle then P should hold
-- everywhere to its left and everywhere *strictly* to its right
All P (sx || x :> xs) = Allˡ P (sx || x :> xs) × Allʳ P (sx <: x || xs)


-- STEP-RIGHT (2 MARKS)
-- Prove that if we have a proof that `P` holds of all the splits
-- in a line focused on the split (sx || x :> xs), we can derive the
-- proof that it holds of all the splits of the same line focused on
-- the split one step to its right.
stepRight : All P (sx || x :> xs) → All P (sx <: x || xs)
stepRight ([<] l ,     [>] r)     = [<] l <: r
stepRight ([<] l ,     (r :> pr)) = ([<] l <: r) , pr
stepRight ((pl <: l) , [>] r)     = (pl <: l) <: r
stepRight ((pl <: l) , (r :> pr)) = ((pl <: l) <: r) , pr

------------------------------------------------------------------------
-- COMPUTING THE LEVENSHTEIN DISTANCE

-- We can now specialise these predicate liftings to our setup.

-- A filled line in the matrix we described earlier is defined by
-- an `All` proof that we have a distance at every possible split.
Line : {A : Set a} {xs ys : [> A ]} → Split xs → Split ys → Set (Level.suc a)
Line spl spr = All (λ spl → ∃ (Dist spl spr)) spl

-- The last piece of the puzzle is the definition of a PartialLine.
-- As we proceed to fill up the current line, we accumulate values
-- right-to-left up to the current split. Correspondingly, a
-- PartialLine is merely an Allʳ
PartialLine : {A : Set a} {xs ys : [> A ]} → Split xs → Split ys → Set (Level.suc a)
PartialLine spl spr = Allʳ (λ spl → ∃ (Dist spl spr)) spl

-- FINALISE (2 MARKS)
-- Prove that once our partial line has reached the leftmost
-- split (i.e. [<] || xs), we can finalise it into a full line.
finalise : PartialLine ([<] || xs) (sy || ys) → Line ([<] || xs) (sy || ys)
finalise ([>] r) = [<] r
finalise (r :> xr) = ([<] r) , xr

-- Let us now compute the Levenshtein distance in a correct by
-- construction manner.

-- HINT: all of these are a lot easier to write if you heavily
-- reuse some of the functions we have defined above.

module _ (_≟_ : DecidableEquality A) where

  -- PARTIALLINE (3 MARKS)
  -- By moving right to left slowly build the current line of values
  partialLine :
    ∀ sx (xs : [> A ]) {sy y ys} →
    -- given the full computation of the line below at the current split:
    Line (sx || xs) (sy <: y || ys) →
    -- produce a partial computation of the current line at the current split:
    PartialLine (sx || xs) (sy || y :> ys)
  partialLine sx [>] line = [>] fromEmpty
  partialLine sx (x :> xs) (lineₗ , lineᵣ) =
    let rest = partialLine (sx <: x) xs (stepRight (lineₗ , lineᵣ))
        dx = currentʳ rest
        dy = currentˡ lineₗ
        dxy = currentʳ lineᵣ
        current = step dxy dx dy (x ≟ _)
    in current :> rest

-- LINE (1 MARK)
  -- Prove that we can compute the current line given the line below
  line :
    ∀ (xs : [> A ]) {sy y ys} →
    -- full computation of the line below:
    Line ([<] || xs) (sy <: y || ys) →
    -- full computation of the current line:
    PartialLine ([<] || xs) (sy || y :> ys)
  line xs below = partialLine [<] xs below

  -- INIT (2 MARKS)
  -- Prove that we can compute the bottom line
  init : ∀ xs → PartialLine (sx || xs) (sy || [>])
  init [>] = [>] fromEmpty
  init (_ :> xs) with fromEmpty
  ... | (_ , d) = (_ , Dist.symmetric d) :> init xs
  
  -- COMPUTE (4 MARKS)
  -- Prove that we can compute the distance between `xs` and `ys`
  -- HINT: You'll need to introduce an auxiliary definition
  -- with a rather different type
  compute : (xs ys : [> A ]) → ∃ (Dist ([<] || xs) ([<] || ys))
  compute xs ys = currentʳ (go [<] ys) where
    go : (sy : [< A ]) (ys' : [> A ]) → PartialLine ([<] || xs) (sy || ys')
    go sy [>] = init xs
    go sy (y :> ys) = go (sy <: y) ys !|> line xs ∘ finalise


------------------------------------------------------------------------
-- APPLICATIONS

import Data.Char as Char using (_≟_)

-- LEVENSHTEIN (2 MARKS)
-- Define the function computing the Levenshtein distance between
-- two strings.
levenshtein : (xs ys : String) → ∃ (xs ≈[_] ys)
levenshtein xs ys =
   let (n , d) = compute Char._≟_ _ _
   in n , mkEdit (d .edit)

module AutomatedExamples where

  -- We can now get all of these proofs automatically

  [bc]ana[nd]a : "banana" ≈[ 2 ] "canada"
  [bc]ana[nd]a = proj₂ (levenshtein _ _)

  i[cr]eland : "iceland" ≈[ 1 ] "ireland"
  i[cr]eland = proj₂ (levenshtein _ _)

  [a]g[oo]d[a] : "agda" ≈[ 4 ] "good"
  [a]g[oo]d[a] = proj₂ (levenshtein _ _)

  [h]ask[h]ell : "haskell" ≈[ 3 ] "ask hell"
  [h]ask[h]ell = proj₂ (levenshtein _ _)

import Data.String as String using (_≟_)

-- WORD-DIFF (1 MARK)
-- Show that we can reuse exactly the same machinery to compute the
-- word-based edit distance between two lists of words.
word-diff : (xs ys : [> String ]) → ∃ (Edit ([<] || xs) ([<] || ys))
word-diff xs ys =
  let (n , e) = compute String._≟_ xs ys
  in n , e .edit

-- WORD-DIFF-EXAMPLE (1 MARK)
-- Provide an example of two sentences that are 2 apart according
-- to the word-based levenshtein distance
word-diff-example : ∃ λ start → ∃ λ end → Edit ([<] || start) ([<] || end) 2
word-diff-example
  = ("hello" :> " " :> "world!" :> [>])
  , ("banana" :> " " :> "canada" :> [>])
  , proj₂ (word-diff _ _)
