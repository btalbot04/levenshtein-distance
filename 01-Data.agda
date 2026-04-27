------------------------------------------------------------------------
-- Introducing the basic datatypes we will use throughout this project.
--
-- In order to talk about the Levenshtein distances between two lists
-- of characters, we need to have a notion of list.
--
-- Better yet, we want to have a notion of positions in a list. This
-- way we can talk about having already handled two lists' respective
-- prefixes and now trying looking at their respective ends.
------------------------------------------------------------------------

module 01-Data where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-identityʳ; +-suc)

open import Level using (Level)

open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; module ≡-Reasoning)

variable
  a : Level
  A : Set a
  x y : A


------------------------------------------------------------------------
-- FORWARDS LISTS

-- Lists that go left-to-right i.e. the current head of
-- the list is always on the left and the tail to its right.
-- The chevron `>` points in the direction of the tail.

-- For compatibility reasons, we use the built-in notion of lists
open import Agda.Builtin.List public
  using ()
  renaming
    ( List to [>_] -- the type of forward lists
    ; []   to [>]  -- the constructor for the empty list
    ; _∷_  to _:>_ -- the constructor to put a head
                   -- `x` to the left of a tail `xs`
    )

-- Mnemonic:
-- lists that go left-to-right have a name that,
-- read left-to-right, is plural e.g. `xs`, `ys`, and `zs`
variable
  xs ys zs as bs : [> A ]

-- LENGTH> (2 MARKS)
-- is the function counting the number of elements in the list
length> : [> A ] → ℕ
length> [>]       = 0
length> (_ :> xs) = 1 + length> xs

------------------------------------------------------------------------
-- BACKWARDS LISTS

-- Lists that go right-to-left i.e. the current head of
-- the list is always on the right and the tail to its left.
-- The chevron `<` points in the direction of the list.

infixl 5 _<:_
data [<_] (A : Set a) : Set a where
  -- the constructor for the empty right-to-left list
  [<]  : [< A ]
  -- the constructor to put a head `x` to the right of a tail `sx`
  _<:_ : (sx : [< A ]) (x : A) → [< A ]

-- Mnemonic:
-- lists that go right-to-left have a name that,
-- read right-to-left, is plural e.g. `sx`, `sy`, and `sz`
variable
  sx sy sz sa sb : [< A ]

-- LENGTH< (2 MARKS)
-- is the function counting the number of elements in the list
length< : [< A ] → ℕ
length< [<]       = 0
length< (sx <: _) = 1 + length< sx


------------------------------------------------------------------------
-- COMBINING (FORWARDS AND BACKWARDS) LISTS

-- FISH (2 MARKS)
-- (_<><_) is a function that takes
-- + a list `sx` that goes right-to-left
-- + a list `xs` that goes left-to-right
-- and returns
-- + a list that goes right-to-left and corresponds
--   to syntactically putting the values in `sx` next
--   to the values in `xs`.
-- See unit test below.
infixl 6 _<><_
_<><_ : (sx : [< A ]) (xs : [> A ]) → [< A ]
sx <>< [>] = sx
sx <>< (x :> xs) = (sx <: x) <>< xs

-- Unit test for FISH: putting [<1,2] and [>3,4] side by side
-- gives us [<1,2,3,4].
_ : ([<] <: 1 <: 2) <>< (3 :> 4 :> [>])
  ≡ ([<] <: 1 <: 2    <: 3 <: 4       )
_ = refl

-- LENGTH-FISH (3 MARKS)
-- The length of the FISH'd lists is
-- the sum of the respective lengths of the inputs.
length-<>< : ∀ (sx : [< A ]) xs →
  length< (sx <>< xs) ≡ length< sx + length> xs
length-<>< [<] [>] = refl
length-<>< [<] (x :> xs) = length-<>< ([<] <: x) xs
length-<>< (sx <: x) [>] = sym (+-identityʳ (suc (length< sx)))  
length-<>< sx (y :> ys) = let open ≡-Reasoning in
  begin
  length< (sx <>< (y :> ys))      ≡⟨⟩
  length< ((sx <: y) <>< ys)      ≡⟨ length-<>< (sx <: y) ys ⟩
  length< (sx <: y) + length> ys  ≡⟨ sym (+-suc (length< sx) (length> ys)) ⟩
  length< sx + suc (length> ys)   ∎


-- CHIPS (2 MARKS)
-- _<>>_ is a function similar to fish except that its output
-- type now goes left-to-right.
-- Again see the unit test below.
infixr 6 _<>>_
_<>>_ : [< A ] → [> A ] → [> A ]
[<] <>> xs = xs
(sx <: x) <>> xs = sx <>> (x :> xs)

-- Unit test for CHIPS putting 1,2 and 3,4 side by side.
_ : ([<] <: 1 <: 2) <>> (3 :> 4 :> [>])
  ≡ (       1 :> 2 :>    3 :> 4 :> [>])
_ = refl

------------------------------------------------------------------------
-- SPLITTING A LIST AT A POSITION

infix 1 _||_
data Split {A : Set a} : [> A ] → Set a where
  _||_ : (sx : [< A ]) → -- things to the left of the position
         (xs : [> A ]) → -- things to the right of the position
         Split (sx <>> xs) -- if we put things to the left & to the right side by side,
                           -- we recover the full list

variable
  spl spm spr : Split xs

-- EXAMPLES-SPLIT (2 MARKS)
-- Give two *distinct* examples of a split of (1 :> 2 :> [>])

_ : Split (1 :> 2 :> [>])
_ = ([<] <: 1) || (2 :> [>])

_ : Split (1 :> 2 :> [>])
_ = ([<]) || (1 :> 2 :> [>])

-- MOVELEFT (1 MARK)
-- move a split's position one step to the left (if possible)
-- if you're already in the leftmost position, just return
-- the split unchanged.
-- Note that the index of `Split` is left unchanged: we are
-- not changing the list, merely where the position of interest
-- is located.
moveLeft : Split xs → Split xs
moveLeft ([<] || ys) = ([<] || ys)
moveLeft (sx <: x || ys) = sx || x :> ys

-- MOVERIGHT (1 MARK)
-- move a split's position one step to the right (if possible)
-- if you're already in the rightmost position, just return
-- the split unchanged
moveRight : Split xs → Split xs
moveRight (sx || [>]) = (sx || [>])
moveRight (sx || y :> ys) = sx <: y || ys

-- ALLSPLITS (5 MARKS) (HARD!)
-- is the function generating the list of all possible *distinct* splits
-- of its input, with the position of the split moving left-to-right.
-- HINT: Generalise the induction hypothesis.
allSplits-acc : (sx : [< A ]) (xs : [> A ]) → [> Split (sx <>> xs) ]
allSplits-acc sx [>] = (sx || [>]) :> [>]
allSplits-acc sx (x :> xs) = (sx || x :> xs) :> allSplits-acc (sx <: x) xs

allSplits : (xs : [> A ]) → [> Split xs ]
allSplits xs = allSplits-acc [<] xs

_ : length> (allSplits (1 :> 2 :> 3 :> [>])) ≡ 4
_ = refl
