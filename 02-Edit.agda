------------------------------------------------------------------------
-- Studying the moves one can use to turn one string into another.
--
-- The Levenshtein uses a given set of moves (deletion, insertion,
-- substitution, matching) to explain how to turn a given string into
-- an other. Each move has an associated cost we need to pay to
-- perform it.
--
-- In this file we define a type describing these moves and their cost
-- and studying their properties. We do not bother (yet!) with computing
-- an optimal solution minimising the cost to pay.
------------------------------------------------------------------------

module 02-Edit where

open import 01-Data

open import Data.Nat.Base using (ℕ; zero; _+_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties
  using
  ( 0≢1+n; +-suc
  ; n≤1+n; 1+n≰n; +-monoʳ-≤; module ≤-Reasoning; ≤-trans; ≤-reflexive)
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.String.Base using (String; toList; fromList)

open import Function.Base using (_$_)

open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong)
open import Relation.Nullary using (¬_)

variable
  k l m : ℕ

------------------------------------------------------------------------
-- EDITING WORDS

-- Edit is indexed by:
-- * two words `source` and `target`
-- * respective splits of `(sx || xs)` and `(sy || ys)` of each
-- * a natural number `k`
-- and it describes how we can, assuming we already know how to turn
-- `sx` into `sy`, finish the job by turning `xs` into `ys` while paying
-- `k` for the moves we choose.
--
-- For instance, if we have the words
--   source = 1 :> 2 :> 3 :> 4 :> [>]
--   target = 9 :> 8 :> 5 :> [>]
-- and the splits
--   (sx || xs) = ([<] <: 1 <: 2 <: 3 || 4 :> [>])
--   (sy || ys) = ([<] <: 9 <: 8      || 5 :> [>])
-- we can bridge the gap between `xs` and `ys` for a cost of `1` by
-- swapping `5` for `4` and then observing we are done because we
-- are left with `[>]` on both sides.
-- The fact that `sx` and `sy` are wildely different different does
-- not matter in the slightest here as they are both the left parts
-- of the split.

data Edit {A : Set a} : {source target : [> A ]} →
  Split source → Split target → ℕ → Set a where

  -- When both suffixes are empty, we are done for a cost of 0
  done : Edit (sx || [>]) (sy || [>]) 0

  delL :
    -- If we can turn `xs` into `ys` for a cost of `k`
    Edit (sx <: x || xs) (sy || ys) k →
    -- then we can turn `x :> xs` into `ys` for a cost of `1 + k`
    -- by simply deleting `x`!
    Edit (sx || x :> xs) (sy || ys) (1 + k)


  delR :
    -- If we can turn `xs` into `ys` for a cost of `k`
    Edit (sx || xs) (sy <: y || ys) k →
    -- then we can turn `xs` into `y :> ys` for a cost of `1 + k`
    -- by simply deleting `y`!
    Edit (sx || xs) (sy || y :> ys) (1 + k)

  same :
    -- If we can turn `xs` into `ys` for a cost of `k`
    Edit (sx <: x || xs) (sy <: x || ys) k →
    -- then adding `x` to both sides to turn `x :> xs` into `x :> ys`
    -- can be done at no extra cost!
    Edit (sx || x :> xs) (sy || x :> ys) k

  swap :
    -- If we can turn `xs` into `ys` for a cost of `k`
    Edit (sx <: x || xs) (sy <: y || ys) k →
    -- then we can turn `x :> xs` into `y :> ys` for a cost of `1 + k`
    -- by simply swapping `y` for `x`!
    Edit (sx || x :> xs) (sy || y :> ys) (1 + k)

-- A full edit from source to target is simply an edit where
-- we start with empty prefixes.
FullEdit : {A : Set a} (source target : [> A ]) → ℕ → Set a
FullEdit source target k = Edit ([<] || source) ([<] || target) k

-- We say that a string `xs` is equal up to `k` to another string `ys`
-- if there is a full edit from `xs` to `ys` with a cost of `k`.
-- The following definition gives a nice syntax to that idea by using
-- `toList` to convert such strings into lists of characters.
record _≈[_]_ (xs : String) (k : ℕ) (ys : String) : Set where
  constructor mkEdit
  field edit : FullEdit (toList xs) (toList ys) k

module ManualExamples where

  -- EDIT-EXAMPLES (4 MARKS)
  -- We state below that some strings are equal up to some small cost.
  -- Build the corresponding proofs.

  [bc]ana[nd]a : "banana" ≈[ 2 ] "canada"
  [bc]ana[nd]a = mkEdit (swap (same (same (same (swap (same done))))))

  i[cr]eland : "iceland" ≈[ 1 ] "ireland"
  i[cr]eland = mkEdit (same (swap (same (same (same (same (same done)))))))

  [a]g[oo]d[a] : "agda" ≈[ 4 ] "good"
  [a]g[oo]d[a] = mkEdit (delL (same (delR (swap (swap done)))))

  [h]ask[h]ell : "haskell" ≈[ 3 ] "ask hell"
  [h]ask[h]ell = mkEdit (delL (same (same (same (delR (delR (same (same (same done)))))))))

------------------------------------------------------------------------
-- PROPERTIES OF EDIT

-- CAST (1 MARK)
-- Prove that if two costs `k` and `l` are equal then we can turn an
-- Edit costing `k` into one costing `l`.
cast : k ≡ l → Edit spl spr k → Edit spl spr l
cast refl e = e

-- CHANGE-PREFIX (1 MARKS)
-- We claimed that prefixes do not contribute towards the cost.
-- Prove so!
changePrefix : Edit (sx || xs) (sy || ys) k → Edit (sa || xs) (sb || ys) k
changePrefix done = done
changePrefix (delL e) = delL (changePrefix e)
changePrefix (delR e) = delR (changePrefix e)
changePrefix (same e) = same (changePrefix e)
changePrefix (swap e) = swap (changePrefix e)

-- REFLEXIVE (2 MARKS)
-- Prove that if two splits have matching suffixes then
-- there is a 0 cost Edit between them.
reflexiveAux : (todo : [> A ]) → Edit (sx || todo) (sy || todo) 0
reflexiveAux [>] = done
reflexiveAux (_ :> e) = same (reflexiveAux e)

-- Corollary: Edit is reflexive
reflexive : Edit spl spl 0
reflexive {spl = _ || _} = reflexiveAux _

-- REFLEXIVE-INVERT (2 MARKS)
-- If there is a 0 cost edit between two splits then the
-- two suffixes are equal to each other
reflexive-invert : Edit (sx || xs) (sy || ys) 0 → xs ≡ ys
reflexive-invert done = refl
reflexive-invert (same e) = cong (_ :>_) (reflexive-invert e)

-- SYMMETRIC (1 MARK)
-- Prove that the cost of editing a suffix `xs` into `ys`
-- is the same as editing the suffix `ys` into `xs`.
symmetricAux : Edit (sx || xs) (sy || ys) k → Edit (sy || ys) (sx || xs) k
symmetricAux done = done
symmetricAux (delL e) = delR (symmetricAux e)
symmetricAux (delR e) = delL (symmetricAux e)
symmetricAux (same e) = same (symmetricAux e)
symmetricAux (swap e) = swap (symmetricAux e)

-- Corollary: Edit is symmetric
symmetric : Edit spl spr k → Edit spr spl k
symmetric {spl = _ || _} {spr = _ || _} = symmetricAux


------------------------------------------------------------------------
-- EDIT IS NOT A DISTANCE

-- Given an arbitrary notion of `edit`s, we can define what it means to
-- have unique costs.
-- In English:
-- given any two splits `spl` and `spr` and any two costs `k` and `l`
-- if there is an edit from `spl` to `spr` at cost `k` and another one
-- at cost `l` then `k` is equal to `l`.
-- Formally:
Unique : {A : Set a} (edit : {xs ys : [> A ]} → Split xs → Split ys → ℕ → Set a) → Set a
Unique {A = A} edit =
  ∀ {xs : [> A ]} (spl spr : Split xs) (k l : ℕ) →
  edit spl spr k → edit spl spr l → k ≡ l

-- NOT-UNIQUE (2 MARK)
-- Prove that if the set of characters we are considering is
-- non-empty then the Edit cost is not unique (1 mark for the
-- proof, 1 mark for it being minimal).
not-unique : (x : A) → ¬ (Unique {A = A} Edit)
not-unique x unique = 
  let
    spl = [<] || x :> [>]
  in
    0≢1+n $ unique spl spl 0 1 (same done) (swap done)

-- The triangle inequality is a characteristic of distances stating that
-- it's always shorter to go directly from `x` to `z` than via `y`. We
-- can state if for an arbitrary notion of `edit`.
-- In English:
-- given any three splits `spl`, `spm` and `spr` and costs `k`, `l`, `m`
-- if we can:
--   edit `spl` into `spm` at cost `k`
--   edit `spm` into `spr` at cost `l`
--   edit `spl` into `spr` at cost `m`
-- then `m` is less than the sum of `k` and `l`.
-- Formally:
Triangle : {A : Set a} (dist : {xs ys : [> A ]} → Split xs → Split ys → ℕ → Set a) → Set a
Triangle {A = A} dist
  = ∀ {xs : [> A ]} (spl spm spr : Split xs) (k l m : ℕ) →
    dist spl spm k → dist spm spr l → dist spl spr m →
    m ≤ k + l

-- NOT-TRIANGLE (2 MARKS)
-- If the set we are considering is non-empty then Edit
-- does not satisfy the triangle inequality (1 mark for the
-- proof, 1 mark for it being minimal).
not-triangle : (x : A) → ¬ (Triangle {A = A} Edit)
not-triangle x tri = 
  let
    spl = [<] || x :> [>]
    e0 = same done
    e1 = swap done
  in
    1+n≰n $ tri spl spl spl 0 0 1 e0 e0 e1

------------------------------------------------------------------------
-- INTERESTING PROPERTIES OF EDIT

-- COMPOSE (5 MARKS) (TEDIOUS!)
-- Even though Edit is not a distance (the cost is not unique, it does
-- not respect the triangle inequality), we can still recover the fact
-- that Edit admits a sub-additive composition operator i.e. if we can:
--   edit from `spl` to `spm` at cost `k`
--   edit from `spm` to `spr` at cost `l`
-- then we can compute an edit from `spl` to `spr` at cost `m` such
-- that `m` is less than the sum of `k` and `l`.
--
-- NB: I do not think this is particularly difficult, however it has
-- a lot of cases (my solution has 12) and is somewhat tedious.
-- HINT: remember that we explicitly list useful lemmas in the
-- standard library imports at the top of the file

compose : Edit spl spm k → Edit spm spr l →
  ∃ λ m → Edit spl spr m × m ≤ k + l
compose {spl = _ || _} {spm = _ || _} {spr = _ || _} = go where

  go : ∀ {sx xs sy ys sz zs} {k l} →
    Edit (sx || xs) (sy || ys) k →
    Edit (sy || ys) (sz || zs) l →
    ∃ λ m → Edit (sx || xs) (sz || zs) m
          × m ≤ k + l
  -- Base cases
  go done done = 0 , done , z≤n
  go ea (delR eb) with go ea eb
  ... | k , e , p = 1 + k , delR e , ≤-trans (s≤s p) (≤-reflexive (sym (+-suc _ _)))
  go (delL ea) eb with go ea eb
  ... | k , e , p = 1 + k , delL e , s≤s p
  -- DELR CASES
  go (delR ea) (delL eb) with go ea eb
  ... | k , e , p = k , e , ≤-trans p (≤-trans (n≤1+n _) (s≤s (+-monoʳ-≤ _ (n≤1+n _))))
  go (delR ea) (same eb) with go ea eb
  ... | k , e , p = 1 + k , delR e , s≤s p
  go (delR ea) (swap eb) with go ea eb
  ... | k , e , p = 1 + k , delR e , s≤s (≤-trans p (+-monoʳ-≤ _ (n≤1+n _)))
  -- SAME CASES
  go (same ea) (delL eb) with go ea eb
  ... | k , e , p = 1 + k , delL e , ≤-trans (s≤s p) (≤-reflexive (sym (+-suc _ _)))
  go (same ea) (same eb) with go ea eb
  ... | k , e , p = k , same e , p
  go (same ea) (swap eb) with go ea eb
  ... | k , e , p = 1 + k , swap e , ≤-trans (s≤s p) (≤-reflexive (sym (+-suc _ _)))
  -- SWAP CASES
  go (swap ea) (delL eb) with go ea eb
  ... | k , e , p = 1 + k , delL e , s≤s (≤-trans p (+-monoʳ-≤ _ (n≤1+n _)))
  go (swap ea) (same eb) with go ea eb
  ... | k , e , p = 1 + k , swap e , s≤s p
  go (swap ea) (swap eb) with go ea eb
  ... | k , e , p = 1 + k , swap e , s≤s (≤-trans p (+-monoʳ-≤ _ (n≤1+n _)))
