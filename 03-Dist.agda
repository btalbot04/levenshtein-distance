------------------------------------------------------------------------
-- Actually defining the Levenshtein distance
--
-- Insisting on getting the smallest edit cost between two lists of
-- values gives us a proper notion of distance with the right sort
-- of properties.
--
-- We still do not care about its effective computation.
------------------------------------------------------------------------

module 03-Dist where

open import 01-Data
open import 02-Edit as Edit
  -- We are hiding some names as we are introducing
  -- new definitions with the same name in this module.
  -- You can use them qualified instead e.g. Edit.reflexive
  hiding (reflexive; reflexive-invert; symmetric)

open import Data.Nat.Base using (ℕ; suc; _+_; _≤_; z≤n; s≤s; _⊓_; _⊓′_; _<ᵇ_)
open import Data.Nat.Properties using (module ≤-Reasoning; ≤-antisym; ≤-trans; n≤1+n; ≤-refl; m⊓n≤m; ⊓≡⊓′; m⊓n≤n)
open import Data.Product.Base using (∃; _,_)

open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
open import Relation.Nullary using (Dec; does; yes; no; contradiction)

------------------------------------------------------------------------
-- DEFINITION OF DIST

-- To fix the issues we highlighted in 02-Edit,
-- we define Dist as the Edit with the smallest cost.
record Dist {A : Set a} {xs ys : [> A ]}
  (spl : Split xs) (spr : Split ys)
  (cost : ℕ)
  : Set a where
  constructor _,_
  field
    -- An edit from `spl` to `spr` with the stated cost
    edit : Edit spl spr cost
    -- A proof that all other edits are at least as expensive
    mini : ∀ cost' → Edit spl spr cost' → cost ≤ cost'
open Dist public

------------------------------------------------------------------------
-- DIST DEFINES A DISTANCE

-- Now that we have fixed the definition, we can prove that
-- `Dist` defines a distance:
-- 1. it is reflexive
-- 2. it is symmetric
-- 3. it is unique
-- 4. it satisfies the triangle inequality

-- REFLEXIVE (2 MARKS)
-- Prove that the distance from one split to itself is 0
reflexive : Dist spl spl 0
reflexive = (Edit.reflexive , λ cost _ → z≤n)

-- REFLEXIVE-INVERT (1 MARK)
reflexive-invert : Dist ([<] || xs) ([<] || ys) 0 → xs ≡ ys
reflexive-invert (edit , _) = Edit.reflexive-invert edit

-- SYMMETRIC (2 MARKS)
-- Prove that the distance is a symmetric relation
symmetric : Dist spl spr k → Dist spr spl k
symmetric (e , prf) = Edit.symmetric e , λ cost' e' → prf cost' (Edit.symmetric e')

-- UNIQUE (1 MARK)
-- Prove that the cost is unique
unique : Unique {A = A} Dist
unique spl spr k l dk dl = ≤-antisym (dk .mini l (dl .edit)) (dl .mini k (dk .edit))

-- TRIANGLE (2 MARKS)
-- Prove that Dist satisfies the triangle inequality
-- HINT: a direct proof will be horrible; try to reuse
-- some known facts instead.
triangle : Triangle {A = A} Dist
triangle spl spm spr k l m dk dl dm with Edit.compose (dk .edit) (dl .edit)
... | n , e , p = ≤-trans (dm .mini n e) p

------------------------------------------------------------------------
-- DISTANCE TO THE EMPTY SUFFIX

-- Prove that you can always find the distance
-- from the empty suffix to an arbitrary one.
fromEmpty : ∃ (Dist (sx || [>]) spr)
fromEmpty {sx = sx} {spr = sy || ys} =
  -- to make matters simpler, we split this definition into
  -- three separate functions defined below
  cEmpty sy ys , eEmpty sy ys , mEmpty sy ys where

  -- COST-EMPTY (1 MARK)
  -- Define the cost of turning an empty suffix into `ys`.
  cEmpty : (sy : [< A ]) (ys : [> A ]) → ℕ
  cEmpty sy ys = length> ys
  
-- EDIT-EMPTY (2 MARKS)
  -- Prove that you can deliver an edit with cost cEmpty
  eEmpty : ∀ sy ys → Edit (sx || [>]) (sy || ys) (cEmpty sy ys)
  eEmpty sy [>]       = done
  eEmpty sy (y :> ys) = delR (eEmpty (sy <: y) ys)
  
-- MINI-EMPTY (2 MARKS)
  -- Prove your edit has minimal cost
  mEmpty : ∀ sy ys →
    ∀ c → Edit (sx || [>]) (sy || ys) c →
    cEmpty sy ys ≤ c
  mEmpty sy [>]       c e        = z≤n
  mEmpty sy (x :> ys) c (delR e) = s≤s (mEmpty (sy <: x) ys _ e)

------------------------------------------------------------------------
-- DISTANCE ONE STEP AWAY

-- Looking at two splits with non-empty suffixes
--   sx || x :> xs
--   sy || y :> ys
-- we have a few move we can perform in the process of
-- building an edit from the first to the second. We can:
--   1. skip over both x and y
--   2. skip over x alone
--   3. skip over y alone
-- each by using an appropriate Edit constructor.

-- Let's build the function that choses the most efficient
-- strategy.

-- To make your life easier we are providing you with a small
-- library defining an efficient function taking the minimum
-- of three ℕ values, together with its properties.
open import lib.Min3
  using ( min3
        ; viewMin3; first; second; third
        ; min3[m,n,o]≤m; min3[m,n,o]≤n; min3[m,n,o]≤o
        )

step :
  -- Correspondingly, if you know:
  -- the distance after skipping over both `x` & `y`
  ∃ (Dist (sx <: x || xs) (sy <: y || ys)) →
  -- the distance after skipping over `x` alone
  ∃ (Dist (sx <: x || xs) (sy || y :> ys)) →
  -- the distance after skipping over `y` alone
  ∃ (Dist (sx || x :> xs) (sy <: y || ys)) →
  -- the ability to decide whether `x` is equal to `y`
  Dec (x ≡ y) →
  -----------------------------------------
  -- then you can compute the following distance
  ∃ (Dist (sx || x :> xs) (sy || y :> ys))
step
  {sx = sx} {x = x} {xs = xs} {sy = sy} {y = y} {ys = ys}
  (k , dxy) (l , dx) (m , dy) x≡?y =
  -- to make matters simpler, we split this definition into
  -- three separate functions defined below
  costStep x≡?y , editStep x≡?y , miniStep x≡?y where

   -- COST-STEP (1 MARK)
   costStep : Dec (x ≡ y) → ℕ
   costStep (yes _) = min3 k       (1 + l) (1 + m)
   costStep (no  _) = min3 (1 + k) (1 + l) (1 + m)
  
   -- EDIT-STEP (2 MARKS)
   editStep : (eq : Dec (x ≡ y)) → Edit (sx || x :> xs) (sy || y :> ys) (costStep eq)
   editStep (yes refl) with viewMin3 k (1 + l) (1 + m)
   ... | first  p = cast (sym p) (same (dxy .edit))
   ... | second p = cast (sym p) (delL (dx .edit))
   ... | third  p = cast (sym p) (delR (dy .edit))
   editStep (no _) with viewMin3 (1 + k) (1 + l) (1 + m)
   ... | first  p = cast (sym p) (swap (dxy .edit))
   ... | second p = cast (sym p) (delL (dx .edit))
   ... | third  p = cast (sym p) (delR (dy .edit))

   -- MINI-STEP (4 MARKS)
   -- Prove that your strategy is optimal
   --
   -- Proofs can be hard to read if you are not using the ≤-Reasoning kit
   -- so we open it for you:
   open ≤-Reasoning

   miniStep :
     (x≡?y : Dec (x ≡ y)) →
     ∀ c → Edit (sx || x :> xs) (sy || y :> ys) c →
     costStep x≡?y ≤ c
   --miniStep (yes p) c (delL e) = ≤-trans (min3[m,n,o]≤n k (1 + l) (1 + m)) (s≤s (dx .mini _ e))
   miniStep (yes p) c (delL e) = begin
     min3 k (1 + l) (1 + m) ≤⟨ min3[m,n,o]≤n k (1 + l) (1 + m) ⟩
     1 + l                  ≤⟨ s≤s (dx .mini _ e) ⟩
     c                      ∎
   miniStep (yes p) c (delR e) = begin
     min3 k (1 + l) (1 + m) ≤⟨ min3[m,n,o]≤o k (1 + l) (1 + m) ⟩
     1 + m                  ≤⟨ s≤s (dy .mini _ e) ⟩
     c                      ∎
   miniStep (yes p) c (same e) = begin
     min3 k (1 + l) (1 + m) ≤⟨ min3[m,n,o]≤m k (1 + l) (1 + m) ⟩
     k                      ≤⟨ dxy .mini _ e ⟩
     c                      ∎
   miniStep (yes refl) c (swap e) = begin
     min3 k (1 + l) (1 + m) ≤⟨ min3[m,n,o]≤m k (1 + l) (1 + m) ⟩
     k                      ≤⟨ n≤1+n k ⟩
     1 + k                  ≤⟨ s≤s (dxy .mini _ e) ⟩
     c                      ∎
   miniStep (no  p) c (delL e) = begin
     min3 (1 + k) (1 + l) (1 + m) ≤⟨ min3[m,n,o]≤n (1 + k) (1 + l) (1 + m) ⟩
     1 + l                         ≤⟨ s≤s (dx .mini _ e) ⟩
     c                             ∎
   miniStep (no  p) c (delR e) = begin
     min3 (1 + k) (1 + l) (1 + m) ≤⟨ min3[m,n,o]≤o (1 + k) (1 + l) (1 + m) ⟩
     1 + m                         ≤⟨ s≤s (dy .mini _ e) ⟩
     c                             ∎
   miniStep (no  p) c (swap e) = begin
     min3 (1 + k) (1 + l) (1 + m) ≤⟨ min3[m,n,o]≤m (1 + k) (1 + l) (1 + m) ⟩
     1 + k                         ≤⟨ s≤s (dxy .mini _ e) ⟩
     c                             ∎
   miniStep (no  p) c (same e) = contradiction refl p
