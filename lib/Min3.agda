------------------------------------------------------------------------
-- An efficient function to take the min of 3 natural numbers,
-- together with properties
------------------------------------------------------------------------

module lib.Min3 where

open import Data.Bool.Base using (true; false)
open import Data.Nat.Base using (ℕ; _<ᵇ_; _≤_; _⊓_; _⊓′_)
open import Data.Nat.Properties using (module ≤-Reasoning; m⊓n≤m; ⊓≡⊓′; m⊓n≤n)

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- The function taking the minimum of 3 natural numbers
-- Note that we use the efficient definition _⊓′_ rather than
-- the proof-friendly definition _⊓_.
min3 : (k l m : ℕ) → ℕ
min3 k l m = k ⊓′ l ⊓′ m

------------------------------------------------------------------------
-- View of the result of min3

data Min3 (k l m : ℕ) : Set where
  first  : min3 k l m ≡ k → Min3 k l m
  second : min3 k l m ≡ l → Min3 k l m
  third  : min3 k l m ≡ m → Min3 k l m

-- The result of min3 is equal to one of its inputs
viewMin3 : (k l m : ℕ) → Min3 k l m
viewMin3 k l m with first {k} {l} {m} | second {k} {l} {m} | third {k} {l} {m}
... | f | s | t with k <ᵇ l
viewMin3 k l m | f | s | t | false with l <ᵇ m
... | true  = s refl
... | false = t refl
viewMin3 k l m | f | s | t | true with k <ᵇ m
... | true = f refl
... | false = t refl

------------------------------------------------------------------------
-- min3 is smaller than each of its arguments


min3[m,n,o]≤m : ∀ m n o → m ⊓′ n ⊓′ o ≤ m
min3[m,n,o]≤m m n o = begin
  m ⊓′ n ⊓′ o ≡⟨ ⊓≡⊓′ (m ⊓′ n) o ⟨
  m ⊓′ n ⊓ o  ≤⟨ m⊓n≤m (m ⊓′ n) o ⟩
  m ⊓′ n      ≡⟨ ⊓≡⊓′ m n ⟨
  m ⊓ n       ≤⟨ m⊓n≤m m n ⟩
  m           ∎
  where open ≤-Reasoning

min3[m,n,o]≤n : ∀ m n o → m ⊓′ n ⊓′ o ≤ n
min3[m,n,o]≤n m n o = begin
  m ⊓′ n ⊓′ o ≡⟨ ⊓≡⊓′ (m ⊓′ n) o ⟨
  m ⊓′ n ⊓ o  ≤⟨ m⊓n≤m (m ⊓′ n) o ⟩
  m ⊓′ n      ≡⟨ ⊓≡⊓′ m n ⟨
  m ⊓ n       ≤⟨ m⊓n≤n m n ⟩
  n           ∎
  where open ≤-Reasoning

min3[m,n,o]≤o : ∀ m n o → m ⊓′ n ⊓′ o ≤ o
min3[m,n,o]≤o m n o = begin
  m ⊓′ n ⊓′ o ≡⟨ ⊓≡⊓′ (m ⊓′ n) o ⟨
  m ⊓′ n ⊓ o  ≤⟨ m⊓n≤n (m ⊓′ n) o ⟩
  o           ∎
  where open ≤-Reasoning
