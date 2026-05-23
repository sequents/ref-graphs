{- Basic constructions on (displayed) reflexive graphs.

   Ported from Ian Ray's "neutral" (TypeTopology) development to cubical Agda
   on top of the cubical-mini library.

   See the index of the original development for references to Sterling,
   Buchholtz, etc.
-}

module ReflexiveGraphs.Constructions where

open import Prelude
  hiding (⟪_⟫; [_]; _⊗_; _⊕_; _ᵒᵖ)

open import Combinatorics.Power.Base
open import Data.Sum.Base using (inl; inr)

open import ReflexiveGraphs.Type
open import ReflexiveGraphs.Displayed

private variable
  ℓ ℓ′ ℓ″ ℓ‴ ℓᵗ ℓʷ : Level

-- We define the binary product and binary sums of reflexive graphs.

refl-graph-× : Refl-Graph ℓ ℓ′
             → Refl-Graph ℓ″ ℓ‴
             → Refl-Graph (ℓ ⊔ ℓ″) (ℓ′ ⊔ ℓ‴)
refl-graph-× 𝓐₁ 𝓐₂ .ob = ⟨ 𝓐₁ ⟩ × ⟨ 𝓐₂ ⟩
refl-graph-× 𝓐₁ 𝓐₂ .edge (x₁ , x₂) (y₁ , y₂) = (x₁ ≈⟨ 𝓐₁ ⟩ y₁) × (x₂ ≈⟨ 𝓐₂ ⟩ y₂)
refl-graph-× 𝓐₁ 𝓐₂ .rfl (x₁ , x₂) = ≈-refl 𝓐₁ x₁ , ≈-refl 𝓐₂ x₂

syntax refl-graph-× 𝓐 𝓐' = 𝓐 ⊗ 𝓐'

refl-graph-+ : Refl-Graph ℓ ℓ′
             → Refl-Graph ℓ″ ℓ‴
             → Refl-Graph (ℓ ⊔ ℓ″) (ℓ′ ⊔ ℓ‴)
refl-graph-+ {ℓ′} {ℓ‴} 𝓐 𝓐' = mk-refl-graph (⟨ 𝓐 ⟩ ⊎ ⟨ 𝓐' ⟩) EdgeR II
 where
  EdgeR : ⟨ 𝓐 ⟩ ⊎ ⟨ 𝓐' ⟩ → ⟨ 𝓐 ⟩ ⊎ ⟨ 𝓐' ⟩ → 𝒰 (ℓ′ ⊔ ℓ‴)
  EdgeR (inl x) (inl y) = Lift ℓ‴ (x ≈⟨ 𝓐 ⟩ y)
  EdgeR (inl x) (inr y) = Lift (ℓ′ ⊔ ℓ‴) ⊥ₜ
  EdgeR (inr x) (inl y) = Lift (ℓ′ ⊔ ℓ‴) ⊥ₜ
  EdgeR (inr x) (inr y) = Lift ℓ′ (x ≈⟨ 𝓐' ⟩ y)
  II : (t : ⟨ 𝓐 ⟩ ⊎ ⟨ 𝓐' ⟩) → EdgeR t t
  II (inl x) = lift (≈-refl 𝓐 x)
  II (inr x) = lift (≈-refl 𝓐' x)

syntax refl-graph-+ 𝓐 𝓐' = 𝓐 ⊕ 𝓐'

-- Of course, we can generalize to products of reflexive graphs as follows.

refl-graph-Π : (A : 𝒰 ℓ″)
             → (A → Refl-Graph ℓ ℓ′)
             → Refl-Graph (ℓ″ ⊔ ℓ) (ℓ″ ⊔ ℓ′)
refl-graph-Π {ℓ″} {ℓ} {ℓ′} A 𝓑
 = mk-refl-graph ((x : A) → ⟨ 𝓑 x ⟩) EdgeR II
 where
  EdgeR : ((x : A) → ⟨ 𝓑 x ⟩)
    → ((x : A) → ⟨ 𝓑 x ⟩)
    → 𝒰 (ℓ″ ⊔ ℓ′)
  EdgeR f f' = (x : A) → f x ≈⟨ 𝓑 x ⟩ f' x
  II : (f : (x : A) → ⟨ 𝓑 x ⟩) → EdgeR f f
  II f x = ≈-refl (𝓑 x) (f x)

syntax refl-graph-Π A (λ x → 𝓑) = ∏ x ˸ A , 𝓑

-- We define the coproduct of reflexive graphs in terms of sigma types.

refl-graph-Σ : (A : 𝒰 ℓ″)
             → (A → Refl-Graph ℓ ℓ′)
             → Refl-Graph (ℓ″ ⊔ ℓ) (ℓ″ ⊔ ℓ′)
refl-graph-Σ {ℓ″} {ℓ} {ℓ′} A 𝓑
 = mk-refl-graph (Σ[ x ꞉ A ] ⟨ 𝓑 x ⟩) EdgeR II
 where
  EdgeR : Σ[ x ꞉ A ] ⟨ 𝓑 x ⟩
    → Σ[ x ꞉ A ] ⟨ 𝓑 x ⟩
    → 𝒰 (ℓ″ ⊔ ℓ′)
  EdgeR (a , b) (a' , b')
   = Σ[ p ꞉ a ＝ a' ] subst (λ - → ⟨ 𝓑 - ⟩) p b ≈⟨ 𝓑 a' ⟩ b'
  II : (t : Σ[ x ꞉ A ] ⟨ 𝓑 x ⟩) → EdgeR t t
  II (a , b)
   = (refl , subst (λ z → z ≈⟨ 𝓑 a ⟩ b) (transport-refl b ⁻¹) (≈-refl (𝓑 a) b))

syntax refl-graph-Σ A (λ x → 𝓑) = ∐ x ˸ A , 𝓑

-- The tensor and cotensor of reflexive graphs can be defined in terms of
-- product and coproduct.

cotensor-refl-graph : 𝒰 ℓ″
                    → Refl-Graph ℓ ℓ′
                    → Refl-Graph (ℓ″ ⊔ ℓ) (ℓ″ ⊔ ℓ′)
cotensor-refl-graph A 𝓑 = ∏ _ ˸ A , 𝓑

syntax cotensor-refl-graph A 𝓑 = A ➙ 𝓑

tensor-refl-graph : 𝒰 ℓ″
                  → Refl-Graph ℓ ℓ′
                  → Refl-Graph (ℓ″ ⊔ ℓ) (ℓ″ ⊔ ℓ′)
tensor-refl-graph A 𝓑 = ∐ _ ˸ A , 𝓑

𝕌 : ∀ ℓ → Refl-Graph (ℓsuc ℓ) (ℓsuc ℓ)
𝕌 ℓ .ob = 𝒰 ℓ
𝕌 ℓ .edge A B = A → B → 𝒰 ℓ
𝕌 ℓ .rfl A x y = x ＝ y

-- We have a canonical discrete reflexive graph given by the identity type.
-- On the other end of the extreme we have the codiscrete reflexive graph.

discrete-reflexive-graph : 𝒰 ℓ → Refl-Graph ℓ ℓ
discrete-reflexive-graph A = mk-refl-graph A _＝_ (λ _ → refl)

syntax discrete-reflexive-graph A = Δ A

codiscrete-reflexive-graph : 𝒰 ℓ → Refl-Graph ℓ ℓ
codiscrete-reflexive-graph {ℓ} A = mk-refl-graph A (λ _ _ → Lift ℓ ⊤ₜ) (λ _ → lift tt)

-- We can restrict a reflexive graph structure to a subset of the carrier of a
-- reflexive graph.

refl-graph-⊆ : (𝓐 : Refl-Graph ℓ ℓ′)
             → ℙ ⟨ 𝓐 ⟩ ℓ″
             → Refl-Graph (ℓ ⊔ ℓ″) ℓ′
refl-graph-⊆ {ℓ′} 𝓐 S = mk-refl-graph Carrier EdgeR II
 where
  Carrier = Σ[ x ꞉ ⟨ 𝓐 ⟩ ] x ∈ S
  EdgeR : Carrier → Carrier → 𝒰 ℓ′
  EdgeR (x , _) (y , _) = x ≈⟨ 𝓐 ⟩ y
  II : (p : Carrier) → EdgeR p p
  II (x , _) = ≈-refl 𝓐 x

-- We can give opposite constructions for (displayed) reflexive graphs.

opposite-refl-graph : Refl-Graph ℓ ℓ′ → Refl-Graph ℓ ℓ′
opposite-refl-graph {ℓ′} 𝓐 = mk-refl-graph ⟨ 𝓐 ⟩ EdgeR (≈-refl 𝓐)
 where
  EdgeR : ⟨ 𝓐 ⟩ → ⟨ 𝓐 ⟩ → 𝒰 ℓ′
  EdgeR x y = y ≈⟨ 𝓐 ⟩ x

syntax opposite-refl-graph 𝓐 = 𝓐 ᵒᵖ

private
 observation₀ : (𝓐 : Refl-Graph ℓ ℓ′)
              → (𝓐 ᵒᵖ) ᵒᵖ ＝ 𝓐
 observation₀ 𝓐 = refl
