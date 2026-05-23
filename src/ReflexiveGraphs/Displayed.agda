{- Displayed reflexive graphs.

   Ported from Ian Ray's "neutral" (TypeTopology) development to cubical Agda
   on top of the cubical-mini library.

   Given a reflexive graph (A , ≈), a displayed reflexive graph over A
   consists of a type family B : A → Type together with a reflexive relation
   ≈ₚ : B x → B y → Type, for every x, y : A and p : x ≈ y.
-}

module ReflexiveGraphs.Displayed where

open import Prelude
  hiding (⟪_⟫)

open import ReflexiveGraphs.Type

private variable
  ℓ ℓ′ ℓ″ ℓ‴ ℓᵗ ℓʷ ℓᵗ′ ℓʷ′ : Level

record Displayed-Refl-Graph (ℓᵗ ℓʷ : Level) (𝓐 : Refl-Graph ℓ ℓ′)
                          : 𝒰 (ℓ ⊔ ℓ′ ⊔ ℓsuc (ℓᵗ ⊔ ℓʷ)) where
  constructor mk-displayed-refl-graph
  field
    ob↓   : ⟨ 𝓐 ⟩ → 𝒰 ℓᵗ
    edge↓ : {x y : ⟨ 𝓐 ⟩} (p : x ≈⟨ 𝓐 ⟩ y) → ob↓ x → ob↓ y → 𝒰 ℓʷ
    rfl↓  : {x : ⟨ 𝓐 ⟩} (u : ob↓ x) → edge↓ (≈-refl 𝓐 x) u u

open Displayed-Refl-Graph public

-- Just as with reflexive graphs we add some boiler plate and syntax to work
-- more easily with displayed reflexive graphs.

module _ {𝓐 : Refl-Graph ℓ ℓ′} where

 ⟪_⟫ : Displayed-Refl-Graph ℓᵗ ℓʷ 𝓐 → ⟨ 𝓐 ⟩ → 𝒰 ℓᵗ
 ⟪ 𝓑 ⟫ = 𝓑 .ob↓

 displayed-edge-rel : (𝓑 : Displayed-Refl-Graph ℓᵗ ℓʷ 𝓐)
                    → {x y : ⟨ 𝓐 ⟩} (p : x ≈⟨ 𝓐 ⟩ y)
                    → ⟪ 𝓑 ⟫ x → ⟪ 𝓑 ⟫ y → 𝒰 ℓʷ
 displayed-edge-rel 𝓑 = 𝓑 .edge↓

 syntax displayed-edge-rel 𝓑 p u v = u ≈⟨ 𝓑 ⸴ p ⟩ v

 ≈-disp-refl : (𝓑 : Displayed-Refl-Graph ℓᵗ ℓʷ 𝓐)
             → {x : ⟨ 𝓐 ⟩} (u : ⟪ 𝓑 ⟫ x)
             → u ≈⟨ 𝓑 ⸴ ≈-refl 𝓐 x ⟩ u
 ≈-disp-refl 𝓑 = 𝓑 .rfl↓

 -- We show that each component of a displayed reflexive graph is itself a
 -- reflexive graph.

 component-refl-graph : Displayed-Refl-Graph ℓᵗ ℓʷ 𝓐
                      → ⟨ 𝓐 ⟩
                      → Refl-Graph ℓᵗ ℓʷ
 component-refl-graph 𝓑 x
  = mk-refl-graph (⟪ 𝓑 ⟫ x) (displayed-edge-rel 𝓑 (≈-refl 𝓐 x)) (≈-disp-refl 𝓑)

 syntax component-refl-graph 𝓑 x = [ 𝓑 ] x

-- Displayed reflexive graph homomorphism.

record Displayed-Refl-Graph-Hom
  {𝓐 : Refl-Graph ℓ ℓ′} {𝓐' : Refl-Graph ℓ″ ℓ‴}
  (F : Refl-Graph-Hom 𝓐 𝓐')
  (𝓑 : Displayed-Refl-Graph ℓᵗ ℓʷ 𝓐)
  (𝓑' : Displayed-Refl-Graph ℓᵗ′ ℓʷ′ 𝓐')
  : 𝒰 (ℓ ⊔ ℓ′ ⊔ ℓᵗ ⊔ ℓʷ ⊔ ℓᵗ′ ⊔ ℓʷ′) where
  constructor mk-displayed-refl-graph-hom
  field
    G : (x : ⟨ 𝓐 ⟩) → ⟪ 𝓑 ⟫ x → ⟪ 𝓑' ⟫ (F .func x)
    G' : (x y : ⟨ 𝓐 ⟩) (p : x ≈⟨ 𝓐 ⟩ y) (u : ⟪ 𝓑 ⟫ x) (v : ⟪ 𝓑 ⟫ y)
       → u ≈⟨ 𝓑 ⸴ p ⟩ v
       → (G x u) ≈⟨ 𝓑' ⸴ (F .pres-≈ x y p) ⟩ (G y v)
    G-pres-refl : (x : ⟨ 𝓐 ⟩) (u : ⟪ 𝓑 ⟫ x)
                → G' x x (≈-refl 𝓐 x) u u (≈-disp-refl 𝓑 u)
                ＝ subst (λ - → (G x u) ≈⟨ 𝓑' ⸴ - ⟩ (G x u))
                    (F .pres-≈-refl x ⁻¹) (≈-disp-refl 𝓑' (G x u))

open Displayed-Refl-Graph-Hom public
