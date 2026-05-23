{- Univalent families.

   Ported from Ian Ray's "neutral" (TypeTopology) development to cubical Agda
   on top of the cubical-mini library.

   We define the notion of univalent family in terms of a reflexive graph
   image.  The terminology is borrowed from Jon Sterling's "Reflexive graph
   lenses in univalent foundations".
-}

module ReflexiveGraphs.UnivalentFamilies where

open import Prelude

open import ReflexiveGraphs.Type
open import ReflexiveGraphs.Univalent

private variable
  ℓ ℓ′ ℓ″ : Level

-- The reflexive graph image with carrier A on a family B : A → Type has
-- edges x ≈ y given by an equivalence B x ≃ B y of fibres.

refl-graph-image : (A : 𝒰 ℓ) → (A → 𝒰 ℓ′) → Refl-Graph ℓ ℓ′
refl-graph-image A B = mk-refl-graph A (λ x y → B x ≃ B y) (λ _ → id , id-is-equiv)

is-univalent-family : Σ[ A ꞉ 𝒰 ℓ ] (A → 𝒰 ℓ′) → 𝒰 (ℓ ⊔ ℓ′)
is-univalent-family (A , B) = is-univalent-refl-graph (refl-graph-image A B)

-- Equivalent characterizations of a univalent family of types.

id-to-equiv-family : {A : 𝒰 ℓ} {B : A → 𝒰 ℓ′}
                   → (x y : A)
                   → x ＝ y
                   → B x ≃ B y
id-to-equiv-family {A} {B} x y = id-to-edge (refl-graph-image A B) {x} {y}

is-univalent-family-implies-id-to-equiv
 : {A : 𝒰 ℓ} {B : A → 𝒰 ℓ′}
 → is-univalent-family (A , B)
 → (x y : A)
 → is-equiv (id-to-equiv-family x y)
is-univalent-family-implies-id-to-equiv {A} {B}
 = prop-fans-implies-id-to-edge-equiv (refl-graph-image A B)

id-to-equiv-family-implies-univalent-family
 : {A : 𝒰 ℓ} {B : A → 𝒰 ℓ′}
 → ((x y : A) → is-equiv (id-to-equiv-family x y))
 → is-univalent-family (A , B)
id-to-equiv-family-implies-univalent-family {A} {B}
 = id-to-edge-equiv-implies-prop-fans (refl-graph-image A B)

-- A univalent family of univalent reflexive graphs.

univalent-family-of-univalent-refl-graphs
 : Σ[ U ꞉ 𝒰 ℓ ] (U → Univalent-Refl-Graph ℓ′ ℓ″)
 → 𝒰 (ℓ ⊔ ℓ′)
univalent-family-of-univalent-refl-graphs (U , 𝓔)
 = is-univalent-refl-graph (refl-graph-image U (λ A → ⟨ 𝓔 A ⟩ᵤ))
