{- Reflexive graphs.

   Ported from Ian Ray's "neutral" (TypeTopology) development to cubical Agda
   on top of the cubical-mini library.

   We give the definition of reflexive graph following Jonathan Sterling's
   treatment in "Reflexive graph lenses in univalent foundations"
   (see https://doi.org/10.48550/arXiv.2404.07854).
-}

module ReflexiveGraphs.Type where

open import Prelude

private variable
  ℓ ℓ′ ℓ″ ℓ‴ : Level

-- A reflexive graph consists of a type, a binary type valued relation and a
-- reflexivity datum.

record Refl-Graph (ℓ ℓ′ : Level) : 𝒰 (ℓsuc (ℓ ⊔ ℓ′)) where
  constructor mk-refl-graph
  field
    ob   : 𝒰 ℓ
    edge : ob → ob → 𝒰 ℓ′
    rfl  : (x : ob) → edge x x

open Refl-Graph public

-- We provide boiler plate and syntax which allows us to conveniently discuss
-- the components of a reflexive graph.

⟨_⟩ : Refl-Graph ℓ ℓ′ → 𝒰 ℓ
⟨ 𝓐 ⟩ = 𝓐 .ob

edge-rel : (𝓐 : Refl-Graph ℓ ℓ′) → ⟨ 𝓐 ⟩ → ⟨ 𝓐 ⟩ → 𝒰 ℓ′
edge-rel 𝓐 = 𝓐 .edge

syntax edge-rel 𝓐 x y = x ≈⟨ 𝓐 ⟩ y

≈-refl : (𝓐 : Refl-Graph ℓ ℓ′) → (x : ⟨ 𝓐 ⟩) → x ≈⟨ 𝓐 ⟩ x
≈-refl 𝓐 = 𝓐 .rfl

-- We define homomorphisms of reflexive graphs.

record Refl-Graph-Hom (𝓐 : Refl-Graph ℓ ℓ′) (𝓐' : Refl-Graph ℓ″ ℓ‴)
                     : 𝒰 (ℓ ⊔ ℓ′ ⊔ ℓ″ ⊔ ℓ‴) where
 constructor mk-refl-graph-hom
 field
  func        : ⟨ 𝓐 ⟩ → ⟨ 𝓐' ⟩
  pres-≈      : (x y : ⟨ 𝓐 ⟩) → x ≈⟨ 𝓐 ⟩ y → func x ≈⟨ 𝓐' ⟩ func y
  pres-≈-refl : (x : ⟨ 𝓐 ⟩) → pres-≈ x x (≈-refl 𝓐 x) ＝ ≈-refl 𝓐' (func x)

open Refl-Graph-Hom public
