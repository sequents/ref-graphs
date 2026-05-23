{- Univalent displayed reflexive graphs.

   Ported from Ian Ray's "neutral" (TypeTopology) development to cubical Agda
   on top of the cubical-mini library.

   We define what it means for a displayed reflexive graph to be univalent
   (see the index of the original development for references to Sterling,
   Buchholtz, etc.)
-}

module ReflexiveGraphs.DisplayedUnivalent where

open import Prelude
  hiding (⟪_⟫; [_])

open import ReflexiveGraphs.Type
open import ReflexiveGraphs.Displayed
open import ReflexiveGraphs.Univalent

private variable
  ℓ ℓ′ ℓᵗ ℓʷ : Level

-- A displayed reflexive graph is univalent when each of its components (or
-- fibres) is univalent.

is-displayed-univalent-refl-graph : (𝓐 : Refl-Graph ℓ ℓ′)
                                    (𝓑 : Displayed-Refl-Graph ℓᵗ ℓʷ 𝓐)
                                  → 𝒰 (ℓ ⊔ ℓᵗ ⊔ ℓʷ)
is-displayed-univalent-refl-graph 𝓐 𝓑 =
  (x : ⟨ 𝓐 ⟩) → is-univalent-refl-graph ([ 𝓑 ] x)

record Displayed-Univalent-Refl-Graph (ℓᵗ ℓʷ : Level) (𝓐 : Refl-Graph ℓ ℓ′)
                                     : 𝒰 (ℓ ⊔ ℓ′ ⊔ ℓsuc (ℓᵗ ⊔ ℓʷ)) where
  constructor mk-displayed-univalent-refl-graph
  field
    durg-graph     : Displayed-Refl-Graph ℓᵗ ℓʷ 𝓐
    durg-univalent : is-displayed-univalent-refl-graph 𝓐 durg-graph

open Displayed-Univalent-Refl-Graph public

underlying-displayed-refl-graph : {𝓐 : Refl-Graph ℓ ℓ′}
                                → Displayed-Univalent-Refl-Graph ℓᵗ ℓʷ 𝓐
                                → Displayed-Refl-Graph ℓᵗ ℓʷ 𝓐
underlying-displayed-refl-graph 𝓑 = 𝓑 .durg-graph

syntax underlying-displayed-refl-graph 𝓑 = 𝓑 ∣ᵤ
