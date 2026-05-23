{- Basic constructions on (displayed) reflexive graphs.

   Ported from Ian Ray's "neutral" (TypeTopology) development to cubical Agda
   on top of the cubical-mini library.

   See the index of the original development for references to Sterling,
   Buchholtz, etc.
-}

module ReflexiveGraphs.DisplayedConstructions where

open import Prelude
  hiding (⟪_⟫; [_]; _⊗_; _⊕_; _ᵒᵖ)

open import Combinatorics.Power.Base
open import Data.Sum.Base using (inl; inr)

open import ReflexiveGraphs.Type
open import ReflexiveGraphs.Constructions
open import ReflexiveGraphs.Displayed

private variable
  ℓ ℓ′ ℓ″ ℓ‴ ℓᵗ ℓʷ : Level

-- Displayed constructions

-- Given a reflexive graph and a displayed reflexive graph over it we can
-- define the total reflexive graph as follows.

total-refl-graph : (𝓐 : Refl-Graph ℓ ℓ′)
                 → Displayed-Refl-Graph ℓᵗ ℓʷ 𝓐
                 → Refl-Graph (ℓ ⊔ ℓᵗ) (ℓ′ ⊔ ℓʷ)
total-refl-graph {ℓ′} {ℓʷ} 𝓐 𝓑 =
  mk-refl-graph (Σ[ x ꞉ ⟨ 𝓐 ⟩ ] ⟪ 𝓑 ⟫ x) EdgeR II
 where
  EdgeR : Σ[ x ꞉ ⟨ 𝓐 ⟩ ] ⟪ 𝓑 ⟫ x
    → Σ[ x ꞉ ⟨ 𝓐 ⟩ ] ⟪ 𝓑 ⟫ x
    → 𝒰 (ℓ′ ⊔ ℓʷ)
  EdgeR (a , b) (a' , b') = Σ[ p ꞉ a ≈⟨ 𝓐 ⟩ a' ] b ≈⟨ 𝓑 ⸴ p ⟩ b'
  II : (t : Σ[ x ꞉ ⟨ 𝓐 ⟩ ] ⟪ 𝓑 ⟫ x)
     → EdgeR t t
  II (a , b) = (≈-refl 𝓐 a , ≈-disp-refl 𝓑 b)

syntax total-refl-graph 𝓐 𝓑 = 𝓐 ﹐ 𝓑

-- We define the projection map from the total reflexive graph to the base
-- reflexive graph.

total-refl-graph-projection
 : {𝓐 : Refl-Graph ℓ ℓ′} (𝓑 : Displayed-Refl-Graph ℓᵗ ℓʷ 𝓐)
 → Refl-Graph-Hom (𝓐 ﹐ 𝓑) 𝓐
total-refl-graph-projection 𝓑 = mk-refl-graph-hom fst (λ t t' → fst) (λ _ → refl)

syntax total-refl-graph-projection 𝓑 = π 𝓑

-- We can give the constant displayed reflexive graph.

constant-displayed-reflexive-graph : (𝓐 : Refl-Graph ℓ ℓ′)
                                   → Refl-Graph ℓ″ ℓ‴
                                   → Displayed-Refl-Graph ℓ″ ℓ‴ 𝓐
constant-displayed-reflexive-graph 𝓐 𝓑 = mk-displayed-refl-graph EdgeR II (≈-refl 𝓑)
 where
  EdgeR : ⟨ 𝓐 ⟩ → 𝒰 _
  EdgeR x = ⟨ 𝓑 ⟩
  II : {x y : ⟨ 𝓐 ⟩} → x ≈⟨ 𝓐 ⟩ y → ⟨ 𝓑 ⟩ → ⟨ 𝓑 ⟩ → 𝒰 _
  II _ u v = u ≈⟨ 𝓑 ⟩ v

syntax constant-displayed-reflexive-graph 𝓐 𝓑 = 𝓐 * 𝓑

private
 observation₁ : (𝓐 : Refl-Graph ℓ ℓ′) (𝓑 : Refl-Graph ℓ″ ℓ‴)
              → (x : ⟨ 𝓐 ⟩)
              → [ 𝓐 * 𝓑 ] x ＝ 𝓑
 observation₁ 𝓐 𝓑 x = refl

 observation₂ : (𝓐 : Refl-Graph ℓ ℓ′) (𝓑 : Refl-Graph ℓ″ ℓ‴)
              → 𝓐 ﹐ (𝓐 * 𝓑) ＝ 𝓐 ⊗ 𝓑
 observation₂ 𝓐 𝓑 = refl

opposite-displayed-refl-graph
 : (𝓐 : Refl-Graph ℓ ℓ′)
 → Displayed-Refl-Graph ℓᵗ ℓʷ 𝓐
 → Displayed-Refl-Graph ℓᵗ ℓʷ (𝓐 ᵒᵖ)
opposite-displayed-refl-graph {ℓʷ} 𝓐 𝓑 = mk-displayed-refl-graph ⟪ 𝓑 ⟫ EdgeR (≈-disp-refl 𝓑)
 where
  EdgeR : {x y : ⟨ 𝓐 ⟩} (p : x ≈⟨ 𝓐 ᵒᵖ ⟩ y)
    → ⟪ 𝓑 ⟫ x → ⟪ 𝓑 ⟫ y → 𝒰 ℓʷ
  EdgeR p u v = v ≈⟨ 𝓑 ⸴ p ⟩ u

syntax opposite-displayed-refl-graph 𝓐 𝓑 = 𝓑 ᵒᵖ at 𝓐

private
 observation₄
  : (𝓐 : Refl-Graph ℓ ℓ′) (𝓑 : Displayed-Refl-Graph ℓᵗ ℓʷ 𝓐)
  → (𝓑 ᵒᵖ at 𝓐) ᵒᵖ at (𝓐 ᵒᵖ) ＝ 𝓑
 observation₄ 𝓐 𝓑 = refl

-- We can define the restriction of an iterated displayed reflexive graph.

restriction-iterated-displayed-refl-graph
 : {𝓐 : Refl-Graph ℓ ℓ′} (𝓑 : Displayed-Refl-Graph ℓᵗ ℓʷ 𝓐)
 → Displayed-Refl-Graph ℓᵗ ℓʷ (𝓐 ﹐ 𝓑)
 → (x : ⟨ 𝓐 ⟩)
 → Displayed-Refl-Graph ℓᵗ ℓʷ ([ 𝓑 ] x)
restriction-iterated-displayed-refl-graph {ℓᵗ} {ℓʷ} {𝓐} 𝓑 𝓒 x
 = mk-displayed-refl-graph EdgeR II III
 where
  EdgeR : ⟪ 𝓑 ⟫ x → 𝒰 ℓᵗ
  EdgeR u = ⟪ 𝓒 ⟫ (x , u)
  II : {u v : ⟪ 𝓑 ⟫ x} (p : u ≈⟨ 𝓑 ⸴ ≈-refl 𝓐 x ⟩ v)
     → ⟪ 𝓒 ⟫ (x , u) → ⟪ 𝓒 ⟫ (x , v) → 𝒰 ℓʷ
  II p c c' = c ≈⟨ 𝓒 ⸴ (≈-refl 𝓐 x , p) ⟩ c'
  III : {u : ⟪ 𝓑 ⟫ x} (c : EdgeR u)
      → c ≈⟨ 𝓒 ⸴ (≈-refl 𝓐 x , ≈-disp-refl 𝓑 u) ⟩ c
  III c = ≈-disp-refl 𝓒 c

syntax restriction-iterated-displayed-refl-graph 𝓑 𝓒 x = 𝓒 ∣ 𝓑 , x
