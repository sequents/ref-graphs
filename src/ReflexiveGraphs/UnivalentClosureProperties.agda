{- Closure properties of univalent reflexive graphs.

   Ported from Ian Ray's "neutral" (TypeTopology) development to cubical Agda
   on top of the cubical-mini library.

   Where the original assumes function extensionality (`Fun-Ext`) it is simply
   dropped here: cubical Agda has function extensionality natively.
-}

module ReflexiveGraphs.UnivalentClosureProperties where

open import Prelude
  hiding (⟪_⟫; [_]; _⊗_; _ᵒᵖ)

open import Combinatorics.Power.Base

open import ReflexiveGraphs.Type
open import ReflexiveGraphs.Displayed
open import ReflexiveGraphs.Constructions
open import ReflexiveGraphs.DisplayedConstructions
open import ReflexiveGraphs.Univalent
open import ReflexiveGraphs.DisplayedUnivalent

private variable
  ℓ ℓ′ ℓ″ ℓ‴ ℓᵗ ℓʷ : Level

-- The based path space is contractible.

private
  sing-contr : {A : 𝒰 ℓ} (x : A) → is-contr (Σ[ x′ ꞉ A ] (x ＝ x′))
  sing-contr x .fst        = x , refl
  sing-contr x .snd (_ , p) i = p i , λ j → p (i ∧ j)

-- Conceptually, a total reflexive graph is univalent when the base reflexive
-- graph and the displayed reflexive graph over it are both univalent.  We
-- 'contract away' edges using the univalence assumptions, in two steps.

total-component-fans-prop-lemma
 : (𝓐 : Refl-Graph ℓ ℓ′) (𝓑 : Displayed-Refl-Graph ℓᵗ ℓʷ 𝓐)
 → is-displayed-univalent-refl-graph 𝓐 𝓑
 → (x : ⟨ 𝓐 ⟩) (y : ⟪ 𝓑 ⟫ x)
 → ((y₀ , q₀) (y₁ , q₁) : fan ([ 𝓑 ] x) y)
 → _＝_ {A = fan (𝓐 ﹐ 𝓑) (x , y)}
        ((x , y₀) , (≈-refl 𝓐 x , q₀))
        ((x , y₁) , (≈-refl 𝓐 x , q₁))
total-component-fans-prop-lemma 𝓐 𝓑 ua-𝓑 x y
 = Π-from-prop (y , ≈-refl ([ 𝓑 ] x) y) (ua-𝓑 x y)
    (Π-from-prop (y , ≈-refl ([ 𝓑 ] x) y) (ua-𝓑 x y) refl)

total-fans-prop-lemma
 : (𝓐 : Refl-Graph ℓ ℓ′) (𝓑 : Displayed-Refl-Graph ℓᵗ ℓʷ 𝓐)
 → is-univalent-refl-graph 𝓐
 → is-displayed-univalent-refl-graph 𝓐 𝓑
 → (x : ⟨ 𝓐 ⟩) (y : ⟪ 𝓑 ⟫ x)
 → ((x₀ , p₀) (x₁ , p₁) : fan 𝓐 x)
 → (y₀ : ⟪ 𝓑 ⟫ x₀) (q₀ : y ≈⟨ 𝓑 ⸴ p₀ ⟩ y₀)
 → (y₁ : ⟪ 𝓑 ⟫ x₁) (q₁ : y ≈⟨ 𝓑 ⸴ p₁ ⟩ y₁)
 → _＝_ {A = fan (𝓐 ﹐ 𝓑) (x , y)}
        ((x₀ , y₀) , (p₀ , q₀)) ((x₁ , y₁) , (p₁ , q₁))
total-fans-prop-lemma 𝓐 𝓑 ua-𝓐 ua-𝓑 x y
 = Π-from-prop (x , ≈-refl 𝓐 x) (ua-𝓐 x)
    (Π-from-prop (x , ≈-refl 𝓐 x) (ua-𝓐 x)
     (λ y₀ q₀ y₁ q₁
       → total-component-fans-prop-lemma 𝓐 𝓑 ua-𝓑 x y (y₀ , q₀) (y₁ , q₁)))

univalence-closed-under-total
 : (𝓐 : Refl-Graph ℓ ℓ′) (𝓑 : Displayed-Refl-Graph ℓᵗ ℓʷ 𝓐)
 → is-univalent-refl-graph 𝓐
 → is-displayed-univalent-refl-graph 𝓐 𝓑
 → is-univalent-refl-graph (𝓐 ﹐ 𝓑)
univalence-closed-under-total 𝓐 𝓑 ua-𝓐 ua-𝓑
 (x , y) ((x₀ , y₀) , (p₀ , q₀)) ((x₁ , y₁) , (p₁ , q₁))
 = total-fans-prop-lemma 𝓐 𝓑 ua-𝓐 ua-𝓑 x y (x₀ , p₀) (x₁ , p₁) y₀ q₀ y₁ q₁

-- The remaining closure conditions are relatively straightforward.

univalence-closed-under-op : (𝓐 : Refl-Graph ℓ ℓ′)
                           → is-univalent-refl-graph 𝓐
                           → is-univalent-refl-graph (𝓐 ᵒᵖ)
univalence-closed-under-op 𝓐 𝓐-ua = prop-fan-to-cofan 𝓐 𝓐-ua

univalence-closed-under-op-op : (𝓐 : Refl-Graph ℓ ℓ′)
                              → is-univalent-refl-graph (𝓐 ᵒᵖ)
                              → is-univalent-refl-graph 𝓐
univalence-closed-under-op-op 𝓐 = univalence-closed-under-op (𝓐 ᵒᵖ)

univalence-closed-under-constant
 : (𝓐 : Refl-Graph ℓ ℓ′)
 → (𝓑 : Refl-Graph ℓ″ ℓ‴)
 → is-univalent-refl-graph 𝓑
 → is-displayed-univalent-refl-graph 𝓐 (𝓐 * 𝓑)
univalence-closed-under-constant 𝓐 𝓑 ua-𝓑 x = ua-𝓑

univalence-closed-under-×
 : (𝓐 : Refl-Graph ℓ ℓ′) (𝓐' : Refl-Graph ℓ″ ℓ‴)
 → is-univalent-refl-graph 𝓐
 → is-univalent-refl-graph 𝓐'
 → is-univalent-refl-graph (𝓐 ⊗ 𝓐')
univalence-closed-under-× 𝓐 𝓐' ua-𝓐 ua-𝓐'
 = univalence-closed-under-total 𝓐 (𝓐 * 𝓐') ua-𝓐
    (univalence-closed-under-constant 𝓐 𝓐' ua-𝓐')

-- Cubical Agda has function extensionality, so no `Fun-Ext` argument.

univalence-closed-under-Π : (A : 𝒰 ℓ″) (𝓑 : A → Refl-Graph ℓ ℓ′)
                          → ((x : A) → is-univalent-refl-graph (𝓑 x))
                          → is-univalent-refl-graph (∏ x ˸ A , (𝓑 x))
univalence-closed-under-Π A 𝓑 ua-𝓑 f
 = ≃→is-of-hlevel 1 (Σ-Π-distrib ⁻¹)
    (Π-is-of-hlevel 1 (λ x → ua-𝓑 x (f x)))

univalence-closed-under-cotensor : (A : 𝒰 ℓ″) (𝓑 : Refl-Graph ℓ ℓ′)
                                 → is-univalent-refl-graph 𝓑
                                 → is-univalent-refl-graph (A ➙ 𝓑)
univalence-closed-under-cotensor A 𝓑 ua-𝓑
 = univalence-closed-under-Π A (λ _ → 𝓑) (λ _ → ua-𝓑)

univalence-closed-under-Σ : (A : 𝒰 ℓ″) (𝓑 : A → Refl-Graph ℓ ℓ′)
                          → ((x : A) → is-univalent-refl-graph (𝓑 x))
                          → is-univalent-refl-graph (∐ x ˸ A , (𝓑 x))
univalence-closed-under-Σ A 𝓑 ua-𝓑 (x , y)
 = ≃→is-of-hlevel 1 fan-Σ-≃ (ua-𝓑 x y)
 where
  fan-Σ-≃ : fan (∐ x ˸ A , (𝓑 x)) (x , y) ≃ fan (𝓑 x) y
  fan-Σ-≃ =
      Σ-assoc ⁻¹
    ∙ Σ-ap-snd (λ _ → Σ-swap)
    ∙ Σ-assoc
    ∙ Σ-contract-fst (sing-contr x)
    ∙ Σ-ap-snd (λ y′ → =→≃ (ap (λ z → z ≈⟨ 𝓑 x ⟩ y′) (transport-refl y)))

univalence-closed-under-tensor : (A : 𝒰 ℓ″) (𝓑 : Refl-Graph ℓ ℓ′)
                               → is-univalent-refl-graph 𝓑
                               → is-univalent-refl-graph (∐ _ ˸ A , 𝓑)
univalence-closed-under-tensor A 𝓑 ua-𝓑
 = univalence-closed-under-Σ A (λ _ → 𝓑) (λ _ → ua-𝓑)

discrete-refl-graph-is-univalent : (A : 𝒰 ℓ) → is-univalent-refl-graph (Δ A)
discrete-refl-graph-is-univalent A x = is-contr→is-prop (sing-contr x)

codiscrete-refl-graph-is-univalent-when-prop
 : (A : 𝒰 ℓ)
 → is-prop A
 → is-univalent-refl-graph (codiscrete-reflexive-graph A)
codiscrete-refl-graph-is-univalent-when-prop A A-prop x
 = ≃→is-of-hlevel 1 (Σ-contract-snd (λ _ → lift tt , λ _ → refl)) A-prop

codiscrete-refl-graph-is-univalent-implies-prop
 : (A : 𝒰 ℓ)
 → is-univalent-refl-graph (codiscrete-reflexive-graph A)
 → is-prop A
codiscrete-refl-graph-is-univalent-implies-prop A ua-codis-A x y
 = ap fst (ua-codis-A x (x , lift tt) (y , lift tt))

univalence-closed-under-subgraph : (𝓐 : Refl-Graph ℓ ℓ′)
                                 → (S : ℙ ⟨ 𝓐 ⟩ ℓ″)
                                 → is-univalent-refl-graph 𝓐
                                 → is-univalent-refl-graph (refl-graph-⊆ 𝓐 S)
univalence-closed-under-subgraph 𝓐 S ua-𝓐 (x , s)
 = ≃→is-of-hlevel 1 fan-⊆-≃ (n-Type.carrier-is-tr (S x))
 where
  fan-⊆-≃ : fan (refl-graph-⊆ 𝓐 S) (x , s) ≃ (x ∈ S)
  fan-⊆-≃ =
      Σ-assoc ⁻¹
    ∙ Σ-ap-snd (λ _ → ×-swap)
    ∙ Σ-assoc
    ∙ Σ-contract-fst (inhabited-prop-is-contr (x , ≈-refl 𝓐 x) (ua-𝓐 x))

-- Displayed univalence properties

-- Closure under the function-displayed-RG construction:
-- given two displayed univalent reflexive graphs T₁, T₂ over a common base
-- 𝓒, the displayed RG of "logical-relation functions" between them is again
-- displayed-univalent.

private
  -- The underlying displayed RG of function pairs with logical-relation
  -- edges.  Pulled out so that `_⇒ᵈ_`'s univalence proof can refer to it
  -- without recurring on `_⇒ᵈ_` itself (which trips Agda's termination
  -- checker).
  ⇒ᵈ-graph
    : {𝓒 : Refl-Graph ℓ ℓ′}
      {ℓ₁ᵗ ℓ₁ʷ ℓ₂ᵗ ℓ₂ʷ : Level}
      (T₁ : Displayed-Univalent-Refl-Graph ℓ₁ᵗ ℓ₁ʷ 𝓒)
      (T₂ : Displayed-Univalent-Refl-Graph ℓ₂ᵗ ℓ₂ʷ 𝓒)
    → Displayed-Refl-Graph (ℓ₁ᵗ ⊔ ℓ₂ᵗ) (ℓ₁ᵗ ⊔ ℓ₁ʷ ⊔ ℓ₂ʷ) 𝓒
  ⇒ᵈ-graph T₁ T₂ .ob↓ γ
   = T₁ .durg-graph .ob↓ γ → T₂ .durg-graph .ob↓ γ
  ⇒ᵈ-graph T₁ T₂ .edge↓ {x = γ} {y = δ} e f g
   = (a : T₁ .durg-graph .ob↓ γ) (a' : T₁ .durg-graph .ob↓ δ)
     → T₁ .durg-graph .edge↓ e a a'
     → T₂ .durg-graph .edge↓ e (f a) (g a')
  ⇒ᵈ-graph T₁ T₂ .rfl↓ {x = γ} f a a' e =
    let ar = ap fst (T₁ .durg-univalent γ a (a' , e)
                       (a , T₁ .durg-graph .rfl↓ a))
    in id-to-edge (component-refl-graph (T₂ .durg-graph) γ) (ap f ar ⁻¹)

infixr 0 _⇒ᵈ_

_⇒ᵈ_ : {𝓒 : Refl-Graph ℓ ℓ′}
       {ℓ₁ᵗ ℓ₁ʷ ℓ₂ᵗ ℓ₂ʷ : Level}
       (T₁ : Displayed-Univalent-Refl-Graph ℓ₁ᵗ ℓ₁ʷ 𝓒)
       (T₂ : Displayed-Univalent-Refl-Graph ℓ₂ᵗ ℓ₂ʷ 𝓒)
     → Displayed-Univalent-Refl-Graph (ℓ₁ᵗ ⊔ ℓ₂ᵗ) (ℓ₁ᵗ ⊔ ℓ₁ʷ ⊔ ℓ₂ʷ) 𝓒
(T₁ ⇒ᵈ T₂) .durg-graph = ⇒ᵈ-graph T₁ T₂
_⇒ᵈ_ {𝓒 = 𝓒} T₁ T₂ .durg-univalent γ f =
  is-contr→is-prop
    (≃→is-of-hlevel 0 fan-≃ (singletonₚ-is-contr (f , refl)))
 where
  fibA = T₁ .durg-graph .ob↓ γ
  fibB = T₂ .durg-graph .ob↓ γ

  idext₁-≃ : (a a' : fibA)
           → T₁ .durg-graph .edge↓ (≈-refl 𝓒 γ) a a' ≃ (a ＝ a')
  idext₁-≃ a a' =
    (id-to-edge (component-refl-graph (T₁ .durg-graph) γ) ,
     prop-fans-implies-id-to-edge-equiv
       (component-refl-graph (T₁ .durg-graph) γ)
       (T₁ .durg-univalent γ) a a') ⁻¹

  idext₂-≃ : (p q : fibB)
           → T₂ .durg-graph .edge↓ (≈-refl 𝓒 γ) p q ≃ (p ＝ q)
  idext₂-≃ p q =
    (id-to-edge (component-refl-graph (T₂ .durg-graph) γ) ,
     prop-fans-implies-id-to-edge-equiv
       (component-refl-graph (T₂ .durg-graph) γ)
       (T₂ .durg-univalent γ) p q) ⁻¹

  fan-≃ : fan (component-refl-graph (⇒ᵈ-graph T₁ T₂) γ) f
        ≃ (Σ[ g ꞉ (fibA → fibB) ] (f ＝ g))
  fan-≃ = Σ-ap-snd λ g →
       Π-cod-≃ (λ a → Π-cod-≃ λ a' →
                       function-≃ (idext₁-≃ a a') (id , id-is-equiv))
    ∙  Π-cod-≃ (λ a → curry-≃
                    ∙ Π-contract-dom (singletonₚ-is-contr (a , refl)))
    ∙  Π-cod-≃ (λ a → idext₂-≃ (f a) (g a))
    ∙  fun-ext-≃ ⁻¹
