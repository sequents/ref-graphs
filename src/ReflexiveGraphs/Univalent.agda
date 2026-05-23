{- Univalent reflexive graphs.

   Ported from Ian Ray's "neutral" (TypeTopology) development to cubical Agda
   on top of the cubical-mini library.

   We provide some equivalent descriptions of univalent reflexive graphs (see
   the index of the original development for references to Sterling,
   Buchholtz, etc.)

   In this file we give some properties about fans (terminology borrowed from
   Sterling), which are analogous to singletons up to the edge relation. Then
   we provide some equivalent characterizations of univalent reflexive graphs.
   It is worth noting that, although Sterling makes no choice for the
   definition in his paper, we are required to. There is good reason to go with
   the 'propositional fans' definition as it simplifies many proofs later on.
-}

module ReflexiveGraphs.Univalent where

open import Prelude

open import ReflexiveGraphs.Type

private variable
  ℓ ℓ′ ℓ″ : Level

-- A small amount of backward equational reasoning, mirroring the chain
-- combinators used in the original development: a chain
--   A ←⟨ f ⟩ B ←⟨ g ⟩ C ▢
-- denotes the composite function C → A.

private
  _←⟨_⟩_ : (A : 𝒰 ℓ) {B : 𝒰 ℓ′} {C : 𝒰 ℓ″} → (B → A) → (C → B) → (C → A)
  (_ ←⟨ f ⟩ g) c = f (g c)
  infixr 0 _←⟨_⟩_

  _▢ : (A : 𝒰 ℓ) → A → A
  (_ ▢) a = a
  infix 3 _▢

-- If A is a proposition and B a holds, then B holds everywhere on A.
Π-from-prop : {A : 𝒰 ℓ} {B : A → 𝒰 ℓ′}
            → (a : A) → is-prop A → B a → (x : A) → B x
Π-from-prop {B} a A-prop b x = subst B (A-prop a x) b

module _ (𝓐 : Refl-Graph ℓ ℓ′) where

 fan : ⟨ 𝓐 ⟩ → 𝒰 (ℓ ⊔ ℓ′)
 fan x = Σ[ y ꞉ ⟨ 𝓐 ⟩ ] x ≈⟨ 𝓐 ⟩ y

 cofan : ⟨ 𝓐 ⟩ → 𝒰 (ℓ ⊔ ℓ′)
 cofan x = Σ[ y ꞉ ⟨ 𝓐 ⟩ ] y ≈⟨ 𝓐 ⟩ x

 -- We show that propositional fans imply propositional cofans and vice versa.
 -- The crux of the proofs is to observe that if (y , s) : cofan x for some x
 -- then (x , s) : fan y, the rest amounts to shuffling data within sigma
 -- types.

 prop-fan-to-cofan : ((x : ⟨ 𝓐 ⟩) → is-prop (fan x))
                   → ((x : ⟨ 𝓐 ⟩) → is-prop (cofan x))
 prop-fan-to-cofan fan-prop = chain (λ _ → refl)
  where
   chain : ((y' : ⟨ 𝓐 ⟩) → (y' , 𝓐 .rfl y') ＝ (y' , 𝓐 .rfl y'))
         → (x : ⟨ 𝓐 ⟩) → is-prop (cofan x)
   chain =
    ((x : ⟨ 𝓐 ⟩) → is-prop (cofan x))                                ←⟨ id ⟩
    ((x : ⟨ 𝓐 ⟩) → ((y , s) (y' , t) : cofan x)
       → _＝_ {A = cofan x} (y , s) (y' , t))                         ←⟨ II ⟩
    ((x y : ⟨ 𝓐 ⟩) (s : y ≈⟨ 𝓐 ⟩ x) (y' : ⟨ 𝓐 ⟩) (t : y' ≈⟨ 𝓐 ⟩ x)
       → _＝_ {A = cofan x} (y , s) (y' , t))                         ←⟨ III ⟩
    ((y x : ⟨ 𝓐 ⟩) (s : y ≈⟨ 𝓐 ⟩ x) (y' : ⟨ 𝓐 ⟩) (t : y' ≈⟨ 𝓐 ⟩ x)
       → _＝_ {A = cofan x} (y , s) (y' , t))                         ←⟨ IV ⟩
    ((y : ⟨ 𝓐 ⟩) ((x , s) : fan y) (y' : ⟨ 𝓐 ⟩) (t : y' ≈⟨ 𝓐 ⟩ x)
       → _＝_ {A = cofan x} (y , s) (y' , t))                         ←⟨ V ⟩
    ((y y' : ⟨ 𝓐 ⟩) (t : y' ≈⟨ 𝓐 ⟩ y)
       → _＝_ {A = cofan y} (y , ≈-refl 𝓐 y) (y' , t))                ←⟨ VI ⟩
    ((y' y : ⟨ 𝓐 ⟩) (t : y' ≈⟨ 𝓐 ⟩ y)
       → _＝_ {A = cofan y} (y , ≈-refl 𝓐 y) (y' , t))                ←⟨ VII ⟩
    ((y' : ⟨ 𝓐 ⟩) ((y , t) : fan y')
       → _＝_ {A = cofan y} (y , ≈-refl 𝓐 y) (y' , t))                ←⟨ VIII ⟩
    ((y' : ⟨ 𝓐 ⟩)
       → _＝_ {A = fan y'} (y' , ≈-refl 𝓐 y') (y' , ≈-refl 𝓐 y'))     ▢
    where
     II   = (λ f x (y , s) (y' , t) → f x y s y' t)
     III  = (λ f x y → f y x)
     IV   = (λ f y x s y' t → f y (x , s) y' t)
     V    = (λ f y → Π-from-prop (y , ≈-refl 𝓐 y) (fan-prop y) (f y))
     VI   = (λ f y' y → f y y')
     VII  = (λ f y' y t → f y' (y , t))
     VIII = (λ _ y' → Π-from-prop (y' , ≈-refl 𝓐 y') (fan-prop y') refl)

 prop-cofan-to-fan : ((x : ⟨ 𝓐 ⟩) → is-prop (cofan x))
                   → ((x : ⟨ 𝓐 ⟩) → is-prop (fan x))
 prop-cofan-to-fan co-prop = chain (λ _ → refl)
  where
   chain =
    ((x : ⟨ 𝓐 ⟩) → is-prop (fan x))                                  ←⟨ id ⟩
    ((x : ⟨ 𝓐 ⟩) → ((y , s) (y' , t) : fan x)
       → _＝_ {A = fan x} (y , s) (y' , t))                           ←⟨ II ⟩
    ((x y : ⟨ 𝓐 ⟩) (s : x ≈⟨ 𝓐 ⟩ y) (y' : ⟨ 𝓐 ⟩) (t : x ≈⟨ 𝓐 ⟩ y')
       → _＝_ {A = fan x} (y , s) (y' , t))                           ←⟨ III ⟩
    ((y x : ⟨ 𝓐 ⟩) (s : x ≈⟨ 𝓐 ⟩ y) (y' : ⟨ 𝓐 ⟩) (t : x ≈⟨ 𝓐 ⟩ y')
       → _＝_ {A = fan x} (y , s) (y' , t))                           ←⟨ IV ⟩
    ((y : ⟨ 𝓐 ⟩) ((x , s) : cofan y) (y' : ⟨ 𝓐 ⟩) (t : x ≈⟨ 𝓐 ⟩ y')
       → _＝_ {A = fan x} (y , s) (y' , t))                           ←⟨ V ⟩
    ((y y' : ⟨ 𝓐 ⟩) (t : y ≈⟨ 𝓐 ⟩ y')
       → _＝_ {A = fan y} (y , ≈-refl 𝓐 y) (y' , t))                  ←⟨ VI ⟩
    ((y' y : ⟨ 𝓐 ⟩) (t : y ≈⟨ 𝓐 ⟩ y')
       → _＝_ {A = fan y} (y , ≈-refl 𝓐 y) (y' , t))                  ←⟨ VII ⟩
    ((y' : ⟨ 𝓐 ⟩) ((y , t) : cofan y')
       → _＝_ {A = fan y} (y , ≈-refl 𝓐 y) (y' , t))                  ←⟨ VIII ⟩
    ((y' : ⟨ 𝓐 ⟩)
       → _＝_ {A = fan y'} (y' , ≈-refl 𝓐 y') (y' , ≈-refl 𝓐 y'))     ▢
    where
     II   = (λ f x (y , s) (y' , t) → f x y s y' t)
     III  = (λ f x y → f y x)
     IV   = (λ f y x s y' t → f y (x , s) y' t)
     V    = (λ f y → Π-from-prop (y , ≈-refl 𝓐 y) (co-prop y) (f y))
     VI   = (λ f y y' → f y' y)
     VII  = (λ f y' y t → f y' (y , t))
     VIII = (λ _ y' → Π-from-prop (y' , ≈-refl 𝓐 y') (co-prop y') refl)

 contr-fan-to-prop : ((x : ⟨ 𝓐 ⟩) → is-contr (fan x))
                   → ((x : ⟨ 𝓐 ⟩) → is-prop (fan x))
 contr-fan-to-prop fan-contr x = is-contr→is-prop (fan-contr x)

 prop-fan-to-contr : ((x : ⟨ 𝓐 ⟩) → is-prop (fan x))
                   → ((x : ⟨ 𝓐 ⟩) → is-contr (fan x))
 prop-fan-to-contr fan-prop x
  = inhabited-prop-is-contr (x , ≈-refl 𝓐 x) (fan-prop x)

 contr-fan-to-cofan : ((x : ⟨ 𝓐 ⟩) → is-contr (fan x))
                    → ((x : ⟨ 𝓐 ⟩) → is-contr (cofan x))
 contr-fan-to-cofan contr-fan x
  = inhabited-prop-is-contr (x , ≈-refl 𝓐 x)
     (prop-fan-to-cofan (λ - → is-contr→is-prop (contr-fan -)) x)

 prop-fan-to-contr-cofan : ((x : ⟨ 𝓐 ⟩) → is-prop (fan x))
                         → ((x : ⟨ 𝓐 ⟩) → is-contr (cofan x))
 prop-fan-to-contr-cofan fan-prop x
  = contr-fan-to-cofan (prop-fan-to-contr fan-prop) x

 contr-cofan-to-fan : ((x : ⟨ 𝓐 ⟩) → is-contr (cofan x))
                    → ((x : ⟨ 𝓐 ⟩) → is-contr (fan x))
 contr-cofan-to-fan contr-cofan x
  = inhabited-prop-is-contr (x , ≈-refl 𝓐 x)
     (prop-cofan-to-fan (λ - → is-contr→is-prop (contr-cofan -)) x)

 -- We give the canonical function from an identification to an edge.

 id-to-edge : {x y : ⟨ 𝓐 ⟩} → x ＝ y → x ≈⟨ 𝓐 ⟩ y
 id-to-edge {x} p = subst (λ z → x ≈⟨ 𝓐 ⟩ z) p (≈-refl 𝓐 x)

 -- If each fan is propositional then id-to-edge is an equivalence.

 module _ (prop-fans : (x : ⟨ 𝓐 ⟩) → is-prop (fan x)) (x y : ⟨ 𝓐 ⟩) where

  prop-fans-edge-to-id : x ≈⟨ 𝓐 ⟩ y → x ＝ y
  prop-fans-edge-to-id p = ap fst (prop-fans x (x , ≈-refl 𝓐 x) (y , p))

  -- The total map of id-to-edge sends a singleton type onto the fan of x,
  -- and both are contractible, so it is an equivalence.  By fibrewise
  -- equivalence this exhibits id-to-edge itself as an equivalence.

  prop-fans-gives-id-to-edge-equiv : is-equiv (id-to-edge {x} {y})
  prop-fans-gives-id-to-edge-equiv =
   total-is-equiv→fibrewise-is-equiv {f = λ _ → id-to-edge}
    (is-contr→is-equiv (singletonₚ-is-contr (x , refl))
                       (inhabited-prop-is-contr (x , ≈-refl 𝓐 x) (prop-fans x)))
    {y}

  id-to-edge-≃ : (x ＝ y) ≃ (x ≈⟨ 𝓐 ⟩ y)
  id-to-edge-≃ = id-to-edge , prop-fans-gives-id-to-edge-equiv

  prop-fans-gives-retraction : has-retraction (id-to-edge {x} {y})
  prop-fans-gives-retraction = ≅→to-has-retraction (≃→≅ id-to-edge-≃)

  id-are-retracts-of-edges : Retractₜ (x ＝ y) (x ≈⟨ 𝓐 ⟩ y)
  id-are-retracts-of-edges
   = qinv→retract id-to-edge (≅→qinv (≃→≅ id-to-edge-≃))

  prop-fans-gives-section : has-section (id-to-edge {x} {y})
  prop-fans-gives-section = ≅→to-has-section (≃→≅ id-to-edge-≃)

  edges-are-retracts-of-id : Retractₜ (x ≈⟨ 𝓐 ⟩ y) (x ＝ y)
  edges-are-retracts-of-id
   = qinv→retract⁻ id-to-edge (≅→qinv (≃→≅ id-to-edge-≃))

 id-to-edge-equiv-implies-prop-fans
  : ((x y : ⟨ 𝓐 ⟩) → is-equiv (id-to-edge {x} {y}))
  → ((x : ⟨ 𝓐 ⟩) → is-prop (fan x))
 id-to-edge-equiv-implies-prop-fans e x
  = is-contr→is-prop
     (≃→is-of-hlevel 0 ((total (λ _ → id-to-edge) , total-eqv) ⁻¹)
       (singletonₚ-is-contr (x , refl)))
  where
   total-eqv : is-equiv (total {P = x ＝_} {Q = λ z → x ≈⟨ 𝓐 ⟩ z} (λ _ → id-to-edge))
   total-eqv = fibrewise-is-equiv→total-is-equiv (λ {x'} → e x x')

 prop-fans-implies-id-to-edge-equiv
  : ((x : ⟨ 𝓐 ⟩) → is-prop (fan x))
  → ((x y : ⟨ 𝓐 ⟩) → is-equiv (id-to-edge {x} {y}))
 prop-fans-implies-id-to-edge-equiv prop-fans x y
  = prop-fans-gives-id-to-edge-equiv prop-fans x y

-- We now define univalent reflexive graphs in terms of propositional fans, but
-- one could use any of the equivalent characterizations.

is-univalent-refl-graph : (𝓐 : Refl-Graph ℓ ℓ′) → 𝒰 (ℓ ⊔ ℓ′)
is-univalent-refl-graph 𝓐 = (x : ⟨ 𝓐 ⟩) → is-prop (fan 𝓐 x)

record Univalent-Refl-Graph (ℓ ℓ′ : Level) : 𝒰 (ℓsuc (ℓ ⊔ ℓ′)) where
  constructor mk-univalent-refl-graph
  field
    urg-graph     : Refl-Graph ℓ ℓ′
    urg-univalent : is-univalent-refl-graph urg-graph

open Univalent-Refl-Graph public

-- We now record some boiler plate code for univalent reflexive graphs.

underlying-refl-graph : Univalent-Refl-Graph ℓ ℓ′ → Refl-Graph ℓ ℓ′
underlying-refl-graph 𝓐 = 𝓐 .urg-graph

syntax underlying-refl-graph 𝓐 = 𝓐 /ᵤ

underlying-refl-graph-is-univalent : (𝓐 : Univalent-Refl-Graph ℓ ℓ′)
                                   → is-univalent-refl-graph (𝓐 /ᵤ)
underlying-refl-graph-is-univalent 𝓐 = 𝓐 .urg-univalent

⟨_⟩ᵤ : Univalent-Refl-Graph ℓ ℓ′ → 𝒰 ℓ
⟨ 𝓐 ⟩ᵤ = ⟨ 𝓐 /ᵤ ⟩

edge-relᵤ : (𝓐 : Univalent-Refl-Graph ℓ ℓ′) → ⟨ 𝓐 ⟩ᵤ → ⟨ 𝓐 ⟩ᵤ → 𝒰 ℓ′
edge-relᵤ 𝓐 = edge-rel (𝓐 /ᵤ)

syntax edge-relᵤ 𝓐 x y = x ≈ᵤ⟨ 𝓐 ⟩ y

≈-reflᵤ : (𝓐 : Univalent-Refl-Graph ℓ ℓ′) → (x : ⟨ 𝓐 ⟩ᵤ) → x ≈ᵤ⟨ 𝓐 ⟩ x
≈-reflᵤ 𝓐 x = ≈-refl (𝓐 /ᵤ) x

id-equiv-edge : (𝓐 : Univalent-Refl-Graph ℓ ℓ′)
              → (x y : ⟨ 𝓐 ⟩ᵤ)
              → (x ＝ y) ≃ (x ≈ᵤ⟨ 𝓐 ⟩ y)
id-equiv-edge 𝓐 x y
 = (id-to-edge (𝓐 /ᵤ)
   , prop-fans-implies-id-to-edge-equiv (underlying-refl-graph 𝓐)
      (underlying-refl-graph-is-univalent 𝓐) x y)

edge-to-id : (𝓐 : Univalent-Refl-Graph ℓ ℓ′) {x y : ⟨ 𝓐 ⟩ᵤ}
           → x ≈ᵤ⟨ 𝓐 ⟩ y
           → x ＝ y
edge-to-id 𝓐 {x} {y} = is-equiv→inverse (id-equiv-edge 𝓐 x y .snd)

edge-to-id-preserves-refl : (𝓐 : Univalent-Refl-Graph ℓ ℓ′) {x : ⟨ 𝓐 ⟩ᵤ}
                          → edge-to-id 𝓐 (≈-refl (𝓐 /ᵤ) x) ＝ refl
edge-to-id-preserves-refl 𝓐 {x}
 = ap (edge-to-id 𝓐) (transport-refl (≈-refl (𝓐 /ᵤ) x) ⁻¹)
 ∙ is-equiv→unit (id-equiv-edge 𝓐 x x .snd) refl

-- We show univalence implies edge induction.
--
-- TODO: show they are also equivalent.

module _ (𝓐 : Refl-Graph ℓ ℓ′) where

 edge-induction : 𝒰ω
 edge-induction = {ℓ″ : Level} (P : (x y : ⟨ 𝓐 ⟩) → (x ≈⟨ 𝓐 ⟩ y) → 𝒰 ℓ″)
                → ((x : ⟨ 𝓐 ⟩) → P x x (≈-refl 𝓐 x))
                → (x y : ⟨ 𝓐 ⟩)
                → (p : x ≈⟨ 𝓐 ⟩ y)
                → P x y p

 univalence-implies-edge-induction : is-univalent-refl-graph 𝓐
                                   → edge-induction
 univalence-implies-edge-induction ua P R x y p
  = subst (λ t → P x (fst t) (snd t))
      (ua x (x , ≈-refl 𝓐 x) (y , p)) (R x)
