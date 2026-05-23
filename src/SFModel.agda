{- A reflexive-graph model of System F, displayed style.

   Type contexts are interpreted as reflexive graphs (the n-fold product of
   the universe reflexive graph 𝕌).  A type Δ ⊢ A is interpreted directly as
   a *displayed univalent reflexive graph* (DURG) over ⟦Δ⟧.  Its two fields:

     * `durg-graph`     : the displayed reflexive graph
                          (fibre `ob↓`, relational interpretation `edge↓`,
                           reflexivity datum `rfl↓`),
     * `durg-univalent` : identity extension — each component reflexive graph
                          `[ durg-graph ] γ` is univalent (its fans are
                          propositional).

   The IEL content sits in `durg-univalent`; what `SemTy` used to bundle as a
   direct equivalence `R (≈-refl) u v ≃ (u ＝ v)` is now the same statement in
   the propositional-fans form, equivalent by `Univalent.agda`.

   Following Atkey's Coq model, the carrier of `⟦∀'A⟧` bundles each
   polymorphic function with its parametricity witness — so `rfl↓` for `∀'`
   is just the projection of that witness, with no parametricity axiom
   required.

   The `⇒` case is delegated to the closure lemma `_⇒ᵈ_` in
   `ReflexiveGraphs.UnivalentClosureProperties`.

   Holes:
     * `durg-univalent` for `∀'` — the identity-extension lemma for the
       polymorphic type; provable (no axiom) using IEL of A and funext.
   `∀'` raises the universe level (see `lvl` below): this is predicative ∀ —
   quantification over the `𝒰 0ℓ` of object types.
-}

module SFModel where

open import Prelude
  hiding (_⇒_; _∙_; _∈_; [_])
open import SystemF
open import ReflexiveGraphs.Type
open import ReflexiveGraphs.Constructions
  hiding (discrete-reflexive-graph)
open import ReflexiveGraphs.Displayed
open import ReflexiveGraphs.Univalent
open import ReflexiveGraphs.DisplayedUnivalent
open import ReflexiveGraphs.UnivalentClosureProperties

private variable
  ℓ ℓ′ ℓ″ : Level

-- Type contexts as reflexive graphs: ⟦Δ⟧ is 𝕌 × ⋯ × 𝕌, one factor per type
-- variable.  A point is a tuple of types, an edge a tuple of relations, a
-- reflexive edge a tuple of identity types.

⟦_⟧con' : Con' → Refl-Graph (ℓsuc 0ℓ) (ℓsuc 0ℓ)
⟦ ∙ ⟧con'    = codiscrete-reflexive-graph (Lift (ℓsuc 0ℓ) ⊤)
⟦ Δ ,* ⟧con' = refl-graph-× ⟦ Δ ⟧con' (𝕌 0ℓ)

-- Looking a type variable up in a context point / edge.

lookup : {Δ : Con'} → ⟨ ⟦ Δ ⟧con' ⟩ → *∈ Δ → 𝒰
lookup {Δ = Δ ,*} (γ , X) vz      = X
lookup {Δ = Δ ,*} (γ , X) (vs ix) = lookup γ ix

lookup-edge : {Δ : Con'} {γ δ : ⟨ ⟦ Δ ⟧con' ⟩} → γ ≈⟨ ⟦ Δ ⟧con' ⟩ δ
            → (ix : *∈ Δ) → lookup γ ix → lookup δ ix → 𝒰
lookup-edge {Δ = Δ ,*} {γ , X} {δ , Y} (e , R) vz      u v = R u v
lookup-edge {Δ = Δ ,*} {γ , X} {δ , Y} (e , R) (vs ix) u v = lookup-edge e ix u v

-- A reflexive edge of ⟦Δ⟧ is a tuple of identity types, so the relation read
-- off at any variable is, definitionally, the identity type.

var-rfl : {Δ : Con'} (γ : ⟨ ⟦ Δ ⟧con' ⟩) (ix : *∈ Δ) (u : lookup γ ix)
        → lookup-edge (≈-refl ⟦ Δ ⟧con' γ) ix u u
var-rfl {Δ = Δ ,*} (γ , X) vz      u = refl
var-rfl {Δ = Δ ,*} (γ , X) (vs ix) u = var-rfl γ ix u

var-idext : {Δ : Con'} (γ : ⟨ ⟦ Δ ⟧con' ⟩) (ix : *∈ Δ) (u v : lookup γ ix)
          → lookup-edge (≈-refl ⟦ Δ ⟧con' γ) ix u v ≃ (u ＝ v)
var-idext {Δ = Δ ,*} (γ , X) vz      u v = id , id-is-equiv
var-idext {Δ = Δ ,*} (γ , X) (vs ix) u v = var-idext γ ix u v

-- System F's ∀ is predicative here: it quantifies over 𝒰 0ℓ and so raises
-- the level of the interpreting type.

lvl : {Δ : Con'} → Ty Δ → Level
lvl (var _) = 0ℓ
lvl (A ⇒ B) = lvl A ⊔ lvl B
lvl (∀' A)  = ℓsuc 0ℓ ⊔ lvl A

-- The interpretation of a type as a displayed univalent reflexive graph
-- over its context.

⟦_⟧ty : {Δ : Con'} (A : Ty Δ)
      → Displayed-Univalent-Refl-Graph (lvl A) (lvl A) ⟦ Δ ⟧con'
⟦_⟧ty {Δ} (var ix) =
  mk-displayed-univalent-refl-graph vargraph vgu
  where
  vargraph : Displayed-Refl-Graph 0ℓ 0ℓ ⟦ Δ ⟧con'
  vargraph .ob↓ γ          = lookup γ ix
  vargraph .edge↓ e u v    = lookup-edge e ix u v
  vargraph .rfl↓ {x = γ} u = var-rfl γ ix u
  vgu : is-displayed-univalent-refl-graph ⟦ Δ ⟧con' vargraph
  vgu γ u =
    is-contr→is-prop
      (≃→is-of-hlevel 0 (Σ-ap-snd (var-idext γ ix u))
        (singletonₚ-is-contr (u , refl)))
-- ⇒: delegated to the `_⇒ᵈ_` closure lemma in
-- `ReflexiveGraphs.UnivalentClosureProperties`.
⟦ A ⇒ B ⟧ty = ⟦ A ⟧ty ⇒ᵈ ⟦ B ⟧ty
-- The semantic ∀-type bundles each polymorphic function with its
-- parametricity witness (after Atkey's Coq model): the carrier consists of
-- *parametric* polymorphic functions, so `rfl↓` is just the projection of
-- the witness.
⟦_⟧ty {Δ} (∀' A) .durg-graph .ob↓ γ
 = Σ[ f ꞉ ((X : 𝒰 0ℓ) → ⟦ A ⟧ty .durg-graph .ob↓ (γ , X)) ]
   ((X Y : 𝒰 0ℓ) (R : X → Y → 𝒰 0ℓ)
     → ⟦ A ⟧ty .durg-graph .edge↓
         ((≈-refl ⟦ Δ ⟧con' γ) , R) (f X) (f Y))
⟦ ∀' A ⟧ty .durg-graph .edge↓ {x = γ} {y = δ} e (f , _) (g , _)
 = (X Y : 𝒰 0ℓ) (R : X → Y → 𝒰 0ℓ)
   → ⟦ A ⟧ty .durg-graph .edge↓ (e , R) (f X) (g Y)
-- Reflexivity for ∀': the bundled parametricity witness IS the goal.
⟦ ∀' A ⟧ty .durg-graph .rfl↓ (_ , f-param) = f-param
⟦ ∀' A ⟧ty .durg-univalent γ f = {!!}
