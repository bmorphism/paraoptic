{-# OPTIONS --safe --without-K #-}

------------------------------------------------------------------------
-- ParaOptic.agda — SETOID semantics port of ParaOptic.lean (iteration 1).
--
-- Deliberately DIFFERENT semantics from the Lean artifact: Lean quotients
-- representatives by the sliding relation (`Quot`); here NO quotient is
-- formed.  Theorems are stated directly on representatives, with the
-- sliding relation as the setoid's generating relation and pointwise
-- equality of view/update as the observable equality.
--
--   T1-setoid : toLensRep respects Slide pointwise, and for every o
--               Slide (ofLensRep (toLensRep o)) o — the cartesian coend
--               collapse in ONE sliding step (r := π₁ ∘ fwd, exactly the
--               instantiation of Lean's opticEquivLens.left_inv).
--   T2b-setoid: any two ParaReps are connected by a zigzag of 2 PLax
--               steps through the empty parameter object ⊥ — the lax
--               quotient is degenerate (the lax-collapse counterexample,
--               Lean's ParaRep.plaxCollapse).  Where Lean glued the two
--               ⊥-parameter middles by funext-equality, the setoid glues
--               them by pointwise equality (vacuous, domain is empty):
--               no funext, no quotient, no axioms.
--
-- Self-contained: products, equality, and ⊥ defined here (no stdlib).
------------------------------------------------------------------------

module ParaOptic where

------------------------------------------------------------------------
-- Minimal prelude
------------------------------------------------------------------------

infixr 2 _×_
infixr 4 _,_
infix  4 _≡_

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
open _×_ public

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

data ⊥ : Set where

⊥-elim : {C : Set} → ⊥ → C
⊥-elim ()

variable
  A A' B B' : Set

------------------------------------------------------------------------
-- Optic representatives and the sliding relation
------------------------------------------------------------------------

-- Concrete representative of an optic: residual M, forward writes it,
-- backward reads it.  (Lean: structure OpticRep.)
record OpticRep (A A' B B' : Set) : Set₁ where
  constructor opt
  field
    M   : Set
    fwd : A → M × B
    bwd : M × B' → A'
open OpticRep public

-- ONE coend sliding step across r : M → N: absorb r into the backward
-- pass, or push it out through the forward pass.
-- (Mirrors Lean's OpticRep.Slide.step constructor exactly.)
data Slide {A A' B B' : Set} :
       OpticRep A A' B B' → OpticRep A A' B B' → Set₁ where
  step : {M N : Set} (r : M → N) (f : A → M × B) (b : N × B' → A') →
         Slide (opt M f (λ mb → b (r (fst mb) , snd mb)))
               (opt N (λ a → (r (fst (f a)) , snd (f a))) b)

------------------------------------------------------------------------
-- Lenses: the coend-free normal form over a cartesian base
------------------------------------------------------------------------

record Lens (A A' B B' : Set) : Set where
  constructor lens
  field
    view   : A → B
    update : A × B' → A'
open Lens public

-- Extract the lens normal form of a representative (residual := source).
toLensRep : OpticRep A A' B B' → Lens A A' B B'
toLensRep o =
  lens (λ a → snd (fwd o a))
       (λ ab' → bwd o (fst (fwd o (fst ab')) , snd ab'))

-- Embed a lens as a representative (residual := A itself, cartesianly).
ofLensRep : Lens A A' B B' → OpticRep A A' B B'
ofLensRep {A} l = opt A (λ a → (a , view l a)) (λ ab' → update l ab')

------------------------------------------------------------------------
-- T1-setoid: the cartesian coend collapse, without a quotient
------------------------------------------------------------------------

-- Pointwise (setoid) equality of lenses: the observable equality.
record LensEq {A A' B B' : Set} (l₁ l₂ : Lens A A' B B') : Set where
  constructor lensEq
  field
    view≡   : ∀ a   → view l₁ a ≡ view l₂ a
    update≡ : ∀ ab' → update l₁ ab' ≡ update l₂ ab'

-- T1-setoid (i): toLensRep respects the sliding relation — both fields
-- hold DEFINITIONALLY on each sliding step (Lean: `by cases h; rfl` in
-- Optic.toLens's Quot.lift).
T1-toLensRep-resp : {o₁ o₂ : OpticRep A A' B B'} →
                    Slide o₁ o₂ → LensEq (toLensRep o₁) (toLensRep o₂)
T1-toLensRep-resp (step r f b) = lensEq (λ _ → refl) (λ _ → refl)

-- T1-setoid (ii): the collapse in ONE sliding step, no quotient needed.
-- r := π₁ ∘ fwd — the exact instantiation of Lean's
-- opticEquivLens.left_inv (`Slide.step (fun a => (f a).1) ...`).
T1-collapse : (o : OpticRep A A' B B') → Slide (ofLensRep (toLensRep o)) o
T1-collapse o =
  step (λ a → fst (fwd o a)) (λ a → (a , snd (fwd o a))) (bwd o)

------------------------------------------------------------------------
-- Para representatives, lax reparametrisation, and the lax collapse
------------------------------------------------------------------------

-- Concrete representative of a parametrised map. (Lean: ParaRep.)
record ParaRep (A B : Set) : Set₁ where
  constructor para
  field
    P   : Set
    act : P × A → B
open ParaRep public

-- ONE reparametrisation step by an ARBITRARY map (the lax 2-cell
-- direction).  (Mirrors Lean's ParaRep.PLax.step.)
data PLax {A B : Set} : ParaRep A B → ParaRep A B → Set₁ where
  step : {P Q : Set} (r : P → Q) (g : Q × A → B) →
         PLax (para P (λ pa → g (r (fst pa) , snd pa))) (para Q g)

-- A zigzag of exactly two PLax steps  f ⇐ e₁ ≈ e₂ ⇒ g  whose middle
-- objects share one parameter type and are POINTWISE equal (the setoid
-- gluing; Lean used funext-equality of the two middles here).
data Zigzag {A B : Set} : ParaRep A B → ParaRep A B → Set₁ where
  span : {f g : ParaRep A B} (P : Set) (h k : P × A → B) →
         (∀ pa → h pa ≡ k pa) →
         PLax (para P h) f →
         PLax (para P k) g →
         Zigzag f g

-- T2b-setoid: the lax quotient WOULD BE degenerate — any two ParaReps
-- are zigzag-connected through the empty parameter object.  Both middle
-- acts have empty domain, so the gluing is vacuous (⊥-elim), with no
-- function extensionality.  (Lean: ParaRep.plaxCollapse.)
T2b-plaxCollapse : (f g : ParaRep A B) → Zigzag f g
T2b-plaxCollapse f g =
  span ⊥
       (λ pa → act f (⊥-elim (fst pa) , snd pa))
       (λ pa → act g (⊥-elim (fst pa) , snd pa))
       (λ pa → ⊥-elim (fst pa))
       (step ⊥-elim (act f))
       (step ⊥-elim (act g))
