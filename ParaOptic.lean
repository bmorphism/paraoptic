/-
ParaOptic.lean — iteration 1 of the Para/Optic/Para(Optic) formalization campaign.

Base: C = Type u with its cartesian monoidal structure.
Semantics approach: EXISTENTIAL REPRESENTATIVES quotiented by the coend sliding
relation (`Quot`). The residual `M` of an optic is existentially quantified (∫^M):
it is data of a *representative*, never of the morphism — the sliding relation is
precisely what forgets it.

Grading note (adversarially audited, 2026-07-02, wf_f1671b17: 41 claims, 0 wrong):
the honest grading on the wires is the ℤ/2 VARIANCE from C × C^op (forward
covariant / backward contravariant). The residual `M` is an existential BINDER,
not a graded port — a GF(3) trit reading (+1/0/−1 with Σ≡0) was audited and
KILLED as numerology: no mod-3 law exists under which composition adds trits.
What survives is the operations table at the parameter port (over bases with
discard): choose = close along (I,I)→(P,P'), freeze = (P,I)→(P,P'),
update = attach an optimizer optic.

Theorems, iterations 1–2:
  T1  Optic.opticEquivLens      : Optic(Type) ≃ Lens  (cartesian coend collapse)
  T2  Para.comp_id/id_comp/comp_assoc : the ISO-quotient Para(Type) is a category
  T2b ParaRep.plaxCollapse      : quotienting Para by ALL reparametrisations is
      degenerate — every hom-class is connected through the empty parameter.
      This is the formal reason T2 quotients by isomorphisms only.
  T3  paraOpticEquivLearner     : Para(Optic)(Type) hom (fixed (P,P')) ≃ CGGWZ
      learner (impl, upd) — gradient-based-learning presentation as a corollary
      of T1 at shifted boundary.
  T4  Optic.id_comp/comp_id/comp_assoc : Optic(Type) is a category, each law by
      ONE Quot.sound — unitors and associator on residuals ARE sliding steps
      ("the coend forgets bracketing"); toLens_comp : toLens is functorial.
  T5  Optic.checkpoint_slide    : checkpointing vs rematerialization are the SAME
      optic — the audited "one place the coend is exactly load-bearing":
      storing N and applying h : N → M backward ∼ applying h forward, storing M.

Axiom target: none beyond Lean's Quot primitives (check: #print axioms below).
-/

universe u v

/-- Concrete representative of an optic: residual `M`, forward writes it, backward reads it. -/
structure OpticRep (A A' B B' : Type u) : Type (u + 1) where
  M : Type u
  fwd : A → M × B
  bwd : M × B' → A'

namespace OpticRep

variable {A A' B B' : Type u}

/-- One coend sliding step across `r : M → N`: absorb `r` into the backward pass,
or push it out through the forward pass. -/
inductive Slide : OpticRep A A' B B' → OpticRep A A' B B' → Prop
  | step {M N : Type u} (r : M → N) (f : A → M × B) (b : N × B' → A') :
      Slide ⟨M, f, fun mb => b (r mb.1, mb.2)⟩ ⟨N, fun a => (r (f a).1, (f a).2), b⟩

end OpticRep

/-- `Optic(Type)`: representatives modulo sliding — the coend ∫^M (A → M×B) × (M×B' → A'). -/
def Optic (A A' B B' : Type u) : Type (u + 1) :=
  Quot (@OpticRep.Slide A A' B B')

/-- Concrete lens: over a cartesian base, the coend-free normal form of an optic. -/
structure Lens (A A' B B' : Type u) : Type u where
  view : A → B
  update : A × B' → A'

/-- Self-contained equivalence (no mathlib). -/
structure SimpleEquiv (α : Sort _) (β : Sort _) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- Eliminate the (universe-lifted) empty type into anything. -/
private def peElim {C : Sort v} (e : PEmpty.{u + 1}) : C := nomatch e

namespace Optic

variable {A A' B B' : Type u}

/-- Extract the lens normal form of a representative (residual := source, cartesianly). -/
def toLensRep (o : OpticRep A A' B B') : Lens A A' B B' :=
  ⟨fun a => (o.fwd a).2, fun ab' => o.bwd ((o.fwd ab'.1).1, ab'.2)⟩

/-- The normal form respects sliding — definitionally. -/
def toLens : Optic A A' B B' → Lens A A' B B' :=
  Quot.lift toLensRep (fun _ _ h => by cases h; rfl)

def ofLens (l : Lens A A' B B') : Optic A A' B B' :=
  Quot.mk _ ⟨A, fun a => (a, l.view a), fun ab' => l.update ab'⟩

/-- T1: the coend collapses over a cartesian base — `Optic(Type) ≃ Lens`.
One `Quot.sound` on one sliding step (r := first projection of the forward pass). -/
def opticEquivLens : SimpleEquiv (Optic A A' B B') (Lens A A' B B') where
  toFun := toLens
  invFun := ofLens
  left_inv := by
    intro q
    induction q using Quot.ind with
    | mk o =>
      obtain ⟨M, f, b⟩ := o
      exact Quot.sound
        (OpticRep.Slide.step (fun a : A => (f a).1) (fun a : A => (a, (f a).2)) b)
  right_inv := fun _ => rfl

/-- T5: checkpoint ≡ rematerialize. Storing the small residual `N` and applying
`h : N → M` during the backward pass (rematerialization) is THE SAME MORPHISM as
applying `h` at forward time and storing `M` (checkpointing) — one sliding step.
This is where the coend quotient is semantically load-bearing, not bookkeeping. -/
theorem checkpoint_slide {M N : Type u} (h : N → M) (f : A → N × B) (b : M × B' → A') :
    Quot.mk (@OpticRep.Slide A A' B B') ⟨N, f, fun nb => b (h nb.1, nb.2)⟩
      = Quot.mk (@OpticRep.Slide A A' B B') ⟨M, fun a => (h (f a).1, (f a).2), b⟩ :=
  Quot.sound (OpticRep.Slide.step h f b)

/-- T15: the RESIDUAL TYPE is not an invariant of the morphism — two
representatives of the same optic with provably different residuals, one slide
apart. Consensus reading (graded functorial, latency-shape only — no quorums or
failures modeled): the committed log is the morphism; where the ordering
information lives is representative data. Raft computes the order forward at a
leader and stores it (checkpoint, residual = the ordering); EPaxos stores
dependency sets and recomputes the order backward at execution time
(rematerialize, residual = the deps). One round trip versus two is a property
of the representative; the coend — correctness — forgets it. -/
theorem residual_not_invariant :
    ∃ r₁ r₂ : OpticRep PUnit.{1} PUnit.{1} PUnit.{1} PUnit.{1},
      Quot.mk (@OpticRep.Slide PUnit.{1} PUnit.{1} PUnit.{1} PUnit.{1}) r₁
          = Quot.mk (@OpticRep.Slide PUnit.{1} PUnit.{1} PUnit.{1} PUnit.{1}) r₂
        ∧ r₁.M ≠ r₂.M := by
  refine ⟨⟨PUnit.{1}, fun _ => (PUnit.unit, PUnit.unit), fun _ => PUnit.unit⟩,
          ⟨Bool, fun _ => (true, PUnit.unit), fun _ => PUnit.unit⟩, ?_, ?_⟩
  · exact Quot.sound
      (OpticRep.Slide.step (fun _ : PUnit.{1} => true)
        (fun _ : PUnit.{1} => (PUnit.unit, PUnit.unit))
        (fun _ : Bool × PUnit.{1} => PUnit.unit))
  · intro h
    have h' : PUnit.{1} = Bool := h
    have hb : ∀ a b : Bool, a = b := by
      rw [← h']
      exact fun _ _ => rfl
    exact Bool.noConfusion (hb true false)

end Optic

/-! ## T16: quorum gluing — the fast path IS the sheaf condition (two-cover case)

Two quorums over replicas `I`, value-valued local sections. (⇐) the
EPaxos-shaped fast-path rule is SOUND: pairwise agreement on the overlap
produces a committed global log restricting to both locals; (⇒) SAFETY: any
committed global log certifies overlap agreement — conflicting local sections
can never both fast-commit. For value-valued (function) sections pairwise
agreement is the WHOLE condition — no higher obstruction exists, consistent
with the session audit: observed disagreement is a 0-cocycle failure; genuine
H¹ needs torsor coefficients, which a log-slot value does not carry.
Constructive side condition: `[DecidablePred P₁]` — the glue is a `dite`,
keeping the theorem axiom-free (classically the hypothesis is vacuous; the
textbook statement omits it). -/

section QuorumGlue

variable {I V : Type u} {P₁ P₂ : I → Prop}

theorem glue_iff_agree [DecidablePred P₁]
    (s₁ : {i // P₁ i} → V) (s₂ : {i // P₂ i} → V) :
    (∃ g : {i // P₁ i ∨ P₂ i} → V,
        (∀ (i : I) (h : P₁ i), g ⟨i, Or.inl h⟩ = s₁ ⟨i, h⟩) ∧
        (∀ (i : I) (h : P₂ i), g ⟨i, Or.inr h⟩ = s₂ ⟨i, h⟩))
      ↔ ∀ (i : I) (h₁ : P₁ i) (h₂ : P₂ i), s₁ ⟨i, h₁⟩ = s₂ ⟨i, h₂⟩ := by
  constructor
  · intro hg i h₁ h₂
    obtain ⟨g, hg₁, hg₂⟩ := hg
    exact (hg₁ i h₁).symm.trans (hg₂ i h₂)
  · intro hag
    refine ⟨fun x =>
        if h : P₁ x.1 then s₁ ⟨x.1, h⟩ else s₂ ⟨x.1, Or.resolve_left x.2 h⟩,
      fun i h => ?_, fun i h₂ => ?_⟩
    · exact dif_pos h
    · by_cases h₁ : P₁ i
      · exact (dif_pos h₁).trans (hag i h₁ h₂)
      · exact dif_neg h₁

end QuorumGlue

namespace Lens

variable {A A' B B' C C' : Type u}

/-- Lens composition (the coend-free composite). -/
def comp (p : Lens A A' B B') (q : Lens B B' C C') : Lens A A' C C' :=
  ⟨fun a => q.view (p.view a),
   fun ac' => p.update (ac'.1, q.update (p.view ac'.1, ac'.2))⟩

end Lens

namespace Optic

variable {A A' B B' C C' D D' : Type u}

/-- Identity optic: trivial residual `I = PUnit`. -/
def idO (A A' : Type u) : Optic A A' A A' :=
  Quot.mk _ ⟨PUnit.{u + 1}, fun a => (PUnit.unit, a), fun mb => mb.2⟩

/-- Composition of representatives: residuals TENSOR (in composition order). -/
def compRep (o₁ : OpticRep A A' B B') (o₂ : OpticRep B B' C C') : OpticRep A A' C C' :=
  ⟨o₁.M × o₂.M,
   fun a => (((o₁.fwd a).1, (o₂.fwd (o₁.fwd a).2).1), (o₂.fwd (o₁.fwd a).2).2),
   fun mc' => o₁.bwd (mc'.1.1, o₂.bwd (mc'.1.2, mc'.2))⟩

theorem compRep_left {o₁ o₁' : OpticRep A A' B B'} (h : OpticRep.Slide o₁ o₁')
    (o₂ : OpticRep B B' C C') :
    Quot.mk (@OpticRep.Slide A A' C C') (compRep o₁ o₂)
      = Quot.mk (@OpticRep.Slide A A' C C') (compRep o₁' o₂) := by
  cases h with
  | @step M N r f b =>
    exact Quot.sound
      (OpticRep.Slide.step (fun x : M × o₂.M => (r x.1, x.2))
        (compRep ⟨M, f, fun mb => b (r mb.1, mb.2)⟩ o₂).fwd
        (compRep ⟨N, fun a => (r (f a).1, (f a).2), b⟩ o₂).bwd)

theorem compRep_right (o₁ : OpticRep A A' B B') {o₂ o₂' : OpticRep B B' C C'}
    (h : OpticRep.Slide o₂ o₂') :
    Quot.mk (@OpticRep.Slide A A' C C') (compRep o₁ o₂)
      = Quot.mk (@OpticRep.Slide A A' C C') (compRep o₁ o₂') := by
  cases h with
  | @step M N r f b =>
    exact Quot.sound
      (OpticRep.Slide.step (fun x : o₁.M × M => (x.1, r x.2))
        (compRep o₁ ⟨M, f, fun mb => b (r mb.1, mb.2)⟩).fwd
        (compRep o₁ ⟨N, fun a => (r (f a).1, (f a).2), b⟩).bwd)

/-- Composition on the quotient. -/
def comp (p : Optic A A' B B') (q : Optic B B' C C') : Optic A A' C C' :=
  Quot.lift
    (fun o₁ =>
      Quot.lift (fun o₂ => Quot.mk _ (compRep o₁ o₂))
        (fun _ _ hg => compRep_right o₁ hg) q)
    (fun _ _ hf => by
      induction q using Quot.ind with
      | mk o₂ => exact compRep_left hf o₂)
    p

/-- T4: left unit, by ONE sliding step (`PUnit × M → M`). -/
theorem id_comp (p : Optic A A' B B') : comp (idO A A') p = p := by
  induction p using Quot.ind with
  | mk o =>
    exact Quot.sound
      (OpticRep.Slide.step (fun x : PUnit.{u + 1} × o.M => x.2)
        (compRep ⟨PUnit.{u + 1}, fun a => (PUnit.unit, a), fun mb => mb.2⟩ o).fwd
        o.bwd)

/-- T4: right unit, by ONE sliding step (`M × PUnit → M`). -/
theorem comp_id (p : Optic A A' B B') : comp p (idO B B') = p := by
  induction p using Quot.ind with
  | mk o =>
    exact Quot.sound
      (OpticRep.Slide.step (fun x : o.M × PUnit.{u + 1} => x.1)
        (compRep o ⟨PUnit.{u + 1}, fun b => (PUnit.unit, b), fun mb => mb.2⟩).fwd
        o.bwd)

/-- T4: associativity, by ONE sliding step — the associator on residuals IS a
sliding map: the coend forgets bracketing. -/
theorem comp_assoc (p : Optic A A' B B') (q : Optic B B' C C') (r : Optic C C' D D') :
    comp (comp p q) r = comp p (comp q r) := by
  induction p using Quot.ind with
  | mk o₁ =>
    induction q using Quot.ind with
    | mk o₂ =>
      induction r using Quot.ind with
      | mk o₃ =>
        exact Quot.sound
          (OpticRep.Slide.step
            (fun x : (o₁.M × o₂.M) × o₃.M => (x.1.1, (x.1.2, x.2)))
            (compRep (compRep o₁ o₂) o₃).fwd
            (compRep o₁ (compRep o₂ o₃)).bwd)

/-- T4: `toLens` is functorial — the collapse Optic(Type) → Lens preserves composition,
definitionally at representative level. -/
theorem toLens_comp (p : Optic A A' B B') (q : Optic B B' C C') :
    toLens (comp p q) = Lens.comp (toLens p) (toLens q) := by
  induction p using Quot.ind with
  | mk o₁ =>
    induction q using Quot.ind with
    | mk o₂ => rfl

end Optic

/-- Concrete representative of a parametrised map: parameter object `P` plus action. -/
structure ParaRep (A B : Type u) : Type (u + 1) where
  P : Type u
  act : P × A → B

namespace ParaRep

variable {A B C D : Type u}

/-- Reparametrisation by an ISOMORPHISM of parameter objects (one step).
Quotienting by these gives an honest 1-category (T2); quotienting by arbitrary
reparametrisations does not (T2b). -/
inductive PIso : ParaRep A B → ParaRep A B → Prop
  | step {P Q : Type u} (e : P → Q) (e' : Q → P)
      (he : ∀ p, e' (e p) = p) (he' : ∀ q, e (e' q) = q) (g : Q × A → B) :
      PIso ⟨P, fun pa => g (e pa.1, pa.2)⟩ ⟨Q, g⟩

/-- Reparametrisation by an ARBITRARY map (lax 2-cell direction). -/
inductive PLax : ParaRep A B → ParaRep A B → Prop
  | step {P Q : Type u} (r : P → Q) (g : Q × A → B) :
      PLax ⟨P, fun pa => g (r pa.1, pa.2)⟩ ⟨Q, g⟩

/-- T2b: the lax quotient is DEGENERATE — any two parametrised maps are identified,
connected through the empty parameter object. Formal justification for PIso in T2. -/
theorem plaxCollapse (f g : ParaRep A B) :
    Quot.mk (@PLax A B) f = Quot.mk (@PLax A B) g := by
  have key : ∀ k : ParaRep A B,
      Quot.mk (@PLax A B) ⟨PEmpty.{u + 1}, fun pa => k.act (peElim pa.1, pa.2)⟩
        = Quot.mk (@PLax A B) k :=
    fun k => Quot.sound (PLax.step (fun e : PEmpty.{u + 1} => peElim e) k.act)
  have empty_eq :
      (⟨PEmpty.{u + 1}, fun pa => f.act (peElim pa.1, pa.2)⟩ : ParaRep A B)
        = ⟨PEmpty.{u + 1}, fun pa => g.act (peElim pa.1, pa.2)⟩ :=
    congrArg (ParaRep.mk PEmpty.{u + 1}) (funext fun pa => peElim pa.1)
  calc Quot.mk (@PLax A B) f
      = Quot.mk (@PLax A B) ⟨PEmpty.{u + 1}, fun pa => f.act (peElim pa.1, pa.2)⟩ :=
        (key f).symm
    _ = Quot.mk (@PLax A B) ⟨PEmpty.{u + 1}, fun pa => g.act (peElim pa.1, pa.2)⟩ := by
        rw [empty_eq]
    _ = Quot.mk (@PLax A B) g := key g

end ParaRep

/-- `Para(Type)` with hom-sets = representatives modulo parameter ISOMORPHISM. -/
def Para (A B : Type u) : Type (u + 1) :=
  Quot (@ParaRep.PIso A B)

namespace Para

open ParaRep

variable {A B C D : Type u}

/-- Identity: trivial parameter. -/
def id' (A : Type u) : Para A A :=
  Quot.mk _ ⟨PUnit.{u + 1}, fun pa => pa.2⟩

/-- Composition of representatives: parameters TENSOR (diagrammatic order: `f` then `g`). -/
def compRep (f : ParaRep A B) (g : ParaRep B C) : ParaRep A C :=
  ⟨g.P × f.P, fun qpa => g.act (qpa.1.1, f.act (qpa.1.2, qpa.2))⟩

theorem compRep_left {f₁ f₂ : ParaRep A B} (h : PIso f₁ f₂) (g : ParaRep B C) :
    Quot.mk (@PIso A C) (compRep f₁ g) = Quot.mk (@PIso A C) (compRep f₂ g) := by
  cases h with
  | @step P Q e e' he he' k =>
    exact Quot.sound
      (PIso.step (fun qp : g.P × P => (qp.1, e qp.2)) (fun qq : g.P × Q => (qq.1, e' qq.2))
        (fun qp => congrArg (Prod.mk qp.1) (he qp.2))
        (fun qq => congrArg (Prod.mk qq.1) (he' qq.2))
        (compRep ⟨Q, k⟩ g).act)

theorem compRep_right (f : ParaRep A B) {g₁ g₂ : ParaRep B C} (h : PIso g₁ g₂) :
    Quot.mk (@PIso A C) (compRep f g₁) = Quot.mk (@PIso A C) (compRep f g₂) := by
  cases h with
  | @step P Q e e' he he' k =>
    exact Quot.sound
      (PIso.step (fun pq : P × f.P => (e pq.1, pq.2)) (fun qq : Q × f.P => (e' qq.1, qq.2))
        (fun pq => congrArg (fun z => (z, pq.2)) (he pq.1))
        (fun qq => congrArg (fun z => (z, qq.2)) (he' qq.1))
        (compRep f ⟨Q, k⟩).act)

/-- Composition on the quotient. -/
def comp (f : Para A B) (g : Para B C) : Para A C :=
  Quot.lift
    (fun fr =>
      Quot.lift (fun gr => Quot.mk _ (compRep fr gr))
        (fun _ _ hg => compRep_right fr hg) g)
    (fun _ _ hf => by
      induction g using Quot.ind with
      | mk gr => exact compRep_left hf gr)
    f

/-- T2, unit law: `id ; f = f` via the iso `P × PUnit ≅ P`. -/
theorem id_comp (f : Para A B) : comp (id' A) f = f := by
  induction f using Quot.ind with
  | mk fr =>
    exact Quot.sound
      (PIso.step (fun x : fr.P × PUnit.{u + 1} => x.1) (fun p : fr.P => (p, PUnit.unit))
        (fun _ => rfl) (fun _ => rfl) fr.act)

/-- T2, unit law: `f ; id = f` via the iso `PUnit × P ≅ P`. -/
theorem comp_id (f : Para A B) : comp f (id' B) = f := by
  induction f using Quot.ind with
  | mk fr =>
    exact Quot.sound
      (PIso.step (fun x : PUnit.{u + 1} × fr.P => x.2) (fun p : fr.P => (PUnit.unit, p))
        (fun _ => rfl) (fun _ => rfl) fr.act)

/-- T2, associativity via the iso `R × (Q × P) ≅ (R × Q) × P`. -/
theorem comp_assoc (f : Para A B) (g : Para B C) (h : Para C D) :
    comp (comp f g) h = comp f (comp g h) := by
  induction f using Quot.ind with
  | mk fr =>
    induction g using Quot.ind with
    | mk gr =>
      induction h using Quot.ind with
      | mk hr =>
        exact Quot.sound
          (PIso.step
            (fun x : hr.P × (gr.P × fr.P) => ((x.1, x.2.1), x.2.2))
            (fun y : (hr.P × gr.P) × fr.P => (y.1.1, (y.1.2, y.2)))
            (fun _ => rfl) (fun _ => rfl)
            (compRep fr (compRep gr hr)).act)

end Para

/-! ## T9: Copara and the dual collapse pair

Copara(Type): coparameter on the OUTPUT (`A → M × B`), 2-cells push the
coparameter forward covariantly. The lax quotients of the two binding
disciplines collapse DUALLY, and differently:
  * Para-lax   → INDISCRETE  (T2b: every hom connects through the INITIAL
                 parameter `PEmpty` — all information destroyed);
  * Copara-lax → plain FUNCTIONS (T9: every rep normalizes through the
                 TERMINAL coparameter `PUnit` — exactly the underlying map
                 `a ↦ (act a).2` survives).
The coend's sliding keeps optics interesting precisely because it links a
Copara-shaped forward leg AGAINST a backward consumer — neither collapse fires. -/

/-- Concrete coparametrised map: coparameter `M` beside the output. -/
structure CoparaRep (A B : Type u) : Type (u + 1) where
  M : Type u
  act : A → M × B

namespace CoparaRep

variable {A B : Type u}

/-- Lax coparameter push (one step, covariant). -/
inductive CLax : CoparaRep A B → CoparaRep A B → Prop
  | step {M N : Type u} (r : M → N) (f : A → M × B) :
      CLax ⟨M, f⟩ ⟨N, fun a => (r (f a).1, (f a).2)⟩

/-- Copara modulo lax pushes. -/
def CoparaLax (A B : Type u) : Type (u + 1) := Quot (@CLax A B)

/-- T9: the lax quotient of Copara(Type) is exactly the function type —
the terminal coparameter normalizes every representative. Contrast T2b. -/
def coparaLaxEquivFun : SimpleEquiv (CoparaLax A B) (A → B) where
  toFun :=
    Quot.lift (fun rep => fun a => (rep.act a).2) (fun _ _ h => by cases h; rfl)
  invFun := fun f => Quot.mk _ ⟨PUnit.{u + 1}, fun a => (PUnit.unit, f a)⟩
  left_inv := by
    intro q
    induction q using Quot.ind with
    | mk rep =>
      obtain ⟨M, f⟩ := rep
      exact (Quot.sound (CLax.step (fun _ : M => PUnit.unit) f)).symm
  right_inv := fun _ => rfl

end CoparaRep

/-- CGGWZ learner presentation (fused update/request), fields matching
`Lens (P × A) (P' × A') B B'` on the nose. -/
structure Learner (P P' A A' B B' : Type u) : Type u where
  impl : P × A → B
  upd : (P × A) × B' → P' × A'

/-- A Para(Optic) hom at fixed parameter pair `(P, P')` is an optic with shifted boundary. -/
abbrev ParaOpticHom (P P' A A' B B' : Type u) : Type (u + 1) :=
  Optic (P × A) (P' × A') B B'

/-- T3: Para(Optic)(Type) ≃ learners — the gradient-based-learning presentation,
as an instance of the cartesian coend collapse T1 at boundary (P×A, P'×A'). -/
def paraOpticEquivLearner (P P' A A' B B' : Type u) :
    SimpleEquiv (ParaOpticHom P P' A A' B B') (Learner P P' A A' B B') where
  toFun := fun o => ⟨(Optic.toLens o).view, (Optic.toLens o).update⟩
  invFun := fun L => Optic.ofLens ⟨L.impl, L.upd⟩
  left_inv := fun o => Optic.opticEquivLens.left_inv o
  right_inv := fun _ => rfl

/-! ## T11: the three-regime parameter-port table (the honest "color")

The audited survivor of the GF(3)-coloring idea (the trit arithmetic itself was
killed as numerology): the WIRE grading of an optic is the ℤ/2 variance from
C × C^op; the PORT of a learner supports exactly three canonical moves over a
base with discarding (Type is semicartesian):
  CHOOSE — close the port along a point, delete the update output (inference);
  FREEZE — keep per-call parameters, discard the update signal;
  UPDATE — attach an optimizer `opt : P × P' → P` at the port.
The absorption laws are DEFINITIONAL: any discard downstream of an optimizer
erases it (`choose∘update = choose`, `freeze∘update = freeze`,
`choose∘freeze = choose`) — and yet `update` is not a no-op (Nat witness). -/

namespace Learner

variable {P P' A A' B B' : Type u}

/-- CHOOSE: bake in a point, delete the update port — inference mode. -/
def choose (p₀ : P) (L : Learner P P' A A' B B') :
    Learner PUnit.{u + 1} PUnit.{u + 1} A A' B B' :=
  ⟨fun ua => L.impl (p₀, ua.2),
   fun uab' => (PUnit.unit, (L.upd ((p₀, uab'.1.2), uab'.2)).2)⟩

/-- FREEZE: keep per-call parameters, discard the update signal. -/
def freeze (L : Learner P P' A A' B B') : Learner P PUnit.{u + 1} A A' B B' :=
  ⟨L.impl, fun pab' => (PUnit.unit, (L.upd pab').2)⟩

/-- UPDATE: attach an optimizer at the port — the composite emits the NEW
parameter (gradient step, best response, prompt revision). -/
def update (opt : P × P' → P) (L : Learner P P' A A' B B') :
    Learner P P A A' B B' :=
  ⟨L.impl, fun pab' => (opt (pab'.1.1, (L.upd pab').1), (L.upd pab').2)⟩

/-- T11: freezing before closing changes nothing — discard absorbs discard. -/
theorem choose_freeze (p₀ : P) (L : Learner P P' A A' B B') :
    choose p₀ (freeze L) = choose p₀ L := rfl

/-- T11: updates are invisible through a freeze — the optimizer acts only
through the port the freeze just discarded. -/
theorem freeze_update (opt : P × P' → P) (L : Learner P P' A A' B B') :
    freeze (update opt L) = freeze L := rfl

/-- T11: baked-in weights never see the optimizer. -/
theorem choose_update (p₀ : P) (opt : P × P' → P) (L : Learner P P' A A' B B') :
    choose p₀ (update opt L) = choose p₀ L := rfl

/-- T11: and yet `update` genuinely acts — the regimes are distinct (computed). -/
theorem update_nontrivial :
    (update (fun pp' : Nat × Nat => pp'.2 + 1)
        (⟨fun pa => pa.1, fun _ => (0, 0)⟩ : Learner Nat Nat Nat Nat Nat Nat)).upd ((0, 0), 0)
      ≠ (⟨fun pa => pa.1, fun _ => (0, 0)⟩ : Learner Nat Nat Nat Nat Nat Nat).upd ((0, 0), 0) := by
  decide

end Learner

/-! ## T6: Open games (GHWZ) over Type — the sequential category, with equilibria

Survey wf_a3626efa target #2: no theorem-prover formalization of compositional
open games exists in ANY prover (CyberCat = Haskell; Escardó–Oliva Agda = the
selection-monad lineage). An open game (X,S) → (Y,R) is: a strategy object, a
play map, a coplay map, and a CONTEXT-INDEXED equilibrium predicate
(context = history × continuation, per GHWZ / audited framing F1-17).
Sequential composition composes all four — the continuation each component sees
is built from its co-player's play/coplay — and the category laws hold in the
strategy-iso quotient, where play/coplay transport definitionally and the
equilibrium predicate transports up to `Iff`. -/

private def andCongrL {a b c : Prop} (h : a ↔ b) : a ∧ c ↔ b ∧ c :=
  Iff.intro (fun x => ⟨h.mp x.1, x.2⟩) (fun x => ⟨h.mpr x.1, x.2⟩)

private def andCongrR {a b c : Prop} (h : b ↔ c) : a ∧ b ↔ a ∧ c :=
  Iff.intro (fun x => ⟨x.1, h.mp x.2⟩) (fun x => ⟨x.1, h.mpr x.2⟩)

/-- Concrete open game (X,S) → (Y,R): strategies, play, coplay, equilibrium. -/
structure GameRep (X S Y R : Type u) : Type (u + 1) where
  Strat : Type u
  play : Strat × X → Y
  coplay : Strat × (X × R) → S
  eqm : (X × (Y → R)) → Strat → Prop

namespace GameRep

variable {X S Y R Z Q W V : Type u}

/-- Strategy-set isomorphism: play/coplay transported definitionally (pattern),
equilibrium transported up to `Iff`. -/
inductive GIso : GameRep X S Y R → GameRep X S Y R → Prop
  | step {P Q' : Type u} (e : P → Q') (e' : Q' → P)
      (he : ∀ p, e' (e p) = p) (he' : ∀ q, e (e' q) = q)
      (pl : Q' × X → Y) (cp : Q' × (X × R) → S)
      (E₁ : (X × (Y → R)) → P → Prop) (E₂ : (X × (Y → R)) → Q' → Prop)
      (hE : ∀ c p, E₁ c p ↔ E₂ c (e p)) :
      GIso ⟨P, fun px => pl (e px.1, px.2), fun pxr => cp (e pxr.1, pxr.2), E₁⟩
           ⟨Q', pl, cp, E₂⟩

end GameRep

/-- Open games modulo strategy isomorphism. -/
def Game (X S Y R : Type u) : Type (u + 1) :=
  Quot (@GameRep.GIso X S Y R)

namespace Game

open GameRep

variable {X S Y R Z Q W V : Type u}

/-- Identity game: trivial strategies, echo play/coplay, trivially in equilibrium. -/
def idRep (X S : Type u) : GameRep X S X S :=
  ⟨PUnit.{u + 1}, fun px => px.2, fun pxr => pxr.2.2, fun _ _ => True⟩

def idG (X S : Type u) : Game X S X S := Quot.mk _ (idRep X S)

/-- Sequential composition: strategies pair; `g₁` sees the continuation built from
`g₂`'s coplay against the outer continuation; `g₂` plays after `g₁`'s move.
Equilibrium of the composite = equilibrium of each part in its induced context. -/
def compRep (g₁ : GameRep X S Y R) (g₂ : GameRep Y R Z Q) : GameRep X S Z Q :=
  ⟨g₁.Strat × g₂.Strat,
   fun pz => g₂.play (pz.1.2, g₁.play (pz.1.1, pz.2)),
   fun pxq => g₁.coplay (pxq.1.1, (pxq.2.1,
     g₂.coplay (pxq.1.2, (g₁.play (pxq.1.1, pxq.2.1), pxq.2.2)))),
   fun c σ =>
     g₁.eqm (c.1, fun y => g₂.coplay (σ.2, (y, c.2 (g₂.play (σ.2, y))))) σ.1
       ∧ g₂.eqm (g₁.play (σ.1, c.1), c.2) σ.2⟩

theorem compRep_left {g₁ g₁' : GameRep X S Y R} (h : GIso g₁ g₁') (g₂ : GameRep Y R Z Q) :
    Quot.mk (@GIso X S Z Q) (compRep g₁ g₂) = Quot.mk (@GIso X S Z Q) (compRep g₁' g₂) := by
  cases h with
  | @step P Q' e e' he he' pl cp E₁ E₂ hE =>
    exact Quot.sound
      (GIso.step (fun pq : P × g₂.Strat => (e pq.1, pq.2))
        (fun qq : Q' × g₂.Strat => (e' qq.1, qq.2))
        (fun pq => congrArg (fun z => (z, pq.2)) (he pq.1))
        (fun qq => congrArg (fun z => (z, qq.2)) (he' qq.1))
        (compRep ⟨Q', pl, cp, E₂⟩ g₂).play
        (compRep ⟨Q', pl, cp, E₂⟩ g₂).coplay
        (compRep ⟨P, fun px => pl (e px.1, px.2), fun pxr => cp (e pxr.1, pxr.2), E₁⟩ g₂).eqm
        (compRep ⟨Q', pl, cp, E₂⟩ g₂).eqm
        (fun c σ => andCongrL (hE _ σ.1)))

theorem compRep_right (g₁ : GameRep X S Y R) {g₂ g₂' : GameRep Y R Z Q} (h : GIso g₂ g₂') :
    Quot.mk (@GIso X S Z Q) (compRep g₁ g₂) = Quot.mk (@GIso X S Z Q) (compRep g₁ g₂') := by
  cases h with
  | @step P Q' e e' he he' pl cp E₁ E₂ hE =>
    exact Quot.sound
      (GIso.step (fun pq : g₁.Strat × P => (pq.1, e pq.2))
        (fun qq : g₁.Strat × Q' => (qq.1, e' qq.2))
        (fun pq => congrArg (Prod.mk pq.1) (he pq.2))
        (fun qq => congrArg (Prod.mk qq.1) (he' qq.2))
        (compRep g₁ ⟨Q', pl, cp, E₂⟩).play
        (compRep g₁ ⟨Q', pl, cp, E₂⟩).coplay
        (compRep g₁ ⟨P, fun px => pl (e px.1, px.2), fun pxr => cp (e pxr.1, pxr.2), E₁⟩).eqm
        (compRep g₁ ⟨Q', pl, cp, E₂⟩).eqm
        (fun c σ => andCongrR (hE _ σ.2)))

/-- Sequential composition on the quotient. -/
def comp (p : Game X S Y R) (q : Game Y R Z Q) : Game X S Z Q :=
  Quot.lift
    (fun g₁ =>
      Quot.lift (fun g₂ => Quot.mk _ (compRep g₁ g₂))
        (fun _ _ hg => compRep_right g₁ hg) q)
    (fun _ _ hf => by
      induction q using Quot.ind with
      | mk g₂ => exact compRep_left hf g₂)
    p

/-- T6: left unit — equilibria and dynamics both survive: `True ∧ E ↔ E`. -/
theorem id_comp (g : Game X S Y R) : comp (idG X S) g = g := by
  induction g using Quot.ind with
  | mk gr =>
    exact Quot.sound
      (GIso.step (fun uσ : PUnit.{u + 1} × gr.Strat => uσ.2)
        (fun σ : gr.Strat => (PUnit.unit, σ))
        (fun _ => rfl) (fun _ => rfl)
        gr.play gr.coplay
        (compRep (idRep X S) gr).eqm gr.eqm
        (fun c σ' => Iff.intro And.right (fun hh => ⟨trivial, hh⟩)))

/-- T6: right unit — the identity continuation is the outer one, definitionally. -/
theorem comp_id (g : Game X S Y R) : comp g (idG Y R) = g := by
  induction g using Quot.ind with
  | mk gr =>
    exact Quot.sound
      (GIso.step (fun σu : gr.Strat × PUnit.{u + 1} => σu.1)
        (fun σ : gr.Strat => (σ, PUnit.unit))
        (fun _ => rfl) (fun _ => rfl)
        gr.play gr.coplay
        (compRep gr (idRep Y R)).eqm gr.eqm
        (fun c σ' => Iff.intro And.left (fun hh => ⟨hh, trivial⟩)))

/-- T6: associativity — the continuations each component sees agree
DEFINITIONALLY across bracketings; only the ∧-shape needs `Iff`. -/
theorem comp_assoc (g₁ : Game X S Y R) (g₂ : Game Y R Z Q) (g₃ : Game Z Q W V) :
    comp (comp g₁ g₂) g₃ = comp g₁ (comp g₂ g₃) := by
  induction g₁ using Quot.ind with
  | mk a =>
    induction g₂ using Quot.ind with
    | mk b =>
      induction g₃ using Quot.ind with
      | mk c =>
        exact Quot.sound
          (GIso.step
            (fun x : (a.Strat × b.Strat) × c.Strat => (x.1.1, (x.1.2, x.2)))
            (fun y : a.Strat × (b.Strat × c.Strat) => ((y.1, y.2.1), y.2.2))
            (fun _ => rfl) (fun _ => rfl)
            (compRep a (compRep b c)).play
            (compRep a (compRep b c)).coplay
            (compRep (compRep a b) c).eqm
            (compRep a (compRep b c)).eqm
            (fun ctx σ =>
              Iff.intro (fun h => ⟨h.1.1, h.1.2, h.2⟩) (fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)))

section Tensor

variable {X₁ S₁ Y₁ R₁ X₂ S₂ Y₂ R₂ : Type u}

/-- T7: tensor of games — simultaneous play. The equilibrium predicate of the
tensor is the NASH shape: each component must be in equilibrium against the
continuation obtained by FREEZING the other component's played move (unilateral
deviation). Nash is not added as structure — it falls out of ⊗. -/
def tensorRep (g₁ : GameRep X₁ S₁ Y₁ R₁) (g₂ : GameRep X₂ S₂ Y₂ R₂) :
    GameRep (X₁ × X₂) (S₁ × S₂) (Y₁ × Y₂) (R₁ × R₂) :=
  ⟨g₁.Strat × g₂.Strat,
   fun sx => (g₁.play (sx.1.1, sx.2.1), g₂.play (sx.1.2, sx.2.2)),
   fun sxr => (g₁.coplay (sxr.1.1, (sxr.2.1.1, sxr.2.2.1)),
               g₂.coplay (sxr.1.2, (sxr.2.1.2, sxr.2.2.2))),
   fun c σ =>
     g₁.eqm (c.1.1, fun y₁ => (c.2 (y₁, g₂.play (σ.2, c.1.2))).1) σ.1
       ∧ g₂.eqm (c.1.2, fun y₂ => (c.2 (g₁.play (σ.1, c.1.1), y₂)).2) σ.2⟩

theorem tensorRep_left {g₁ g₁' : GameRep X₁ S₁ Y₁ R₁} (h : GIso g₁ g₁')
    (g₂ : GameRep X₂ S₂ Y₂ R₂) :
    Quot.mk (@GIso (X₁ × X₂) (S₁ × S₂) (Y₁ × Y₂) (R₁ × R₂)) (tensorRep g₁ g₂)
      = Quot.mk _ (tensorRep g₁' g₂) := by
  cases h with
  | @step P Q' e e' he he' pl cp E₁ E₂ hE =>
    exact Quot.sound
      (GIso.step (fun pq : P × g₂.Strat => (e pq.1, pq.2))
        (fun qq : Q' × g₂.Strat => (e' qq.1, qq.2))
        (fun pq => congrArg (fun z => (z, pq.2)) (he pq.1))
        (fun qq => congrArg (fun z => (z, qq.2)) (he' qq.1))
        (tensorRep ⟨Q', pl, cp, E₂⟩ g₂).play
        (tensorRep ⟨Q', pl, cp, E₂⟩ g₂).coplay
        (tensorRep ⟨P, fun px => pl (e px.1, px.2), fun pxr => cp (e pxr.1, pxr.2), E₁⟩ g₂).eqm
        (tensorRep ⟨Q', pl, cp, E₂⟩ g₂).eqm
        (fun c σ => andCongrL (hE _ σ.1)))

theorem tensorRep_right (g₁ : GameRep X₁ S₁ Y₁ R₁) {g₂ g₂' : GameRep X₂ S₂ Y₂ R₂}
    (h : GIso g₂ g₂') :
    Quot.mk (@GIso (X₁ × X₂) (S₁ × S₂) (Y₁ × Y₂) (R₁ × R₂)) (tensorRep g₁ g₂)
      = Quot.mk _ (tensorRep g₁ g₂') := by
  cases h with
  | @step P Q' e e' he he' pl cp E₁ E₂ hE =>
    exact Quot.sound
      (GIso.step (fun pq : g₁.Strat × P => (pq.1, e pq.2))
        (fun qq : g₁.Strat × Q' => (qq.1, e' qq.2))
        (fun pq => congrArg (Prod.mk pq.1) (he pq.2))
        (fun qq => congrArg (Prod.mk qq.1) (he' qq.2))
        (tensorRep g₁ ⟨Q', pl, cp, E₂⟩).play
        (tensorRep g₁ ⟨Q', pl, cp, E₂⟩).coplay
        (tensorRep g₁ ⟨P, fun px => pl (e px.1, px.2), fun pxr => cp (e pxr.1, pxr.2), E₁⟩).eqm
        (tensorRep g₁ ⟨Q', pl, cp, E₂⟩).eqm
        (fun c σ => andCongrR (hE _ σ.2)))

/-- Tensor on the quotient. -/
def tensor (p : Game X₁ S₁ Y₁ R₁) (q : Game X₂ S₂ Y₂ R₂) :
    Game (X₁ × X₂) (S₁ × S₂) (Y₁ × Y₂) (R₁ × R₂) :=
  Quot.lift
    (fun g₁ =>
      Quot.lift (fun g₂ => Quot.mk _ (tensorRep g₁ g₂))
        (fun _ _ hg => tensorRep_right g₁ hg) q)
    (fun _ _ hf => by
      induction q using Quot.ind with
      | mk g₂ => exact tensorRep_left hf g₂)
    p

/-- T8: INTERCHANGE — `(g₁;h₁) ⊗ (g₂;h₂) = (g₁⊗g₂);(h₁⊗h₂)`, the symmetric-monoidal
heart of GHWZ. All four equilibrium conjuncts (each component in its
frozen-opponent context) agree DEFINITIONALLY across the two bracketings; what
remains is the middle-four strategy shuffle and an ∧-rebracketing `Iff`. -/
theorem interchange {Z₁ Q₁ Z₂ Q₂ : Type u}
    (g₁ : Game X₁ S₁ Y₁ R₁) (g₂ : Game X₂ S₂ Y₂ R₂)
    (h₁ : Game Y₁ R₁ Z₁ Q₁) (h₂ : Game Y₂ R₂ Z₂ Q₂) :
    tensor (comp g₁ h₁) (comp g₂ h₂) = comp (tensor g₁ g₂) (tensor h₁ h₂) := by
  induction g₁ using Quot.ind with
  | mk a =>
    induction g₂ using Quot.ind with
    | mk b =>
      induction h₁ using Quot.ind with
      | mk k₁ =>
        induction h₂ using Quot.ind with
        | mk k₂ =>
          exact Quot.sound
            (GIso.step
              (fun x : (a.Strat × k₁.Strat) × (b.Strat × k₂.Strat) =>
                ((x.1.1, x.2.1), (x.1.2, x.2.2)))
              (fun y : (a.Strat × b.Strat) × (k₁.Strat × k₂.Strat) =>
                ((y.1.1, y.2.1), (y.1.2, y.2.2)))
              (fun _ => rfl) (fun _ => rfl)
              (compRep (tensorRep a b) (tensorRep k₁ k₂)).play
              (compRep (tensorRep a b) (tensorRep k₁ k₂)).coplay
              (tensorRep (compRep a k₁) (compRep b k₂)).eqm
              (compRep (tensorRep a b) (tensorRep k₁ k₂)).eqm
              (fun ctx σ =>
                Iff.intro
                  (fun h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩)
                  (fun h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩)))

end Tensor

section NashExample

/-- One-shot argmax decision: strategies ARE moves; equilibrium = the played move
maximizes the continuation. -/
def argmaxDecision (Y R : Type u) (le : R → R → Prop) :
    GameRep PUnit.{u + 1} PUnit.{u + 1} Y R :=
  ⟨Y, fun sx => sx.1, fun _ => PUnit.unit, fun c σ => ∀ m : Y, le (c.2 m) (c.2 σ)⟩

/-- Prisoner's dilemma payoffs (`true` = defect): T=5, R=3, P=1, S=0. -/
def pdPay : Bool → Bool → Nat
  | true, true => 1
  | true, false => 5
  | false, true => 0
  | false, false => 3

/-- PD = decision ⊗ decision. Its equilibrium predicate IS bimatrix Nash. -/
def pd : GameRep (PUnit × PUnit) (PUnit × PUnit) (Bool × Bool) (Nat × Nat) :=
  tensorRep (argmaxDecision Bool Nat (· ≤ ·)) (argmaxDecision Bool Nat (· ≤ ·))

def pdCtx : (PUnit × PUnit) × (Bool × Bool → Nat × Nat) :=
  ((PUnit.unit, PUnit.unit), fun m => (pdPay m.1 m.2, pdPay m.2 m.1))

/-- T7: defect–defect is a Nash equilibrium — by computation. -/
theorem dd_nash : pd.eqm pdCtx (true, true) := by
  constructor <;> intro m <;> cases m <;> decide

/-- T7: cooperate–cooperate is NOT — the unilateral deviation to defect refutes
it, by computation. -/
theorem cc_not_nash : ¬ pd.eqm pdCtx (false, false) :=
  fun h => absurd (h.1 true) (by decide)

end NashExample

section Selection

/-! ### T12: selection functions at the port (Escardó–Oliva ↔ GHWZ)

A selection function `ε : (Y → R) → Y` induces a decision game whose
equilibrium predicate is "the played strategy IS the selection's pick against
the continuation". If `ε` attains its maximum, selection equilibria REFINE
argmax equilibria — the two solution concepts relate by a one-line proof, and
the PD Nash re-derives through the selection profile by computation. Per the
audited framing: retry-with-same-parameter = selection function; this is the
port-level bridge between the two lineages. -/

/-- Escardó–Oliva selection function. -/
def Sel (Y R : Type u) : Type u := (Y → R) → Y

/-- The decision game induced by a selection function. -/
def selDecision (ε : Sel Y R) : GameRep PUnit.{u + 1} PUnit.{u + 1} Y R :=
  ⟨Y, fun sx => sx.1, fun _ => PUnit.unit, fun c σ => σ = ε c.2⟩

/-- `ε` attains its maximum w.r.t. `le`. -/
def Attains (ε : Sel Y R) (le : R → R → Prop) : Prop :=
  ∀ (k : Y → R) (m : Y), le (k m) (k (ε k))

/-- T12: selection equilibria refine argmax equilibria. -/
theorem sel_le_argmax {Y R : Type u} {ε : Sel Y R} {le : R → R → Prop}
    (h : Attains ε le) (c : PUnit.{u + 1} × (Y → R)) (σ : Y) :
    (selDecision ε).eqm c σ → (argmaxDecision Y R le).eqm c σ := by
  intro hs m
  rw [show σ = ε c.2 from hs]
  exact h c.2 m

/-- Binary argmax selection over `Nat` payoffs. -/
def selBoolMax : Sel Bool Nat :=
  fun k => if k false ≤ k true then true else false

theorem selBoolMax_attains : Attains selBoolMax (· ≤ ·) := by
  intro k m
  show k m ≤ k (if k false ≤ k true then true else false)
  by_cases h : k false ≤ k true
  · rw [if_pos h]
    cases m with
    | false => exact h
    | true => exact Nat.le_refl _
  · rw [if_neg h]
    cases m with
    | false => exact Nat.le_refl _
    | true => exact Nat.le_of_not_le h

/-- T12: defect–defect is the SELECTION equilibrium of PD — the ⊗-Nash shape
instantiated with selection-function deciders, by computation. -/
theorem pd_sel_nash :
    (tensorRep (selDecision selBoolMax) (selDecision selBoolMax)).eqm pdCtx (true, true) :=
  ⟨rfl, rfl⟩

/-- T12: the Escardó–Oliva binary PRODUCT of selection functions — the second
selection is played inside the first's continuation. This is one step of
backward induction; iterating it is finite-horizon subgame perfection. -/
def prodSel {X Y R : Type u} (ε : Sel X R) (δ : Sel Y R) : Sel (X × Y) R :=
  fun q =>
    let a := ε (fun x => q (x, δ (fun y => q (x, y))))
    (a, δ (fun y => q (a, y)))

/-- T12: the product preserves attainment — "backward induction is optimal",
selection-monad form. Two attainment steps glued by transitivity. -/
theorem prodSel_attains {X Y R : Type u} {ε : Sel X R} {δ : Sel Y R}
    {le : R → R → Prop} (htrans : ∀ {r s t : R}, le r s → le s t → le r t)
    (hε : Attains ε le) (hδ : Attains δ le) : Attains (prodSel ε δ) le := by
  intro q m
  have h1 : le (q m) (q (m.1, δ (fun y => q (m.1, y)))) :=
    hδ (fun y => q (m.1, y)) m.2
  have h2 : le (q (m.1, δ (fun y => q (m.1, y)))) (q (prodSel ε δ q)) :=
    hε (fun x => q (x, δ (fun y => q (x, y)))) m.1
  exact htrans h1 h2

/-- Coordination payoff: match high (5), match low (3), mismatch (1).
(`cond`-form: keeps the equation-compiler matcher — and its `propext` — out.) -/
def qCoord (m : Bool × Bool) : Nat :=
  cond m.1 (cond m.2 5 1) (cond m.2 1 3)

/-- T12: the product COMPUTES the optimum — backward induction runs in the
kernel: the second player best-responds inside the first's deliberation. -/
theorem coord_pick : prodSel selBoolMax selBoolMax qCoord = (true, true) := rfl

/-- T12: and it is optimal, as an instance of `prodSel_attains`. -/
theorem coord_optimal :
    ∀ m, qCoord m ≤ qCoord (prodSel selBoolMax selBoolMax qCoord) := by
  have h : Attains (prodSel selBoolMax selBoolMax) (fun a b : Nat => a ≤ b) :=
    prodSel_attains (le := fun a b : Nat => a ≤ b)
      (fun h₁ h₂ => Nat.le_trans h₁ h₂)
      selBoolMax_attains selBoolMax_attains
  exact fun m => h qCoord m

/-! ### T13: finite-horizon backward induction — the n-fold product -/

/-- Play sequences of horizon `n` (homogeneous moves). -/
def Plays (X : Type u) : Nat → Type u
  | 0 => PUnit.{u + 1}
  | n + 1 => X × Plays X n

/-- The n-fold Escardó–Oliva product: full finite-horizon backward induction,
by iterating the binary product. -/
def prodSelN {X R : Type u} (ε : Sel X R) : (n : Nat) → Sel (Plays X n) R
  | 0 => fun _ => PUnit.unit
  | n + 1 => prodSel ε (prodSelN ε n)

/-- T13: finite-horizon backward induction is optimal — attainment closes under
the n-fold product, by induction on the horizon from `prodSel_attains`. -/
theorem prodSelN_attains {X R : Type u} {ε : Sel X R} {le : R → R → Prop}
    (hrefl : ∀ r, le r r) (htrans : ∀ {r s t : R}, le r s → le s t → le r t)
    (hε : Attains ε le) : ∀ n, Attains (prodSelN ε n) le := by
  intro n
  induction n with
  | zero => intro q m; exact hrefl (q m)
  | succ n ih => exact prodSel_attains htrans hε ih

/-- Majority payoff at horizon 3: (number of `true` moves)². -/
def qMaj (p : Plays Bool 3) : Nat :=
  let c := cond p.1 1 0 + cond p.2.1 1 0 + cond p.2.2.1 1 0
  c * c

/-- T13: the kernel RUNS a three-level backward induction — each mover's best
response is computed inside the previous mover's deliberation. -/
theorem maj_pick :
    prodSelN selBoolMax 3 qMaj = (true, (true, (true, PUnit.unit))) := rfl

/-- T13: and the computed play is optimal, as an instance. -/
theorem maj_optimal : ∀ p, qMaj p ≤ qMaj (prodSelN selBoolMax 3 qMaj) := by
  have h : Attains (prodSelN selBoolMax 3) (fun a b : Nat => a ≤ b) :=
    prodSelN_attains (le := fun a b : Nat => a ≤ b)
      (fun r => Nat.le_refl r) (fun h₁ h₂ => Nat.le_trans h₁ h₂)
      selBoolMax_attains 3
  exact fun p => h qMaj p

/-! ### T14: the weld — sequential game composition IS backward induction

T6's `comp` and T12/T13's selection product are two views of one object:
composing a selection decider with a HISTORY-DEPENDENT selection decider
(strategies `X → Y`, subgame-perfect equilibrium: best-respond at EVERY
history, reached or not) yields a game whose equilibrium predicate is
definitionally the backward-induction pair, whose equilibrium profile is
`⟨rfl, fun _ => rfl⟩`, whose play at that profile IS `prodSel` by `rfl` —
and every equilibrium plays the same outcome (uniqueness, one funext). -/

/-- History-dependent selection decider `(X,R) → (X×Y, R)`: sees the first
move, forwards it, plays against it; passes utility straight back. Equilibrium
is selection-SPE: the play EQUALS δ's pick at every history, reached or not
(the history component of the context is deliberately unused). This reads as
"best-respond at every history" precisely under an `Attains` hypothesis, via
T12's `sel_le_argmax`. -/
def hdDecision {X Y R : Type u} (δ : Sel Y R) : GameRep X R (X × Y) R :=
  ⟨X → Y, fun sx => (sx.2, sx.1 sx.2), fun sxr => sxr.2.2,
   fun c σ₂ => ∀ x, σ₂ x = δ (fun y => c.2 (x, y))⟩

/-- The backward-induction strategy profile: first mover plays prodSel's pick,
second mover plays the pointwise best response. -/
def biProfile {X Y R : Type u} (ε : Sel X R) (δ : Sel Y R) (q : X × Y → R) :
    X × (X → Y) :=
  (ε (fun x => q (x, δ (fun y => q (x, y)))), fun x => δ (fun y => q (x, y)))

/-- T14: the backward-induction profile is an equilibrium of the COMPOSED game —
definitionally. -/
theorem bi_eqm {X Y R : Type u} (ε : Sel X R) (δ : Sel Y R) (q : X × Y → R) :
    (compRep (selDecision ε) (hdDecision δ)).eqm (PUnit.unit, q) (biProfile ε δ q) :=
  ⟨rfl, fun _ => rfl⟩

/-- T14: the composed game's play at that profile IS the selection product —
`comp` of games and `prodSel` of selections are the same computation. -/
theorem bi_play {X Y R : Type u} (ε : Sel X R) (δ : Sel Y R) (q : X × Y → R) :
    (compRep (selDecision ε) (hdDecision δ)).play (biProfile ε δ q, PUnit.unit)
      = prodSel ε δ q := rfl

/-- T14: uniqueness of outcome — EVERY equilibrium of the composed game plays
the backward-induction outcome (subgame perfection pins the play, not the
profile). One funext, on the first mover's continuation. -/
theorem eqm_play_prodSel {X Y R : Type u} {ε : Sel X R} {δ : Sel Y R}
    {q : X × Y → R} {σ : X × (X → Y)}
    (h : (compRep (selDecision ε) (hdDecision δ)).eqm (PUnit.unit, q) σ) :
    (compRep (selDecision ε) (hdDecision δ)).play (σ, PUnit.unit)
      = prodSel ε δ q := by
  obtain ⟨h₁, h₂⟩ := h
  have hk : (fun x => q (x, σ.2 x)) = (fun x => q (x, δ (fun y => q (x, y)))) :=
    funext (fun x => congrArg (fun z => q (x, z)) (h₂ x))
  have hσ1 : σ.1 = ε (fun x => q (x, δ (fun y => q (x, y)))) := by
    rw [show σ.1 = ε (fun x => q (x, σ.2 x)) from h₁, hk]
  show (σ.1, σ.2 σ.1) = prodSel ε δ q
  rw [hσ1, h₂ (ε (fun x => q (x, δ (fun y => q (x, y)))))]
  rfl

end Selection

end Game

/-! ## T10: Dialectica ↔ Lens bridge (survey target #3 — exists in no prover)

De Paiva's original Dialectica over Type: objects (U, X, α ⊆ U×X); a morphism
(U,X,α) → (V,Y,β) is (f : U → V, F : U×Y → X) with α(u, F(u,y)) → β(f u, y).
The bridge: Dialectica composition IS lens composition on the nose — the
forgetful functor to Lens is `rfl`-functorial and FAITHFUL (the condition is a
Prop, hence proof-irrelevant), but NOT FULL (a lens exists between underlying
pairs that no Dialectica morphism covers: the condition `True → False` blocks). -/

/-- Dialectica object: two carriers and a relation. -/
structure DialObj : Type (u + 1) where
  U : Type u
  X : Type u
  rel : U → X → Prop

/-- Dialectica morphism: a lens whose components respect the relations. -/
structure DialHom (D E : DialObj.{u}) : Type u where
  f : D.U → E.U
  F : D.U × E.X → D.X
  cond : ∀ u y, D.rel u (F (u, y)) → E.rel (f u) y

namespace DialHom

variable {D E G : DialObj.{u}}

theorem ext {a b : DialHom D E} (h1 : a.f = b.f) (h2 : a.F = b.F) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

def idD (D : DialObj.{u}) : DialHom D D :=
  ⟨fun u => u, fun ux => ux.2, fun _ _ h => h⟩

def comp (d : DialHom D E) (e : DialHom E G) : DialHom D G :=
  ⟨fun u => e.f (d.f u),
   fun uz => d.F (uz.1, e.F (d.f uz.1, uz.2)),
   fun u z h => e.cond (d.f u) z (d.cond u (e.F (d.f u, z)) h)⟩

theorem id_comp (d : DialHom D E) : comp (idD D) d = d := ext rfl rfl
theorem comp_id (d : DialHom D E) : comp d (idD E) = d := ext rfl rfl
theorem comp_assoc (c : DialHom D E) (d : DialHom E G) {H : DialObj.{u}}
    (e : DialHom G H) : comp (comp c d) e = comp c (comp d e) := ext rfl rfl

/-- The forgetful map to lenses. -/
def toLens (d : DialHom D E) : Lens D.U D.X E.U E.X := ⟨d.f, d.F⟩

/-- T10: forgetting is functorial ON THE NOSE — Dialectica composition IS lens
composition. -/
theorem toLens_comp (d : DialHom D E) (e : DialHom E G) :
    toLens (comp d e) = Lens.comp (toLens d) (toLens e) := rfl

/-- T10: the forgetful functor is FAITHFUL — the condition is proof-irrelevant. -/
theorem toLens_faithful {a b : DialHom D E} (h : toLens a = toLens b) : a = b :=
  ext (congrArg Lens.view h) (congrArg Lens.update h)

/-- T10: the forgetful functor is NOT FULL — between these objects the lens
hom-set is inhabited but the Dialectica hom-set is empty. -/
def trivObj : DialObj.{u} := ⟨PUnit.{u + 1}, PUnit.{u + 1}, fun _ _ => True⟩
def falseObj : DialObj.{u} := ⟨PUnit.{u + 1}, PUnit.{u + 1}, fun _ _ => False⟩

def uncoveredLens : Lens trivObj.{u}.U trivObj.{u}.X falseObj.{u}.U falseObj.{u}.X :=
  ⟨fun u => u, fun ux => ux.2⟩

theorem not_full : DialHom trivObj.{u} falseObj.{u} → False :=
  fun d => d.cond PUnit.unit PUnit.unit trivial

end DialHom

#print axioms Optic.opticEquivLens
#print axioms Optic.checkpoint_slide
#print axioms Optic.residual_not_invariant
#print axioms glue_iff_agree
#print axioms Optic.id_comp
#print axioms Optic.comp_id
#print axioms Optic.comp_assoc
#print axioms Optic.toLens_comp
#print axioms ParaRep.plaxCollapse
#print axioms Para.id_comp
#print axioms Para.comp_id
#print axioms Para.comp_assoc
#print axioms paraOpticEquivLearner
#print axioms CoparaRep.coparaLaxEquivFun
#print axioms DialHom.toLens_comp
#print axioms DialHom.toLens_faithful
#print axioms DialHom.comp_assoc
#print axioms DialHom.not_full
#print axioms Learner.choose_freeze
#print axioms Learner.freeze_update
#print axioms Learner.choose_update
#print axioms Learner.update_nontrivial
#print axioms Game.id_comp
#print axioms Game.comp_id
#print axioms Game.comp_assoc
#print axioms Game.interchange
#print axioms Game.dd_nash
#print axioms Game.cc_not_nash
#print axioms Game.sel_le_argmax
#print axioms Game.selBoolMax_attains
#print axioms Game.pd_sel_nash
#print axioms Game.prodSel_attains
#print axioms Game.coord_pick
#print axioms Game.coord_optimal
#print axioms Game.prodSelN_attains
#print axioms Game.maj_pick
#print axioms Game.maj_optimal
#print axioms Game.bi_eqm
#print axioms Game.bi_play
#print axioms Game.eqm_play_prodSel
