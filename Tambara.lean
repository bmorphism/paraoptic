/-
Tambara.lean — stage A of the Tambara-module / profunctor-representation bridge.

Self-contained (no imports, no mathlib). Local verbatim copies from
ParaOptic.lean: OpticRep, OpticRep.Slide, Optic, SimpleEquiv, and the Optic
category section (idO/compRep/compRep_left/compRep_right/comp/id_comp/comp_id/
comp_assoc).

New in this stage:
  * TambaraOn P     — a Tambara-module structure on a profunctor P (dimap +
                      strength with dinaturality; strength_unit for stage C).
  * toProfAct       — the action of an optic REPRESENTATIVE on any Tambara P.
  * toProfAct_slide — Quot descent: sliding-related representatives act equally
                      (dimap_comp twice around one strength_dinat).
  * TambaraMor      — morphisms of Tambara modules (app commutes with dimap
                      and strength).
  * ProfRep         — profunctor-representation data: an action natural in the
                      Tambara module.
  * toProf          — Optic A A' B B' → ProfRep A A' B B' by Quot.lift.

Stage B (representable Tambara module, fixed target boundary (B, B')):
  * pureOptic / storeOptic          — the two generating optics.
  * pure_comp_pure / store_dinat /
    pure_store_unit /
    store_pure_exchange / store_store — each law of the generators is ONE slide.
  * P₁ B B' := fun X Y => Optic X Y B B'
  * rep₁Tambara     — TambaraOn (P₁ B B'): dimap = pure precomposition,
                      strength = store precomposition; laws assembled from the
                      slide lemmas via comp_assoc/id_comp.

Stage C (the equivalence — Pastro–Street / Boisseau–Gibbons over Type):
  * toProfAct_pure_comp / toProfAct_store_comp — the action turns pure/store
    precomposition into dimap/strength (each: one slide/one dimap_comp chase).
  * evalMor         — Yoneda evaluation-at-t is a Tambara morphism from rep₁.
  * fromProf        — act on idO in the representable module.
  * fromProf_toProf — roundtrip 1: comp_id + ONE slide.
  * toProf_fromProf — roundtrip 2: ρ.natural at evalMor on idO + strength_unit.
  * opticEquivProf  — SimpleEquiv (Optic A A' B B') (ProfRep A A' B B').
    Axiom profile: [Quot.sound] ONLY (no propext, no Classical.choice; funext
    is the core theorem, itself Quot.sound).

Note: TambaraOn carries strength_natural and strength_comp in addition to the
originally-sketched fields — both are genuinely REQUIRED by evalMor.app_strength
(pulling dimap out of strength, then fusing the two strengths); each holds in
rep₁ by one new slide (store_pure_exchange, store_store).
-/

universe u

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

/-- Self-contained equivalence (no mathlib). -/
structure SimpleEquiv (α : Sort _) (β : Sort _) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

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

/-- Left unit, by ONE sliding step (`PUnit × M → M`). -/
theorem id_comp (p : Optic A A' B B') : comp (idO A A') p = p := by
  induction p using Quot.ind with
  | mk o =>
    exact Quot.sound
      (OpticRep.Slide.step (fun x : PUnit.{u + 1} × o.M => x.2)
        (compRep ⟨PUnit.{u + 1}, fun a => (PUnit.unit, a), fun mb => mb.2⟩ o).fwd
        o.bwd)

/-- Right unit, by ONE sliding step (`M × PUnit → M`). -/
theorem comp_id (p : Optic A A' B B') : comp p (idO B B') = p := by
  induction p using Quot.ind with
  | mk o =>
    exact Quot.sound
      (OpticRep.Slide.step (fun x : o.M × PUnit.{u + 1} => x.1)
        (compRep o ⟨PUnit.{u + 1}, fun b => (PUnit.unit, b), fun mb => mb.2⟩).fwd
        o.bwd)

/-- Associativity, by ONE sliding step — the associator on residuals IS a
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

end Optic

/-! ## Tambara modules over Type (cartesian ⊗ = ×) -/

/-- A Tambara-module structure on a profunctor `P`: profunctorial `dimap`
(contravariant in the first argument, covariant in the second) plus a
`strength` for the cartesian action `M × -`, dinatural in `M`.
`strength_unit` (unit coherence at `PUnit`) is included for stage C. -/
structure TambaraOn (P : Type u → Type u → Type (u + 1)) : Type (u + 2) where
  dimap : {A A' B B' : Type u} → (A' → A) → (B → B') → P A B → P A' B'
  strength : {A B : Type u} → (M : Type u) → P A B → P (M × A) (M × B)
  dimap_id : ∀ {A B : Type u} (t : P A B), dimap (fun a => a) (fun b => b) t = t
  dimap_comp : ∀ {A A' A'' B B' B'' : Type u}
      (u₁ : A' → A) (v₁ : B → B') (u₂ : A'' → A') (v₂ : B' → B'') (t : P A B),
      dimap (fun a => u₁ (u₂ a)) (fun x => v₂ (v₁ x)) t = dimap u₂ v₂ (dimap u₁ v₁ t)
  strength_dinat : ∀ {A B : Type u} {M N : Type u} (r : M → N) (t : P A B),
      dimap (fun ma : M × A => (r ma.1, ma.2)) (fun x => x) (strength N t)
        = dimap (fun x => x) (fun mb : M × B => (r mb.1, mb.2)) (strength M t)
  strength_natural : ∀ {A A' B B' : Type u} (M : Type u) (f : A' → A) (g : B → B') (t : P A B),
      strength M (dimap f g t)
        = dimap (fun ma : M × A' => (ma.1, f ma.2)) (fun mb : M × B => (mb.1, g mb.2))
            (strength M t)
  strength_comp : ∀ {A B : Type u} (M N : Type u) (t : P A B),
      strength M (strength N t)
        = dimap (fun x : M × (N × A) => ((x.1, x.2.1), x.2.2))
            (fun x : (M × N) × B => (x.1.1, (x.1.2, x.2)))
            (strength (M × N) t)
  strength_unit : ∀ {A B : Type u} (t : P A B),
      dimap (fun a : A => (PUnit.unit, a)) (fun b : PUnit.{u + 1} × B => b.2)
        (strength PUnit.{u + 1} t) = t

/-- The action of an optic REPRESENTATIVE on any Tambara module:
strengthen along the residual, then dimap along the forward/backward passes. -/
def toProfAct {A A' B B' : Type u} (o : OpticRep A A' B B') :
    ∀ (P : Type u → Type u → Type (u + 1)), TambaraOn P → (P B B' → P A A') :=
  fun _P tp t => tp.dimap o.fwd o.bwd (tp.strength o.M t)

/-- KEY LEMMA (Quot descent): sliding-related representatives act identically on
every Tambara module.

Type audit for `Slide.step r f b` (r : M → N, f : A → M×B, b : N×B' → A'):
  LHS action = dimap f (b ∘ (r×B')) (strength M t)     on P (M×B) (M×B')
  RHS action = dimap ((r×B) ∘ f) b (strength N t)      on P (N×B) (N×B')
Factor LHS by dimap_comp (u₁ := id, v₁ := r×B', u₂ := f, v₂ := b), rewrite the
inner dimap by strength_dinat (symm), refold by dimap_comp
(u₁ := r×B, v₁ := id, u₂ := f, v₂ := b). -/
theorem toProfAct_slide {A A' B B' : Type u} {o₁ o₂ : OpticRep A A' B B'}
    (h : OpticRep.Slide o₁ o₂) (P : Type u → Type u → Type (u + 1))
    (tp : TambaraOn P) (t : P B B') :
    toProfAct o₁ P tp t = toProfAct o₂ P tp t := by
  cases h with
  | @step M N r f b =>
    calc tp.dimap f (fun mb : M × B' => b (r mb.1, mb.2)) (tp.strength M t)
        = tp.dimap f b
            (tp.dimap (fun x => x) (fun mb : M × B' => (r mb.1, mb.2))
              (tp.strength M t)) :=
          tp.dimap_comp (fun x => x) (fun mb : M × B' => (r mb.1, mb.2)) f b
            (tp.strength M t)
      _ = tp.dimap f b
            (tp.dimap (fun ma : M × B => (r ma.1, ma.2)) (fun x => x)
              (tp.strength N t)) :=
          congrArg (tp.dimap f b) (tp.strength_dinat r t).symm
      _ = tp.dimap (fun a : A => (r (f a).1, (f a).2)) b (tp.strength N t) :=
          (tp.dimap_comp (fun ma : M × B => (r ma.1, ma.2)) (fun x => x) f b
            (tp.strength N t)).symm

/-- Morphism of Tambara modules: a family of maps commuting with `dimap` and
`strength`. -/
structure TambaraMor {P Q : Type u → Type u → Type (u + 1)}
    (tp : TambaraOn P) (tq : TambaraOn Q) : Type (u + 1) where
  app : {A B : Type u} → P A B → Q A B
  app_dimap : ∀ {A A' B B' : Type u} (f : A' → A) (g : B → B') (t : P A B),
      app (tp.dimap f g t) = tq.dimap f g (app t)
  app_strength : ∀ {A B : Type u} (M : Type u) (t : P A B),
      app (tp.strength M t) = tq.strength M (app t)

/-- Profunctor-representation data: an action on every Tambara module,
natural in Tambara-module morphisms. -/
structure ProfRep (A A' B B' : Type u) : Type (u + 2) where
  act : ∀ (P : Type u → Type u → Type (u + 1)), TambaraOn P → (P B B' → P A A')
  natural : ∀ {P Q : Type u → Type u → Type (u + 1)}
      (tp : TambaraOn P) (tq : TambaraOn Q) (φ : TambaraMor tp tq) (t : P B B'),
      φ.app (act P tp t) = act Q tq (φ.app t)

/-- Extensionality for `ProfRep`: the action determines the datum (the
naturality field is a Prop). Derived — no axioms beyond `Quot` primitives. -/
theorem ProfRep.ext {A A' B B' : Type u} {x y : ProfRep A A' B B'}
    (h : x.act = y.act) : x = y := by
  cases x; cases y; cases h; rfl

/-- Naturality of the representative-level action: a Tambara morphism commutes
with `toProfAct` (by `app_dimap` then `app_strength`). -/
theorem toProfAct_natural {A A' B B' : Type u} (o : OpticRep A A' B B')
    {P Q : Type u → Type u → Type (u + 1)} (tp : TambaraOn P) (tq : TambaraOn Q)
    (φ : TambaraMor tp tq) (t : P B B') :
    φ.app (toProfAct o P tp t) = toProfAct o Q tq (φ.app t) := by
  calc φ.app (tp.dimap o.fwd o.bwd (tp.strength o.M t))
      = tq.dimap o.fwd o.bwd (φ.app (tp.strength o.M t)) :=
        φ.app_dimap o.fwd o.bwd (tp.strength o.M t)
    _ = tq.dimap o.fwd o.bwd (tq.strength o.M (φ.app t)) :=
        congrArg (tq.dimap o.fwd o.bwd) (φ.app_strength o.M t)

/-- The profunctor representation of a representative. -/
def toProfRep {A A' B B' : Type u} (o : OpticRep A A' B B') : ProfRep A A' B B' :=
  ⟨toProfAct o, fun tp tq φ t => toProfAct_natural o tp tq φ t⟩

/-- The profunctor representation of an optic: `Quot.lift` of `toProfAct`
along the key descent lemma (pointwise, then `funext` + `ProfRep.ext`). -/
def toProf {A A' B B' : Type u} : Optic A A' B B' → ProfRep A A' B B' :=
  Quot.lift toProfRep
    (fun _ _ h =>
      ProfRep.ext
        (funext fun P => funext fun tp => funext fun t => toProfAct_slide h P tp t))

#print axioms toProfAct_slide
#print axioms toProf

/-! ## Stage B: the representable Tambara module `P₁ X Y = Optic X Y B B'`

For a fixed target boundary `(B, B')`, the hom-profunctor of `Optic` is itself
a Tambara module: `dimap` is precomposition by a PURE optic (trivial residual),
`strength` is precomposition by a STORE optic (residual `M`, identity passes).
Every law is `comp_assoc`/`id_comp` around ONE sliding step on the pure/store
optics themselves. -/

/-- Pure optic: trivial residual, forward `u`, backward `v`. -/
def pureOptic {X X' Y Y' : Type u} (u : X → Y) (v : Y' → X') : Optic X X' Y Y' :=
  Quot.mk _ ⟨PUnit.{u + 1}, fun x => (PUnit.unit, u x), fun py => v py.2⟩

/-- Store optic: residual `M`, both passes the identity on `M × -`. -/
def storeOptic {X Y : Type u} (M : Type u) : Optic (M × X) (M × Y) X Y :=
  Quot.mk _ ⟨M, fun mx => mx, fun my => my⟩

/-- Pure functoriality: composing two pure optics is pure at the composites —
ONE sliding step collapsing the `PUnit × PUnit` residual. -/
theorem pure_comp_pure {X X' Y Y' Z Z' : Type u}
    (u₂ : X → Y) (v₂ : Y' → X') (u₁ : Y → Z) (v₁ : Z' → Y') :
    Optic.comp (pureOptic u₂ v₂) (pureOptic u₁ v₁)
      = pureOptic (fun x => u₁ (u₂ x)) (fun z' => v₂ (v₁ z')) :=
  Quot.sound
    (OpticRep.Slide.step
      (fun _ : PUnit.{u + 1} × PUnit.{u + 1} => PUnit.unit)
      (fun x : X => ((PUnit.unit, PUnit.unit), u₁ (u₂ x)))
      (fun pz : PUnit.{u + 1} × Z' => v₂ (v₁ pz.2)))

/-- Dinaturality of the store optic: pushing `r : M → N` out of the backward
pass equals pushing it into the forward pass — ONE sliding step along
`PUnit × M → PUnit × N`. -/
theorem store_dinat {A Bv M N : Type u} (r : M → N) :
    Optic.comp
        (pureOptic (fun x : M × A => x) (fun mb : M × Bv => (r mb.1, mb.2)))
        (storeOptic M)
      = Optic.comp
          (pureOptic (fun ma : M × A => (r ma.1, ma.2)) (fun x : N × Bv => x))
          (storeOptic N) :=
  Quot.sound
    (OpticRep.Slide.step
      (fun pm : PUnit.{u + 1} × M => (pm.1, r pm.2))
      (fun ma : M × A => ((PUnit.unit, ma.1), ma.2))
      (fun x : (PUnit.{u + 1} × N) × Bv => (x.1.2, x.2)))

/-- Unit coherence: pure unitor ∘ store at `PUnit` IS the identity optic —
ONE sliding step collapsing the `PUnit × PUnit` residual. -/
theorem pure_store_unit {X Y : Type u} :
    Optic.comp
        (pureOptic (fun x : X => (PUnit.unit, x)) (fun py : PUnit.{u + 1} × Y => py.2))
        (storeOptic PUnit.{u + 1})
      = Optic.idO X Y :=
  Quot.sound
    (OpticRep.Slide.step
      (fun _ : PUnit.{u + 1} × PUnit.{u + 1} => PUnit.unit)
      (fun x : X => ((PUnit.unit, PUnit.unit), x))
      (fun py : PUnit.{u + 1} × Y => py.2))

/-- Exchange of store past pure: applying `(f, g)` after unstoring equals
unstoring after applying `(M × f, M × g)` — ONE sliding step along the
symmetry `M × PUnit → PUnit × M`. -/
theorem store_pure_exchange {A' A Bv Bv' : Type u} (M : Type u) (f : A' → A) (g : Bv → Bv') :
    Optic.comp (storeOptic M) (pureOptic f g)
      = Optic.comp
          (pureOptic (fun ma : M × A' => (ma.1, f ma.2)) (fun mb : M × Bv => (mb.1, g mb.2)))
          (storeOptic M) :=
  Quot.sound
    (OpticRep.Slide.step
      (fun z : M × PUnit.{u + 1} => (z.2, z.1))
      (fun mx : M × A' => ((mx.1, PUnit.unit), f mx.2))
      (fun mc' : (PUnit.{u + 1} × M) × Bv => (mc'.1.2, g mc'.2)))

/-- Multiplicativity of store: storing `M` then `N` equals the associator (pure)
then storing `M × N` — ONE sliding step along `M × N → PUnit × (M × N)`. -/
theorem store_store {A Bv : Type u} (M N : Type u) :
    Optic.comp (storeOptic M) (storeOptic N)
      = Optic.comp
          (pureOptic (fun x : M × (N × A) => ((x.1, x.2.1), x.2.2))
            (fun x : (M × N) × Bv => (x.1.1, (x.1.2, x.2))))
          (storeOptic (M × N)) :=
  Quot.sound
    (OpticRep.Slide.step
      (fun z : M × N => (PUnit.unit, z))
      (fun a : M × (N × A) => ((a.1, a.2.1), a.2.2))
      (fun mc' : (PUnit.{u + 1} × (M × N)) × Bv => (mc'.1.2.1, (mc'.1.2.2, mc'.2))))

/-- `dimap_comp` for the representable module: reassociate, then pure
functoriality. -/
theorem rep₁_dimap_comp {B B' A A' A'' Bv Bv' Bv'' : Type u}
    (u₁ : A' → A) (v₁ : Bv → Bv') (u₂ : A'' → A') (v₂ : Bv' → Bv'')
    (t : Optic A Bv B B') :
    Optic.comp (pureOptic (fun a => u₁ (u₂ a)) (fun x => v₂ (v₁ x))) t
      = Optic.comp (pureOptic u₂ v₂) (Optic.comp (pureOptic u₁ v₁) t) := by
  calc Optic.comp (pureOptic (fun a => u₁ (u₂ a)) (fun x => v₂ (v₁ x))) t
      = Optic.comp (Optic.comp (pureOptic u₂ v₂) (pureOptic u₁ v₁)) t :=
        congrArg (fun z => Optic.comp z t) (pure_comp_pure u₂ v₂ u₁ v₁).symm
    _ = Optic.comp (pureOptic u₂ v₂) (Optic.comp (pureOptic u₁ v₁) t) :=
        Optic.comp_assoc (pureOptic u₂ v₂) (pureOptic u₁ v₁) t

/-- `strength_dinat` for the representable module: reassociate both sides
around `store_dinat`. -/
theorem rep₁_strength_dinat {B B' A Bv M N : Type u} (r : M → N)
    (t : Optic A Bv B B') :
    Optic.comp (pureOptic (fun ma : M × A => (r ma.1, ma.2)) (fun x : N × Bv => x))
        (Optic.comp (storeOptic N) t)
      = Optic.comp (pureOptic (fun x : M × A => x) (fun mb : M × Bv => (r mb.1, mb.2)))
          (Optic.comp (storeOptic M) t) := by
  calc Optic.comp (pureOptic (fun ma : M × A => (r ma.1, ma.2)) (fun x : N × Bv => x))
          (Optic.comp (storeOptic N) t)
      = Optic.comp
          (Optic.comp
            (pureOptic (fun ma : M × A => (r ma.1, ma.2)) (fun x : N × Bv => x))
            (storeOptic N)) t :=
        (Optic.comp_assoc _ (storeOptic N) t).symm
    _ = Optic.comp
          (Optic.comp
            (pureOptic (fun x : M × A => x) (fun mb : M × Bv => (r mb.1, mb.2)))
            (storeOptic M)) t :=
        congrArg (fun z => Optic.comp z t) (store_dinat r).symm
    _ = Optic.comp (pureOptic (fun x : M × A => x) (fun mb : M × Bv => (r mb.1, mb.2)))
          (Optic.comp (storeOptic M) t) :=
        Optic.comp_assoc _ (storeOptic M) t

/-- `strength_natural` for the representable module: reassociate both sides
around `store_pure_exchange`. -/
theorem rep₁_strength_natural {B B' A₀' A₀ Bv Bv' : Type u} (M : Type u)
    (f : A₀' → A₀) (g : Bv → Bv') (t : Optic A₀ Bv B B') :
    Optic.comp (storeOptic M) (Optic.comp (pureOptic f g) t)
      = Optic.comp
          (pureOptic (fun ma : M × A₀' => (ma.1, f ma.2)) (fun mb : M × Bv => (mb.1, g mb.2)))
          (Optic.comp (storeOptic M) t) := by
  calc Optic.comp (storeOptic M) (Optic.comp (pureOptic f g) t)
      = Optic.comp (Optic.comp (storeOptic M) (pureOptic f g)) t :=
        (Optic.comp_assoc (storeOptic M) (pureOptic f g) t).symm
    _ = Optic.comp
          (Optic.comp
            (pureOptic (fun ma : M × A₀' => (ma.1, f ma.2))
              (fun mb : M × Bv => (mb.1, g mb.2)))
            (storeOptic M)) t :=
        congrArg (fun z => Optic.comp z t) (store_pure_exchange M f g)
    _ = Optic.comp
          (pureOptic (fun ma : M × A₀' => (ma.1, f ma.2)) (fun mb : M × Bv => (mb.1, g mb.2)))
          (Optic.comp (storeOptic M) t) :=
        Optic.comp_assoc _ (storeOptic M) t

/-- `strength_comp` for the representable module: reassociate both sides
around `store_store`. -/
theorem rep₁_strength_comp {B B' A₀ Bv : Type u} (M N : Type u) (t : Optic A₀ Bv B B') :
    Optic.comp (storeOptic M) (Optic.comp (storeOptic N) t)
      = Optic.comp
          (pureOptic (fun x : M × (N × A₀) => ((x.1, x.2.1), x.2.2))
            (fun x : (M × N) × Bv => (x.1.1, (x.1.2, x.2))))
          (Optic.comp (storeOptic (M × N)) t) := by
  calc Optic.comp (storeOptic M) (Optic.comp (storeOptic N) t)
      = Optic.comp (Optic.comp (storeOptic M) (storeOptic N)) t :=
        (Optic.comp_assoc (storeOptic M) (storeOptic N) t).symm
    _ = Optic.comp
          (Optic.comp
            (pureOptic (fun x : M × (N × A₀) => ((x.1, x.2.1), x.2.2))
              (fun x : (M × N) × Bv => (x.1.1, (x.1.2, x.2))))
            (storeOptic (M × N))) t :=
        congrArg (fun z => Optic.comp z t) (store_store M N)
    _ = Optic.comp
          (pureOptic (fun x : M × (N × A₀) => ((x.1, x.2.1), x.2.2))
            (fun x : (M × N) × Bv => (x.1.1, (x.1.2, x.2))))
          (Optic.comp (storeOptic (M × N)) t) :=
        Optic.comp_assoc _ (storeOptic (M × N)) t

/-- `strength_unit` for the representable module: reassociate, collapse the
pure-unitor∘store composite to the identity optic, left unit. -/
theorem rep₁_strength_unit {B B' A Bv : Type u} (t : Optic A Bv B B') :
    Optic.comp
        (pureOptic (fun a : A => (PUnit.unit, a)) (fun pb : PUnit.{u + 1} × Bv => pb.2))
        (Optic.comp (storeOptic PUnit.{u + 1}) t)
      = t := by
  calc Optic.comp
          (pureOptic (fun a : A => (PUnit.unit, a)) (fun pb : PUnit.{u + 1} × Bv => pb.2))
          (Optic.comp (storeOptic PUnit.{u + 1}) t)
      = Optic.comp
          (Optic.comp
            (pureOptic (fun a : A => (PUnit.unit, a)) (fun pb : PUnit.{u + 1} × Bv => pb.2))
            (storeOptic PUnit.{u + 1})) t :=
        (Optic.comp_assoc _ _ t).symm
    _ = Optic.comp (Optic.idO A Bv) t :=
        congrArg (fun z => Optic.comp z t) (pure_store_unit (X := A) (Y := Bv))
    _ = t := Optic.id_comp t

/-- The representable profunctor at fixed target boundary `(B, B')`. -/
def P₁ (B B' : Type u) : Type u → Type u → Type (u + 1) :=
  fun X Y => Optic X Y B B'

/-- The representable Tambara module: `Optic - - B B'` with pure precomposition
as `dimap` and store precomposition as `strength`. -/
def rep₁Tambara (B B' : Type u) : TambaraOn (P₁ B B') where
  dimap u v t := Optic.comp (pureOptic u v) t
  strength M t := Optic.comp (storeOptic M) t
  dimap_id t := Optic.id_comp t
  dimap_comp u₁ v₁ u₂ v₂ t := rep₁_dimap_comp u₁ v₁ u₂ v₂ t
  strength_dinat r t := rep₁_strength_dinat r t
  strength_natural M f g t := rep₁_strength_natural M f g t
  strength_comp M N t := rep₁_strength_comp M N t
  strength_unit t := rep₁_strength_unit t

#print axioms pure_comp_pure
#print axioms store_dinat
#print axioms pure_store_unit
#print axioms rep₁Tambara

/-! ## Stage C: the equivalence `Optic A A' B B' ≃ ProfRep A A' B B'`

`fromProf` evaluates a profunctor representation at the representable Tambara
module on the identity optic. Roundtrip 1 is a computation in `Optic`
(one `comp_id` + one slide). Roundtrip 2 is the Yoneda step: for each Tambara
module `(P, tp)` and point `t : P B B'`, evaluation-at-`t` is a Tambara
morphism `rep₁Tambara B B' ⟶ tp` (`evalMor`), and `ρ.natural` at the identity
optic forces `ρ` to agree with `toProf (fromProf ρ)`. -/

/-- Precomposing a PURE representative and acting equals acting then `dimap`:
one slide (collapsing the `PUnit` residual factor) + one `dimap_comp`. -/
theorem toProfAct_pure_comp {B B' X X' Y Y' : Type u} (u₀ : X' → X) (v₀ : Y → Y')
    (o : OpticRep X Y B B') (P : Type u → Type u → Type (u + 1))
    (tp : TambaraOn P) (t : P B B') :
    toProfAct
        (Optic.compRep
          (⟨PUnit.{u + 1}, fun x : X' => (PUnit.unit, u₀ x),
            fun py : PUnit.{u + 1} × Y => v₀ py.2⟩ : OpticRep X' Y' X Y)
          o)
        P tp t
      = tp.dimap u₀ v₀ (toProfAct o P tp t) := by
  calc toProfAct
          (Optic.compRep
            (⟨PUnit.{u + 1}, fun x : X' => (PUnit.unit, u₀ x),
              fun py : PUnit.{u + 1} × Y => v₀ py.2⟩ : OpticRep X' Y' X Y)
            o)
          P tp t
      = toProfAct
          (⟨o.M, fun x : X' => ((o.fwd (u₀ x)).1, (o.fwd (u₀ x)).2),
            fun nb : o.M × B' => v₀ (o.bwd nb)⟩ : OpticRep X' Y' B B')
          P tp t :=
        toProfAct_slide
          (OpticRep.Slide.step
            (fun z : PUnit.{u + 1} × o.M => z.2)
            (fun x : X' => ((PUnit.unit, (o.fwd (u₀ x)).1), (o.fwd (u₀ x)).2))
            (fun nb : o.M × B' => v₀ (o.bwd nb)))
          P tp t
    _ = tp.dimap u₀ v₀ (toProfAct o P tp t) :=
        tp.dimap_comp o.fwd o.bwd u₀ v₀ (tp.strength o.M t)

/-- Precomposing a STORE representative and acting equals acting then
`strength`: one `dimap_comp` + `strength_comp` + `strength_natural`. -/
theorem toProfAct_store_comp {B B' X Y : Type u} (M : Type u)
    (o : OpticRep X Y B B') (P : Type u → Type u → Type (u + 1))
    (tp : TambaraOn P) (t : P B B') :
    toProfAct
        (Optic.compRep
          (⟨M, fun mx : M × X => mx, fun my : M × Y => my⟩ : OpticRep (M × X) (M × Y) X Y)
          o)
        P tp t
      = tp.strength M (toProfAct o P tp t) := by
  calc toProfAct
          (Optic.compRep
            (⟨M, fun mx : M × X => mx, fun my : M × Y => my⟩ : OpticRep (M × X) (M × Y) X Y)
            o)
          P tp t
      = tp.dimap (fun ma : M × X => (ma.1, o.fwd ma.2))
          (fun mb : M × (o.M × B') => (mb.1, o.bwd mb.2))
          (tp.dimap (fun x : M × (o.M × B) => ((x.1, x.2.1), x.2.2))
            (fun x : (M × o.M) × B' => (x.1.1, (x.1.2, x.2)))
            (tp.strength (M × o.M) t)) :=
        tp.dimap_comp
          (fun x : M × (o.M × B) => ((x.1, x.2.1), x.2.2))
          (fun x : (M × o.M) × B' => (x.1.1, (x.1.2, x.2)))
          (fun ma : M × X => (ma.1, o.fwd ma.2))
          (fun mb : M × (o.M × B') => (mb.1, o.bwd mb.2))
          (tp.strength (M × o.M) t)
    _ = tp.dimap (fun ma : M × X => (ma.1, o.fwd ma.2))
          (fun mb : M × (o.M × B') => (mb.1, o.bwd mb.2))
          (tp.strength M (tp.strength o.M t)) :=
        congrArg
          (fun z =>
            tp.dimap (fun ma : M × X => (ma.1, o.fwd ma.2))
              (fun mb : M × (o.M × B') => (mb.1, o.bwd mb.2)) z)
          (tp.strength_comp M o.M t).symm
    _ = tp.strength M (toProfAct o P tp t) :=
        (tp.strength_natural M o.fwd o.bwd (tp.strength o.M t)).symm

/-- Yoneda evaluation: for a Tambara module `(P, tp)` and a point `t : P B B'`,
evaluating the profunctor representation of an optic at `t` is a Tambara-module
morphism from the representable module. -/
def evalMor {B B' : Type u} (P : Type u → Type u → Type (u + 1))
    (tp : TambaraOn P) (t : P B B') : TambaraMor (rep₁Tambara B B') tp where
  app q := (toProf q).act P tp t
  app_dimap u v q := by
    induction q using Quot.ind with
    | mk o => exact toProfAct_pure_comp u v o P tp t
  app_strength M q := by
    induction q using Quot.ind with
    | mk o => exact toProfAct_store_comp M o P tp t

#print axioms evalMor

/-- Extract an optic from a profunctor representation: act on the identity
optic in the representable Tambara module. -/
def fromProf {A A' B B' : Type u} (ρ : ProfRep A A' B B') : Optic A A' B B' :=
  ρ.act (P₁ B B') (rep₁Tambara B B') (Optic.idO B B')

/-- Roundtrip 1: `fromProf ∘ toProf = id`. On a representative `⟨M, f, b⟩` the
representable action computes `pure f b ∘ (store M ∘ id)`; kill the `id` by
`comp_id`, then ONE slide (collapsing the `PUnit` residual factor) lands back
on `⟨M, f, b⟩`. -/
theorem fromProf_toProf {A A' B B' : Type u} (p : Optic A A' B B') :
    fromProf (toProf p) = p := by
  induction p using Quot.ind with
  | mk o =>
    calc Optic.comp (pureOptic o.fwd o.bwd)
            (Optic.comp (storeOptic o.M) (Optic.idO B B'))
        = Optic.comp (pureOptic o.fwd o.bwd) (storeOptic o.M) :=
          congrArg (Optic.comp (pureOptic o.fwd o.bwd)) (Optic.comp_id (storeOptic o.M))
      _ = Quot.mk _ o :=
          Quot.sound
            (OpticRep.Slide.step
              (fun z : PUnit.{u + 1} × o.M => z.2)
              (fun a : A => ((PUnit.unit, (o.fwd a).1), (o.fwd a).2))
              o.bwd)

/-- Roundtrip 2 (the Yoneda step): `toProf ∘ fromProf = id`. Naturality of `ρ`
at `evalMor P tp t` applied to the identity optic, then `strength_unit`
collapses `evalMor`'s value on the identity to `t`. -/
theorem toProf_fromProf {A A' B B' : Type u} (ρ : ProfRep A A' B B') :
    toProf (fromProf ρ) = ρ := by
  refine ProfRep.ext (funext fun P => funext fun tp => funext fun t => ?_)
  calc (toProf (fromProf ρ)).act P tp t
      = ρ.act P tp ((evalMor P tp t).app (Optic.idO B B')) :=
        ρ.natural (rep₁Tambara B B') tp (evalMor P tp t) (Optic.idO B B')
    _ = ρ.act P tp t := congrArg (ρ.act P tp) (tp.strength_unit t)

/-- THE THEOREM: optics over `Type u` are exactly the profunctor
representations over all Tambara modules (Pastro–Street / Boisseau–Gibbons,
here for the cartesian action, fully self-contained). -/
def opticEquivProf (A A' B B' : Type u) :
    SimpleEquiv (Optic A A' B B') (ProfRep A A' B B') where
  toFun := toProf
  invFun := fromProf
  left_inv := fromProf_toProf
  right_inv := toProf_fromProf

#print axioms fromProf_toProf
#print axioms toProf_fromProf
#print axioms opticEquivProf
