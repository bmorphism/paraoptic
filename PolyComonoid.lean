/-
PolyComonoid.lean — Ahman–Uustalu "Directed containers are categories":
comonoids in (Poly, ◁, y) ≃ director-style category presentations (CatOut),
self-contained over Type u.  Stage A theorem: comonoidEquivCatOut.

Presentation choice (documented): the three comonoid laws are equalities of
PolyHoms p → p (through the unitor isos y ◁ p ≅ p ≅ p ◁ y) and
p → p ◁ (p ◁ p) (through the associator).  A PolyHom equality splits
pointwise into position components (plain equalities) and direction
components (equalities up to transport along the position components).
We state the laws in exactly this pointwise form — this avoids a PolyHom-ext
lemma inside the structure and matches how the equivalence is proven anyway:

* right counit (id ◁ ε) ∘ δ = id   ⇒  rc_pos, rc_dir
* left  counit (ε ◁ id) ∘ δ = id   ⇒  lc_pos, lc_dir
* coassoc (δ ◁ id) ∘ δ = (id ◁ δ) ∘ δ  ⇒  ca_mid, ca_out, ca_dir
  (its first position component, (δP a₀).1 = a₀ for a₀ := (comult.onPos a).1,
   is an instance of rc_pos at a₀, so it is not a separate field; the
   transports in ca_* are written along rc_pos a₀ — by definitional proof
   irrelevance the choice of proof of a position equality never matters.)

Transport discipline (worked out on paper, mirroring DeltaLens.lean):
quantify each direction variable over its SOURCE type and put the single
transport `▸` on the RHS along the already-listed position component, so no
`symm` appears in any law.
-/

universe u

structure Poly : Type (u + 1) where
  pos : Type u
  dir : pos → Type u

/-- The identity polynomial `y`. -/
def y : Poly.{u} := ⟨PUnit.{u + 1}, fun _ => PUnit.{u + 1}⟩

/-- Polynomial composition `p ◁ q`. -/
def Poly.tri (p q : Poly.{u}) : Poly.{u} :=
  ⟨Σ a : p.pos, (p.dir a → q.pos), fun aq => Σ d : p.dir aq.1, q.dir (aq.2 d)⟩

infixl:70 " ◁ " => Poly.tri

/-- Polynomial morphism: FORWARD on positions, BACKWARD on directions. -/
structure PolyHom (p q : Poly.{u}) : Type u where
  onPos : p.pos → q.pos
  onDir : ∀ a, q.dir (onPos a) → p.dir a

/-! ## Transport toolkit: every transported equation converts to HEq. -/

section Transport
variable {α : Type u} {P : α → Type u}

theorem castP_heq {x z : α} (h : x = z) (d : P x) : HEq (h ▸ d) d := by
  cases h; rfl

theorem castP_cancel {x z : α} (h : x = z) (d : P z) :
    h ▸ (h.symm ▸ d : P x) = d := by
  cases h; rfl

theorem castP_eq_castP {x z w : α} (h1 : x = w) (h2 : z = w) {d1 : P x} {d2 : P z}
    (hd : HEq d1 d2) : h1 ▸ d1 = h2 ▸ d2 := by
  cases h1; cases h2; exact eq_of_heq hd

theorem sigma_mk_eq {β : α → Type u} {x x' : α} {b : β x} {b' : β x'}
    (hx : x = x') (hb : HEq b b') : (⟨x, b⟩ : Σ z, β z) = ⟨x', b'⟩ := by
  cases hx; cases eq_of_heq hb; rfl

end Transport

/-- Director-style category presentation of a comonoid on `p`
    (Ahman–Uustalu): positions are objects, directions at `a` are the
    morphisms OUT of `a`, `cod` their codomains.

    Transport bookkeeping (worked out on paper):
    * `comp_ident_left`: quantify `d` over the SOURCE type
      `p.dir (cod (ident a))` and transport on the RHS along
      `cod_ident a : cod (ident a) = a`, giving `cod_ident a ▸ d : p.dir a`
      — no `symm`, and this is literally the pointwise left-counit direction
      component of the comonoid.
    * `comp_assoc`: `f : p.dir (cod (comp d e))` moves to `p.dir (cod e)` by
      transporting along `cod_comp d e` — again RHS-only. -/
structure CatOut (p : Poly.{u}) : Type u where
  cod : ∀ {a : p.pos}, p.dir a → p.pos
  ident : ∀ a : p.pos, p.dir a
  comp : ∀ {a : p.pos} (d : p.dir a), p.dir (cod d) → p.dir a
  cod_ident : ∀ a, cod (ident a) = a
  cod_comp : ∀ {a : p.pos} (d : p.dir a) (e : p.dir (cod d)),
    cod (comp d e) = cod e
  comp_ident_right : ∀ {a : p.pos} (d : p.dir a), comp d (ident (cod d)) = d
  comp_ident_left : ∀ (a : p.pos) (d : p.dir (cod (ident a))),
    comp (ident a) d = cod_ident a ▸ d
  comp_assoc : ∀ {a : p.pos} (d : p.dir a) (e : p.dir (cod d))
      (f : p.dir (cod (comp d e))),
    comp (comp d e) f = comp d (comp e (cod_comp d e ▸ f))

/-- Comonoid in (Poly, ◁, y), laws stated pointwise (see file header for the
    derivation from the monoidal-composite form).  Notation in comments:
    `δP := comult.onPos`, `δD := comult.onDir`,
    `ε x := counit.onDir x PUnit.unit`, `a₀ := (δP a).1`. -/
structure Comonoid (p : Poly.{u}) : Type u where
  counit : PolyHom p y
  comult : PolyHom p (p ◁ p)
  /-- right counit, positions: `(δP a).1 = a`. -/
  rc_pos : ∀ a, (comult.onPos a).1 = a
  /-- right counit, directions: `δD a ⟨d, ε ((δP a).2 d)⟩ = d` transported. -/
  rc_dir : ∀ a (d : p.dir (comult.onPos a).1),
    comult.onDir a ⟨d, counit.onDir ((comult.onPos a).2 d) PUnit.unit⟩
      = rc_pos a ▸ d
  /-- left counit, positions: `(δP a).2 (ε a₀) = a`. -/
  lc_pos : ∀ a,
    (comult.onPos a).2 (counit.onDir (comult.onPos a).1 PUnit.unit) = a
  /-- left counit, directions: `δD a ⟨ε a₀, d⟩ = d` transported. -/
  lc_dir : ∀ a
      (d : p.dir ((comult.onPos a).2 (counit.onDir (comult.onPos a).1 PUnit.unit))),
    comult.onDir a ⟨counit.onDir (comult.onPos a).1 PUnit.unit, d⟩
      = lc_pos a ▸ d
  /-- coassoc, middle position component:
      `(δP a₀).2 d = (δP ((δP a).2 d̂)).1` where `d̂ := rc_pos a₀ ▸ d`. -/
  ca_mid : ∀ a (d : p.dir (comult.onPos (comult.onPos a).1).1),
    (comult.onPos (comult.onPos a).1).2 d
      = (comult.onPos ((comult.onPos a).2 (rc_pos (comult.onPos a).1 ▸ d))).1
  /-- coassoc, outer position component:
      `(δP a).2 (δD a₀ ⟨d, e⟩) = (δP ((δP a).2 d̂)).2 ê`. -/
  ca_out : ∀ a (d : p.dir (comult.onPos (comult.onPos a).1).1)
      (e : p.dir ((comult.onPos (comult.onPos a).1).2 d)),
    (comult.onPos a).2 (comult.onDir (comult.onPos a).1 ⟨d, e⟩)
      = (comult.onPos ((comult.onPos a).2 (rc_pos (comult.onPos a).1 ▸ d))).2
          (ca_mid a d ▸ e)
  /-- coassoc, directions:
      `δD a ⟨δD a₀ ⟨d, e⟩, f⟩ = δD a ⟨d̂, δD ((δP a).2 d̂) ⟨ê, f̂⟩⟩`. -/
  ca_dir : ∀ a (d : p.dir (comult.onPos (comult.onPos a).1).1)
      (e : p.dir ((comult.onPos (comult.onPos a).1).2 d))
      (f : p.dir ((comult.onPos a).2 (comult.onDir (comult.onPos a).1 ⟨d, e⟩))),
    comult.onDir a ⟨comult.onDir (comult.onPos a).1 ⟨d, e⟩, f⟩
      = comult.onDir a ⟨rc_pos (comult.onPos a).1 ▸ d,
          comult.onDir ((comult.onPos a).2 (rc_pos (comult.onPos a).1 ▸ d))
            ⟨ca_mid a d ▸ e, ca_out a d e ▸ f⟩⟩

/-! ## Toolkit extensions: dependent congruence, all proven on VARIABLE
    endpoints (so `cases h` is available inside the lemma even though the
    instantiating equalities have compound endpoints like `(δP a).1 = a`). -/

section Transport2
variable {α : Type u}

/-- Transporting a dependent function value backward: `h.symm ▸ g y = g x`. -/
theorem dcast_apply {P : α → Type u} (g : ∀ z, P z) {x y : α} (h : x = y) :
    h.symm ▸ g y = g x := by cases h; rfl

/-- Precomposition with a cast is heterogeneously the identity. -/
theorem precomp_cast_heq {P : α → Type u} {Q : Type u} {x y : α} (h : x = y)
    (F : P x → Q) : HEq (fun d : P y => F (h.symm ▸ d)) F := by cases h; rfl

/-- Dependent congruence: apply a doubly-dependent function to heterogeneously
    equal arguments over propositionally equal indices. -/
theorem apply_heq {P Q : α → Type u} (F : ∀ z, P z → Q z) {x y : α}
    (h : x = y) {u : P x} {v : P y} (hu : HEq u v) : HEq (F x u) (F y v) := by
  cases h; cases eq_of_heq hu; rfl

/-- Sigma pairs over an indexed family `B` are HEq when all pieces are. -/
theorem sigma_heq {P : α → Type u} {B : ∀ z : α, P z → Type u} {x y : α}
    (h : x = y) {u : P x} {v : P y} (hu : HEq u v) {su : B x u} {sv : B y v}
    (hs : HEq su sv) :
    HEq (⟨u, su⟩ : Σ w : P x, B x w) (⟨v, sv⟩ : Σ w : P y, B y w) := by
  cases h; cases eq_of_heq hu; cases eq_of_heq hs; rfl

/-- Casting only the first component of a sigma whose second family absorbs
    the cast: heterogeneously nothing happens. -/
theorem sigma_cast_heq {P : α → Type u} {x y : α} (h : x = y)
    (G : P x → Type u) (d : P y) (e : G (h.symm ▸ d)) :
    HEq (⟨h.symm ▸ d, e⟩ : Σ w : P x, G w)
        (⟨d, e⟩ : Σ w : P y, G (h.symm ▸ w)) := by cases h; rfl

end Transport2

/-! ## Backward direction: a director-style category gives a comonoid.
    This is the direct construction: `δP a := ⟨a, cod⟩` is in normal form
    (first component literally `a`), so `rc_pos` is `rfl` and every transport
    in the comonoid laws reduces definitionally; the seven laws are exactly
    the seven `CatOut` laws. -/
def CatOut.toComonoid {p : Poly.{u}} (C : CatOut p) : Comonoid p where
  counit := ⟨fun _ => PUnit.unit, fun a _ => C.ident a⟩
  comult := ⟨fun a => ⟨a, fun d => C.cod d⟩, fun _ de => C.comp de.1 de.2⟩
  rc_pos := fun _ => rfl
  rc_dir := fun _ d => C.comp_ident_right d
  lc_pos := fun a => C.cod_ident a
  lc_dir := fun a d => C.comp_ident_left a d
  ca_mid := fun _ _ => rfl
  ca_out := fun _ d e => C.cod_comp d e
  ca_dir := fun _ d e f => C.comp_assoc d e f

/-! ## Forward direction: extracting the category from a comonoid.
    The dictionary: `ident a := ε a`; `cod` is NOT directly `(δP a).2`
    because `(δP a).1 = a` only propositionally (`rc_pos`), so directions at
    `a` are first normalized by `hat := (rc_pos a).symm ▸ ·`. -/

namespace Comonoid
variable {p : Poly.{u}} (M : Comonoid p)

/-- The identity morphism at `x` (counit direction map). -/
def eps (x : p.pos) : p.dir x := M.counit.onDir x PUnit.unit

/-- Normalize a direction at `a` to a direction at `(δP a).1`. -/
def hat {a : p.pos} (d : p.dir a) : p.dir (M.comult.onPos a).1 :=
  (M.rc_pos a).symm ▸ d

/-- Codomain of a direction, read off `comult`'s position map. -/
def cod {a : p.pos} (d : p.dir a) : p.pos :=
  (M.comult.onPos a).2 (M.hat d)

/-- Composition of consecutive directions, read off `comult`'s direction map. -/
def cmp {a : p.pos} (d : p.dir a) (e : p.dir (M.cod d)) : p.dir a :=
  M.comult.onDir a ⟨M.hat d, e⟩

theorem hat_eps (a : p.pos) :
    M.hat (M.eps a) = M.eps (M.comult.onPos a).1 :=
  dcast_apply M.eps (M.rc_pos a)

theorem cod_eps (a : p.pos) : M.cod (M.eps a) = a := by
  show (M.comult.onPos a).2 (M.hat (M.eps a)) = a
  rw [hat_eps]
  exact M.lc_pos a

theorem cmp_eps_right {a : p.pos} (d : p.dir a) :
    M.cmp d (M.eps (M.cod d)) = d :=
  (M.rc_dir a (M.hat d)).trans (castP_cancel (M.rc_pos a) d)

theorem cmp_eps_left (a : p.pos) (d : p.dir (M.cod (M.eps a))) :
    M.cmp (M.eps a) d = M.cod_eps a ▸ d := by
  have hg : (M.comult.onPos a).2 (M.hat (M.eps a))
      = (M.comult.onPos a).2 (M.eps (M.comult.onPos a).1) :=
    congrArg _ (M.hat_eps a)
  have step1 : M.cmp (M.eps a) d
      = M.comult.onDir a ⟨M.eps (M.comult.onPos a).1, hg ▸ d⟩ :=
    congrArg (M.comult.onDir a)
      (sigma_mk_eq (M.hat_eps a) (castP_heq (P := p.dir) hg d).symm)
  have step2 : M.comult.onDir a ⟨M.eps (M.comult.onPos a).1, hg ▸ d⟩
      = M.lc_pos a ▸ (hg ▸ d) := M.lc_dir a (hg ▸ d)
  have step3 : M.lc_pos a ▸ (hg ▸ d) = M.cod_eps a ▸ d :=
    castP_eq_castP (M.lc_pos a) (M.cod_eps a) (castP_heq (P := p.dir) hg d)
  exact step1.trans (step2.trans step3)

/-! ### The coassociativity dictionary.
    `ca_mid/ca_out/ca_dir` speak about `δD (δP a).1` applied to pairs
    `⟨d₀, e₀⟩` with `d₀ : p.dir (δP (δP a).1).1`, while `cod/cmp` speak about
    `δD a` applied to `⟨hat d, e⟩`.  The bridge is `hat_cmp` below, a
    dependent congruence along `rc_pos a : (δP a).1 = a`. -/

/-- The doubly-normalized first component fed to `ca_*`. -/
def d0 {a : p.pos} (d : p.dir a) :
    p.dir (M.comult.onPos (M.comult.onPos a).1).1 :=
  (M.rc_pos (M.comult.onPos a).1).symm ▸ M.hat d

theorem d0_cancel {a : p.pos} (d : p.dir a) :
    M.rc_pos (M.comult.onPos a).1 ▸ M.d0 d = M.hat d :=
  castP_cancel (M.rc_pos (M.comult.onPos a).1) (M.hat d)

/-- `(δP (δP a).1).2 (d0 d) = cod d`: the middle codomain agrees. -/
theorem he {a : p.pos} (d : p.dir a) :
    (M.comult.onPos (M.comult.onPos a).1).2 (M.d0 d) = M.cod d :=
  (M.ca_mid a (M.d0 d)).trans
    ((congrArg (fun z => (M.comult.onPos ((M.comult.onPos a).2 z)).1)
        (M.d0_cancel d)).trans (M.rc_pos (M.cod d)))

/-- The second component fed to `ca_*`. -/
def e0 {a : p.pos} (d : p.dir a) (e : p.dir (M.cod d)) :
    p.dir ((M.comult.onPos (M.comult.onPos a).1).2 (M.d0 d)) :=
  (M.he d).symm ▸ e

/-- THE BRIDGE: normalizing a composite direction is `δD (δP a).1` on the
    normalized pieces — dependent congruence along `rc_pos a`. -/
theorem hat_cmp {a : p.pos} (d : p.dir a) (e : p.dir (M.cod d)) :
    M.hat (M.cmp d e)
      = M.comult.onDir (M.comult.onPos a).1 ⟨M.d0 d, M.e0 d e⟩ :=
  eq_of_heq
    ((castP_heq (P := p.dir) (M.rc_pos a).symm (M.cmp d e)).trans
      (apply_heq (P := fun z => (p ◁ p).dir (M.comult.onPos z)) (Q := p.dir)
        M.comult.onDir (M.rc_pos a)
        (sigma_heq (P := fun z => p.dir (M.comult.onPos z).1)
          (B := fun z w => p.dir ((M.comult.onPos z).2 w))
          (M.rc_pos a)
          (castP_heq (P := p.dir) (M.rc_pos (M.comult.onPos a).1).symm (M.hat d))
          (castP_heq (P := p.dir) (M.he d).symm e))).symm)

/-- The transported `e0` is heterogeneously just `hat e`. -/
theorem mid_heq {a : p.pos} (d : p.dir a) (e : p.dir (M.cod d)) :
    HEq (M.ca_mid a (M.d0 d) ▸ M.e0 d e) (M.hat e) :=
  ((castP_heq (P := p.dir) (M.ca_mid a (M.d0 d)) (M.e0 d e)).trans
    (castP_heq (P := p.dir) (M.he d).symm e)).trans
    (castP_heq (P := p.dir) (M.rc_pos (M.cod d)).symm e).symm

/-- Codomain of a composite = codomain of the second factor. -/
theorem cod_cmp {a : p.pos} (d : p.dir a) (e : p.dir (M.cod d)) :
    M.cod (M.cmp d e) = M.cod e := by
  have h1 : M.cod (M.cmp d e)
      = (M.comult.onPos a).2
          (M.comult.onDir (M.comult.onPos a).1 ⟨M.d0 d, M.e0 d e⟩) :=
    congrArg _ (M.hat_cmp d e)
  have h2 := M.ca_out a (M.d0 d) (M.e0 d e)
  have h3 : (M.comult.onPos
        ((M.comult.onPos a).2 (M.rc_pos (M.comult.onPos a).1 ▸ M.d0 d))).2
          (M.ca_mid a (M.d0 d) ▸ M.e0 d e)
      = (M.comult.onPos (M.cod d)).2 (M.hat e) :=
    eq_of_heq
      (apply_heq (P := fun z => p.dir (M.comult.onPos ((M.comult.onPos a).2 z)).1)
        (Q := fun _ => p.pos)
        (fun z w => (M.comult.onPos ((M.comult.onPos a).2 z)).2 w)
        (M.d0_cancel d) (M.mid_heq d e))
  exact h1.trans (h2.trans h3)

/-- Associativity of `cmp`, with the canonical transport along `cod_cmp`. -/
theorem cmp_assoc {a : p.pos} (d : p.dir a) (e : p.dir (M.cod d))
    (f : p.dir (M.cod (M.cmp d e))) :
    M.cmp (M.cmp d e) f = M.cmp d (M.cmp e (M.cod_cmp d e ▸ f)) := by
  have hg : (M.comult.onPos a).2 (M.hat (M.cmp d e))
      = (M.comult.onPos a).2
          (M.comult.onDir (M.comult.onPos a).1 ⟨M.d0 d, M.e0 d e⟩) :=
    congrArg _ (M.hat_cmp d e)
  have step1 : M.cmp (M.cmp d e) f
      = M.comult.onDir a
          ⟨M.comult.onDir (M.comult.onPos a).1 ⟨M.d0 d, M.e0 d e⟩, hg ▸ f⟩ :=
    congrArg (M.comult.onDir a)
      (sigma_mk_eq (M.hat_cmp d e) (castP_heq (P := p.dir) hg f).symm)
  have step2 := M.ca_dir a (M.d0 d) (M.e0 d e) (hg ▸ f)
  have step3 : M.comult.onDir a
        ⟨M.rc_pos (M.comult.onPos a).1 ▸ M.d0 d,
          M.comult.onDir
            ((M.comult.onPos a).2 (M.rc_pos (M.comult.onPos a).1 ▸ M.d0 d))
            ⟨M.ca_mid a (M.d0 d) ▸ M.e0 d e,
              M.ca_out a (M.d0 d) (M.e0 d e) ▸ hg ▸ f⟩⟩
      = M.cmp d (M.cmp e (M.cod_cmp d e ▸ f)) := by
    refine congrArg (M.comult.onDir a) (sigma_mk_eq (M.d0_cancel d) ?_)
    refine apply_heq (P := fun z => (p ◁ p).dir (M.comult.onPos z)) (Q := p.dir)
      M.comult.onDir (congrArg (fun z => (M.comult.onPos a).2 z) (M.d0_cancel d))
      ?_
    refine sigma_heq (P := fun z => p.dir (M.comult.onPos z).1)
      (B := fun z w => p.dir ((M.comult.onPos z).2 w))
      (congrArg (fun z => (M.comult.onPos a).2 z) (M.d0_cancel d))
      (M.mid_heq d e) ?_
    exact ((castP_heq (P := p.dir) (M.ca_out a (M.d0 d) (M.e0 d e)) (hg ▸ f)).trans
      (castP_heq (P := p.dir) hg f)).trans
      (castP_heq (P := p.dir) (M.cod_cmp d e) f).symm
  exact step1.trans (step2.trans step3)

end Comonoid

/-- Forward direction: a comonoid presents a director-style category. -/
def Comonoid.toCatOut {p : Poly.{u}} (M : Comonoid p) : CatOut p where
  cod := fun {_} d => M.cod d
  ident := fun a => M.eps a
  comp := fun {_} d e => M.cmp d e
  cod_ident := fun a => M.cod_eps a
  cod_comp := fun {_} d e => M.cod_cmp d e
  comp_ident_right := fun {_} d => M.cmp_eps_right d
  comp_ident_left := fun a d => M.cmp_eps_left a d
  comp_assoc := fun {_} d e f => M.cmp_assoc d e f

/-! ## Stage A theorem: `Comonoid p ≃ CatOut p`. -/

/-- A bijection presented by explicit inverses (as in ParaOptic.lean). -/
structure SimpleEquiv (α : Sort _) (β : Sort _) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- Extensionality for `PolyHom`, with the direction components compared
    heterogeneously (their types differ along `hP`). -/
theorem PolyHom.ext' {p q : Poly.{u}} {f g : PolyHom p q}
    (hP : f.onPos = g.onPos)
    (hD : ∀ a (dq : q.dir (f.onPos a)) (dq' : q.dir (g.onPos a)),
      HEq dq dq' → f.onDir a dq = g.onDir a dq') : f = g := by
  cases f with | mk fP fD =>
  cases g with | mk gP gD =>
  cases show fP = gP from hP
  have hfg : fD = gD :=
    funext fun a => funext fun dq => hD a dq dq HEq.rfl
  rw [hfg]

/-- Extensionality for `Comonoid`: the seven laws are Props, so the two data
    fields determine the structure (definitional proof irrelevance). -/
theorem Comonoid.ext {p : Poly.{u}} {M N : Comonoid p}
    (h1 : M.counit = N.counit) (h2 : M.comult = N.comult) : M = N := by
  cases M with | mk c1 m1 _ _ _ _ _ _ _ =>
  cases N with | mk c2 m2 _ _ _ _ _ _ _ =>
  cases show c1 = c2 from h1
  cases show m1 = m2 from h2
  rfl

/-- Roundtrip on the comonoid side.  `counit` survives definitionally
    (`PUnit` eta); `comult` is recovered up to the `hat`-normalization,
    handled by `sigma_cast_heq` along `rc_pos`. -/
theorem toComonoid_toCatOut {p : Poly.{u}} (M : Comonoid p) :
    (M.toCatOut).toComonoid = M := by
  refine Comonoid.ext rfl (PolyHom.ext' ?_ ?_)
  · funext a
    exact sigma_mk_eq (M.rc_pos a).symm
      (precomp_cast_heq (P := p.dir) (M.rc_pos a) (M.comult.onPos a).2)
  · intro a dq dq' hq
    refine congrArg (M.comult.onDir a) (eq_of_heq (HEq.trans ?_ hq))
    exact sigma_cast_heq (P := p.dir) (M.rc_pos a)
      (fun w => p.dir ((M.comult.onPos a).2 w)) dq.1 dq.2

/-- Roundtrip on the category side: `rfl`.  The backward construction is in
    normal form (`rc_pos = rfl`), so every `hat`-transport in the forward
    extraction reduces definitionally. -/
theorem toCatOut_toComonoid {p : Poly.{u}} (C : CatOut p) :
    (C.toComonoid).toCatOut = C := rfl

/-- STAGE A THEOREM (Ahman–Uustalu): comonoids in `(Poly, ◁, y)` are exactly
    director-style category presentations. -/
def comonoidEquivCatOut (p : Poly.{u}) :
    SimpleEquiv (Comonoid p) (CatOut p) where
  toFun := Comonoid.toCatOut
  invFun := CatOut.toComonoid
  left_inv := toComonoid_toCatOut
  right_inv := toCatOut_toComonoid

/-! # Stage B: bridge to the hom-family presentation.

`SmallCat` is transcribed VERBATIM from DeltaLens.lean.  For a `CatOut C`
the bridge category has `Obj := p.pos` and `Hom a b := {d : p.dir a //
C.cod d = b}`: the subtype's Prop field absorbs every `cod`-transport
(the underlying direction of a composite is `C.comp d e`, its cod-proof
`cod_comp` chained with `e`'s proof — no data transport), which is why
the subtype presentation is the right bridge.

To make the equivalence an honest `SimpleEquiv` in `Type u` (a `SmallCat`
with a type-equality `Obj = p.pos` would force `Type (u+1)` and ugly
casts), we interpose `FibCat p`: categories whose object type is
LITERALLY `p.pos` and whose hom-family is LITERALLY the fibre
`{d : p.dir a // cod d = b}` of a codomain map on directions.  `FibCat`
forgets to `SmallCat` by `FibCat.toSmallCat` (definitional repackaging),
and `CatOut p ≃ FibCat p` is proven as `SimpleEquiv`. -/

structure SmallCat : Type (u + 1) where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : (a : Obj) → Hom a a
  comp : {a b c : Obj} → Hom a b → Hom b c → Hom a c
  id_comp : ∀ {a b : Obj} (f : Hom a b), comp (id a) f = f
  comp_id : ∀ {a b : Obj} (f : Hom a b), comp f (id b) = f
  assoc : ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)

/-- Subtype extensionality (self-contained; proofs are irrelevant). -/
theorem sub_ext {α : Type u} {P : α → Prop} {x y : Subtype P}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

/-- Hom-family presentation of a directed container: object type is
`p.pos`, morphisms `a → b` are the fibre of a codomain map over `b`.
All three laws are PLAIN equalities — the subtype indices line up, so no
transport appears anywhere in the statement. -/
structure FibCat (p : Poly.{u}) : Type u where
  cod : ∀ {a : p.pos}, p.dir a → p.pos
  id : ∀ a : p.pos, {d : p.dir a // cod d = a}
  comp : ∀ {a b c : p.pos},
    {d : p.dir a // cod d = b} → {d : p.dir b // cod d = c} →
    {d : p.dir a // cod d = c}
  id_comp : ∀ {a b : p.pos} (f : {d : p.dir a // cod d = b}),
    comp (id a) f = f
  comp_id : ∀ {a b : p.pos} (f : {d : p.dir a // cod d = b}),
    comp f (id b) = f
  assoc : ∀ {a b c e : p.pos} (f : {d : p.dir a // cod d = b})
      (g : {d : p.dir b // cod d = c}) (h : {d : p.dir c // cod d = e}),
    comp (comp f g) h = comp f (comp g h)

/-- A `FibCat` IS a small category (definitional repackaging). -/
def FibCat.toSmallCat {p : Poly.{u}} (F : FibCat p) : SmallCat.{u} where
  Obj := p.pos
  Hom := fun a b => {d : p.dir a // F.cod d = b}
  id := F.id
  comp := fun {_ _ _} f g => F.comp f g
  id_comp := fun {_ _} f => F.id_comp f
  comp_id := fun {_ _} f => F.comp_id f
  assoc := fun {_ _ _ _} f g h => F.assoc f g h

/-! ## Congruence toolkit for the bridge (all on variable endpoints). -/

/-- `cod` ignores a position transport on its argument. -/
theorem CatOut.cod_cast {p : Poly.{u}} (C : CatOut p) {a b : p.pos}
    (h : a = b) (d : p.dir a) : C.cod (h ▸ d) = C.cod d := by
  cases h; rfl

/-- Congruence for `CatOut.comp` across a base-position equality. -/
theorem CatOut.comp_congr {p : Poly.{u}} (C : CatOut p) {a a' : p.pos}
    (ha : a = a') {d : p.dir a} {d' : p.dir a'} (hd : HEq d d')
    {e : p.dir (C.cod d)} {e' : p.dir (C.cod d')} (he : HEq e e') :
    HEq (C.comp d e) (C.comp d' e') := by
  cases ha; cases eq_of_heq hd; cases eq_of_heq he; rfl

/-- `FibCat.cod` ignores a position transport on its argument. -/
theorem FibCat.cod_cast {p : Poly.{u}} (F : FibCat p) {a b : p.pos}
    (h : a = b) (d : p.dir a) : F.cod (h ▸ d) = F.cod d := by
  cases h; rfl

/-- Congruence for `FibCat.comp` (underlying values) across the target
index `c` — the second argument may carry a different cod-proof. -/
theorem FibCat.comp_fst_congr {p : Poly.{u}} (F : FibCat p)
    {a b c c' : p.pos} (hc : c = c') (f : {d : p.dir a // F.cod d = b})
    {g : {d : p.dir b // F.cod d = c}} {g' : {d : p.dir b // F.cod d = c'}}
    (hg : g.val = g'.val) : (F.comp f g).val = (F.comp f g').val := by
  cases hc; cases sub_ext hg; rfl

/-- Congruence for `FibCat.comp` (underlying values) across BOTH inner
indices `b` and `c`. -/
theorem FibCat.comp_congr2 {p : Poly.{u}} (F : FibCat p)
    {a b b' c c' : p.pos} (hb : b = b') (hc : c = c')
    {f : {d : p.dir a // F.cod d = b}} {f' : {d : p.dir a // F.cod d = b'}}
    (hf : f.val = f'.val)
    {g : {d : p.dir b // F.cod d = c}} {g' : {d : p.dir b' // F.cod d = c'}}
    (hg : HEq g.val g'.val) : (F.comp f g).val = (F.comp f' g').val := by
  cases hb; cases hc; cases sub_ext hf; cases sub_ext (eq_of_heq hg); rfl

/-! ## Forward: `CatOut → FibCat`.  The subtype Prop field absorbs the
transports: the only `▸` is the pull-back of `g`'s value along `f`'s
cod-proof, and it disappears (HEq-invisibly) in every law. -/

def CatOut.toFibCat {p : Poly.{u}} (C : CatOut p) : FibCat p where
  cod := fun {_} d => C.cod d
  id := fun a => ⟨C.ident a, C.cod_ident a⟩
  comp := fun {_ _ c} f g =>
    ⟨C.comp f.val (f.property.symm ▸ g.val),
     (C.cod_comp f.val (f.property.symm ▸ g.val)).trans
       ((C.cod_cast f.property.symm g.val).trans g.property)⟩
  id_comp := fun {a b} f => sub_ext
    ((C.comp_ident_left a ((C.cod_ident a).symm ▸ f.val)).trans
      (castP_cancel (C.cod_ident a) f.val))
  comp_id := fun {_ _} f => sub_ext
    ((congrArg (C.comp f.val) (dcast_apply C.ident f.property)).trans
      (C.comp_ident_right f.val))
  assoc := fun {a b c e} f g h => by
    refine sub_ext ?_
    show C.comp (C.comp f.val (f.property.symm ▸ g.val)) _
        = C.comp f.val (f.property.symm ▸ C.comp g.val (g.property.symm ▸ h.val))
    refine (C.comp_assoc f.val (f.property.symm ▸ g.val) _).trans
      (congrArg (C.comp f.val) (eq_of_heq ?_))
    refine HEq.trans
      (C.comp_congr f.property (castP_heq (P := p.dir) f.property.symm g.val)
        ?_)
      (castP_heq (P := p.dir) f.property.symm
        (C.comp g.val (g.property.symm ▸ h.val))).symm
    exact ((castP_heq (P := p.dir) _ _).trans
      (castP_heq (P := p.dir) _ h.val)).trans
      (castP_heq (P := p.dir) g.property.symm h.val).symm

/-! ## Backward: `FibCat → CatOut`.  A raw direction `d : p.dir a` is
promoted to the hom `⟨d, rfl⟩ : Hom a (cod d)` — every direction is a
morphism onto its own codomain, so `CatOut.comp d e := (F.comp ⟨d,rfl⟩
⟨e,rfl⟩).val` and `cod_comp` is literally the composite's Prop field. -/

def FibCat.toCatOut {p : Poly.{u}} (F : FibCat p) : CatOut p where
  cod := fun {_} d => F.cod d
  ident := fun a => (F.id a).val
  comp := fun {_} d e => (F.comp ⟨d, rfl⟩ ⟨e, rfl⟩).val
  cod_ident := fun a => (F.id a).property
  cod_comp := fun {_} d e => (F.comp ⟨d, rfl⟩ ⟨e, rfl⟩).property
  comp_ident_right := fun {a} d =>
    (F.comp_fst_congr (F.id (F.cod d)).property ⟨d, rfl⟩ rfl).trans
      (congrArg Subtype.val (F.comp_id ⟨d, rfl⟩))
  comp_ident_left := fun a d =>
    (F.comp_congr2 (F.id a).property
        (F.cod_cast (F.id a).property d).symm
        (f := ⟨(F.id a).val, rfl⟩) (f' := F.id a) rfl
        (g := ⟨d, rfl⟩) (g' := ⟨(F.id a).property ▸ d, rfl⟩)
        (castP_heq (P := p.dir) (F.id a).property d).symm).trans
      (congrArg Subtype.val (F.id_comp ⟨(F.id a).property ▸ d, rfl⟩))
  comp_assoc := fun {a} d e f => by
    let q := F.comp (⟨d, rfl⟩ : {x : p.dir a // F.cod x = F.cod d}) ⟨e, rfl⟩
    show (F.comp ⟨q.val, rfl⟩ ⟨f, rfl⟩).val
      = (F.comp ⟨d, rfl⟩
          ⟨(F.comp ⟨e, rfl⟩ ⟨q.property ▸ f, rfl⟩).val, rfl⟩).val
    have h1 : (F.comp ⟨q.val, rfl⟩ ⟨f, rfl⟩).val
        = (F.comp q ⟨q.property ▸ f, rfl⟩).val :=
      F.comp_congr2 q.property (F.cod_cast q.property f).symm
        (f := ⟨q.val, rfl⟩) (f' := q) rfl
        (castP_heq (P := p.dir) q.property f).symm
    have h2 : (F.comp q ⟨q.property ▸ f, rfl⟩).val
        = (F.comp ⟨d, rfl⟩ (F.comp ⟨e, rfl⟩ ⟨q.property ▸ f, rfl⟩)).val :=
      congrArg Subtype.val (F.assoc ⟨d, rfl⟩ ⟨e, rfl⟩ ⟨q.property ▸ f, rfl⟩)
    have h3 : (F.comp ⟨d, rfl⟩ (F.comp ⟨e, rfl⟩ ⟨q.property ▸ f, rfl⟩)).val
        = (F.comp ⟨d, rfl⟩
            ⟨(F.comp ⟨e, rfl⟩ ⟨q.property ▸ f, rfl⟩).val, rfl⟩).val :=
      (F.comp_fst_congr (F.comp ⟨e, rfl⟩ ⟨q.property ▸ f, rfl⟩).property
        ⟨d, rfl⟩ rfl).symm
    exact (h1.trans h2).trans h3

/-! ## Stage B roundtrips and equivalence. -/

/-- Roundtrip on the `CatOut` side: `rfl`.  The only residual transport is
`rfl.symm ▸ e`, which K-like `Eq.rec` reduction kills; the Prop fields are
definitionally irrelevant. -/
theorem toCatOut_toFibCat {p : Poly.{u}} (C : CatOut p) :
    (C.toFibCat).toCatOut = C := rfl

/-- Extensionality for `FibCat`: the three laws are Props, so the three
data fields determine the structure. -/
theorem FibCat.ext {p : Poly.{u}} {F G : FibCat p}
    (h1 : @FibCat.cod p F = @FibCat.cod p G)
    (h2 : HEq F.id G.id)
    (h3 : HEq (@FibCat.comp p F) (@FibCat.comp p G)) : F = G := by
  cases F with | mk cod1 id1 comp1 _ _ _ =>
  cases G with | mk cod2 id2 comp2 _ _ _ =>
  cases show @cod1 = @cod2 from h1
  cases show id1 = id2 from eq_of_heq h2
  cases show @comp1 = @comp2 from eq_of_heq h3
  rfl

/-- Roundtrip on the `FibCat` side.  `cod` and `id` survive definitionally
(structure eta + proof irrelevance); `comp` is recovered by the double
congruence along `f`'s cod-proof. -/
theorem toFibCat_toCatOut {p : Poly.{u}} (F : FibCat p) :
    (F.toCatOut).toFibCat = F := by
  refine FibCat.ext rfl HEq.rfl (heq_of_eq ?_)
  have hpt : ∀ (a b c : p.pos) (f : {d : p.dir a // F.cod d = b})
      (g : {d : p.dir b // F.cod d = c}),
      ((F.toCatOut).toFibCat).comp f g = F.comp f g := by
    intro a b c f g
    refine sub_ext ?_
    show (F.comp ⟨f.val, rfl⟩ ⟨f.property.symm ▸ g.val, rfl⟩).val
      = (F.comp f g).val
    exact F.comp_congr2 f.property
      ((F.cod_cast f.property.symm g.val).trans g.property)
      (f := ⟨f.val, rfl⟩) (f' := f) rfl
      (castP_heq (P := p.dir) f.property.symm g.val)
  exact funext fun a => funext fun b => funext fun c =>
    funext fun f => funext fun g => hpt a b c f g

/-- STAGE B THEOREM: director-style presentations are exactly hom-family
(fibred-subtype) presentations — `CatOut p ≃ FibCat p`. -/
def catOutEquivFibCat (p : Poly.{u}) :
    SimpleEquiv (CatOut p) (FibCat p) where
  toFun := CatOut.toFibCat
  invFun := FibCat.toCatOut
  left_inv := toCatOut_toFibCat
  right_inv := toFibCat_toCatOut

/-! ## The bridge to genuine small categories. -/

/-- The small category presented by a directed container:
`Obj = p.pos`, `Hom a b = {d : p.dir a // C.cod d = b}`. -/
def CatOut.toSmallCat {p : Poly.{u}} (C : CatOut p) : SmallCat.{u} :=
  (C.toFibCat).toSmallCat

/-- Capstone of Stages A+B: every polynomial comonoid is a small category. -/
def Comonoid.toSmallCat {p : Poly.{u}} (M : Comonoid p) : SmallCat.{u} :=
  (M.toCatOut).toSmallCat

/-- Hom-sets ARE the fibres of `cod` — definitionally. -/
theorem toSmallCat_Hom {p : Poly.{u}} (C : CatOut p) (a b : p.pos) :
    (C.toSmallCat).Hom a b = {d : p.dir a // C.cod d = b} := rfl

/-- Dictionary: the identity of the bridge category is `ident`. -/
theorem toSmallCat_id_val {p : Poly.{u}} (C : CatOut p) (a : p.pos) :
    ((C.toSmallCat).id a).val = C.ident a := rfl

/-- Dictionary: composition in the bridge category is `comp`, with `g`'s
value pulled back along `f`'s cod-proof. -/
theorem toSmallCat_comp_val {p : Poly.{u}} (C : CatOut p) {a b c : p.pos}
    (f : {d : p.dir a // C.cod d = b}) (g : {d : p.dir b // C.cod d = c}) :
    ((C.toSmallCat).comp f g).val
      = C.comp f.val (f.property.symm ▸ g.val) := rfl

/-- Fullness/faithfulness-style correspondence on hom-sets: the TOTAL
hom-set out of `a` (all morphisms, fibred over their codomain) is exactly
the direction set `p.dir a`.  Together with `toSmallCat_Hom` (each fibre
definitionally a `cod`-fibre) this says the bridge functor is bijective
on out-hom-sets. -/
def CatOut.outEquiv {p : Poly.{u}} (C : CatOut p) (a : p.pos) :
    SimpleEquiv (Σ b : p.pos, (C.toSmallCat).Hom a b) (p.dir a) where
  toFun := fun x => x.2.val
  invFun := fun d => ⟨C.cod d, d, rfl⟩
  left_inv := fun x => match x with | ⟨_, _, rfl⟩ => rfl
  right_inv := fun _ => rfl

-- Axiom audit.
#print axioms castP_heq
#print axioms castP_cancel
#print axioms castP_eq_castP
#print axioms sigma_mk_eq
#print axioms dcast_apply
#print axioms precomp_cast_heq
#print axioms apply_heq
#print axioms sigma_heq
#print axioms sigma_cast_heq
#print axioms CatOut.toComonoid
#print axioms Comonoid.hat_eps
#print axioms Comonoid.cod_eps
#print axioms Comonoid.cmp_eps_right
#print axioms Comonoid.cmp_eps_left
#print axioms Comonoid.d0_cancel
#print axioms Comonoid.he
#print axioms Comonoid.hat_cmp
#print axioms Comonoid.mid_heq
#print axioms Comonoid.cod_cmp
#print axioms Comonoid.cmp_assoc
#print axioms Comonoid.toCatOut
#print axioms PolyHom.ext'
#print axioms Comonoid.ext
#print axioms toComonoid_toCatOut
#print axioms toCatOut_toComonoid
#print axioms comonoidEquivCatOut

-- Stage B axiom audit.
#print axioms sub_ext
#print axioms FibCat.toSmallCat
#print axioms CatOut.cod_cast
#print axioms CatOut.comp_congr
#print axioms FibCat.cod_cast
#print axioms FibCat.comp_fst_congr
#print axioms FibCat.comp_congr2
#print axioms CatOut.toFibCat
#print axioms FibCat.toCatOut
#print axioms toCatOut_toFibCat
#print axioms FibCat.ext
#print axioms toFibCat_toCatOut
#print axioms catOutEquivFibCat
#print axioms CatOut.toSmallCat
#print axioms Comonoid.toSmallCat
#print axioms toSmallCat_Hom
#print axioms toSmallCat_id_val
#print axioms toSmallCat_comp_val
#print axioms CatOut.outEquiv
