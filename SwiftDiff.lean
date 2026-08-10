/-
SwiftDiff.lean — the Swift Differentiable-Programming manifesto
(swiftlang/swift/docs/DifferentiableProgramming.md) audited against the
Para/Optic development (ParaOptic.lean). Self-contained, no imports, no axioms
beyond Quot-free core (check: #print axioms at bottom).

Claims constructed:
  S1 VJP.equivLens          : Swift's VJP type `(a:A) → (value, pullback)` IS a
                              lens — the equivalence is currying, both ways rfl.
  S2 VJP.comp_is_lensComp   : Swift's chain rule (pullback closures compose in
                              reverse) IS lens composition — definitional.
  S3 tape_denote            : the runtime bundle's "shared context" is the optic
                              residual; Swift's capture-the-input pullback is
                              the T1 normal form (residual := A). Together with
                              ParaOptic.T15 (residual_not_invariant): the
                              context is representative data, not morphism data
                              — checkpointing vs recompute is ABI, not semantics.
  S4a no_transpose          : a non-linear map with NO transpose w.r.t. the
                              ∧-pairing on Bool — the manifesto's restriction of
                              `@transpose` to the linear fragment is FORCED, not
                              a design choice.
  S4b transpose_unique      : w.r.t. a separating pairing the transpose is
                              unique — `@transpose` registration is well-posed
                              (at most one correct answer to register).
  S4c transpose_unconstrained : w.r.t. a degenerate pairing EVERY map transposes
                              every map — absent duality structure, forward
                              differentiability does not constrain the pullback
                              AT ALL. Reverse-mode is STRUCTURE, not property
                              (the CCG dagger must be supplied; Swift makes it a
                              registration obligation).
  S5 linearToVJP / vjpToFun : the manifesto's subtype tower
                              `@differentiable(linear) <: @differentiable <: (T)->U`
                              as forgetful maps — upcast is projection, downcast
                              demands data (the transpose / the pullback).
-/

universe u

/-- Self-contained equivalence (mirrors ParaOptic.lean). -/
structure SimpleEquiv (α : Sort _) (β : Sort _) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- Concrete lens (mirrors ParaOptic.lean). -/
structure Lens (A A' B B' : Type u) : Type u where
  view : A → B
  update : A × B' → A'

def Lens.comp {A A' B B' C C' : Type u}
    (p : Lens A A' B B') (q : Lens B B' C C') : Lens A A' C C' :=
  ⟨fun a => q.view (p.view a),
   fun ac' => p.update (ac'.1, q.update (p.view ac'.1, ac'.2))⟩

/-- Swift's VJP shape: `(a : A) → (value : B, pullback : B' → A')`.
Swift concretely: A' = A.TangentVector, B' = B.TangentVector. -/
def VJP (A A' B B' : Type u) : Type u := A → B × (B' → A')

namespace VJP

variable {A A' B B' C C' : Type u}

/-- S1: a VJP is EXACTLY a lens — currying, both round trips `rfl`. -/
def equivLens : SimpleEquiv (VJP A A' B B') (Lens A A' B B') where
  toFun v := ⟨fun a => (v a).1, fun ab' => (v ab'.1).2 ab'.2⟩
  invFun l := fun a => (l.view a, fun b' => l.update (a, b'))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Swift's chain rule: run forward in order, compose pullback closures in
reverse — the manifesto's `diff_g ∘ diff_f` closure composition. -/
def comp (f : VJP A A' B B') (g : VJP B B' C C') : VJP A A' C C' :=
  fun a =>
    let fb := f a
    let gc := g fb.1
    (gc.1, fun c' => fb.2 (gc.2 c'))

/-- S2: the chain rule IS lens composition — definitionally. -/
theorem comp_is_lensComp (f : VJP A A' B B') (g : VJP B B' C C') :
    equivLens.toFun (comp f g) = Lens.comp (equivLens.toFun f) (equivLens.toFun g) := rfl

end VJP

/-! ## S3: the runtime bundle — context = residual -/

/-- Swift's runtime `@differentiable` bundle: captured context `M`, forward pass
writes it, the pullback reads it. This is `OpticRep` from ParaOptic.lean
verbatim — the "shared context for captured values" IS the optic residual. -/
structure Bundle (A A' B B' : Type u) : Type (u + 1) where
  M : Type u
  fwd : A → M × B
  bwd : M × B' → A'

/-- The lens a bundle denotes (the T1 normal form of ParaOptic.lean). -/
def Bundle.denote {A A' B B' : Type u} (b : Bundle A A' B B') : Lens A A' B B' :=
  ⟨fun a => (b.fwd a).2, fun ab' => b.bwd ((b.fwd ab'.1).1, ab'.2)⟩

/-- Input-taping: the canonical bundle capturing the whole input — Swift's
pullback closure capturing `x`. Residual := A, exactly `Optic.ofLens`. -/
def tape {A A' B B' : Type u} (v : VJP A A' B B') : Bundle A A' B B' :=
  ⟨A, fun a => (a, (v a).1), fun ab' => (v ab'.1).2 ab'.2⟩

/-- S3: taping is denotation-faithful — the capture-everything bundle denotes
precisely the VJP's lens. With ParaOptic.T15 (`residual_not_invariant`): any
smaller captured context denoting the same lens is the SAME morphism, one
sliding step away — checkpoint-vs-recompute is representative data. -/
theorem tape_denote {A A' B B' : Type u} (v : VJP A A' B B') :
    (tape v).denote = VJP.equivLens.toFun v := rfl

/-! ## S4: the transpose — reverse-mode is structure, not property

The manifesto: "@transpose ... Required for reverse-mode AD; without it, only
forward-mode is possible." We audit this over the smallest honest linear
fragment: `Bool` as the two-element semilattice, pairing `⟨a,b⟩ = a && b`. -/

/-- The ∧-pairing on `Bool` (the semilattice inner product). -/
def bpair (a b : Bool) : Bool := a && b

/-- `g` is a transpose of `f` w.r.t. the ∧-pairing: `⟨f v, w⟩ = ⟨v, g w⟩`. -/
def IsTranspose (f g : Bool → Bool) : Prop :=
  ∀ v w, bpair (f v) w = bpair v (g w)

/-- S4a: `const true` — non-linear (it does not preserve `false = 0`) — has NO
transpose. Instantiate at `v := false, w := true`: `⟨true, true⟩ = true` but
`⟨false, g true⟩ = false`, definitionally. The manifesto's restriction of
`@transpose` to `@differentiable(linear)` is forced by the mathematics. -/
theorem no_transpose : ¬ ∃ g, IsTranspose (fun _ => true) g :=
  fun ⟨_, h⟩ => Bool.noConfusion (h false true)

/-- The linear fragment DOES transpose: identity is self-transpose … -/
theorem id_transpose : IsTranspose id id := fun _ _ => rfl

/-- … and so is the zero map (`cases` on the basepoint side only). -/
theorem zero_transpose : IsTranspose (fun _ => false) (fun _ => false) := by
  intro v w; cases v <;> rfl

/-- S4b: w.r.t. the separating ∧-pairing, the transpose is UNIQUE when it
exists (evaluate the defining equation at `v := true`) — `@transpose`
registration is well-posed: there is at most one correct function to register. -/
theorem transpose_unique {f g₁ g₂ : Bool → Bool}
    (h₁ : IsTranspose f g₁) (h₂ : IsTranspose f g₂) : g₁ = g₂ :=
  funext fun w => (h₁ true w).symm.trans (h₂ true w)

/-- S4d: the EXACT characterization — over the Bool semilattice a transpose
exists IFF `f` preserves zero, which is precisely linearity here (the two
zero-preserving maps, `id` and `const false`, are exactly the ∨-homomorphisms).
Swift's rule "@transpose only on the linear fragment" is an iff, not merely a
sound restriction. Moreover the transpose, when it exists, is `f` itself —
the ∧-pairing makes the linear fragment self-dual. -/
theorem transpose_iff_linear (f : Bool → Bool) :
    (∃ g, IsTranspose f g) ↔ f false = false := by
  constructor
  · rintro ⟨g, h⟩
    exact (Bool.and_true (f false)).symm.trans (h false true)
  · intro hf
    refine ⟨f, fun v w => ?_⟩
    cases v with
    | false => rw [hf]; rfl
    | true =>
      cases w with
      | false => rw [hf]; exact Bool.and_false _
      | true  => exact Bool.and_true _

/-- Degenerate pairing: constantly zero — "no duality structure supplied". -/
def zpair (_ _ : Bool) : Bool := false

def IsTransposeZ (f g : Bool → Bool) : Prop :=
  ∀ v w, zpair (f v) w = zpair v (g w)

/-- S4c: w.r.t. the degenerate pairing EVERY map is a transpose of EVERY map.
Forward data alone — no pairing — does not constrain the pullback at all:
reverse-mode is EXTRA STRUCTURE (the CCG dagger), never a derived property.
Swift's `@transpose` obligation is the operational form of supplying it. -/
theorem transpose_unconstrained (f g : Bool → Bool) : IsTransposeZ f g :=
  fun _ _ => rfl

/-! ## S5: the subtype tower as forgetful maps -/

/-- Downcast-with-data: a linear map WITH a registered transpose yields a VJP —
the pullback is the transpose, constant in the basepoint (linearity is exactly
basepoint-independence of the derivative). -/
def linearToVJP (f g : Bool → Bool) (_ : IsTranspose f g) :
    VJP Bool Bool Bool Bool :=
  fun a => (f a, g)

/-- Upcast: a VJP forgets to its underlying function — always succeeds
(`@differentiable (T) -> U <: (T) -> U`). -/
def vjpToFun {A A' B B' : Type u} (v : VJP A A' B B') : A → B :=
  fun a => (v a).1

/-- The tower composes: registered-linear → differentiable → function recovers
the original map. -/
theorem tower_coherent (f g : Bool → Bool) (h : IsTranspose f g) :
    vjpToFun (linearToVJP f g h) = f := rfl

#print axioms VJP.comp_is_lensComp
#print axioms tape_denote
#print axioms no_transpose
#print axioms transpose_iff_linear
#print axioms transpose_unique
#print axioms transpose_unconstrained
#print axioms tower_coherent
