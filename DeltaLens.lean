/-
DeltaLens.lean — delta lenses between small categories, self-contained.
Stage A: SmallCat, Fun, eqToHom, DeltaLens (functor + lifting), idDelta,
compDelta, ext lemma, category laws. No imports, universe u.
-/

universe u

structure SmallCat : Type (u + 1) where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : (a : Obj) → Hom a a
  comp : {a b c : Obj} → Hom a b → Hom b c → Hom a c
  id_comp : ∀ {a b : Obj} (f : Hom a b), comp (id a) f = f
  comp_id : ∀ {a b : Obj} (f : Hom a b), comp f (id b) = f
  assoc : ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)

structure Fun (A B : SmallCat.{u}) : Type u where
  obj : A.Obj → B.Obj
  map : {a b : A.Obj} → A.Hom a b → B.Hom (obj a) (obj b)
  map_id : ∀ (a : A.Obj), map (A.id a) = B.id (obj a)
  map_comp : ∀ {a b c : A.Obj} (f : A.Hom a b) (g : A.Hom b c),
    map (A.comp f g) = B.comp (map f) (map g)

/-- Cast an object equality into a morphism. -/
def eqToHom (B : SmallCat.{u}) {a b : B.Obj} (h : a = b) : B.Hom a b :=
  h ▸ B.id a

theorem eqToHom_refl (B : SmallCat.{u}) (a : B.Obj) :
    eqToHom B (rfl : a = a) = B.id a := rfl

theorem eqToHom_trans (B : SmallCat.{u}) {a b c : B.Obj} (h : a = b) (h' : b = c) :
    B.comp (eqToHom B h) (eqToHom B h') = eqToHom B (h.trans h') := by
  cases h; cases h'; exact B.id_comp (B.id a)

/-- Postcomposition with `eqToHom` is invisible up to `HEq`:
    `comp f (eqToHom h) = g ↔ HEq f g`.  The workhorse that converts every
    transport-flavoured law into a plain heterogeneous equality. -/
theorem comp_eqToHom_eq_iff (A : SmallCat.{u}) {a x y : A.Obj}
    (f : A.Hom a x) (g : A.Hom a y) (h : x = y) :
    A.comp f (eqToHom A h) = g ↔ HEq f g := by
  cases h
  exact ⟨fun e => heq_of_eq ((A.comp_id f).symm.trans e),
         fun e => (A.comp_id f).trans (eq_of_heq e)⟩

/-- Precomposition with `eqToHom` is invisible up to `HEq`. -/
theorem eqToHom_comp_heq (C : SmallCat.{u}) {x y z : C.Obj} (h : x = y)
    (f : C.Hom y z) : HEq (C.comp (eqToHom C h) f) f := by
  cases h; exact heq_of_eq (C.id_comp f)

/-- Precomposing with `eqToHom` along a longer (trans) equality is `HEq` to
    precomposing along the tail equality. -/
theorem eqToHom_trans_comp_heq (C : SmallCat.{u}) {x x' y z : C.Obj}
    (h : x = x') (h' : x' = y) (w : C.Hom y z) :
    HEq (C.comp (eqToHom C (h.trans h')) w) (C.comp (eqToHom C h') w) := by
  cases h; rfl

/-- Congruence for `comp` in the right argument, across a codomain equality. -/
theorem comp_congr_right_heq (A : SmallCat.{u}) {a x y y' : A.Obj} (hy : y = y')
    (f : A.Hom a x) {g : A.Hom x y} {g' : A.Hom x y'} (hg : HEq g g') :
    HEq (A.comp f g) (A.comp f g') := by
  cases hy; cases eq_of_heq hg; rfl

/-- A delta lens `A → B`: a functor part (`obj`/`map`) plus a lifting part.
    Every morphism `v : B.Hom (obj a) b` lifts to `liftHom a v : A.Hom a (liftObj a v)`
    sitting over it (`lift_obj`/`lift_map`, the transport packaged as `eqToHom`),
    compatibly with identities and composition.

    Transport bookkeeping for `lift_comp_*`: given `v : B.Hom (obj a) b` and
    `w : B.Hom b c`, the second-leg lift happens at `liftObj a v`, whose image is
    only propositionally `b` (via `lift_obj a v : obj (liftObj a v) = b`), so `w`
    is pulled back by *precomposing* with `eqToHom B (lift_obj a v) :
    B.Hom (obj (liftObj a v)) b` — no `▸` needed on the data. -/
structure DeltaLens (A B : SmallCat.{u}) : Type u where
  obj : A.Obj → B.Obj
  map : {a b : A.Obj} → A.Hom a b → B.Hom (obj a) (obj b)
  map_id : ∀ (a : A.Obj), map (A.id a) = B.id (obj a)
  map_comp : ∀ {a b c : A.Obj} (f : A.Hom a b) (g : A.Hom b c),
    map (A.comp f g) = B.comp (map f) (map g)
  liftObj : (a : A.Obj) → {b : B.Obj} → B.Hom (obj a) b → A.Obj
  liftHom : (a : A.Obj) → {b : B.Obj} → (v : B.Hom (obj a) b) → A.Hom a (liftObj a v)
  lift_obj : ∀ (a : A.Obj) {b : B.Obj} (v : B.Hom (obj a) b), obj (liftObj a v) = b
  lift_map : ∀ (a : A.Obj) {b : B.Obj} (v : B.Hom (obj a) b),
    B.comp (map (liftHom a v)) (eqToHom B (lift_obj a v)) = v
  lift_id_obj : ∀ (a : A.Obj), liftObj a (B.id (obj a)) = a
  lift_id_hom : ∀ (a : A.Obj),
    A.comp (liftHom a (B.id (obj a))) (eqToHom A (lift_id_obj a)) = A.id a
  lift_comp_obj : ∀ (a : A.Obj) {b c : B.Obj} (v : B.Hom (obj a) b) (w : B.Hom b c),
    liftObj a (B.comp v w) =
      liftObj (liftObj a v) (B.comp (eqToHom B (lift_obj a v)) w)
  lift_comp_hom : ∀ (a : A.Obj) {b c : B.Obj} (v : B.Hom (obj a) b) (w : B.Hom b c),
    A.comp (liftHom a (B.comp v w)) (eqToHom A (lift_comp_obj a v w)) =
      A.comp (liftHom a v)
        (liftHom (liftObj a v) (B.comp (eqToHom B (lift_obj a v)) w))

namespace DeltaLens

variable {A B C : SmallCat.{u}}

/-- Forget the lifting part. -/
def toFun (d : DeltaLens A B) : Fun A B :=
  { obj := d.obj, map := d.map, map_id := d.map_id, map_comp := d.map_comp }

theorem map_eqToHom (d : DeltaLens A B) {a b : A.Obj} (h : a = b) :
    d.map (eqToHom A h) = eqToHom B (congrArg d.obj h) := by
  cases h; exact d.map_id a

/-- `map` congruence across a codomain equality. -/
theorem map_congr_heq (d : DeltaLens A B) {a b b' : A.Obj} (h : b = b')
    {f : A.Hom a b} {f' : A.Hom a b'} (hf : HEq f f') :
    HEq (d.map f) (d.map f') := by
  cases h; cases eq_of_heq hf; rfl

/-- `liftObj` congruence in the morphism argument, across a codomain equality. -/
theorem liftObj_hom_cast (d : DeltaLens A B) (a : A.Obj) {b b' : B.Obj}
    (h : b = b') {x : B.Hom (d.obj a) b} {y : B.Hom (d.obj a) b'} (hxy : HEq x y) :
    d.liftObj a x = d.liftObj a y := by
  cases h; cases eq_of_heq hxy; rfl

/-- `liftHom` congruence in the morphism argument, across a codomain equality. -/
theorem liftHom_hom_cast (d : DeltaLens A B) (a : A.Obj) {b b' : B.Obj}
    (h : b = b') {x : B.Hom (d.obj a) b} {y : B.Hom (d.obj a) b'} (hxy : HEq x y) :
    HEq (d.liftHom a x) (d.liftHom a y) := by
  cases h; cases eq_of_heq hxy; rfl

/-- `liftObj` congruence across a base-point equality. -/
theorem liftObj_full_cast (e : DeltaLens B C) {b b' : B.Obj} (h : b = b')
    {c : C.Obj} {v : C.Hom (e.obj b) c} {v' : C.Hom (e.obj b') c}
    (hv : HEq v v') : e.liftObj b v = e.liftObj b' v' := by
  cases h; cases eq_of_heq hv; rfl

/-- `liftHom` congruence across a base-point equality. -/
theorem liftHom_full_cast (e : DeltaLens B C) {b b' : B.Obj} (h : b = b')
    {c : C.Obj} {v : C.Hom (e.obj b) c} {v' : C.Hom (e.obj b') c}
    (hv : HEq v v') : HEq (e.liftHom b v) (e.liftHom b' v') := by
  cases h; cases eq_of_heq hv; rfl

end DeltaLens

/-- The identity delta lens: identity functor, lifts are the morphisms themselves. -/
def idDelta (A : SmallCat.{u}) : DeltaLens A A where
  obj a := a
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  liftObj := fun _ {b} _ => b
  liftHom := fun _ {_} v => v
  lift_obj := fun _ {_} _ => rfl
  lift_map := fun _ {_} v => A.comp_id v
  lift_id_obj _ := rfl
  lift_id_hom a := A.comp_id (A.id a)
  lift_comp_obj := fun _ {_ _} _ _ => rfl
  lift_comp_hom := fun _ {_ _} v w =>
    (A.comp_id (A.comp v w)).trans (congrArg (A.comp v) (A.id_comp w)).symm

namespace DeltaLens

variable {A B C : SmallCat.{u}}

/- Composite-lift bookkeeping, in the notation of `compDelta d e` below:
   `u  := e.liftHom (d.obj a) v`   (first-leg lift in `B`)
   `b1 := e.liftObj (d.obj a) v`,  `a1 := d.liftObj a u`
   `hd := d.lift_obj a u : d.obj a1 = b1`, `he := e.lift_obj (d.obj a) v : e.obj b1 = c`
   `w2 := C.comp (eqToHom C he) w` (e's own transported second leg)
   `u2 := e.liftHom b1 w2`
   `w1 := C.comp (eqToHom C ((congrArg e.obj hd).trans he)) w` (the composite's transported leg). -/

/-- Object part of the composite-lens functoriality of lifting. -/
theorem comp_lift_comp_obj (d : DeltaLens A B) (e : DeltaLens B C)
    (a : A.Obj) {c c' : C.Obj} (v : C.Hom (e.obj (d.obj a)) c) (w : C.Hom c c') :
    d.liftObj a (e.liftHom (d.obj a) (C.comp v w)) =
      d.liftObj (d.liftObj a (e.liftHom (d.obj a) v))
        (e.liftHom (d.obj (d.liftObj a (e.liftHom (d.obj a) v)))
          (C.comp
            (eqToHom C
              ((congrArg e.obj (d.lift_obj a (e.liftHom (d.obj a) v))).trans
                (e.lift_obj (d.obj a) v)))
            w)) := by
  -- step1 : the (C.comp v w)-lift in B is HEq to `B.comp u u2`
  have step1 :
      HEq (e.liftHom (d.obj a) (C.comp v w))
        (B.comp (e.liftHom (d.obj a) v)
          (e.liftHom (e.liftObj (d.obj a) v)
            (C.comp (eqToHom C (e.lift_obj (d.obj a) v)) w))) :=
    (comp_eqToHom_eq_iff B _ _ _).mp (e.lift_comp_hom (d.obj a) v w)
  have step2 :
      d.liftObj a (e.liftHom (d.obj a) (C.comp v w)) =
        d.liftObj a (B.comp (e.liftHom (d.obj a) v)
          (e.liftHom (e.liftObj (d.obj a) v)
            (C.comp (eqToHom C (e.lift_obj (d.obj a) v)) w))) :=
    d.liftObj_hom_cast a (e.lift_comp_obj (d.obj a) v w) step1
  -- step3 : d's own lift_comp_obj, applied to u and u2
  have step3 := d.lift_comp_obj a (e.liftHom (d.obj a) v)
    (e.liftHom (e.liftObj (d.obj a) v)
      (C.comp (eqToHom C (e.lift_obj (d.obj a) v)) w))
  -- step4 : `w1 ≍ w2` (the two eqToHom-transported second legs agree)
  have step4 := eqToHom_trans_comp_heq C
    (congrArg e.obj (d.lift_obj a (e.liftHom (d.obj a) v)))
    (e.lift_obj (d.obj a) v) w
  -- step5/6 : lifting w1 at `d.obj a1` agrees with lifting w2 at `b1`
  have step5 := e.liftObj_full_cast (d.lift_obj a (e.liftHom (d.obj a) v)) step4
  have step6 := e.liftHom_full_cast (d.lift_obj a (e.liftHom (d.obj a) v)) step4
  -- step7/8 : `B.comp (eqToHom hd) u2 ≍ e.liftHom (d.obj a1) w1`
  have step7 := eqToHom_comp_heq B (d.lift_obj a (e.liftHom (d.obj a) v))
    (e.liftHom (e.liftObj (d.obj a) v)
      (C.comp (eqToHom C (e.lift_obj (d.obj a) v)) w))
  have step8 := step7.trans step6.symm
  have step9 := d.liftObj_hom_cast (d.liftObj a (e.liftHom (d.obj a) v))
    step5.symm step8
  exact step2.trans (step3.trans step9)

/-- Morphism part of the composite-lens functoriality of lifting. -/
theorem comp_lift_comp_hom (d : DeltaLens A B) (e : DeltaLens B C)
    (a : A.Obj) {c c' : C.Obj} (v : C.Hom (e.obj (d.obj a)) c) (w : C.Hom c c') :
    A.comp (d.liftHom a (e.liftHom (d.obj a) (C.comp v w)))
        (eqToHom A (comp_lift_comp_obj d e a v w)) =
      A.comp (d.liftHom a (e.liftHom (d.obj a) v))
        (d.liftHom (d.liftObj a (e.liftHom (d.obj a) v))
          (e.liftHom (d.obj (d.liftObj a (e.liftHom (d.obj a) v)))
            (C.comp
              (eqToHom C
                ((congrArg e.obj (d.lift_obj a (e.liftHom (d.obj a) v))).trans
                  (e.lift_obj (d.obj a) v)))
              w))) := by
  have step1 :
      HEq (e.liftHom (d.obj a) (C.comp v w))
        (B.comp (e.liftHom (d.obj a) v)
          (e.liftHom (e.liftObj (d.obj a) v)
            (C.comp (eqToHom C (e.lift_obj (d.obj a) v)) w))) :=
    (comp_eqToHom_eq_iff B _ _ _).mp (e.lift_comp_hom (d.obj a) v w)
  have step4 := eqToHom_trans_comp_heq C
    (congrArg e.obj (d.lift_obj a (e.liftHom (d.obj a) v)))
    (e.lift_obj (d.obj a) v) w
  have step5 := e.liftObj_full_cast (d.lift_obj a (e.liftHom (d.obj a) v)) step4
  have step6 := e.liftHom_full_cast (d.lift_obj a (e.liftHom (d.obj a) v)) step4
  have step7 := eqToHom_comp_heq B (d.lift_obj a (e.liftHom (d.obj a) v))
    (e.liftHom (e.liftObj (d.obj a) v)
      (C.comp (eqToHom C (e.lift_obj (d.obj a) v)) w))
  have step8 := step7.trans step6.symm
  have step9 := d.liftObj_hom_cast (d.liftObj a (e.liftHom (d.obj a) v))
    step5.symm step8
  -- s1 : lift the HEq of step1 through d.liftHom
  have s1 := d.liftHom_hom_cast a (e.lift_comp_obj (d.obj a) v w) step1
  -- s2 : d's own lift_comp_hom at u, u2 as an HEq
  have s2 :=
    (comp_eqToHom_eq_iff A _ _ _).mp
      (d.lift_comp_hom a (e.liftHom (d.obj a) v)
        (e.liftHom (e.liftObj (d.obj a) v)
          (C.comp (eqToHom C (e.lift_obj (d.obj a) v)) w)))
  -- s3 : swap `B.comp (eqToHom hd) u2` for `e.liftHom (d.obj a1) w1` under d.liftHom
  have s3 := d.liftHom_hom_cast (d.liftObj a (e.liftHom (d.obj a) v))
    step5.symm step8
  -- s4 : the same swap under `A.comp (d.liftHom a u) _`
  have s4 := comp_congr_right_heq A step9
    (d.liftHom a (e.liftHom (d.obj a) v)) s3
  exact (comp_eqToHom_eq_iff A _ _ _).mpr (s1.trans (s2.trans s4))

end DeltaLens

/-- Composition of delta lenses `A → B → C`.  The lifting DATA composes with no
    transport: `liftObj a v := d.liftObj a (e.liftHom (d.obj a) v)`; only the
    laws need eq-chasing (done in `comp_lift_comp_obj/hom` above). -/
def compDelta {A B C : SmallCat.{u}} (d : DeltaLens A B) (e : DeltaLens B C) :
    DeltaLens A C where
  obj a := e.obj (d.obj a)
  map f := e.map (d.map f)
  map_id a := by rw [d.map_id, e.map_id]
  map_comp := fun {_ _ _} f g => by rw [d.map_comp, e.map_comp]
  liftObj := fun a {_} v => d.liftObj a (e.liftHom (d.obj a) v)
  liftHom := fun a {_} v => d.liftHom a (e.liftHom (d.obj a) v)
  lift_obj := fun a {_} v =>
    (congrArg e.obj (d.lift_obj a (e.liftHom (d.obj a) v))).trans
      (e.lift_obj (d.obj a) v)
  lift_map := fun a {_} v => by
    have h1 : HEq (d.map (d.liftHom a (e.liftHom (d.obj a) v)))
        (e.liftHom (d.obj a) v) :=
      (comp_eqToHom_eq_iff B _ _ _).mp (d.lift_map a (e.liftHom (d.obj a) v))
    have h2 := e.map_congr_heq (d.lift_obj a (e.liftHom (d.obj a) v)) h1
    have h3 : HEq (e.map (e.liftHom (d.obj a) v)) v :=
      (comp_eqToHom_eq_iff C _ _ _).mp (e.lift_map (d.obj a) v)
    exact (comp_eqToHom_eq_iff C _ _ _).mpr (h2.trans h3)
  lift_id_obj := fun a => by
    have hu : HEq (e.liftHom (d.obj a) (C.id (e.obj (d.obj a))))
        (B.id (d.obj a)) :=
      (comp_eqToHom_eq_iff B _ _ _).mp (e.lift_id_hom (d.obj a))
    exact (d.liftObj_hom_cast a (e.lift_id_obj (d.obj a)) hu).trans
      (d.lift_id_obj a)
  lift_id_hom := fun a => by
    have hu : HEq (e.liftHom (d.obj a) (C.id (e.obj (d.obj a))))
        (B.id (d.obj a)) :=
      (comp_eqToHom_eq_iff B _ _ _).mp (e.lift_id_hom (d.obj a))
    have h1 := d.liftHom_hom_cast a (e.lift_id_obj (d.obj a)) hu
    have h2 : HEq (d.liftHom a (B.id (d.obj a))) (A.id a) :=
      (comp_eqToHom_eq_iff A _ _ _).mp (d.lift_id_hom a)
    exact (comp_eqToHom_eq_iff A _ _ _).mpr (h1.trans h2)
  lift_comp_obj := fun a {_ _} v w => DeltaLens.comp_lift_comp_obj d e a v w
  lift_comp_hom := fun a {_ _} v w => DeltaLens.comp_lift_comp_hom d e a v w

/-- Extensionality for delta lenses: the four data fields determine the lens
    (Prop fields are free by proof irrelevance; structure eta makes the final
    step `rfl`). -/
theorem DeltaLens.ext {A B : SmallCat.{u}} {d e : DeltaLens A B}
    (hobj : d.obj = e.obj)
    (hmap : HEq (@DeltaLens.map A B d) (@DeltaLens.map A B e))
    (hliftObj : HEq (@DeltaLens.liftObj A B d) (@DeltaLens.liftObj A B e))
    (hliftHom : HEq (@DeltaLens.liftHom A B d) (@DeltaLens.liftHom A B e)) :
    d = e := by
  cases d; cases e
  cases hobj
  cases hmap
  cases hliftObj
  cases hliftHom
  rfl

/-- Category laws for delta lenses: all three are definitional (`rfl`), since
    the composed data is defeq and Prop fields are proof-irrelevant. -/
theorem idDelta_comp {A B : SmallCat.{u}} (d : DeltaLens A B) :
    compDelta (idDelta A) d = d := rfl

theorem comp_idDelta {A B : SmallCat.{u}} (d : DeltaLens A B) :
    compDelta d (idDelta B) = d := rfl

theorem compDelta_assoc {A B C D : SmallCat.{u}}
    (d : DeltaLens A B) (e : DeltaLens B C) (f : DeltaLens C D) :
    compDelta (compDelta d e) f = compDelta d (compDelta e f) := rfl

/- ================================================================
   Stage B: codiscrete categories and very-well-behaved lenses.
   ================================================================ -/

/-- The codiscrete category on a type: exactly one morphism between any two
    objects.  All laws are `rfl` by definitional `PUnit` eta. -/
def codisc (X : Type u) : SmallCat.{u} where
  Obj := X
  Hom _ _ := PUnit.{u + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- A very-well-behaved (lawful) lens between types. -/
structure VWBLens (X Y : Type u) : Type u where
  get : X → Y
  put : X × Y → X
  get_put : ∀ x, put (x, get x) = x
  put_get : ∀ x y, get (put (x, y)) = y
  put_put : ∀ x y z, put (put (x, y), z) = put (x, z)

/-- A bijection presented by explicit inverses (as in ParaOptic.lean). -/
structure SimpleEquiv (α : Sort _) (β : Sort _) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- Forward: a delta lens between codiscrete categories yields a VWB lens.
    `get` is the object part; `put (x, y)` is the object lift of the unique
    morphism `d.obj x → y`.  The three lens laws are exactly the three
    object-level lift laws. -/
def DeltaLens.toVWB {X Y : Type u} (d : DeltaLens (codisc X) (codisc Y)) :
    VWBLens X Y where
  get := d.obj
  put p := d.liftObj p.1 (b := p.2) PUnit.unit
  get_put x := d.lift_id_obj x
  put_get x y := d.lift_obj x (b := y) PUnit.unit
  put_put x y z := (d.lift_comp_obj x (b := y) (c := z) PUnit.unit PUnit.unit).symm

/-- Backward: a VWB lens yields a delta lens between codiscrete categories.
    All hom-level laws are `rfl` by definitional `PUnit` eta; the object-level
    laws are exactly the lens laws. -/
def VWBLens.toDelta {X Y : Type u} (l : VWBLens X Y) :
    DeltaLens (codisc X) (codisc Y) where
  obj := l.get
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl
  liftObj := fun a {b} _ => l.put (a, b)
  liftHom := fun _ {_} _ => PUnit.unit
  lift_obj := fun a {b} _ => l.put_get a b
  lift_map := fun _ {_} _ => rfl
  lift_id_obj a := l.get_put a
  lift_id_hom _ := rfl
  lift_comp_obj := fun a {b c} _ _ => (l.put_put a b c).symm
  lift_comp_hom := fun _ {_ _} _ _ => rfl
/-- THE BRIDGE THEOREM: delta lenses between codiscrete categories are exactly
    very-well-behaved lenses.  Both roundtrips are `rfl`: the data fields are
    componentwise definitionally equal (function eta, `Prod` eta, and `PUnit`
    eta are all definitional), and the Prop fields are free by proof
    irrelevance plus structure eta. -/
def deltaCodiscreteEquivVWB (X Y : Type u) :
    SimpleEquiv (DeltaLens (codisc X) (codisc Y)) (VWBLens X Y) where
  toFun := DeltaLens.toVWB
  invFun := VWBLens.toDelta
  left_inv _ := rfl
  right_inv _ := rfl

-- Axiom audit: every theorem in this file.
#print axioms eqToHom_refl
#print axioms eqToHom_trans
#print axioms comp_eqToHom_eq_iff
#print axioms eqToHom_comp_heq
#print axioms eqToHom_trans_comp_heq
#print axioms comp_congr_right_heq
#print axioms DeltaLens.map_eqToHom
#print axioms DeltaLens.map_congr_heq
#print axioms DeltaLens.liftObj_hom_cast
#print axioms DeltaLens.liftHom_hom_cast
#print axioms DeltaLens.liftObj_full_cast
#print axioms DeltaLens.liftHom_full_cast
#print axioms DeltaLens.comp_lift_comp_obj
#print axioms DeltaLens.comp_lift_comp_hom
#print axioms DeltaLens.ext
#print axioms idDelta_comp
#print axioms comp_idDelta
#print axioms compDelta_assoc
#print axioms DeltaLens.toVWB
#print axioms VWBLens.toDelta
#print axioms deltaCodiscreteEquivVWB
