/*
ParaOptic.dfy — third prover of the Para/Optic formalization campaign
(Lean 4: ParaOptic.lean; Agda: ParaOptic.agda). Ports:
  (A) T7-adjacent VWB lens core: very-well-behaved lenses compose.
  (B) T11: the three-regime parameter-port table on CGGWZ learners
      (choose / freeze / update) with the definitional absorption laws,
      stated as pointwise (extensional) equalities of components.
  (C) T7/T12 Nash example: PD = tensor of argmax decisions; defect-defect
      IS Nash, cooperate-cooperate is NOT (each player deviates against
      the other's frozen move).
Verified with: dafny verify ParaOptic.dfy (Dafny 4.11.0, self-contained
arm64-macos release, bundled Z3).
*/

// ------------------------------------------------------------------
// (A) Very-well-behaved lenses
// ------------------------------------------------------------------

datatype Lens<!X, !Y> = Lens(get: X -> Y, put: (X, Y) -> X)

ghost predicate GetPut<X(!new), Y(!new)>(l: Lens<X, Y>) {
  forall x: X :: l.put(x, l.get(x)) == x
}

ghost predicate PutGet<X(!new), Y(!new)>(l: Lens<X, Y>) {
  forall x: X, y: Y :: l.get(l.put(x, y)) == y
}

ghost predicate PutPut<X(!new), Y(!new)>(l: Lens<X, Y>) {
  forall x: X, y: Y, y': Y :: l.put(l.put(x, y), y') == l.put(x, y')
}

ghost predicate VWB<X(!new), Y(!new)>(l: Lens<X, Y>) {
  GetPut(l) && PutGet(l) && PutPut(l)
}

function Compose<X, Y, Z>(l1: Lens<X, Y>, l2: Lens<Y, Z>): Lens<X, Z> {
  Lens((x: X) => l2.get(l1.get(x)),
       (x: X, z: Z) => l1.put(x, l2.put(l1.get(x), z)))
}

lemma ComposeVWB<X(!new), Y(!new), Z(!new)>(l1: Lens<X, Y>, l2: Lens<Y, Z>)
  requires VWB(l1) && VWB(l2)
  ensures VWB(Compose(l1, l2))
{
  var c := Compose(l1, l2);
  forall x: X
    ensures c.put(x, c.get(x)) == x
  {
    assert l2.put(l1.get(x), l2.get(l1.get(x))) == l1.get(x);
  }
  forall x: X, z: Z
    ensures c.get(c.put(x, z)) == z
  {
    assert l1.get(l1.put(x, l2.put(l1.get(x), z))) == l2.put(l1.get(x), z);
  }
  forall x: X, z: Z, z': Z
    ensures c.put(c.put(x, z), z') == c.put(x, z')
  {
    var w := l2.put(l1.get(x), z);
    assert l1.get(l1.put(x, w)) == w;
    assert l2.put(w, z') == l2.put(l1.get(x), z');
    assert l1.put(l1.put(x, w), l2.put(w, z')) == l1.put(x, l2.put(w, z'));
  }
  assert GetPut(c);
  assert PutGet(c);
  assert PutPut(c);
}

// ------------------------------------------------------------------
// (B) T11: three-regime port table on CGGWZ learners
// ------------------------------------------------------------------

datatype Unit = Unit

datatype Learner<!P, !Pp, !A, !Ap, !B, !Bp> =
  Learner(impl: (P, A) -> B, upd: (P, A, Bp) -> (Pp, Ap))

// CHOOSE: bake in a point, delete the update port — inference mode.
function Choose<P, Pp, A, Ap, B, Bp>(p0: P, L: Learner<P, Pp, A, Ap, B, Bp>)
  : Learner<Unit, Unit, A, Ap, B, Bp>
{
  Learner((u: Unit, a: A) => L.impl(p0, a),
          (u: Unit, a: A, bp: Bp) => (Unit, L.upd(p0, a, bp).1))
}

// FREEZE: keep per-call parameters, discard the update signal.
function Freeze<P, Pp, A, Ap, B, Bp>(L: Learner<P, Pp, A, Ap, B, Bp>)
  : Learner<P, Unit, A, Ap, B, Bp>
{
  Learner(L.impl,
          (p: P, a: A, bp: Bp) => (Unit, L.upd(p, a, bp).1))
}

// UPDATE: attach an optimizer at the port — the composite emits the NEW parameter.
function Update<P, Pp, A, Ap, B, Bp>(opt: (P, Pp) -> P, L: Learner<P, Pp, A, Ap, B, Bp>)
  : Learner<P, P, A, Ap, B, Bp>
{
  Learner(L.impl,
          (p: P, a: A, bp: Bp) => (opt(p, L.upd(p, a, bp).0), L.upd(p, a, bp).1))
}

// T11: freezing before closing changes nothing — discard absorbs discard.
lemma ChooseFreeze<P, Pp, A, Ap, B, Bp>(p0: P, L: Learner<P, Pp, A, Ap, B, Bp>)
  ensures forall u: Unit, a: A ::
    Choose(p0, Freeze(L)).impl(u, a) == Choose(p0, L).impl(u, a)
  ensures forall u: Unit, a: A, bp: Bp ::
    Choose(p0, Freeze(L)).upd(u, a, bp) == Choose(p0, L).upd(u, a, bp)
{
}

// T11: updates are invisible through a freeze.
lemma FreezeUpdate<P, Pp, A, Ap, B, Bp>(opt: (P, Pp) -> P, L: Learner<P, Pp, A, Ap, B, Bp>)
  ensures forall p: P, a: A ::
    Freeze(Update(opt, L)).impl(p, a) == Freeze(L).impl(p, a)
  ensures forall p: P, a: A, bp: Bp ::
    Freeze(Update(opt, L)).upd(p, a, bp) == Freeze(L).upd(p, a, bp)
{
}

// T11: baked-in weights never see the optimizer.
lemma ChooseUpdate<P, Pp, A, Ap, B, Bp>(p0: P, opt: (P, Pp) -> P, L: Learner<P, Pp, A, Ap, B, Bp>)
  ensures forall u: Unit, a: A ::
    Choose(p0, Update(opt, L)).impl(u, a) == Choose(p0, L).impl(u, a)
  ensures forall u: Unit, a: A, bp: Bp ::
    Choose(p0, Update(opt, L)).upd(u, a, bp) == Choose(p0, L).upd(u, a, bp)
{
}

// T11: and yet Update genuinely acts — the regimes are distinct (computed witness,
// mirroring Learner.update_nontrivial over Nat in the Lean source).
function LNat(): Learner<nat, nat, nat, nat, nat, nat> {
  Learner((p: nat, a: nat) => p, (p: nat, a: nat, bp: nat) => (0, 0))
}

lemma UpdateNontrivial()
  ensures Update((p: nat, pp: nat) => pp + 1, LNat()).upd(0, 0, 0) != LNat().upd(0, 0, 0)
{
}

// ------------------------------------------------------------------
// (C) T7: PD Nash from the tensor equilibrium shape
// ------------------------------------------------------------------

// Prisoner's dilemma payoff for the row player (true = defect): T=5, R=3, P=1, S=0.
function PdPay(m1: bool, m2: bool): nat {
  if m1 && m2 then 1
  else if m1 && !m2 then 5
  else if !m1 && m2 then 0
  else 3
}

// Tensor-equilibrium (Nash) shape: each player unilaterally deviates
// against the other's FROZEN move — mirrors Game.tensorRep eqm in Lean.
ghost predicate IsNash(s1: bool, s2: bool) {
  (forall m: bool :: PdPay(m, s2) <= PdPay(s1, s2)) &&
  (forall m: bool :: PdPay(m, s1) <= PdPay(s2, s1))
}

// T7: defect-defect is a Nash equilibrium.
lemma DDNash()
  ensures IsNash(true, true)
{
}

// T7: cooperate-cooperate is NOT — deviation to defect refutes it.
lemma CCNotNash()
  ensures !IsNash(false, false)
{
  assert PdPay(true, false) == 5;
  assert PdPay(false, false) == 3;
  assert !(PdPay(true, false) <= PdPay(false, false));
}
