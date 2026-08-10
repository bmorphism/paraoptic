# Para(C) · Optic(C) · Para(Optic(C)) — a formalization campaign

Three constructions, **3 provers and 6 formalized semantics presentations**
(the Lean flagship additionally contains game-theoretic and concrete-lens
sections), everything at
`[Quot.sound]` or below. The conceptual frame was adversarially audited (41
claims, 0 wrong) *before* the theorems were written, and the finished
statements were audited again by a hostile-referee fleet (5 auditors, 0
critical / 0 major findings) *after* — this README incorporates that second
audit's corrections. What is exact is proven; what was decorative got killed
and is documented as killed; what is a hom-level result is not called a
category equivalence.

## Thesis

Optic and Para install the same bookkeeping move — an interface object
accumulated by ⊗ along composition — under opposite binding disciplines:
Optic **existentially quantifies** its residual (the coend ∫^M is ∃M; the
residual is data of a representative, never of the morphism), Para **exposes**
its parameter at a port and adds a 2-categorical layer of reparametrisations.
Para(Optic(C)) stacks the declared discipline on the quantified one: parameter
pairs (P, P′) exist *for a purely formal reason* (the base's objects are
pairs), P′ is where the learning signal exits, and the residual has no port.
The order is forced: Optic(Para(C)) is ill-typed.

## Files and verification

| file | prover | semantics | verify | profile |
|---|---|---|---|---|
| `ParaOptic.lean` (T1–T16) | Lean 4.28 | existential reps / `Quot`-coend | `lean ParaOptic.lean` | 40 audited: 22 axiom-free, 18×`[Quot.sound]` |
| `Tambara.lean` | Lean 4.28 | profunctor / Tambara modules | `lean Tambara.lean` | 10 audited: 1 axiom-free, 9×`[Quot.sound]` |
| `DeltaLens.lean` | Lean 4.28 | delta lenses / cofunctors | `lean DeltaLens.lean` | **21/21 audited declarations axiom-free** |
| `PolyComonoid.lean` | Lean 4.28 | Poly / directed containers | `lean PolyComonoid.lean` | 45 audited: 40 axiom-free, 5×`[Quot.sound]` |
| `ParaOptic.agda` | Agda 2.8.0 | **setoid** (no funext, pointwise glue) | `agda --safe --without-K ParaOptic.agda` (from this dir) | 0 postulates |
| `ParaOptic.dfy` | Dafny 4.11 | **SMT-extensional** | `dafny verify ParaOptic.dfy` | 10 verified, 0 errors, 0 assumes |

Binaries (self-contained releases; no nix/sudo):
`~/worlds/scratch/lean-bin/lean-4.28.0-darwin_aarch64/bin/lean` ·
`~/worlds/scratch/agda-bin/agda` · `~/worlds/scratch/dafny-bin/dafny/dafny`.

## Theorem inventory

**ParaOptic.lean** (T1–T16)
- **T1** `opticEquivLens` — Optic(Type) ≅ Lens: the cartesian coend collapse, one `Quot.sound` (r := π₁∘fwd).
- **T2** Para (iso-quotient) is a category; **T2b** `plaxCollapse` — the lax quotient is *provably trivial* (every hom connects through `PEmpty`): the design choice is a theorem. The iso-quotients used elsewhere (`PIso`, `GIso`) carry two-sided inverses and are referee-checked non-degenerate.
- **T3** `paraOpticEquivLearner` — a **hom-level bijection at fixed parameter pair** (P, P′): Para(Optic)(Type)((P,P′)-hom) ≅ CGGWZ learner data, as T1 at boundary (P×A, P′×A′). *Not* the CGGWZ Learn *category* equivalence (no reparametrisation 2-cells, no learner composition are formalized).
- **T4** Optic(Type) is a category with **each law a single sliding step** — unitors and the associator on residuals *are* coend moves; `toLens_comp` functorial by `rfl`.
- **T5** `checkpoint_slide` — checkpointing ≡ rematerialization *as morphisms*. Immediate from the generator (one `Quot.sound`, naming the `Slide` relation); the checkpoint/rematerialize interpretation is carried by the reading, not by deductive distance.
- **T6** Open games (GHWZ): sequential category with context-indexed equilibrium predicates. Composition referee-verified to be GHWZ's on the nose.
- **T7** Tensor of games with the GHWZ equilibrium clause: the frozen-opponent shape is *definitional in ⊗* (as in GHWZ), and instantiating it on argmax deciders **yields bimatrix Nash**: `dd_nash`, `cc_not_nash` axiom-free by `decide`.
- **T8** `interchange` — (g₁;h₁)⊗(g₂;h₂) = (g₁⊗g₂);(h₁⊗h₂): one `Quot.sound` (all four equilibrium conjuncts agree definitionally across bracketings).
- **T9** Copara and the **dual collapse pair**: Para-lax → indiscrete via the *initial* parameter; Copara-lax → plain functions via the *terminal* coparameter.
- **T10** Dialectica→Lens bridge: composition-preserving **by `rfl`**, faithful, *not full* (concrete witness) — all axiom-free.
- **T11** Three-regime port table (`choose`/`freeze`/`update`): absorption laws all `rfl`; `update_nontrivial` by `decide` — all axiom-free.
- **T12** Selection functions at the port (Escardó–Oliva↔GHWZ): `sel_le_argmax`; PD's selection equilibrium is definitional (`⟨rfl, rfl⟩`); binary product `prodSel` with `prodSel_attains`.
- **T13** Finite-horizon backward induction: `prodSelN` (n-fold product), optimality by induction on the horizon; `maj_pick` — the kernel *runs* a 3-level backward induction as a `rfl`.
- **T14** The weld: with a history-dependent decider (selection-SPE: play equals δ's pick at *every* history; "best response" under `Attains` via T12), sequential game composition definitionally produces the backward-induction pair; `bi_play` — composite play at the BI profile **is** `prodSel`, by `rfl`; `eqm_play_prodSel` — every equilibrium plays that outcome (one funext).
- **T15** `residual_not_invariant` — the residual *type* is not an invariant of the morphism (two representatives, one slide apart, `PUnit` vs `Bool`). Consensus reading (functorial, latency-shape only): committed log = the morphism; Raft = checkpoint the ordering forward, EPaxos = rematerialize it backward; **the coend forgets round trips**.
- **T16** `glue_iff_agree` — two-quorum value-sections glue **iff** they agree on the overlap (axiom-free; constructive side condition `[DecidablePred P₁]`). Protocol names on the directions: (⇐) fast-path soundness, (⇒) safety. For value-valued sections pairwise agreement is the whole condition — no higher obstruction.

**Tambara.lean** — `opticEquivProf`: the **Boisseau–Gibbons "Yoneda" form of the
profunctor representation theorem** over Type: for each boundary (A,A′,B,B′), a
bijection Optic ≅ ProfRep, quantifying over `Type u → Type u → Type (u+1)`-valued
Tambara modules (the universe bump is forced by the representable
`P₁ X Y := Optic X Y B B′`; small-valued modules are not literally in the
quantification range). Both
roundtrips proven; descent lemma `toProfAct_slide` axiom-free. Naturality of
the bijection in the boundary and functoriality of `toProf` are *not* stated —
Pastro–Street's full-strength statement is that much larger.

**DeltaLens.lean** — the category of delta lenses (Clarke) with the transport
discipline (`comp_eqToHom_eq_iff`), and `deltaCodiscreteEquivVWB`: for each
(X,Y), a bijection between delta lenses on codiscrete categories and
very-well-behaved lenses, both roundtrips `rfl` — the three VWB laws *are* the
three cofunctor-lift laws. (Compatibility of the bijection with composition is
not separately stated.) The whole file has an empty axiom profile.

**PolyComonoid.lean** — `comonoidEquivCatOut`: the **fixed-carrier structure
bijection** Comonoid p ≅ CatOut p (Ahman–Uustalu's dictionary), plus
CatOut p ≅ FibCat p and an object-level repackaging into `SmallCat`
(`Comonoid.toSmallCat`, axiom-free; `toSmallCat_Hom` — hom-sets are the
cod-fibres — by `rfl`). *Not* the full "directed containers ≃ small categories"
categorical equivalence: no morphism level, no essential surjectivity.

**ParaOptic.agda** — the setoid presentation: the `Slide`-respect lemma and the
left-inverse collapse in one `Slide` step (the right inverse is definitional in
the quotient formulation and has no setoid analogue stated); T2b as a 2-step
span glued *pointwise* (no funext in `--safe` Agda — an honest semantics
divergence, not a port). Relations are proof-relevant `Set₁`-valued, vs Lean's
`Prop` — statement-level identical, referee-verified.

**ParaOptic.dfy** — VWB lens algebra (`ComposeVWB`), T11 absorption laws with
**empty lemma bodies** (SMT beta-reduction = Lean's `rfl`: definitional in two
independent paradigms), PD Nash in the same frozen-opponent tensor shape as the
Lean `tensorRep` (referee-checked, not the weaker "best-respond to outcome").

**SwiftDiff.lean** — Swift autodiff VJP ≃ Lens by `rfl`. Bracketed finding:
T1–T10 are **silent** on `@transpose` — `no_transpose` + `unconstrained`
delimit the silence; reverse-mode is *structure*, not a property the campaign's
theorems constrain. The silence is shipped as a finding, not hidden as a gap.

Cold re-verification 2026-08-10: 5×Lean exit 0 (4.28.0), Agda `--safe
--without-K` exit 0 (2.8.0), Dafny 10 verified / 0 errors (4.11).

## What the audits killed (kept on the record)

- **GF(3) trit arithmetic on optic legs** — numerology. The wire grading is
  ℤ/2 variance from C × C^op; the residual's "0" is an existential *binder*,
  not a group element; no mod-3 composition law exists. Survivor: the T11
  three-regime port table (which needs a discard, hence semicartesian bases).
- **"The optimizer must be deterministic" as a theorem** — it is a *choice*
  (restricting 2-cells to the deterministic wide subcategory).
- **"Optic = Copara∘Para as a pseudomonad distributive law"** — folklore;
  the hom-wise gluing (coend = π₀ of the PreOptic sliding category) is the
  theorem-level statement.
- **In-run "H¹" for straight orchestration diagrams** — observed disagreement
  is a coboundary on any shape; genuine H¹ needs torsor structure.

## Provenance

Session 2026-07-02→06 (`/loop`, ultracode). Conceptual frame fixed by a
judge-panel workflow + adversarial precision audit (41 claims: 0 wrong).
Prover/semantics gaps established by a 5-agent survey (181 verified fetches);
**"first in any prover" claims are provenance from that survey, not properties
of the files.** Heavy files landed by a staged-delegate protocol (its
monolithic predecessor died on the 64k output cap; the failure is part of the
record). Statement-fidelity validated by a second 5-auditor fleet
(0 critical / 0 major / 3 minor / 13 notes; the minors were documentation
drift and are fixed in this README). Every artifact independently re-verified
cold by the orchestrator.
