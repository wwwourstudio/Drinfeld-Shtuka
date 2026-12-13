# Roadmap

This file lists the open work, broken into tasks that can be forked and worked on
separately. Each task says what to prove, where it goes, what it depends on, which Mathlib
API is likely to help, and a rough size.

**The main goal is `GluedShtuka ≃ SchemeShtuka`.** This is the proof that Drinfeld's
sheaf-theoretic definition (Part III) agrees with the chart-based glued definition
(Part II). After that come the moduli stack and the steps toward Lafforgue.

Each task has a paste-ready AI prompt in `prompts/<task>.md` (all together in `PROMPTS.md`).

Status legend: ✅ done and building clean · 🟡 partly done · ⬜ not started

---

## Where things stand

| Area | Status |
|---|---|
| Parts I–V (matrix and module models, ℙ¹, sheaf definition, Frobenius, category) | ✅ |
| Part VI: modules ↔ quasi-coherent sheaves on an affine chart | ✅ |
| Part VI: base change `Spec(φ)* M̃ ≅ (S ⊗_R M)~` | ✅ |
| Part VI: sheaf shtuka → module data `(E, E', j, t)` on a `τ`-stable chart | ✅ |
| Part VI: cokernels and injectivity carried to charts | ✅ (see task A1) |
| Direction **sheaf → glued** | 🟡 about 40% |
| Direction **glued → sheaf** | ⬜ |
| Moduli stack | ⬜ |

Every result in `DrinfeldShtukaOneFile.lean` builds with no `sorry`, using only the standard
axioms.

---

## Track A: sheaf → glued (restriction to charts)

These tasks finish the direction `SchemeShtuka → GluedShtuka`. It needs no gluing.

### A1. Restricting to a chart keeps monomorphisms ⬜
*Size: 30–80 lines. Depends on: nothing. File: `DrinfeldShtuka/Affine.lean`, after
`ChartMono`.*

Prove:
```lean
instance (ι : Spec B ⟶ Y) [IsOpenImmersion ι] :
    (Scheme.Modules.restrictFunctor ι).PreservesMonomorphisms
```
This removes the `[Mono ((restrictFunctor ι).map j)]` hypotheses from `chartJ_injective`
and `chartT_injective`.

Hints:
- `restrictFunctorIsoPullback ι : restrictFunctor ι ≅ pullback ι`.
- Restriction along an open immersion takes sections over `ι(V)`, so it is exact. One
  route: monomorphisms of sheaves of modules are monomorphisms of the underlying presheaves,
  i.e. injective on sections, and restriction is precomposition on opens.
- Another route: build the left adjoint `ι_!` (extension by zero), which makes `restrictFunctor` a right
  adjoint. That is more work but reusable.

### A2. Cokernel on a leg ↔ `IsLineOn` on the chart ⬜
*Size: 150–300. Depends on: A1 (optional). File: `Affine.lean`.*

`SchemeShtuka.coker_j` says `cokernel j ≅ (graph pole)_* L` with `L` a line bundle on `S`.
Part II's `IsShtuka.coker_j` says `IsLineOn (E' ⧸ range j) pole`. Prove that they match on
a chart:
1. `chartCokerIso` (done) identifies `coker j` on the chart with `(coker chartJ)~`.
2. Show that the pushforward of a line bundle along the graph of `pole`, restricted to the
   chart, is the tilde of a module killed exactly by the leg ideal and locally cyclic.
3. Use `tildeEquiv` to transfer the isomorphism to modules.

Hints: `isIso_fromTildeΓ_pushforward`, and `IsShtukaAt` (Part II, legs as ideals) is the right
module-side target.

### A3. Vector bundles are quasi-coherent, and the rank carries over ⬜
*Size: 150–300. Depends on: nothing. File: new section in `Affine.lean`, or a new
`DrinfeldShtuka/VectorBundle.lean`.*

Prove:
```lean
theorem isIso_fromTildeΓ_of_isVectorBundle ... -- on each affine chart
theorem isLocallyFreeOfRank_chartModule ...    -- rank r on the chart
```
Hints:
- `tildeFinsupp ι : tilde (ι →₀ R) ≅ SheafOfModules.free ι`, so free sheaves are tildes.
- `isQuasicoherent_iff_isIso_fromTildeΓ`,
  `Scheme.Modules.isQuasicoherent_restrictFunctor`.
- Quasi-coherence is local: Mathlib has `Scheme.Modules.exists_affineOpenCover_presentation`
  and `presentationRestrict`.
- The rank uses `Module.finrank` after localization, as in `IsLocallyFreeOfRank`.

### A4. Package the chart data as a `GluedShtuka` ⬜
*Size: 150–300. Depends on: A1–A3. File: new `DrinfeldShtuka/Comparison.lean`.*

`GluedShtuka` (Part II) uses a **ring-level** cover (`FrobCover`: rings, overlap rings and
Frobenius maps). The work:
1. From an affine open cover of `X ×_{𝔽_q} S` by `τ`-stable charts `Spec B_i`, build a
   `FrobCover`, with overlaps as rings of `Spec B_i ∩ Spec B_j` (affine when the base is
   separated).
2. Use `chartData` (done) on each chart, and check that the chart data agree on overlaps,
   which gives the cocycle.
3. Define `SchemeShtuka.toGlued`.

Note: products `U ×_{𝔽_q} V` of affine opens `U ⊆ X`, `V ⊆ S` are `τ`-stable affine charts.
`τ = id_X × Frob_S`, and `Frob_S` is the identity on the points of `S`, so it maps `V` into
itself. (A general open set of `X ×_{𝔽_q} S` need not be `τ`-stable: the partial Frobenius
can move points.)

---

## Track B: glued → sheaf (Zariski descent)

### B1. Gluing sheaves of modules along an open cover ⬜ (the main foundation)
*Size: 500–1,000. Depends on: nothing. File: new `DrinfeldShtuka/Descent.lean`. This is
general and worth upstreaming to Mathlib.*

Given a scheme `Y`, an open cover `U : ι → Y.Opens`, sheaves `M i : (U i).Modules`, isos
`φ i j` between their restrictions to `U i ⊓ U j`, and the cocycle condition on triple
overlaps:
1. Define the glued presheaf: sections over `V` are the families
   `s i ∈ M i (V ⊓ U i)` that agree under `φ` on overlaps. As a limit, it is an equalizer of
   products.
2. Prove the sheaf condition. The sheaf property of each `M i` gives it.
3. Make it an `𝒪_Y`-module.
4. Prove that its restriction to `U i` is isomorphic to `M i`, compatibly with `φ`.
5. Glue morphisms: compatible morphisms on the pieces glue uniquely.

Hints:
- Mathlib glues **schemes** and **morphisms of schemes** (`Scheme.GlueData`,
  `Scheme.Cover.glueMorphisms`), but not sheaves of modules.
- `Scheme.GlueData.sheafValGluedMk` (in `GluingOneHypercover`) glues sections of sheaves of
  types and may be a useful model.
- An alternative is to prove that `Scheme.Modules` forms a stack for the Zariski topology,
  using Mathlib's descent and pseudofunctor API (`Scheme.Modules.pseudofunctor`).

### B2. Glued → sheaf shtuka ⬜
*Size: 150–250. Depends on: B1, A3 (for the vector-bundle condition). File:
`Comparison.lean`.*

From a `GluedShtuka`, glue `E` and `E'` (using `tilde` on each chart and the gluing
isomorphisms), then glue `j` and `t`. `t` needs `chartTauIso` (done) to see `τ*` on each chart.
Then prove the `SchemeShtuka` conditions from the chart conditions, which is the reverse
of A1–A3.

### B3. The equivalence ⬜
*Size: 100–200. Depends on: A4, B2.*

```lean
def gluedSchemeEquiv : GluedShtukaCat ... ≌ SchemeShtuka ... 
```
Use `SchemeShtuka.category` (Part V). Define the matching category on `GluedShtuka`, then
build the unit and counit from B1's "restriction of the glued sheaf ≅ the original piece".

---

## Track C: Frobenius and functoriality

### C1. Frobenius of a general `S` ⬜
*Size: 150–300.* Build `AbsFrob` for any `𝔽_q`-scheme: the identity on points, and
`x ↦ x^q` on sections. `qFrob` (Part V) is natural in ring maps, so the affine Frobenii glue
with `Scheme.Cover.glueMorphisms`. The real work is proving `pow` on every open set.

### C2. Pullback of shtukas along `S' → S` ⬜
*Size: 200–400.* Needs `Frob_S ∘ f = f ∘ Frob_{S'}`, which follows from C1 by naturality, and
`Scheme.Modules.pullbackComp`. Start with affine bases `Spec R' → Spec R`, where everything
is explicit through `pullbackTildeIso`.

### C3. The moduli prestack ⬜
*Size: 150–300. Depends on: C2.* The functor sending `S` to `ShtukaGroupoid` (Part V), as a
pseudofunctor `(Sch/𝔽_q)ᵒᵖ ⥤ Groupoid`. Stating that it is an algebraic stack needs stacks
in Mathlib, which do not exist yet.

---

## Track D: examples and sanity checks

- **D1** ⬜ Glue the explicit rank-2 shtuka on ℙ¹ (Part IV) into a `SchemeShtuka` on
  `ℙ¹ × Spec R`, using B2.
- **D2** ⬜ Rank-1 shtukas ↔ line bundles with `L ≅ τ*L(zero − pole)`, at the sheaf level.
- **D3** ⬜ Drinfeld modules give shtukas (a sheaf version of the companion-matrix examples).

---

## Dependency graph

```
A1 ─┐
A2 ─┼─▶ A4 ─┐
A3 ─┘       ├─▶ B3  (GluedShtuka ≃ SchemeShtuka)
B1 ─▶ B2 ───┘
C1 ─▶ C2 ─▶ C3
B2 ─▶ D1
```
A1, A3, B1 and C1 can start in parallel today.

---

## Rough size

| Track | Lines |
|---|---|
| A (sheaf → glued) | 480–980 |
| B (glued → sheaf, equivalence) | 750–1,450 |
| C (Frobenius, functoriality) | 500–1,000 |
| D (examples) | 300–600 |

The comparison `GluedShtuka ≃ SchemeShtuka` (Tracks A and B) is roughly 1,200–2,400 lines.
