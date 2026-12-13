# Drinfeld shtukas in Lean 4 / Mathlib

A formalization of **Drinfeld shtukas** in Lean 4 with Mathlib. It goes from the matrix
picture, through modules, the projective line and affine curves, to Drinfeld's
sheaf-theoretic definition on `X ×_{𝔽_q} S`. It also builds the Frobenius instead of
assuming it, and proves the first, affine, step of the comparison between the glued
(module) definition and the sheaf definition.

Everything builds with **no `sorry`**. Every theorem depends only on Lean's standard
axioms (`propext`, `Quot.sound`, and `Classical.choice` where needed). The `#print axioms`
lines in the source show this when you build.

---

## What a shtuka is

Fix a finite field `𝔽_q`, a smooth, proper, geometrically connected curve `X` over `𝔽_q`,
and a base scheme `S` over `𝔽_q`. Let `τ = id_X × Frob_S` on `X ×_{𝔽_q} S`.

A **rank-`r` Drinfeld shtuka** over `S` is

```
        j            t
  E ─────────▶ E' ◀───────── τ*E
```

where

- `E`, `E'` are rank-`r` vector bundles on `X ×_{𝔽_q} S`;
- `j` and `t` are injective;
- `coker j` is a line bundle on the graph of a point `pole : S → X`, and `coker t` is a line
  bundle on the graph of a point `zero : S → X`;
- the two legs (`zero` and `pole`) are disjoint.

Shtukas are the objects at the heart of Drinfeld's proof of the Langlands correspondence
for `GL₂` over function fields, and of L. Lafforgue's proof for `GLₙ`.

In Lean this is `Shtuka.Scheme.SchemeShtuka` (Part III). With `τ` built from the absolute
Frobenius it is `DrinfeldSchemeShtuka`; over an affine base `Spec R`, with the Frobenius
constructed, it is `AffineDrinfeldShtuka` (Part V).

---

## Repository layout

There are two ways to read the code. They contain the same code.

| Path | What it is |
|---|---|
| `DrinfeldShtukaOneFile.lean` | **The whole development in one file** (about 2,500 lines). This is the version that was compiled and checked. |
| `DrinfeldShtuka.lean` | Root of the modular library. It imports the six modules below. |
| `DrinfeldShtuka/MatrixModel.lean` | Part I: the matrix model |
| `DrinfeldShtuka/Module.lean` | Part II: the module model, ℙ¹, curves, glued shtukas |
| `DrinfeldShtuka/Scheme.lean` | Part III: Drinfeld's sheaf-theoretic definition |
| `DrinfeldShtuka/P1Example.lean` | Part IV: free base change, matrix morphisms, an explicit rank-2 shtuka on ℙ¹ |
| `DrinfeldShtuka/FrobeniusCategory.lean` | Part V: the Frobenius, constructed; the category of shtukas over `S` |
| `DrinfeldShtuka/Affine.lean` | Part VI: affine step of `GluedShtuka ↔ SchemeShtuka` |
| `ROADMAP.md` | Open work as forkable tasks, with dependencies and sizes |
| `CONTRIBUTING.md` | Rules and workflow for contributors |
| `prompts/`, `PROMPTS.md` | One paste-ready AI prompt per open task |
| `.github/workflows/build.yml` | CI: builds both the one-file version and the modular library on every push |

Each module imports only the one before it: Part I, then II, III, IV, V, VI.

---

## Contents, part by part

### Part I. Matrix model (`namespace Shtuka`)
Over `R[t]`, with `τ` acting as Frobenius on the coefficients:
- `EffAMotive` (one leg), `TwoLegShtuka` (Drinfeld's `E →j E' ←t τ*E`);
- **minuscule** condition: `det = unit · leg`, plus a rank-1 cokernel condition stated with
  the adjugate;
- morphisms, isomorphisms (`refl`, `symm`, `trans`), gauge equivalence, base change;
- `IsFrobenius`: `σ` is the `q`-power map with `q = pⁿ`, in characteristic `p`;
- examples: rank-1 shtukas, the Carlitz motive, rank-2 Drinfeld-module motives (companion
  matrix), and a concrete example over `𝔽₂[θ]`.

### Part II. Module model (`namespace Shtuka.Mod`)
- Finite projective modules of constant rank `r` replace matrices.
- `t` is semilinear. Its linearization `tLin : τ*E ⟶ E'` comes from the adjunction
  `extendScalars ⊣ restrictScalars`.
- `IsShtuka`: injectivity, and cokernels that are line bundles on the legs.
- The free model `ofMatrices` is proved to satisfy every condition. The base-change
  isomorphism `τ*(A^r) ≅ A^r` is built from the adjunction, not by induction on tensors.
- `𝔽_q`-structure: `IsQFrobenius`, `frobAlgHom`.
- **ℙ¹**: two charts `R[t]`, `R[s]` with overlap `R[t, t⁻¹]`, Frobenius on the overlap
  (`frobL`), and gluing.
- Smooth affine curves, and legs given by ideals (`IsShtukaAt`).
- `GluedShtuka`: shtukas on any curve over any separated base, given by an affine cover and
  a cocycle.

### Part III. Drinfeld's definition on schemes (`namespace Shtuka.Scheme`)
- `X ⟶ Spec 𝔽_q` is proper (`IsProper`), smooth of relative dimension 1
  (`SmoothOfRelativeDimension 1`), and geometrically connected (`IsGeomConnected`: `X`
  over the algebraic closure of `𝔽_q` is connected).
- `τ = id_X × F`, built with `pullback.map`.
- `IsVectorBundle`: locally isomorphic to `𝒪^r` on an open cover.
- `SchemeShtuka`: Mathlib's `Scheme.Modules` for `E` and `E'`; `j`, `t` monomorphisms;
  cokernels isomorphic to pushforwards of line bundles along the graphs of the legs; legs
  disjoint.

### Part IV. An explicit rank-2 shtuka on ℙ¹
- `extendScalarsFreeIso`: `f*(R^r) ≅ S^r` as an isomorphism of modules.
- Morphisms and isomorphisms given by intertwining matrices (`homOfMatrix`, `isoOfMatrix`).
- A companion-matrix shtuka on both charts of ℙ¹. Both charts are proved to be shtukas
  (`compS0_isShtuka`, `compSInf_isShtuka`), and the gluing identities on the overlap are
  proved (`comp_gluing_j`, `comp_gluing_t`).

### Part V. The Frobenius, constructed; the category of shtukas
- `qFrob`: `x ↦ x^q` on **any** `𝔽_q`-algebra, as a ring map. The identity
  `(x + y)^q = x^q + y^q` is proved from the characteristic (`add_pow_card`).
- `specFrob`: the Frobenius of `Spec R`, built from `qFrob` and proved to be a map over
  `𝔽_q`.
- `AffineDrinfeldShtuka`: shtukas over `Spec R` with **no Frobenius assumed**.
- `SchemeShtuka.Hom`, and a `Category` instance with identities, composition and the
  category laws.
- `ShtukaGroupoid`: the groupoid of shtukas over `S`, which is the moduli stack's value at
  `S`.

### Part VI. Glued ↔ sheaf: the affine step (`namespace Shtuka.Affine`)
- `modulesEquivQcoh`: on `Spec B`, `B`-modules are the same as quasi-coherent sheaves
  (Mathlib's `tildeEquiv`).
- `tildeFree`: the free module `B^r` gives the free sheaf `𝒪^r`.
- `tildeHomEquiv`, `tilde_map_injective`: maps of sheaves `M̃ ⟶ Ñ` are exactly maps of
  modules `M ⟶ N`.
- **Base change**: `pullbackTildeIso`, `pullbackTilde`, i.e. `Spec(φ)* M̃ ≅ (S ⊗_R M)~`.
  The proof: both sides are left adjoint to "global sections of the pushforward", so
  `Adjunction.leftAdjointUniq` identifies them. This is the step that makes the module
  `τ*` and the sheaf `τ*` agree.
- `toSpec`: module shtuka data on `Spec B` becomes sheaf shtuka data. `j` and `t` can be
  recovered from it (`toSpec_j`, `toSpec_t_eq`, `toSpec_tLin`).
- **Sheaf → chart** (`chartModule`, `chartIso`, `chartSections`, `chartMap`): restricting
  a sheaf to an affine chart `ι : Spec B ↪ Y` gives a `B`-module, and a quasi-coherent sheaf
  is the tilde of that module on the chart.
- **`τ` on a chart** (`chartTauIso`, `chartTauTilde`): on a chart that `τ` maps into itself,
  restricting commutes with `τ*`.
- **Module shtuka data from a sheaf shtuka** (`chartJ`, `chartT`, `chartData`,
  `chartData_tLin`): `j` and `t` become module maps on each chart.
- **Cokernels** (`restrictCokernelIso`, `tildeCokernelIso`, `chartCokerIso`): `coker j` on
  a chart is the tilde of the cokernel of the module map.
- **Injectivity** (`injective_of_mono_tilde`, `chartJ_injective`, `chartT_injective`): `j`
  or `t` mono on a chart makes the module map injective.

---

## What is new here

As far as we could find, no Drinfeld shtuka had been formalized in any proof assistant
before this. Searches found related work, but nothing on shtukas:

- Drinfeld **modules** have been studied in Lean (work by María Inés de Frutos-Fernández and
  others) and are implemented in SageMath. A Drinfeld module is the rank-`r`, one-leg special
  case, which in our code is the `EffAMotive` and companion-matrix examples.
- Recent "absolute shtuka" announcements come with Lean files that only *state* results,
  using `sorry`, and do not define shtukas in Mathlib's language.

The new pieces in this repository:

1. **Drinfeld's definition, in full, on Mathlib schemes** (`SchemeShtuka`). It uses actual
   sheaves of modules on `X ×_{𝔽_q} S`, the twist `τ = id × Frob`, the cokernel condition
   on the graphs of the legs, and a proper, smooth, geometrically connected curve.
2. **A single development connecting every standard model**: matrices, modules, ℙ¹ charts,
   affine curves, glued covers, and sheaves.
3. **The base Frobenius built, not assumed**: `qFrob` and `specFrob`, with the
   characteristic-`p` identity proved.
4. **A fully proved explicit example**: a rank-2 shtuka on ℙ¹ with both charts and the
   gluing checked.
5. **The affine half of "glued = sheaf"**, including compatibility with `τ*`
   (`pullbackTildeIso`).
6. **The category and groupoid of shtukas over `S`**.

## Why this was hard (and likely why it hadn't been done)

- **The foundations only arrived recently.** Shtukas are statements about sheaves of
  modules on products of schemes, twisted by Frobenius. Mathlib gained sheaves of modules on
  schemes (`Scheme.Modules`), pullback and pushforward with their adjunction, and the
  equivalence between modules and quasi-coherent sheaves on `Spec R` (`tildeEquiv`) only
  recently. Without them, the definition cannot even be stated faithfully.
- **Frobenius twists are awkward to formalize.** The map `t` lives on `τ*E`, a pullback
  along a map that is not over `S`. Making the semilinear version, the linearized version
  and the sheaf version agree needs the base-change adjunctions to line up exactly. That is
  Part II's `twistFwd`/`twistBwd` and Part VI's `pullbackTildeIso`.
- **The cokernel condition is geometric.** "A line bundle supported on the graph of a leg"
  involves the graph `S → X ×_{𝔽_q} S` as a closed immersion, pushforward along it, and
  cokernels in `Scheme.Modules`. At the module level it becomes an annihilator condition
  plus local cyclicity.
- **The community's focus was elsewhere.** Formalization in arithmetic geometry has
  concentrated on the number-field side (perfectoid spaces, Fermat's Last Theorem) and on
  Drinfeld *modules*. The function-field Langlands machinery built on shtukas sits on top
  of these foundations and had not been started.

## What is *not* done yet

- **`GluedShtuka ↔ SchemeShtuka`, the rest.** The sheaf → glued direction is about 40%
  done (Part VI). The glued → sheaf direction needs Zariski gluing of sheaves of modules,
  which Mathlib does not have yet. See ROADMAP.md, tracks A and B.
- **The Frobenius of a general `S`.** For non-affine `S` it is still an input
  (`AbsFrob`). For `S = Spec R` it is constructed (Part V).
- **Pullback of shtukas along `S' → S`, and the moduli stack itself.** Mathlib has no
  algebraic stacks. The groupoid over each `S` is done.
- **Lafforgue's Langlands correspondence.** This is far beyond the present foundations.

## Roadmap and contributing

The open work is broken into forkable tasks in **[ROADMAP.md](ROADMAP.md)**. Each task says
what to prove, where it goes, what it depends on, and which Mathlib API is likely to help.
Tasks A1, A3, B1 and C1 can start in parallel. See **[CONTRIBUTING.md](CONTRIBUTING.md)**
for the rules (no `sorry`, clean builds, both versions kept in sync).

Every open task also has a ready-to-paste prompt for an AI coding agent: one per task in
[`prompts/`](prompts/README.md), or all of them together in [PROMPTS.md](PROMPTS.md).

---

## How this was built

The development went in stages:

1. A matrix model over `R[t]`, then tightened: `IsFrobenius` with `q = pⁿ`, the minuscule
   condition with a rank-1 cokernel, isomorphisms, base change, and the one-leg case
   renamed `EffAMotive`.
2. A module version with semilinear `t` and its linearization.
3. ℙ¹ with Laurent-polynomial charts, Frobenius on the overlap, and gluing; then smooth
   affine curves and glued shtukas over any separated base.
4. Drinfeld's sheaf-theoretic definition on Mathlib schemes, with geometric
   connectedness.
5. An explicit rank-2 shtuka on ℙ¹, proved on both charts and on the overlap.
6. The Frobenius of an affine base, constructed; the category of shtukas.
7. The affine step of the glued/sheaf comparison, using Mathlib's `tilde` construction
   and a left-adjoint-uniqueness argument for base change.
8. The restriction direction, sheaf → chart: module data, `τ` on charts, cokernels and
   injectivity.

Every stage was compiled against current Mathlib, and every error and warning was fixed
until the build was clean.

---

## Building

You need [`elan`](https://github.com/leanprover/elan). Then:

```bash
# use the same Lean version as Mathlib master
curl -fsSL https://raw.githubusercontent.com/leanprover-community/mathlib4/master/lean-toolchain -o lean-toolchain
lake update
lake exe cache get      # download prebuilt Mathlib
lake build
```

`lake build` compiles both `DrinfeldShtukaOneFile` and the modular `DrinfeldShtuka`
library. The `#print axioms` lines report the axioms each main result uses.

To try a single file without installing anything, paste `DrinfeldShtukaOneFile.lean` into
the Lean 4 web editor (https://live.lean-lang.org), which ships with Mathlib.

> Note: `DrinfeldShtukaOneFile.lean` is the version that was compiled and checked. The
> modular files are the same code, split along part boundaries, with an `import` of the
> previous part added at the top of each. CI builds both.

## References

- V. G. Drinfeld, *Commutative subrings of certain noncommutative rings*, Funct. Anal. Appl.
  11 (1977); *Varieties of modules of F-sheaves*, Funct. Anal. Appl. 21 (1987).
- L. Lafforgue, *Chtoucas de Drinfeld et correspondance de Langlands*, Invent. Math. 147
  (2002).
- V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands
  globale*, J. Amer. Math. Soc. 31 (2018).
- The Stacks Project, Tag 03SM (absolute Frobenius).
- Mathlib: `Mathlib.AlgebraicGeometry.Modules.Tilde`, `Mathlib.AlgebraicGeometry.Modules.Sheaf`.

## License

Apache 2.0, the same license as Mathlib. See `LICENSE`.
