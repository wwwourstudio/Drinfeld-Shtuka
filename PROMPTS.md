# All task prompts

One prompt per open task. Copy everything inside a code block into your AI agent.

# Task A1: Restricting to a chart keeps monomorphisms

```text
You are working in the GitHub repo DrinfeldShtuka: a Lean 4 / Mathlib formalization of Drinfeld shtukas.
Read README.md and ROADMAP.md first. The code is in DrinfeldShtukaOneFile.lean (single file) and, identically, in DrinfeldShtuka/*.lean (modules MatrixModel, Module, Scheme, P1Example, FrobeniusCategory, Affine; each imports the previous one).

Rules (all mandatory):
- No sorry, admit, axiom, or native_decide. Every #print axioms must report only [propext, Classical.choice, Quot.sound].
- `lake build` must finish with zero errors and zero warnings. Run it after every change and fix everything it reports.
- Before using any Mathlib name, confirm it exists (search .lake/packages/mathlib or https://leanprover-community.github.io/mathlib4_docs/). Mathlib renames often.
- Make the same change in DrinfeldShtukaOneFile.lean and in the matching DrinfeldShtuka/*.lean module.
- Give every new def and main theorem a docstring. Add `#print axioms` for each main theorem.
- When done, update the task's status in ROADMAP.md to ✅ and add a one-line entry to the README part summary.
- If you cannot finish without sorry, stop, leave the file building clean, and write what blocks you in ROADMAP.md under the task.

Setup (if not done):
  curl -fsSL https://raw.githubusercontent.com/leanprover-community/mathlib4/master/lean-toolchain -o lean-toolchain
  lake update && lake exe cache get && lake build

TASK A1: Restricting to a chart keeps monomorphisms
Depends on: Nothing
Where: DrinfeldShtuka/Affine.lean, new section after `ChartMono`

Prove that restriction of sheaves of modules along an open immersion preserves monomorphisms:

  instance {Y : Scheme.{u}} {B : CommRingCat.{u}} (ι : Spec B ⟶ Y) [IsOpenImmersion ι] :
      (Scheme.Modules.restrictFunctor ι).PreservesMonomorphisms

(If more convenient, prove it for any open immersion f : X ⟶ Y.)
Then remove the `[Mono ((Scheme.Modules.restrictFunctor ι).map j)]` and `[Mono (... .map t)]` hypotheses from `chartJ_injective` and `chartT_injective`, replacing them with `[Mono j]` / `[Mono t]`.

Hints:
- `Scheme.Modules.restrictFunctorIsoPullback ι : restrictFunctor ι ≅ pullback ι`.
- Restriction along an open immersion takes sections over ι(V); a mono of sheaves of modules is injective on sections (go through the underlying presheaf of modules / `SheafOfModules.toPresheaf`, which is a right adjoint, so preserves and, being faithful, reflects monos).
- Alternative: show restrictFunctor preserves finite limits (kernels), since it is computed sectionwise.
```

---

# Task A2: Cokernel on a leg ↔ IsLineOn on the chart

```text
You are working in the GitHub repo DrinfeldShtuka: a Lean 4 / Mathlib formalization of Drinfeld shtukas.
Read README.md and ROADMAP.md first. The code is in DrinfeldShtukaOneFile.lean (single file) and, identically, in DrinfeldShtuka/*.lean (modules MatrixModel, Module, Scheme, P1Example, FrobeniusCategory, Affine; each imports the previous one).

Rules (all mandatory):
- No sorry, admit, axiom, or native_decide. Every #print axioms must report only [propext, Classical.choice, Quot.sound].
- `lake build` must finish with zero errors and zero warnings. Run it after every change and fix everything it reports.
- Before using any Mathlib name, confirm it exists (search .lake/packages/mathlib or https://leanprover-community.github.io/mathlib4_docs/). Mathlib renames often.
- Make the same change in DrinfeldShtukaOneFile.lean and in the matching DrinfeldShtuka/*.lean module.
- Give every new def and main theorem a docstring. Add `#print axioms` for each main theorem.
- When done, update the task's status in ROADMAP.md to ✅ and add a one-line entry to the README part summary.
- If you cannot finish without sorry, stop, leave the file building clean, and write what blocks you in ROADMAP.md under the task.

Setup (if not done):
  curl -fsSL https://raw.githubusercontent.com/leanprover-community/mathlib4/master/lean-toolchain -o lean-toolchain
  lake update && lake exe cache get && lake build

TASK A2: Cokernel on a leg ↔ IsLineOn on the chart
Depends on: A1 optional
Where: DrinfeldShtuka/Affine.lean, new section `ChartLeg`

Connect the sheaf-level leg condition of `SchemeShtuka` (Part III):
  coker_j : ∃ L : S.Modules, IsVectorBundle L 1 ∧ Nonempty (cokernel j ≅ (Scheme.Modules.pushforward (graph pole pole_over)).obj L)
to the module-level condition of Part II:
  IsLineOnIdeal (E' ⧸ LinearMap.range j) (legIdeal)   (see `ShtukaData.IsShtukaAt`)
on an affine chart ι : Spec B ↪ X ×_𝔽q S of the form U ×_𝔽q V (U ⊆ X, V ⊆ S affine opens).

Steps:
1. Already done: `chartCokerIso ι eE eE' j : (restrictFunctor ι).obj (cokernel j) ≅ tilde (cokernel (chartJ ι eE eE' j))`.
2. Show the pushforward of a line bundle L along the graph of `pole`, restricted to the chart, is the tilde of a B-module Q with annihilator exactly the ideal of the graph (the leg ideal) and locally cyclic.
3. Use `tildeEquiv` / `tildeHomEquiv` to turn the sheaf iso into a module iso `cokernel (chartJ …) ≅ Q`, and conclude `IsLineOnIdeal`.
4. Do the same for t with `chartT` and the zero leg.
Hints: `isIso_fromTildeΓ_pushforward`, `pushforwardCompModulesSpecToSheafIso`, closed immersions in Mathlib (`IsClosedImmersion`), the graph is `pullback.lift x (𝟙 S) _` (see `graph` in Part III).
Deliver at least the j-direction (sheaf → module); the converse is optional.
```

---

# Task A3: Vector bundles are quasi-coherent; rank carries over

```text
You are working in the GitHub repo DrinfeldShtuka: a Lean 4 / Mathlib formalization of Drinfeld shtukas.
Read README.md and ROADMAP.md first. The code is in DrinfeldShtukaOneFile.lean (single file) and, identically, in DrinfeldShtuka/*.lean (modules MatrixModel, Module, Scheme, P1Example, FrobeniusCategory, Affine; each imports the previous one).

Rules (all mandatory):
- No sorry, admit, axiom, or native_decide. Every #print axioms must report only [propext, Classical.choice, Quot.sound].
- `lake build` must finish with zero errors and zero warnings. Run it after every change and fix everything it reports.
- Before using any Mathlib name, confirm it exists (search .lake/packages/mathlib or https://leanprover-community.github.io/mathlib4_docs/). Mathlib renames often.
- Make the same change in DrinfeldShtukaOneFile.lean and in the matching DrinfeldShtuka/*.lean module.
- Give every new def and main theorem a docstring. Add `#print axioms` for each main theorem.
- When done, update the task's status in ROADMAP.md to ✅ and add a one-line entry to the README part summary.
- If you cannot finish without sorry, stop, leave the file building clean, and write what blocks you in ROADMAP.md under the task.

Setup (if not done):
  curl -fsSL https://raw.githubusercontent.com/leanprover-community/mathlib4/master/lean-toolchain -o lean-toolchain
  lake update && lake exe cache get && lake build

TASK A3: Vector bundles are quasi-coherent; rank carries over
Depends on: Nothing
Where: new module DrinfeldShtuka/VectorBundle.lean (import DrinfeldShtuka.Affine; add to DrinfeldShtuka.lean root) and append the same code to DrinfeldShtukaOneFile.lean

Part III defines
  IsVectorBundle (M : Y.Modules) (r : ℕ) : ∃ ι U, (⨆ i, U i) = ⊤ ∧ ∀ i, Nonempty ((Scheme.Modules.pullback (U i).ι).obj M ≅ SheafOfModules.free (ULift (Fin r)))
Prove:
1. `SheafOfModules.IsQuasicoherent M` (or, if that class is awkward with `Y.Modules` — it was in this repo — the equivalent: for every open immersion ι : Spec B ⟶ Y, `IsIso ((Scheme.Modules.restrictFunctor ι).obj M).fromTildeΓ`).
2. For such a chart, the chart module `chartModule ι M` satisfies `Shtuka.Mod.IsLocallyFreeOfRank B (chartModule ι M) r`.
Hints:
- `tildeFinsupp ι : tilde (ι →₀ R) ≅ SheafOfModules.free ι`, so free sheaves on Spec are tildes of free modules.
- `isQuasicoherent_iff_isIso_fromTildeΓ`, `Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent`, `Scheme.Modules.isQuasicoherent_restrictFunctor`, `Scheme.Modules.exists_affineOpenCover_presentation`, `presentationRestrict`.
- Quasi-coherence is local on an open cover.
- Rank: localize; `IsLocallyFreeOfRank` is finite + projective + finrank of every localization at a prime = r.
```

---

# Task A4: Package chart data as a GluedShtuka (SchemeShtuka → GluedShtuka)

```text
You are working in the GitHub repo DrinfeldShtuka: a Lean 4 / Mathlib formalization of Drinfeld shtukas.
Read README.md and ROADMAP.md first. The code is in DrinfeldShtukaOneFile.lean (single file) and, identically, in DrinfeldShtuka/*.lean (modules MatrixModel, Module, Scheme, P1Example, FrobeniusCategory, Affine; each imports the previous one).

Rules (all mandatory):
- No sorry, admit, axiom, or native_decide. Every #print axioms must report only [propext, Classical.choice, Quot.sound].
- `lake build` must finish with zero errors and zero warnings. Run it after every change and fix everything it reports.
- Before using any Mathlib name, confirm it exists (search .lake/packages/mathlib or https://leanprover-community.github.io/mathlib4_docs/). Mathlib renames often.
- Make the same change in DrinfeldShtukaOneFile.lean and in the matching DrinfeldShtuka/*.lean module.
- Give every new def and main theorem a docstring. Add `#print axioms` for each main theorem.
- When done, update the task's status in ROADMAP.md to ✅ and add a one-line entry to the README part summary.
- If you cannot finish without sorry, stop, leave the file building clean, and write what blocks you in ROADMAP.md under the task.

Setup (if not done):
  curl -fsSL https://raw.githubusercontent.com/leanprover-community/mathlib4/master/lean-toolchain -o lean-toolchain
  lake update && lake exe cache get && lake build

TASK A4: Package chart data as a GluedShtuka (SchemeShtuka → GluedShtuka)
Depends on: A1, A2, A3
Where: new module DrinfeldShtuka/Comparison.lean (import the last module; add to root) + same code in DrinfeldShtukaOneFile.lean

Define `SchemeShtuka.toGlued : SchemeShtuka sX sS F r → GluedShtuka …` (GluedShtuka and FrobCover are in Part II, section `Glued`; read them first — their covers are ring-level).
Steps:
1. From an affine open cover of X ×_𝔽q S by τ-stable charts Spec B_i (products U_a ×_𝔽q V_b of affine opens of X and S — the partial Frobenius id_X × Frob_S maps these into themselves; general opens are NOT τ-stable), build the ring-level FrobCover: rings B_i, overlap rings, the Frobenius τ_i on each B_i with Spec.map τ_i ≫ ι_i = ι_i ≫ τ.
2. On each chart use the existing `chartData ι τY τB h eE eE' j t` (Part VI) with eE, eE' from `chartIso` (needs A3 for the IsIso hypothesis).
3. Prove the chart data satisfy `IsShtukaAt` using `chartJ_injective`, `chartT_injective` (A1) and A2.
4. Prove the chart data agree on overlaps (the gluing isomorphisms and cocycle) — restriction is functorial: `Scheme.Modules.restrictFunctorComp`, `restrictFunctorCongr`.
If the FrobCover structure needs a small generalization to accept scheme charts, make it, keeping all existing Part II results building.
```

---

# Task B1: Gluing sheaves of modules along an open cover (Zariski descent)

```text
You are working in the GitHub repo DrinfeldShtuka: a Lean 4 / Mathlib formalization of Drinfeld shtukas.
Read README.md and ROADMAP.md first. The code is in DrinfeldShtukaOneFile.lean (single file) and, identically, in DrinfeldShtuka/*.lean (modules MatrixModel, Module, Scheme, P1Example, FrobeniusCategory, Affine; each imports the previous one).

Rules (all mandatory):
- No sorry, admit, axiom, or native_decide. Every #print axioms must report only [propext, Classical.choice, Quot.sound].
- `lake build` must finish with zero errors and zero warnings. Run it after every change and fix everything it reports.
- Before using any Mathlib name, confirm it exists (search .lake/packages/mathlib or https://leanprover-community.github.io/mathlib4_docs/). Mathlib renames often.
- Make the same change in DrinfeldShtukaOneFile.lean and in the matching DrinfeldShtuka/*.lean module.
- Give every new def and main theorem a docstring. Add `#print axioms` for each main theorem.
- When done, update the task's status in ROADMAP.md to ✅ and add a one-line entry to the README part summary.
- If you cannot finish without sorry, stop, leave the file building clean, and write what blocks you in ROADMAP.md under the task.

Setup (if not done):
  curl -fsSL https://raw.githubusercontent.com/leanprover-community/mathlib4/master/lean-toolchain -o lean-toolchain
  lake update && lake exe cache get && lake build

TASK B1: Gluing sheaves of modules along an open cover (Zariski descent)
Depends on: Nothing
Where: new module DrinfeldShtuka/Descent.lean (import DrinfeldShtuka.Affine is fine; it is general) + same code appended to DrinfeldShtukaOneFile.lean

Mathlib can glue schemes and morphisms of schemes but NOT sheaves of modules. Build it.
Input: Y : Scheme.{u}, an open cover U : ι → Y.Opens with ⨆ U = ⊤, M i : (U i).toScheme.Modules (or M i : Y.Modules supported data — choose the cleanest), isomorphisms φ i j between the restrictions of M i and M j to U i ⊓ U j, with φ i i = id and the cocycle φ j k ∘ φ i j = φ i k on triple overlaps.
Output:
1. `glue : Y.Modules` — sections over V are families s i ∈ M i (V ⊓ U i) compatible under φ on overlaps (an equalizer of products).
2. Proof of the sheaf condition (from the sheaf property of each M i).
3. The 𝒪_Y-module structure.
4. `glueRestrictIso i : (restriction of glue to U i) ≅ M i`, compatible with φ.
5. Gluing of morphisms: compatible morphisms on the pieces glue uniquely (existence + uniqueness).
Suggested structure: do it first for presheaves of modules on a topological space (TopCat.Presheaf / PresheafOfModules), then sheafify the statement.
Hints: `Scheme.GlueData`, `Scheme.Cover.glueMorphisms`, `Scheme.GlueData.sheafValGluedMk` (Mathlib/AlgebraicGeometry/GluingOneHypercover — glues sections of type-valued sheaves, a good model), `TopCat.Sheaf.existsUnique_gluing`, `Scheme.Modules.restrictFunctor`, `Scheme.Modules.pseudofunctor` (descent API alternative).
This is large; split into sub-lemmas, build after each, commit each building step. It is a good candidate for upstreaming to Mathlib.
```

---

# Task B2: GluedShtuka → SchemeShtuka

```text
You are working in the GitHub repo DrinfeldShtuka: a Lean 4 / Mathlib formalization of Drinfeld shtukas.
Read README.md and ROADMAP.md first. The code is in DrinfeldShtukaOneFile.lean (single file) and, identically, in DrinfeldShtuka/*.lean (modules MatrixModel, Module, Scheme, P1Example, FrobeniusCategory, Affine; each imports the previous one).

Rules (all mandatory):
- No sorry, admit, axiom, or native_decide. Every #print axioms must report only [propext, Classical.choice, Quot.sound].
- `lake build` must finish with zero errors and zero warnings. Run it after every change and fix everything it reports.
- Before using any Mathlib name, confirm it exists (search .lake/packages/mathlib or https://leanprover-community.github.io/mathlib4_docs/). Mathlib renames often.
- Make the same change in DrinfeldShtukaOneFile.lean and in the matching DrinfeldShtuka/*.lean module.
- Give every new def and main theorem a docstring. Add `#print axioms` for each main theorem.
- When done, update the task's status in ROADMAP.md to ✅ and add a one-line entry to the README part summary.
- If you cannot finish without sorry, stop, leave the file building clean, and write what blocks you in ROADMAP.md under the task.

Setup (if not done):
  curl -fsSL https://raw.githubusercontent.com/leanprover-community/mathlib4/master/lean-toolchain -o lean-toolchain
  lake update && lake exe cache get && lake build

TASK B2: GluedShtuka → SchemeShtuka
Depends on: B1, A3 (for the vector-bundle condition)
Where: DrinfeldShtuka/Comparison.lean + DrinfeldShtukaOneFile.lean

Define `GluedShtuka.toScheme : GluedShtuka … → SchemeShtuka sX sS F r`.
Steps:
1. For each chart, form tilde of the chart modules E_i, E'_i (`tilde`), and the gluing isos from the GluedShtuka cocycle via `tilde.map` / `tildeEquiv`.
2. Glue E and E' with B1's `glue`.
3. Glue j: on each chart `tilde.map j_i`; compatible by the GluedShtuka axioms; use B1's morphism gluing.
4. Glue t: on each chart compose `(chartTauTilde …)` / `pullbackTildeIso τ_i E_i` with `tilde.map (tLin_i)`; τ* commutes with restriction by `chartTauIso`.
5. Prove the SchemeShtuka conditions: vector bundle (tildeFree on each chart), Mono j, Mono t (tilde exact / injective chart maps), coker conditions (A2 in reverse), legs disjoint (from the GluedShtuka leg data).
```

---

# Task B3: The equivalence GluedShtuka ≃ SchemeShtuka

```text
You are working in the GitHub repo DrinfeldShtuka: a Lean 4 / Mathlib formalization of Drinfeld shtukas.
Read README.md and ROADMAP.md first. The code is in DrinfeldShtukaOneFile.lean (single file) and, identically, in DrinfeldShtuka/*.lean (modules MatrixModel, Module, Scheme, P1Example, FrobeniusCategory, Affine; each imports the previous one).

Rules (all mandatory):
- No sorry, admit, axiom, or native_decide. Every #print axioms must report only [propext, Classical.choice, Quot.sound].
- `lake build` must finish with zero errors and zero warnings. Run it after every change and fix everything it reports.
- Before using any Mathlib name, confirm it exists (search .lake/packages/mathlib or https://leanprover-community.github.io/mathlib4_docs/). Mathlib renames often.
- Make the same change in DrinfeldShtukaOneFile.lean and in the matching DrinfeldShtuka/*.lean module.
- Give every new def and main theorem a docstring. Add `#print axioms` for each main theorem.
- When done, update the task's status in ROADMAP.md to ✅ and add a one-line entry to the README part summary.
- If you cannot finish without sorry, stop, leave the file building clean, and write what blocks you in ROADMAP.md under the task.

Setup (if not done):
  curl -fsSL https://raw.githubusercontent.com/leanprover-community/mathlib4/master/lean-toolchain -o lean-toolchain
  lake update && lake exe cache get && lake build

TASK B3: The equivalence GluedShtuka ≃ SchemeShtuka
Depends on: A4, B2
Where: DrinfeldShtuka/Comparison.lean + DrinfeldShtukaOneFile.lean

Prove the two definitions agree as categories:
  def gluedSchemeEquiv : GluedShtukaCat … ≌ SchemeShtuka sX sS F r
Steps:
1. Define morphisms of GluedShtuka (chartwise morphisms compatible with gluing) and a Category instance (mirror `SchemeShtuka.category` in Part V).
2. Make toGlued (A4) and toScheme (B2) functors.
3. Unit: toGlued ∘ toScheme ≅ id, from `glueRestrictIso` (B1) and `tildeHomEquiv_symm_map`.
4. Counit: toScheme ∘ toGlued ≅ id, from B1's uniqueness of gluing and `chartIso`.
5. Use `CategoryTheory.Equivalence.mk` or show toScheme is fully faithful and essentially surjective.
Add `#print axioms gluedSchemeEquiv`. Update README: remove the "not done" item for the comparison.
```

---

# Task C1: Absolute Frobenius of a general 𝔽_q-scheme

```text
You are working in the GitHub repo DrinfeldShtuka: a Lean 4 / Mathlib formalization of Drinfeld shtukas.
Read README.md and ROADMAP.md first. The code is in DrinfeldShtukaOneFile.lean (single file) and, identically, in DrinfeldShtuka/*.lean (modules MatrixModel, Module, Scheme, P1Example, FrobeniusCategory, Affine; each imports the previous one).

Rules (all mandatory):
- No sorry, admit, axiom, or native_decide. Every #print axioms must report only [propext, Classical.choice, Quot.sound].
- `lake build` must finish with zero errors and zero warnings. Run it after every change and fix everything it reports.
- Before using any Mathlib name, confirm it exists (search .lake/packages/mathlib or https://leanprover-community.github.io/mathlib4_docs/). Mathlib renames often.
- Make the same change in DrinfeldShtukaOneFile.lean and in the matching DrinfeldShtuka/*.lean module.
- Give every new def and main theorem a docstring. Add `#print axioms` for each main theorem.
- When done, update the task's status in ROADMAP.md to ✅ and add a one-line entry to the README part summary.
- If you cannot finish without sorry, stop, leave the file building clean, and write what blocks you in ROADMAP.md under the task.

Setup (if not done):
  curl -fsSL https://raw.githubusercontent.com/leanprover-community/mathlib4/master/lean-toolchain -o lean-toolchain
  lake update && lake exe cache get && lake build

TASK C1: Absolute Frobenius of a general 𝔽_q-scheme
Depends on: Nothing
Where: DrinfeldShtuka/FrobeniusCategory.lean (Part V) + DrinfeldShtukaOneFile.lean

Construct `absFrob (S : Scheme.{u}) (sS : S ⟶ Spec (CommRingCat.of Fq)) : AbsFrob Fq S sS` for every 𝔽_q-scheme (AbsFrob is in Part III: fields frob, frob_over, le_preimage, pow).
Route A (gluing): on an affine open cover, use `specFrob` (Part V, built from `qFrob`). Prove `qFrob` is natural for ring maps (`qFrob_naturality : f.comp (qFrob Fq R) = (qFrob Fq R').comp f` for 𝔽_q-algebra maps) so the affine Frobenii agree on overlaps, then glue with `Scheme.Cover.glueMorphisms`.
Route B (direct): build the morphism of locally ringed spaces that is the identity on points and x ↦ x^q on sections; locality of stalk maps holds because x^q is a unit iff x is.
Then prove `pow` on every open and `le_preimage` (the frob is the identity on the underlying space).
```

---

# Task C2: Pullback of shtukas along S' → S

```text
You are working in the GitHub repo DrinfeldShtuka: a Lean 4 / Mathlib formalization of Drinfeld shtukas.
Read README.md and ROADMAP.md first. The code is in DrinfeldShtukaOneFile.lean (single file) and, identically, in DrinfeldShtuka/*.lean (modules MatrixModel, Module, Scheme, P1Example, FrobeniusCategory, Affine; each imports the previous one).

Rules (all mandatory):
- No sorry, admit, axiom, or native_decide. Every #print axioms must report only [propext, Classical.choice, Quot.sound].
- `lake build` must finish with zero errors and zero warnings. Run it after every change and fix everything it reports.
- Before using any Mathlib name, confirm it exists (search .lake/packages/mathlib or https://leanprover-community.github.io/mathlib4_docs/). Mathlib renames often.
- Make the same change in DrinfeldShtukaOneFile.lean and in the matching DrinfeldShtuka/*.lean module.
- Give every new def and main theorem a docstring. Add `#print axioms` for each main theorem.
- When done, update the task's status in ROADMAP.md to ✅ and add a one-line entry to the README part summary.
- If you cannot finish without sorry, stop, leave the file building clean, and write what blocks you in ROADMAP.md under the task.

Setup (if not done):
  curl -fsSL https://raw.githubusercontent.com/leanprover-community/mathlib4/master/lean-toolchain -o lean-toolchain
  lake update && lake exe cache get && lake build

TASK C2: Pullback of shtukas along S' → S
Depends on: C1 (or start with affine bases, which needs nothing)
Where: DrinfeldShtuka/FrobeniusCategory.lean + DrinfeldShtukaOneFile.lean

Define `SchemeShtuka.pullback (f : S' ⟶ S) (hf : f ≫ sS = sS') : SchemeShtuka sX sS F r → SchemeShtuka sX sS' F' r` where F, F' are the Frobenii (C1, or `specFrob` for affine bases) and f commutes with them: F'.frob ≫ f = f ≫ F.frob.
Steps:
1. Start with affine bases Spec R' → Spec R: everything is explicit via `pullbackTildeIso`; prove commutation of `specFrob` with `Spec.map` using `qFrob` naturality.
2. id_X × f : X ×_𝔽q S' ⟶ X ×_𝔽q S (pullback.map); pull back E, E', j, t with `Scheme.Modules.pullback`, using `Scheme.Modules.pullbackComp` and the commutation (id × f) ∘ τ' = τ ∘ (id × f).
3. Legs: zero' = f ≫ zero, pole' = f ≫ pole; graphs pull back; cokernels: pullback is a left adjoint, so it preserves cokernels.
4. Vector bundles pull back to vector bundles.
5. Monos: needs flatness of id × f over X (S' → S arbitrary, but E' is locally free and coker is flat over S… this is subtle — state the precise extra hypothesis you need, or prove it from local freeness of the cokernels).
6. Make it a functor between the categories of Part V.
```

---

# Task C3: The moduli prestack of shtukas

```text
You are working in the GitHub repo DrinfeldShtuka: a Lean 4 / Mathlib formalization of Drinfeld shtukas.
Read README.md and ROADMAP.md first. The code is in DrinfeldShtukaOneFile.lean (single file) and, identically, in DrinfeldShtuka/*.lean (modules MatrixModel, Module, Scheme, P1Example, FrobeniusCategory, Affine; each imports the previous one).

Rules (all mandatory):
- No sorry, admit, axiom, or native_decide. Every #print axioms must report only [propext, Classical.choice, Quot.sound].
- `lake build` must finish with zero errors and zero warnings. Run it after every change and fix everything it reports.
- Before using any Mathlib name, confirm it exists (search .lake/packages/mathlib or https://leanprover-community.github.io/mathlib4_docs/). Mathlib renames often.
- Make the same change in DrinfeldShtukaOneFile.lean and in the matching DrinfeldShtuka/*.lean module.
- Give every new def and main theorem a docstring. Add `#print axioms` for each main theorem.
- When done, update the task's status in ROADMAP.md to ✅ and add a one-line entry to the README part summary.
- If you cannot finish without sorry, stop, leave the file building clean, and write what blocks you in ROADMAP.md under the task.

Setup (if not done):
  curl -fsSL https://raw.githubusercontent.com/leanprover-community/mathlib4/master/lean-toolchain -o lean-toolchain
  lake update && lake exe cache get && lake build

TASK C3: The moduli prestack of shtukas
Depends on: C2
Where: DrinfeldShtuka/FrobeniusCategory.lean (or new Moduli.lean) + DrinfeldShtukaOneFile.lean

Package S ↦ ShtukaGroupoid (Part V) as a pseudofunctor from (affine, or all) 𝔽_q-schemes, opposite category, to groupoids, using C2's pullback and `Scheme.Modules.pullbackComp` / `pullbackId` for the coherence isos.
Prove the pseudofunctor axioms. Optionally prove it is a stack for the Zariski topology using B1 (descent of the sheaves E, E' and of j, t).
Do not claim algebraicity (Mathlib has no algebraic stacks); document that in the docstring.
```

---

# Task D1: Glue the explicit rank-2 ℙ¹ shtuka into a SchemeShtuka

```text
You are working in the GitHub repo DrinfeldShtuka: a Lean 4 / Mathlib formalization of Drinfeld shtukas.
Read README.md and ROADMAP.md first. The code is in DrinfeldShtukaOneFile.lean (single file) and, identically, in DrinfeldShtuka/*.lean (modules MatrixModel, Module, Scheme, P1Example, FrobeniusCategory, Affine; each imports the previous one).

Rules (all mandatory):
- No sorry, admit, axiom, or native_decide. Every #print axioms must report only [propext, Classical.choice, Quot.sound].
- `lake build` must finish with zero errors and zero warnings. Run it after every change and fix everything it reports.
- Before using any Mathlib name, confirm it exists (search .lake/packages/mathlib or https://leanprover-community.github.io/mathlib4_docs/). Mathlib renames often.
- Make the same change in DrinfeldShtukaOneFile.lean and in the matching DrinfeldShtuka/*.lean module.
- Give every new def and main theorem a docstring. Add `#print axioms` for each main theorem.
- When done, update the task's status in ROADMAP.md to ✅ and add a one-line entry to the README part summary.
- If you cannot finish without sorry, stop, leave the file building clean, and write what blocks you in ROADMAP.md under the task.

Setup (if not done):
  curl -fsSL https://raw.githubusercontent.com/leanprover-community/mathlib4/master/lean-toolchain -o lean-toolchain
  lake update && lake exe cache get && lake build

TASK D1: Glue the explicit rank-2 ℙ¹ shtuka into a SchemeShtuka
Depends on: B2
Where: DrinfeldShtuka/P1Example.lean (or a new Examples.lean) + DrinfeldShtukaOneFile.lean

Part IV proves a companion-matrix shtuka on both charts of ℙ¹ (`compS0_isShtuka`, `compSInf_isShtuka`) and the gluing identities (`comp_gluing_j`, `comp_gluing_t`).
Turn it into a `SchemeShtuka` on ℙ¹ ×_𝔽q Spec R:
1. Realize ℙ¹ over 𝔽_q as a Mathlib scheme (Proj of a graded ring, or glue two copies of 𝔸¹ with `Scheme.GlueData`), with its two affine charts.
2. Prove ℙ¹ is proper, smooth of relative dimension 1 and geometrically connected (some may already be in Mathlib — search first).
3. Use B2 with the chart data from Part IV.
```

---

# Task D2: Rank-1 shtukas ↔ line bundles with L ≅ τ*L(zero − pole)

```text
You are working in the GitHub repo DrinfeldShtuka: a Lean 4 / Mathlib formalization of Drinfeld shtukas.
Read README.md and ROADMAP.md first. The code is in DrinfeldShtukaOneFile.lean (single file) and, identically, in DrinfeldShtuka/*.lean (modules MatrixModel, Module, Scheme, P1Example, FrobeniusCategory, Affine; each imports the previous one).

Rules (all mandatory):
- No sorry, admit, axiom, or native_decide. Every #print axioms must report only [propext, Classical.choice, Quot.sound].
- `lake build` must finish with zero errors and zero warnings. Run it after every change and fix everything it reports.
- Before using any Mathlib name, confirm it exists (search .lake/packages/mathlib or https://leanprover-community.github.io/mathlib4_docs/). Mathlib renames often.
- Make the same change in DrinfeldShtukaOneFile.lean and in the matching DrinfeldShtuka/*.lean module.
- Give every new def and main theorem a docstring. Add `#print axioms` for each main theorem.
- When done, update the task's status in ROADMAP.md to ✅ and add a one-line entry to the README part summary.
- If you cannot finish without sorry, stop, leave the file building clean, and write what blocks you in ROADMAP.md under the task.

Setup (if not done):
  curl -fsSL https://raw.githubusercontent.com/leanprover-community/mathlib4/master/lean-toolchain -o lean-toolchain
  lake update && lake exe cache get && lake build

TASK D2: Rank-1 shtukas ↔ line bundles with L ≅ τ*L(zero − pole)
Depends on: B3 helpful
Where: new Examples.lean + DrinfeldShtukaOneFile.lean

At the sheaf level, prove that a rank-1 SchemeShtuka is the same as a line bundle L on X ×_𝔽q S with an isomorphism τ*L ⊗ 𝒪(zero) ≅ L ⊗ 𝒪(pole) — or prove the module-level statement on charts first (Part I/II already have rank-1 examples: `rank1`, `rank1_isMinuscule`). State precisely which direction you prove.
```

---

# Task D3: Drinfeld modules give shtukas (sheaf level)

```text
You are working in the GitHub repo DrinfeldShtuka: a Lean 4 / Mathlib formalization of Drinfeld shtukas.
Read README.md and ROADMAP.md first. The code is in DrinfeldShtukaOneFile.lean (single file) and, identically, in DrinfeldShtuka/*.lean (modules MatrixModel, Module, Scheme, P1Example, FrobeniusCategory, Affine; each imports the previous one).

Rules (all mandatory):
- No sorry, admit, axiom, or native_decide. Every #print axioms must report only [propext, Classical.choice, Quot.sound].
- `lake build` must finish with zero errors and zero warnings. Run it after every change and fix everything it reports.
- Before using any Mathlib name, confirm it exists (search .lake/packages/mathlib or https://leanprover-community.github.io/mathlib4_docs/). Mathlib renames often.
- Make the same change in DrinfeldShtukaOneFile.lean and in the matching DrinfeldShtuka/*.lean module.
- Give every new def and main theorem a docstring. Add `#print axioms` for each main theorem.
- When done, update the task's status in ROADMAP.md to ✅ and add a one-line entry to the README part summary.
- If you cannot finish without sorry, stop, leave the file building clean, and write what blocks you in ROADMAP.md under the task.

Setup (if not done):
  curl -fsSL https://raw.githubusercontent.com/leanprover-community/mathlib4/master/lean-toolchain -o lean-toolchain
  lake update && lake exe cache get && lake build

TASK D3: Drinfeld modules give shtukas (sheaf level)
Depends on: B2 helpful
Where: new Examples.lean + DrinfeldShtukaOneFile.lean

Part I has the motive of a rank-2 Drinfeld module via the companion matrix (`drinfeldModuleRank2`, `companion2_isMinuscule`). Generalize to rank r: from a Drinfeld 𝔽_q[t]-module φ_t = θ + g_1 τ + … + g_r τ^r with g_r a unit over R, build the module shtuka on 𝔸¹ × Spec R (companion r×r matrix), prove `IsShtuka`, and (if B2 is done) extend to ℙ¹ ×_𝔽q Spec R with a pole at ∞.
```
