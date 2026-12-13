import DrinfeldShtuka.FrobeniusCategory

universe u

/-! # Part VI. Toward `GluedShtuka ≃ SchemeShtuka`: the affine step

On an affine piece `Spec B` of `X ×_{𝔽_q} S`, `B`-modules and quasi-coherent sheaves are the
same thing (Mathlib's `tildeEquiv`). This is the local half of the comparison between the
glued (module) definition and the sheaf definition: free modules go to free sheaves, and
module maps (`j`) are exactly sheaf maps. -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Shtuka.Affine

variable (B : CommRingCat.{u})

/-- On `Spec B`, `B`-modules are equivalent to quasi-coherent `𝒪`-modules. -/
abbrev modulesEquivQcoh := tildeEquiv (R := B)

/-- The free module `B^r` gives the free sheaf `𝒪^r` on `Spec B`. -/
def tildeFree (r : ℕ) :
    tilde (ModuleCat.of B (ULift.{u} (Fin r) →₀ B)) ≅ SheafOfModules.free (ULift.{u} (Fin r)) :=
  tildeFinsupp (R := B) (ULift.{u} (Fin r))

variable {B}

/-- Sheaf maps `M̃ ⟶ Ñ` are exactly module maps `M ⟶ N`. -/
def tildeHomEquiv (M N : ModuleCat.{u} B) : (M ⟶ N) ≃ (tilde M ⟶ tilde N) :=
  (tilde.fullyFaithfulFunctor (R := B)).homEquiv

/-- A module map is recovered from its sheaf map. -/
theorem tildeHomEquiv_symm_map {M N : ModuleCat.{u} B} (f : M ⟶ N) :
    (tildeHomEquiv M N).symm (tilde.map f) = f :=
  (tildeHomEquiv M N).symm_apply_apply f

/-- Two module maps with the same sheaf map are equal. -/
theorem tilde_map_injective {M N : ModuleCat.{u} B} {f g : M ⟶ N}
    (h : tilde.map f = tilde.map g) : f = g := by
  rw [← tildeHomEquiv_symm_map f, h, tildeHomEquiv_symm_map]

/-! ## Base change: pulling back `M̃` along `Spec S → Spec R` is `(S ⊗_R M)~`

This is what turns the module-level `τ*` (extension of scalars along `τ`) into the
sheaf-level `τ*` (pullback along `Spec τ`). Proof: both functors are left adjoint to
"global sections of the pushforward", so they agree (`Adjunction.leftAdjointUniq`). -/

section BaseChange

open Opposite

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- Global sections commute with pushforward along `Spec S → Spec R`. -/
def gammaPushforwardIso :
    Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor ≅
      moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars φ.hom :=
  Functor.isoWhiskerRight (pushforwardCompModulesSpecToSheafIso φ)
    (TopCat.Sheaf.forget (ModuleCat.{u} R) _ ⋙ (evaluation _ _).obj (op ⊤))

/-- `Spec(φ)^* ∘ (~) ≅ (~) ∘ (S ⊗_R -)` as functors. -/
def pullbackTildeIso :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map φ) ≅
      ModuleCat.extendScalars φ.hom ⋙ tilde.functor S :=
  Adjunction.leftAdjointUniq
    (tilde.adjunction.comp (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)))
    (((ModuleCat.extendRestrictScalarsAdj φ.hom).comp tilde.adjunction).ofNatIsoRight
      (gammaPushforwardIso φ).symm)

/-- `Spec(φ)^* M̃ ≅ (S ⊗_R M)~`. -/
def pullbackTilde (M : ModuleCat.{u} R) :
    (Scheme.Modules.pullback (Spec.map φ)).obj (tilde M) ≅
      tilde ((ModuleCat.extendScalars φ.hom).obj M) :=
  (pullbackTildeIso φ).app M

end BaseChange

/-! ## Step 2: module shtuka data on `Spec B` ↦ sheaf shtuka data on `Spec B`

A module-level `(E, E', j, t)` over `B` with Frobenius `τ` gives sheaves
`Ẽ, Ẽ'`, `j̃ : Ẽ ⟶ Ẽ'` and `t̃ : (Spec τ)^* Ẽ ≅ (τ^* E)~ ⟶ Ẽ'`; and `j`, `t` are recovered
from `j̃`, `t̃`. -/

section Dictionary

variable {B : CommRingCat.{u}} {τ : B ⟶ B}

/-- Sheaf-level shtuka data on `Spec B` with `τ = Spec τ`. -/
structure SpecShtukaData (B : CommRingCat.{u}) (τ : B ⟶ B) where
  E : (Spec B).Modules
  E' : (Spec B).Modules
  j : E ⟶ E'
  t : (Scheme.Modules.pullback (Spec.map τ)).obj E ⟶ E'

/-- The sheaf shtuka data of a module shtuka data. -/
def toSpec (D : Shtuka.Mod.ShtukaData τ.hom) : SpecShtukaData B τ where
  E := tilde D.E
  E' := tilde D.E'
  j := tilde.map D.j
  t := (pullbackTilde τ D.E).hom ≫ tilde.map D.tLin

/-- `j` is recovered from `j̃`. -/
theorem toSpec_j (D : Shtuka.Mod.ShtukaData τ.hom) :
    (tildeHomEquiv D.E D.E').symm (toSpec D).j = D.j :=
  tildeHomEquiv_symm_map D.j

/-- `t̃` is `t` linearized, transported by the base-change isomorphism. -/
theorem toSpec_t_eq (D : Shtuka.Mod.ShtukaData τ.hom) :
    (toSpec D).t = (pullbackTilde τ D.E).hom ≫ tilde.map D.tLin :=
  rfl

/-- The linearized `t` is recovered from its sheaf map `(tLin)~`. -/
theorem toSpec_tLin (D : Shtuka.Mod.ShtukaData τ.hom) :
    (tildeHomEquiv _ D.E').symm (tilde.map D.tLin) = D.tLin :=
  tildeHomEquiv_symm_map D.tLin

end Dictionary

/-! ## Step 3a: from sheaves to charts (the restriction direction)

`SchemeShtuka → GluedShtuka` needs no gluing: restrict each sheaf to an affine chart
`ι : Spec B ↪ Y` and take sections. A quasi-coherent sheaf is recovered on the chart as the
tilde of its sections (Mathlib's `tildeEquiv`). The other direction,
`GluedShtuka → SchemeShtuka`, is where Zariski gluing is needed. -/

section Restriction

open Opposite

variable {Y : Scheme.{u}} {B : CommRingCat.{u}} (ι : Spec B ⟶ Y) [IsOpenImmersion ι]

/-- The `B`-module of sections of `M` on the chart `ι`. -/
def chartModule (M : Y.Modules) : ModuleCat.{u} B :=
  (modulesSpecToSheaf.obj ((Scheme.Modules.restrictFunctor ι).obj M)).presheaf.obj (op ⊤)

/-- On the chart, `M` is the tilde of its module of sections. The hypothesis is Mathlib's
criterion for quasi-coherence on `Spec B` (`isQuasicoherent_iff_isIso_fromTildeΓ`). -/
def chartIso (M : Y.Modules)
    [IsIso ((Scheme.Modules.restrictFunctor ι).obj M).fromTildeΓ] :=
  asIso ((Scheme.Modules.restrictFunctor ι).obj M).fromTildeΓ

end Restriction

/-! ## Step 3b: maps on charts -/

section ChartMaps

variable {Y : Scheme.{u}} {B : CommRingCat.{u}} (ι : Spec B ⟶ Y) [IsOpenImmersion ι]

/-- Sections over the chart `ι`, as a functor `Y.Modules ⥤ B`-modules. -/
def chartSections : Y.Modules ⥤ ModuleCat.{u} B :=
  Scheme.Modules.restrictFunctor ι ⋙ moduleSpecΓFunctor

/-- A map of sheaves gives a map of the chart modules. -/
def chartMap {M N : Y.Modules} (f : M ⟶ N) :
    (chartSections ι).obj M ⟶ (chartSections ι).obj N :=
  (chartSections ι).map f

theorem chartMap_comp {M N P : Y.Modules} (f : M ⟶ N) (g : N ⟶ P) :
    chartMap ι (f ≫ g) = chartMap ι f ≫ chartMap ι g :=
  (chartSections ι).map_comp f g

theorem chartMap_id (M : Y.Modules) : chartMap ι (𝟙 M) = 𝟙 _ :=
  (chartSections ι).map_id M

end ChartMaps

/-! ## Step 3c: `τ` on a chart, and module shtuka data from sheaf data

If the affine chart `ι : Spec B ↪ Y` is stable under `τ_Y` (that is,
`Spec τ_B ≫ ι = ι ≫ τ_Y`), then restricting to the chart commutes with `τ*`. Together with
`pullbackTildeIso`, this turns sheaf maps `j : E ⟶ E'` and `t : τ*E ⟶ E'` into module maps
on the chart. -/

section ChartTau

variable {Y : Scheme.{u}} {B : CommRingCat.{u}} (ι : Spec B ⟶ Y) [IsOpenImmersion ι]
  (τY : Y ⟶ Y) (τB : B ⟶ B) (h : Spec.map τB ≫ ι = ι ≫ τY)

/-- Restriction to a `τ`-stable chart commutes with `τ*`. -/
def chartTauIso :
    Scheme.Modules.pullback τY ⋙ Scheme.Modules.restrictFunctor ι ≅
      Scheme.Modules.restrictFunctor ι ⋙ Scheme.Modules.pullback (Spec.map τB) :=
  Functor.isoWhiskerLeft _ (Scheme.Modules.restrictFunctorIsoPullback ι) ≪≫
    Scheme.Modules.pullbackComp ι τY ≪≫
    eqToIso (by rw [h]) ≪≫
    (Scheme.Modules.pullbackComp (Spec.map τB) ι).symm ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback ι).symm _

/-- If `E` is `M̃` on the chart, then `τ*E` is `(τ_B^* M)~` on the chart. -/
def chartTauTilde (E : Y.Modules) {M : ModuleCat.{u} B}
    (e : (Scheme.Modules.restrictFunctor ι).obj E ≅ tilde M) :
    (Scheme.Modules.restrictFunctor ι).obj ((Scheme.Modules.pullback τY).obj E) ≅
      tilde ((ModuleCat.extendScalars τB.hom).obj M) :=
  (chartTauIso ι τY τB h).app E ≪≫ (Scheme.Modules.pullback (Spec.map τB)).mapIso e ≪≫
    pullbackTilde τB M

variable {E E' : Y.Modules} {M M' : ModuleCat.{u} B}
  (eE : (Scheme.Modules.restrictFunctor ι).obj E ≅ tilde M)
  (eE' : (Scheme.Modules.restrictFunctor ι).obj E' ≅ tilde M')

/-- `j` on the chart, as a module map. -/
def chartJ (j : E ⟶ E') : M ⟶ M' :=
  (tildeHomEquiv M M').symm (eE.inv ≫ (Scheme.Modules.restrictFunctor ι).map j ≫ eE'.hom)

/-- `t` on the chart, as a module map `τ_B^* M ⟶ M'`. -/
def chartT (t : (Scheme.Modules.pullback τY).obj E ⟶ E') :
    (ModuleCat.extendScalars τB.hom).obj M ⟶ M' :=
  (tildeHomEquiv _ M').symm
    ((chartTauTilde ι τY τB h E eE).inv ≫ (Scheme.Modules.restrictFunctor ι).map t ≫ eE'.hom)

/-- Sheaf shtuka data `(E, E', j, t)` on `Y` gives module shtuka data on each `τ`-stable
affine chart where `E`, `E'` are tildes. -/
def chartData (j : E ⟶ E') (t : (Scheme.Modules.pullback τY).obj E ⟶ E') :
    Shtuka.Mod.ShtukaData τB.hom where
  E := M
  E' := M'
  j := chartJ ι eE eE' j
  t := (ModuleCat.extendRestrictScalarsAdj τB.hom).homEquiv M M' (chartT ι τY τB h eE eE' t)

/-- The linearized `t` of the chart data is the chart `t`. -/
theorem chartData_tLin (j : E ⟶ E') (t : (Scheme.Modules.pullback τY).obj E ⟶ E') :
    (chartData ι τY τB h eE eE' j t).tLin = chartT ι τY τB h eE eE' t :=
  ((ModuleCat.extendRestrictScalarsAdj τB.hom).homEquiv M M').symm_apply_apply _

end ChartTau

/-! ## Step 3d: cokernels on charts

Restriction to a chart and `tilde` are both left adjoints, so both preserve cokernels.
Hence the cokernel of the sheaf map `j`, restricted to a chart, is the tilde of the cokernel
of the module map `chartJ`. This is how the cokernel (leg) condition moves between the
sheaf and the module definitions. -/

section ChartCoker

open Limits

variable {Y : Scheme.{u}} {B : CommRingCat.{u}} (ι : Spec B ⟶ Y) [IsOpenImmersion ι]
  {E E' : Y.Modules} {M M' : ModuleCat.{u} B}
  (eE : (Scheme.Modules.restrictFunctor ι).obj E ≅ tilde M)
  (eE' : (Scheme.Modules.restrictFunctor ι).obj E' ≅ tilde M')

/-- The sheaf map of `chartJ` is `j` on the chart, transported by `eE`, `eE'`. -/
theorem tilde_map_chartJ (j : E ⟶ E') :
    tilde.map (chartJ ι eE eE' j) =
      eE.inv ≫ (Scheme.Modules.restrictFunctor ι).map j ≫ eE'.hom :=
  (tildeHomEquiv M M').apply_symm_apply _

/-- Restriction to a chart preserves cokernels. -/
def restrictCokernelIso (j : E ⟶ E') :
    (Scheme.Modules.restrictFunctor ι).obj (cokernel j) ≅
      cokernel ((Scheme.Modules.restrictFunctor ι).map j) :=
  haveI := (Scheme.Modules.restrictAdjunction ι).leftAdjoint_preservesColimits
  PreservesCokernel.iso _ j

/-- `tilde` preserves cokernels. -/
def tildeCokernelIso (f : M ⟶ M') :
    tilde (cokernel f) ≅ cokernel (tilde.map f) :=
  haveI := (tilde.adjunction (R := B)).leftAdjoint_preservesColimits
  PreservesCokernel.iso (tilde.functor B) f

/-- `coker j` on the chart is the tilde of `coker (chartJ)`. -/
def chartCokerIso (j : E ⟶ E') :
    (Scheme.Modules.restrictFunctor ι).obj (cokernel j) ≅
      tilde (cokernel (chartJ ι eE eE' j)) :=
  restrictCokernelIso ι j ≪≫
    cokernel.mapIso ((Scheme.Modules.restrictFunctor ι).map j) (tilde.map (chartJ ι eE eE' j))
      eE eE' (by rw [tilde_map_chartJ, Iso.hom_inv_id_assoc]) ≪≫
    (tildeCokernelIso (chartJ ι eE eE' j)).symm

end ChartCoker

/-! ## Step 3e: injectivity on charts

If `j` (resp. `t`) is a monomorphism on the chart, then the module map `chartJ`
(resp. `chartT`) is injective: `tilde` is faithful, so it reflects monomorphisms. -/

section ChartMono

variable {Y : Scheme.{u}} {B : CommRingCat.{u}} (ι : Spec B ⟶ Y) [IsOpenImmersion ι]
  {E E' : Y.Modules} {M M' : ModuleCat.{u} B}
  (eE : (Scheme.Modules.restrictFunctor ι).obj E ≅ tilde M)
  (eE' : (Scheme.Modules.restrictFunctor ι).obj E' ≅ tilde M')

/-- A module map whose tilde is a monomorphism is injective. -/
theorem injective_of_mono_tilde {N N' : ModuleCat.{u} B} (f : N ⟶ N')
    (h : Mono (tilde.map f)) : Function.Injective f.hom := by
  have : Mono f := (tilde.functor B).mono_of_mono_map h
  exact (ModuleCat.mono_iff_injective f).mp this

/-- `j` mono on the chart ⇒ `chartJ` injective. -/
theorem chartJ_injective (j : E ⟶ E') [Mono ((Scheme.Modules.restrictFunctor ι).map j)] :
    Function.Injective (chartJ ι eE eE' j).hom := by
  apply injective_of_mono_tilde
  rw [tilde_map_chartJ]
  infer_instance

variable (τY : Y ⟶ Y) (τB : B ⟶ B) (h : Spec.map τB ≫ ι = ι ≫ τY)

/-- The sheaf map of `chartT` is `t` on the chart, transported. -/
theorem tilde_map_chartT (t : (Scheme.Modules.pullback τY).obj E ⟶ E') :
    tilde.map (chartT ι τY τB h eE eE' t) =
      (chartTauTilde ι τY τB h E eE).inv ≫ (Scheme.Modules.restrictFunctor ι).map t ≫
        eE'.hom :=
  (tildeHomEquiv _ M').apply_symm_apply _

/-- `t` mono on the chart ⇒ `chartT` (the linearized `t`) injective. -/
theorem chartT_injective (t : (Scheme.Modules.pullback τY).obj E ⟶ E')
    [Mono ((Scheme.Modules.restrictFunctor ι).map t)] :
    Function.Injective (chartT ι τY τB h eE eE' t).hom := by
  apply injective_of_mono_tilde
  rw [tilde_map_chartT]
  infer_instance

end ChartMono

end Shtuka.Affine

end
