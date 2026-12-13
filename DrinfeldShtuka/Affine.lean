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

end Shtuka.Affine

end
