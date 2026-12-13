import DrinfeldShtuka.MatrixModel

/-! # Part II -/

/-!
# Drinfeld shtukas, module version (Step 1)

Replaces matrices by finitely generated projective modules over `A` (think `A = R[t]`,
`τ = Polynomial.mapRingHom σR`).

* `E, E'` : `ModuleCat A`, locally free of constant rank `r`.
* `j : E ⟶ E'` : modification at the pole.
* `t : E ⟶ τ_* E'` : a `τ`-semilinear map, i.e. a morphism into the restriction of
  scalars of `E'` along `τ`. Its linearization `tLin : τ* E ⟶ E'` is obtained from the
  adjunction `extendScalars τ ⊣ restrictScalars τ`.
* Shtuka conditions: `j`, `tLin` injective; `coker j`, `coker tLin` are line bundles on
  `V(pole)`, `V(zero)` (annihilator exactly the leg, locally cyclic).

`ofMatrices` recovers the matrix model (free modules `A^r`).
-/

universe u

noncomputable section

open CategoryTheory Polynomial
open scoped Matrix TensorProduct

namespace Shtuka.Mod

/-- `(a • M) *ᵥ v = a • (M *ᵥ v)`. -/
theorem smul_mulVec' {A : Type*} [CommRing A] {r : ℕ} (a : A)
    (M : Matrix (Fin r) (Fin r) A) (v : Fin r → A) :
    (a • M) *ᵥ v = a • (M *ᵥ v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-! ## Local conditions on modules -/

section Conditions

/-- `M` is finite projective of constant rank `r` (rank of every localization at a prime). -/
def IsLocallyFreeOfRank (A : Type u) [CommRing A] (M : Type*) [AddCommGroup M] [Module A M] (r : ℕ) : Prop :=
  Module.Finite A M ∧ Module.Projective A M ∧
    ∀ p : PrimeSpectrum A,
      Module.finrank (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl M) = r

/-- `Q` is a line bundle on `V(z)`: annihilated exactly by `z` and locally cyclic.
(For a non-zero-divisor `z` this says `Q` is locally `A/(z)`.) -/
def IsLineOn {A : Type u} [CommRing A] (Q : Type*) [AddCommGroup Q] [Module A Q] (z : A) : Prop :=
  Module.annihilator A Q = Ideal.span {z} ∧
    ∀ p : PrimeSpectrum A, ∃ m : LocalizedModule p.asIdeal.primeCompl Q,
      Submodule.span (Localization.AtPrime p.asIdeal) {m} = ⊤

end Conditions

/-! ## Shtuka data and the shtuka condition -/

section Data

variable {A : Type u} [CommRing A] (τ : A →+* A)

/-- Raw data `E →j E' ←t τ*E`, with `t` given as a `τ`-semilinear map. -/
structure ShtukaData where
  E : ModuleCat.{u} A
  E' : ModuleCat.{u} A
  j : E ⟶ E'
  t : E ⟶ (ModuleCat.restrictScalars τ).obj E'

variable {τ}

/-- Linearization `τ* E ⟶ E'` of the semilinear map `t`. -/
def ShtukaData.tLin (S : ShtukaData τ) :
    (ModuleCat.extendScalars τ).obj S.E ⟶ S.E' :=
  ((ModuleCat.extendRestrictScalarsAdj τ).homEquiv S.E S.E').symm S.t

/-- Drinfeld's conditions for a rank-`r` shtuka with legs `zero`, `pole`. -/
structure ShtukaData.IsShtuka (S : ShtukaData τ) (r : ℕ) (zero pole : A) : Prop where
  rank_E : IsLocallyFreeOfRank A S.E r
  rank_E' : IsLocallyFreeOfRank A S.E' r
  j_injective : Function.Injective S.j.hom
  t_injective : Function.Injective S.tLin.hom
  coker_j : IsLineOn (S.E' ⧸ LinearMap.range S.j.hom) pole
  coker_t : IsLineOn (S.E' ⧸ LinearMap.range S.tLin.hom) zero

/-- A Drinfeld shtuka (module version). -/
structure ModShtuka (τ : A →+* A) (r : ℕ) (zero pole : A) where
  data : ShtukaData τ
  isShtuka : data.IsShtuka r zero pole

/-! ## Morphisms and isomorphisms -/

/-- `(g : E₁ ⟶ E₂, g' : E₁' ⟶ E₂')` commuting with `j` and `t`. -/
structure Hom (S₁ S₂ : ShtukaData τ) where
  mat : S₁.E ⟶ S₂.E
  mat' : S₁.E' ⟶ S₂.E'
  comm_j : S₁.j ≫ mat' = mat ≫ S₂.j
  comm_t : S₁.t ≫ (ModuleCat.restrictScalars τ).map mat' = mat ≫ S₂.t

def Hom.id (S : ShtukaData τ) : Hom S S where
  mat := 𝟙 _
  mat' := 𝟙 _
  comm_j := by rw [Category.comp_id, Category.id_comp]
  comm_t := by rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

def Hom.comp {S₁ S₂ S₃ : ShtukaData τ} (g : Hom S₂ S₃) (f : Hom S₁ S₂) : Hom S₁ S₃ where
  mat := f.mat ≫ g.mat
  mat' := f.mat' ≫ g.mat'
  comm_j := by
    calc S₁.j ≫ (f.mat' ≫ g.mat') = (S₁.j ≫ f.mat') ≫ g.mat' := (Category.assoc _ _ _).symm
      _ = (f.mat ≫ S₂.j) ≫ g.mat' := by rw [f.comm_j]
      _ = f.mat ≫ (S₂.j ≫ g.mat') := Category.assoc _ _ _
      _ = f.mat ≫ (g.mat ≫ S₃.j) := by rw [g.comm_j]
      _ = (f.mat ≫ g.mat) ≫ S₃.j := (Category.assoc _ _ _).symm
  comm_t := by
    calc S₁.t ≫ (ModuleCat.restrictScalars τ).map (f.mat' ≫ g.mat')
          = (S₁.t ≫ (ModuleCat.restrictScalars τ).map f.mat') ≫
              (ModuleCat.restrictScalars τ).map g.mat' := by
            rw [CategoryTheory.Functor.map_comp, Category.assoc]
      _ = (f.mat ≫ S₂.t) ≫ (ModuleCat.restrictScalars τ).map g.mat' := by rw [f.comm_t]
      _ = f.mat ≫ (S₂.t ≫ (ModuleCat.restrictScalars τ).map g.mat') := Category.assoc _ _ _
      _ = f.mat ≫ (g.mat ≫ S₃.t) := by rw [g.comm_t]
      _ = (f.mat ≫ g.mat) ≫ S₃.t := (Category.assoc _ _ _).symm

lemma comp_comp_eq_id {C : Type*} [Category C] {X Y Z : C}
    {a : X ⟶ Y} {b : Y ⟶ Z} {c : Z ⟶ Y} {d : Y ⟶ X}
    (hbc : b ≫ c = 𝟙 Y) (had : a ≫ d = 𝟙 X) : (a ≫ b) ≫ (c ≫ d) = 𝟙 X := by
  rw [Category.assoc, ← Category.assoc b, hbc, Category.id_comp, had]

/-- Isomorphism: both components invertible. -/
structure Iso (S₁ S₂ : ShtukaData τ) where
  hom : Hom S₁ S₂
  inv : Hom S₂ S₁
  hom_inv : hom.mat ≫ inv.mat = 𝟙 _
  hom_inv' : hom.mat' ≫ inv.mat' = 𝟙 _
  inv_hom : inv.mat ≫ hom.mat = 𝟙 _
  inv_hom' : inv.mat' ≫ hom.mat' = 𝟙 _

def Iso.refl (S : ShtukaData τ) : Iso S S where
  hom := Hom.id S
  inv := Hom.id S
  hom_inv := Category.id_comp _
  hom_inv' := Category.id_comp _
  inv_hom := Category.id_comp _
  inv_hom' := Category.id_comp _

def Iso.symm {S₁ S₂ : ShtukaData τ} (e : Iso S₁ S₂) : Iso S₂ S₁ where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  hom_inv' := e.inv_hom'
  inv_hom := e.hom_inv
  inv_hom' := e.hom_inv'

def Iso.trans {S₁ S₂ S₃ : ShtukaData τ} (e : Iso S₁ S₂) (e' : Iso S₂ S₃) : Iso S₁ S₃ where
  hom := e'.hom.comp e.hom
  inv := e.inv.comp e'.inv
  hom_inv := comp_comp_eq_id e'.hom_inv e.hom_inv
  hom_inv' := comp_comp_eq_id e'.hom_inv' e.hom_inv'
  inv_hom := comp_comp_eq_id e.inv_hom e'.inv_hom
  inv_hom' := comp_comp_eq_id e.inv_hom' e'.inv_hom'

end Data

/-! ## The matrix model as the free case -/

section FreeGen

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

/-- `v ↦ T · f(v)` as an `f`-semilinear map `R^r → S^r`. -/
def semilinearMap {r : ℕ} (T : Matrix (Fin r) (Fin r) S) :
    (Fin r → R) →ₛₗ[f] (Fin r → S) where
  toFun v := T.mulVec (fun i => f (v i))
  map_add' v w := by
    rw [← Matrix.mulVec_add]
    congr 1
    ext i
    simp
  map_smul' a v := by
    rw [← Matrix.mulVec_smul]
    congr 1
    ext i
    simp

/-- The same map as a morphism `R^r ⟶ f_* S^r`. -/
def semilinearOfMatrix {r : ℕ} (T : Matrix (Fin r) (Fin r) S) :
    ModuleCat.of R (Fin r → R) ⟶
      (ModuleCat.restrictScalars f).obj (ModuleCat.of S (Fin r → S)) :=
  ModuleCat.semilinearMapAddEquiv f _ _ (semilinearMap f T)

/-- Linearization of `semilinearOfMatrix f T`: `f*(R^r) ⟶ S^r`. -/
def linOfMatrix {r : ℕ} (T : Matrix (Fin r) (Fin r) S) :
    (ModuleCat.extendScalars f).obj (ModuleCat.of R (Fin r → R)) ⟶ ModuleCat.of S (Fin r → S) :=
  ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm (semilinearOfMatrix f T)

/-- `f*(R^r)`. -/
abbrev TwistFree (r : ℕ) : ModuleCat.{u} S :=
  (ModuleCat.extendScalars f).obj (ModuleCat.of R (Fin r → R))

/-- `f*(R^r) ⟶ S^r`, `s ⊗ v ↦ s • f(v)` (linearization of `v ↦ f(v)`). -/
def twistFwd (r : ℕ) : TwistFree f r ⟶ ModuleCat.of S (Fin r → S) :=
  linOfMatrix f (1 : Matrix (Fin r) (Fin r) S)

/-- Unit of the adjunction at `R^r`: `v ↦ 1 ⊗ v`. -/
abbrev unitFree (r : ℕ) :
    ModuleCat.of R (Fin r → R) ⟶ (ModuleCat.restrictScalars f).obj (TwistFree f r) :=
  (ModuleCat.extendRestrictScalarsAdj f).unit.app (ModuleCat.of R (Fin r → R))

/-- Forget the restricted structure (identity on the carrier). -/
def toTw {r : ℕ} (x : (ModuleCat.restrictScalars f).obj (TwistFree f r)) : TwistFree f r := x

/-- `S^r → f*(R^r)`, `w ↦ ∑ wₖ • (1 ⊗ eₖ)`, as a linear map. -/
def twistBwdLin (r : ℕ) : (Fin r → S) →ₗ[S] TwistFree f r where
  toFun w := ∑ k, w k • toTw f ((unitFree f r).hom (Pi.single k (1 : R) : Fin r → R))
  map_add' w w' := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- `S^r ⟶ f*(R^r)`. -/
def twistBwd (r : ℕ) : ModuleCat.of S (Fin r → S) ⟶ TwistFree f r :=
  (ModuleCat.ofHom (twistBwdLin f r) :
    ModuleCat.of S (Fin r → S) ⟶ ModuleCat.of S (TwistFree f r))

theorem pi_eq_sum_single {r : ℕ} (v : Fin r → R) :
    v = ∑ k, v k • (Pi.single k (1 : R) : Fin r → R) := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

theorem twistFwd_comp_twistBwd (r : ℕ) : twistFwd f r ≫ twistBwd f r = 𝟙 _ := by
  apply ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  simp only [twistFwd, linOfMatrix, Equiv.apply_symm_apply]
  rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  show (∑ k, (((1 : Matrix (Fin r) (Fin r) S) *ᵥ fun i => f (v i)) k) •
      toTw f ((unitFree f r).hom (Pi.single k (1 : R) : Fin r → R))) = (unitFree f r).hom v
  rw [Matrix.one_mulVec]
  conv_rhs => rw [pi_eq_sum_single v]
  rw [map_sum]
  simp only [map_smul]
  rfl

theorem twistFwd_injective (r : ℕ) : Function.Injective (twistFwd f r).hom := by
  intro x y hxy
  have hx := congrArg (fun φ => ModuleCat.Hom.hom φ x) (twistFwd_comp_twistBwd f r)
  have hy := congrArg (fun φ => ModuleCat.Hom.hom φ y) (twistFwd_comp_twistBwd f r)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
    at hx hy
  rw [← hx, ← hy, hxy]

/-- The linearization of `v ↦ T f(v)` factors as `T ∘ twistFwd`. -/
theorem linOfMatrix_eq {r : ℕ} (T : Matrix (Fin r) (Fin r) S) :
    linOfMatrix f T = twistFwd f r ≫ ModuleCat.ofHom (Matrix.toLin' T) := by
  apply ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  simp only [twistFwd, linOfMatrix, Equiv.apply_symm_apply]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  show T *ᵥ (fun i => f (v i)) = T *ᵥ ((1 : Matrix (Fin r) (Fin r) S) *ᵥ fun i => f (v i))
  rw [Matrix.one_mulVec]

end FreeGen

section Free

variable {A : Type u} [CommRing A] (τ : A →+* A)

/-- The free shtuka data with matrices `J` (for `j`) and `T` (for `t`). -/
def ofMatrices {r : ℕ} (J T : Matrix (Fin r) (Fin r) A) : ShtukaData τ where
  E := ModuleCat.of A (Fin r → A)
  E' := ModuleCat.of A (Fin r → A)
  j := ModuleCat.ofHom (Matrix.toLin' J)
  t := semilinearOfMatrix τ T

end Free

/-! ## Over `R[t]` -/

/-! ## `𝔽_q`-structure: `σR` is the `q`-Frobenius of an `𝔽_q`-algebra -/

section Fq

variable (Fq : Type u) [Field Fq] [Fintype Fq]

/-- `R` is an `𝔽_q`-algebra and `σR x = x ^ q` with `q = #𝔽_q`. -/
class IsQFrobenius (R : Type u) [CommRing R] [Algebra Fq R] (σR : R →+* R) : Prop where
  pow_card : ∀ x, σR x = x ^ Fintype.card Fq

variable {R : Type u} [CommRing R] [Algebra Fq R] (σR : R →+* R) [IsQFrobenius Fq R σR]

/-- The `q`-Frobenius fixes `𝔽_q`. -/
theorem IsQFrobenius.map_algebraMap (c : Fq) :
    σR (algebraMap Fq R c) = algebraMap Fq R c := by
  rw [IsQFrobenius.pow_card (Fq := Fq) (σR := σR), ← map_pow, FiniteField.pow_card]

/-- `σR` as an `𝔽_q`-algebra map. -/
def frobAlgHom : R →ₐ[Fq] R :=
  { σR with commutes' := IsQFrobenius.map_algebraMap Fq σR }

end Fq

/-! ## The `q`-Frobenius, constructed -/

section QFrob

variable (Fq : Type u) [Field Fq] [Fintype Fq] (R : Type u) [CommRing R] [Algebra Fq R]

/-- `(x + y) ^ q = x ^ q + y ^ q` in any `𝔽_q`-algebra. -/
theorem add_pow_card (x y : R) :
    (x + y) ^ Fintype.card Fq = x ^ Fintype.card Fq + y ^ Fintype.card Fq := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · obtain ⟨n, hp, hn⟩ := FiniteField.card Fq (ringChar Fq)
    have : Fact (ringChar Fq).Prime := ⟨hp⟩
    have : CharP R (ringChar Fq) :=
      charP_of_injective_algebraMap (algebraMap Fq R).injective (ringChar Fq)
    rw [hn]
    exact add_pow_char_pow (R := R) x y (ringChar Fq) (n : ℕ)

/-- The `q`-Frobenius `x ↦ x ^ q` of an `𝔽_q`-algebra, as a ring endomorphism. -/
def qFrob : R →+* R where
  toFun x := x ^ Fintype.card Fq
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_zero' := zero_pow Fintype.card_ne_zero
  map_add' := add_pow_card Fq R

theorem qFrob_apply (x : R) : qFrob Fq R x = x ^ Fintype.card Fq := rfl

instance qFrob_isQFrobenius : IsQFrobenius Fq R (qFrob Fq R) := ⟨fun _ => rfl⟩

end QFrob

section Poly

variable {R : Type u} [CommRing R] (σR : R →+* R)

/-- `τ = Frob_R ⊗ id` on `R[t]`. -/
def tau : R[X] →+* R[X] := Polynomial.mapRingHom σR

/-- Drinfeld shtuka over `R[t]` (module version), zero `θ₀`, pole `θinf`. -/
structure DrinfeldModShtuka (Fq : Type u) [Field Fq] [Fintype Fq] [Algebra Fq R]
    [IsQFrobenius Fq R σR] (r : ℕ) where
  θ₀ : R
  θinf : R
  sht : ModShtuka (tau σR) r (X - C θ₀) (X - C θinf)
  legs_disjoint : IsUnit (θ₀ - θinf)

end Poly


/-! ## Free module `A^r` is locally free of rank `r` -/

theorem isLocallyFreeOfRank_pi (A : Type u) [CommRing A] [Nontrivial A] (r : ℕ) :
    IsLocallyFreeOfRank A (Fin r → A) r := by
  refine ⟨inferInstance, inferInstance, fun p => ?_⟩
  -- `Module.Finite.pi` and `Module.Projective.of_free` (via `Module.Free.function`)
  -- discharge the first two components.
  -- `Nontrivial (Localization.AtPrime _)` comes from its `IsLocalRing` instance.
  -- CHECK: `Module.finrank_of_isLocalizedModule_of_free` — signature
  --   (Rₛ) {Mₛ} ... (S : Submonoid R) (f : M →ₗ[R] Mₛ) [IsLocalization S Rₛ]
  --   [IsLocalizedModule S f] [Module.Free R M] [Module.Finite R M] [Nontrivial Rₛ] :
  --   Module.finrank Rₛ Mₛ = Module.finrank R M
  -- Required instances on `LocalizedModule`: `Module (Localization S) (LocalizedModule S M)`,
  -- `IsScalarTower A (Localization S) (LocalizedModule S M)`,
  -- `IsLocalizedModule S (LocalizedModule.mkLinearMap S M)` — all in
  -- `Mathlib.Algebra.Module.LocalizedModule.Basic`.
  rw [Module.finrank_of_isLocalizedModule_of_free (Localization.AtPrime p.asIdeal)
      p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl (Fin r → A))]
  exact Module.finrank_fin_fun A  -- CHECK: `finrank R (Fin n → R) = n` (StrongRankCondition)


/-! ## 1. Matrices with an adjugate-type left quasi-inverse are injective -/

section Matrix

variable {A : Type u} [CommRing A]

/-- `z * a = 0 → a = 0` for a non-zero-divisor `z` (robust against the exact form of
`mem_nonZeroDivisors_iff` in current Mathlib). -/
lemma eq_zero_of_nzd_mul {z : A} (hz : z ∈ nonZeroDivisors A) {a : A}
    (ha : z * a = 0) : a = 0 := by
  have ha' : a * z = 0 := by rw [mul_comm]; exact ha
  exact (mul_right_mem_nonZeroDivisors_eq_zero_iff hz).mp ha'

theorem toLin'_injective_of_mul_eq_smul {r : ℕ}
    (J Jinv : Matrix (Fin r) (Fin r) A) (z : A) (hz : z ∈ nonZeroDivisors A)
    (h : Jinv * J = z • (1 : Matrix (Fin r) (Fin r) A)) :
    Function.Injective (Matrix.toLin' J) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  change J *ᵥ v = 0 at hv
  have hzv : z • v = 0 := by
    calc z • v = (z • (1 : Matrix (Fin r) (Fin r) A)) *ᵥ v := by
          rw [smul_mulVec', Matrix.one_mulVec]
      _ = (Jinv * J) *ᵥ v := by rw [h]
      _ = Jinv *ᵥ (J *ᵥ v) := (Matrix.mulVec_mulVec v Jinv J).symm
      _ = 0 := by rw [hv, Matrix.mulVec_zero]
  funext i
  have hi : z * v i = 0 := by
    have := congrFun hzv i
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this
  exact eq_zero_of_nzd_mul hz hi

end Matrix

/-! ## 2. `j` of the matrix model is injective -/

section Shtuka

variable {A : Type u} [CommRing A] (τ : A →+* A)

theorem ofMatrices_j_injective {r : ℕ} (J T Jinv : Matrix (Fin r) (Fin r) A) (z : A)
    (hz : z ∈ nonZeroDivisors A) (h : Jinv * J = z • (1 : Matrix (Fin r) (Fin r) A)) :
    Function.Injective (ofMatrices τ J T).j.hom := by
  exact toLin'_injective_of_mul_eq_smul J Jinv z hz h

/-! ## 3. `tLin` of the matrix model is injective -/

/-- `tLin = T ∘ e` for the free model, with `e : τ*(A^r) ≅ A^r`. -/
theorem ofMatrices_tLin_eq_comp {r : ℕ} (J T : Matrix (Fin r) (Fin r) A) :
    ∃ e : (ModuleCat.extendScalars τ).obj (ofMatrices τ J T).E →ₗ[A] (Fin r → A),
      Function.Injective e ∧ ∀ x, (ofMatrices τ J T).tLin.hom x = Matrix.toLin' T (e x) :=
  ⟨(twistFwd τ r).hom, twistFwd_injective τ r, fun x => by
    rw [show (ofMatrices τ J T).tLin = linOfMatrix τ T from rfl, linOfMatrix_eq]
    rfl⟩

/-- `tLin` is injective. -/
theorem ofMatrices_t_injective {r : ℕ} (J T Tinv : Matrix (Fin r) (Fin r) A) (z : A)
    (hz : z ∈ nonZeroDivisors A) (h : Tinv * T = z • (1 : Matrix (Fin r) (Fin r) A)) :
    Function.Injective (ofMatrices τ J T).tLin.hom := by
  obtain ⟨e, he_inj, he⟩ := ofMatrices_tLin_eq_comp τ J T
  intro x y hxy
  rw [he x, he y] at hxy
  exact he_inj (toLin'_injective_of_mul_eq_smul T Tinv z hz h hxy)

end Shtuka

/-! ## Cokernels of minuscule matrices are line bundles on the leg -/

section Coker

open Matrix

def CokerRankOne {S : Type*} [CommRing S] {r : ℕ} (A : Matrix (Fin r) (Fin r) S) (z : S) : Prop :=
  Ideal.span (insert z (Set.range fun ij : Fin r × Fin r => A.adjugate ij.1 ij.2)) = ⊤

variable {A : Type u} [CommRing A] {r : ℕ}

/-- The cokernel of `J` acting on column vectors. -/
abbrev Coker (J : Matrix (Fin r) (Fin r) A) : Type u :=
  (Fin r → A) ⧸ LinearMap.range (Matrix.toLin' J)

lemma coker_mk_surjective {J : Matrix (Fin r) (Fin r) A} (q : Coker J) :
    ∃ y : Fin r → A, (Submodule.Quotient.mk y : Coker J) = q := by
  exact Submodule.Quotient.mk_surjective _ q

/-! ## (a) `z` kills the cokernel -/

lemma smul_mk_eq_zero {J B : Matrix (Fin r) (Fin r) A} {z : A}
    (hJB : J * B = z • (1 : Matrix (Fin r) (Fin r) A)) (y : Fin r → A) :
    z • (Submodule.Quotient.mk y : Coker J) = 0 := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  refine LinearMap.mem_range.mpr ⟨B *ᵥ y, ?_⟩
  show J *ᵥ (B *ᵥ y) = z • y
  rw [Matrix.mulVec_mulVec, hJB, smul_mulVec',
    Matrix.one_mulVec]

lemma span_le_annihilator {J B : Matrix (Fin r) (Fin r) A} {z : A}
    (hJB : J * B = z • (1 : Matrix (Fin r) (Fin r) A)) :
    Ideal.span {z} ≤ Module.annihilator A (Coker J) := by
  rw [Ideal.span_singleton_le_iff_mem, Module.mem_annihilator]  -- CHECK: both names
  intro q
  obtain ⟨y, rfl⟩ := coker_mk_surjective q
  exact smul_mk_eq_zero hJB y

/-! ## (b) `Ann Q ≤ (z)` -/

/-- If `a` kills `coker J`, then `a * adj J k i ∈ (det J)`. -/
lemma mul_adjugate_mem_span_det {J : Matrix (Fin r) (Fin r) A} {a : A}
    (ha : a ∈ Module.annihilator A (Coker J)) (k i : Fin r) :
    a * J.adjugate k i ∈ Ideal.span {J.det} := by
  have h0 : a • (Submodule.Quotient.mk (Pi.single i (1 : A) : Fin r → A) : Coker J) = 0 :=
    Module.mem_annihilator.mp ha _
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp h0
  change J *ᵥ u = _ at hu
  have h1 : J.adjugate *ᵥ (J *ᵥ u) = J.det • u := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, smul_mulVec',
      Matrix.one_mulVec]
  have h2 : (J.adjugate *ᵥ (a • (Pi.single i (1 : A) : Fin r → A))) k
      = a * J.adjugate k i := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
  rw [hu] at h1
  have h3 : a * J.adjugate k i = J.det * u k := by
    rw [← h2, h1]
    simp
  rw [h3]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

lemma annihilator_le_span {J : Matrix (Fin r) (Fin r) A} {z : A}
    (hdet : ∃ w : Aˣ, J.det = w * z) (hcok : CokerRankOne J z) :
    Module.annihilator A (Coker J) ≤ Ideal.span {z} := by
  obtain ⟨w, hw⟩ := hdet
  intro a ha
  -- `{x | a * x ∈ (z)}` as an ideal
  have hS : Ideal.span (insert z (Set.range fun ij : Fin r × Fin r => J.adjugate ij.1 ij.2))
      ≤ Submodule.comap (LinearMap.mulLeft A a) (Ideal.span {z}) := by  -- CHECK: LinearMap.mulLeft
    rw [Ideal.span_le]
    rintro x (hx | ⟨⟨k, i⟩, rfl⟩)
    · rw [hx, SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]  -- CHECK: LinearMap.mulLeft_apply
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self z)
    · show J.adjugate k i ∈ Submodule.comap (LinearMap.mulLeft A a) (Ideal.span {z})
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
      have h := mul_adjugate_mem_span_det ha k i
      rw [hw, Ideal.mem_span_singleton] at h
      rw [Ideal.mem_span_singleton]
      exact (dvd_mul_left z (w : A)).trans h
  have hcok' : Ideal.span (insert z (Set.range fun ij : Fin r × Fin r =>
      J.adjugate ij.1 ij.2)) = ⊤ := hcok
  have h1 := hS (show (1 : A) ∈ _ by rw [hcok']; exact Submodule.mem_top)
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply, mul_one] at h1
  exact h1

/-! ## (c) Local cyclicity -/

/-- Row-linearity of `det` in row `i`, plus `adjugate_apply`. -/
lemma det_updateRow_add_single (J : Matrix (Fin r) (Fin r) A) (i k : Fin r) :
    (J.updateRow i (J i + Pi.single k 1)).det = J.det + J.adjugate k i := by
  rw [Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.adjugate_apply]
  -- CHECK: Matrix.adjugate_apply : adjugate A i j = (A.updateRow j (Pi.single i 1)).det

lemma updateRow_add_single_mulVec (J : Matrix (Fin r) (Fin r) A) (i k : Fin r)
    (v : Fin r → A) :
    J.updateRow i (J i + Pi.single k 1) *ᵥ v = J *ᵥ v + Pi.single i (v k) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [Matrix.mulVec, dotProduct, Matrix.updateRow_apply, Pi.single_apply, add_mul,
      Finset.sum_add_distrib]  -- CHECK: closes (sum of `ite * v l` should reduce to `v k`)
  · simp [Matrix.mulVec, dotProduct, Matrix.updateRow_apply, hj]

/-- Global denominator-clearing form of local cyclicity:
`(det J + adj J k i) • [y] ∈ A • [eᵢ]` in `coker J`. -/
lemma exists_smul_mk_eq (J : Matrix (Fin r) (Fin r) A) (i k : Fin r) (y : Fin r → A) :
    ∃ c : A, (J.det + J.adjugate k i) • (Submodule.Quotient.mk y : Coker J)
      = c • Submodule.Quotient.mk (Pi.single i (1 : A) : Fin r → A) := by
  obtain ⟨v, hv⟩ : ∃ v : Fin r → A,
      v = (J.updateRow i (J i + Pi.single k 1)).adjugate *ᵥ y := ⟨_, rfl⟩
  refine ⟨v k, ?_⟩
  have h1 : (J.det + J.adjugate k i) • y = J *ᵥ v + Pi.single i (v k) := by
    rw [← updateRow_add_single_mulVec J i k, hv, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      smul_mulVec', Matrix.one_mulVec, det_updateRow_add_single]
  have h2 : (Pi.single i (v k) : Fin r → A) = v k • (Pi.single i (1 : A) : Fin r → A) := by
    ext l; simp [Pi.single_apply]
  have h3 : (Submodule.Quotient.mk (J *ᵥ v) : Coker J) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr
      (LinearMap.mem_range.mpr ⟨v, rfl⟩)
  conv_lhs =>
    rw [← Submodule.Quotient.mk_smul, h1, Submodule.Quotient.mk_add, h3, zero_add, h2,
      Submodule.Quotient.mk_smul]

/-- If a single `t ∉ p` and `e` satisfy `t • q ∈ A • e` for all `q`, then `Q_p` is cyclic,
generated by `e / 1`. -/
lemma exists_span_singleton_eq_top {Q : Type*} [AddCommGroup Q] [Module A Q]
    (p : PrimeSpectrum A) {t : A} (ht : t ∉ p.asIdeal) (e : Q)
    (h : ∀ q : Q, ∃ c : A, t • q = c • e) :
    ∃ m : LocalizedModule p.asIdeal.primeCompl Q,
      Submodule.span (Localization.AtPrime p.asIdeal) {m} = ⊤ := by
  have ht' : t ∈ p.asIdeal.primeCompl := by
    exact Ideal.mem_primeCompl_iff.mpr ht
  refine ⟨LocalizedModule.mk e 1, ?_⟩
  rw [eq_top_iff]
  rintro x -
  refine LocalizedModule.induction_on
    (β := fun x => x ∈ Submodule.span (Localization.AtPrime p.asIdeal)
      {LocalizedModule.mk e 1}) (fun q s => ?_) x
  obtain ⟨c, hc⟩ := h q
  have key : LocalizedModule.mk q s
      = (Localization.mk c (⟨t, ht'⟩ * s) : Localization.AtPrime p.asIdeal)
        • LocalizedModule.mk e 1 := by
    rw [LocalizedModule.mk_smul_mk, LocalizedModule.mk_eq]  -- CHECK: both names / forms
    refine ⟨1, ?_⟩
    -- goal: 1 • (⟨t,_⟩ * s * 1) • q = 1 • s • c • e
    have hts : (t * (s : A)) • q = (s : A) • c • e := by
      rw [mul_comm, mul_smul, hc]
    simp only [one_smul, mul_one, Submonoid.smul_def, Submonoid.coe_mul]
    exact hts
  rw [key]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- At a prime containing `z`, some adjugate entry is a unit. -/
lemma exists_adjugate_not_mem {J : Matrix (Fin r) (Fin r) A} {z : A}
    (hcok : CokerRankOne J z) (p : PrimeSpectrum A) (hzp : z ∈ p.asIdeal) :
    ∃ k i : Fin r, J.adjugate k i ∉ p.asIdeal := by
  by_contra hcon
  push Not at hcon
  have hle : Ideal.span (insert z (Set.range fun ij : Fin r × Fin r =>
      J.adjugate ij.1 ij.2)) ≤ p.asIdeal := by
    rw [Ideal.span_le]
    rintro x (hx | ⟨⟨k, i⟩, rfl⟩)
    · rw [hx]; exact hzp
    · exact hcon k i
  have hcok' : Ideal.span (insert z (Set.range fun ij : Fin r × Fin r =>
      J.adjugate ij.1 ij.2)) = ⊤ := hcok
  rw [hcok', top_le_iff] at hle
  exact p.isPrime.ne_top hle

/-! ## Main theorem -/

theorem isLineOn_coker_of_minuscule {J B : Matrix (Fin r) (Fin r) A} {z : A}
    (_hz : z ∈ nonZeroDivisors A)
    (hJB : J * B = z • (1 : Matrix (Fin r) (Fin r) A))
    (_hBJ : B * J = z • (1 : Matrix (Fin r) (Fin r) A))
    (hdet : ∃ w : Aˣ, J.det = w * z) (hcok : CokerRankOne J z) (_hr : 0 < r) :
    IsLineOn ((Fin r → A) ⧸ LinearMap.range (Matrix.toLin' J)) z := by
  refine ⟨le_antisymm (annihilator_le_span hdet hcok) (span_le_annihilator hJB), fun p => ?_⟩
  by_cases hzp : z ∈ p.asIdeal
  · obtain ⟨k, i, hki⟩ := exists_adjugate_not_mem hcok p hzp
    obtain ⟨w, hw⟩ := hdet
    have hd : J.det ∈ p.asIdeal := by
      rw [hw]; exact p.asIdeal.mul_mem_left _ hzp
    have ht : J.det + J.adjugate k i ∉ p.asIdeal := fun h =>
      hki (by simpa using p.asIdeal.sub_mem h hd)
    refine exists_span_singleton_eq_top p ht
      (Submodule.Quotient.mk (Pi.single i (1 : A) : Fin r → A)) fun q => ?_
    obtain ⟨y, rfl⟩ := coker_mk_surjective (J := J) q
    exact exists_smul_mk_eq J i k y
  · refine exists_span_singleton_eq_top p hzp 0 fun q => ⟨0, ?_⟩
    obtain ⟨y, rfl⟩ := coker_mk_surjective (J := J) q
    rw [smul_zero]
    exact smul_mk_eq_zero hJB y


end Coker

/-! # Step 2: shtukas on ℙ¹ (pole at ∞) -/

/-! ## A leg equal to `1` means "no leg": the map is surjective -/

section NoLeg

variable {A : Type u} [CommRing A]

/-- If the cokernel of `f` is a "line bundle on `V(1) = ∅`", then `f` is surjective. -/
theorem surjective_of_isLineOn_one {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (f : M →ₗ[A] N)
    (h : IsLineOn (N ⧸ LinearMap.range f) (1 : A)) : Function.Surjective f := by
  have h1 : (1 : A) ∈ Module.annihilator A (N ⧸ LinearMap.range f) := by
    rw [h.1]
    exact Ideal.mem_span_singleton_self 1
  intro y
  have hy : (Submodule.Quotient.mk y : N ⧸ LinearMap.range f) = 0 := by
    have h2 := Module.mem_annihilator.mp h1 (Submodule.Quotient.mk y)
    rwa [one_smul] at h2
  rw [Submodule.Quotient.mk_eq_zero] at hy
  exact LinearMap.mem_range.mp hy

end NoLeg

/-! ## Charts, overlap and Frobenius -/

section Charts

variable (R : Type u) [CommRing R]

/-- Chart 0 into the overlap: `t ↦ T`. -/
def chart0 : R[X] →+* LaurentPolynomial R :=
  Polynomial.eval₂RingHom (LaurentPolynomial.C : R →+* LaurentPolynomial R) (LaurentPolynomial.T 1)

/-- Chart ∞ into the overlap: `s ↦ T⁻¹`. -/
def chartInf : R[X] →+* LaurentPolynomial R :=
  Polynomial.eval₂RingHom (LaurentPolynomial.C : R →+* LaurentPolynomial R) (LaurentPolynomial.T (-1))

variable {R}

@[simp] theorem chart0_X : chart0 R X = LaurentPolynomial.T 1 := by simp [chart0]
@[simp] theorem chartInf_X : chartInf R X = LaurentPolynomial.T (-1) := by simp [chartInf]
@[simp] theorem chart0_C (a : R) : chart0 R (C a) = LaurentPolynomial.C a := by simp [chart0]
@[simp] theorem chartInf_C (a : R) : chartInf R (C a) = LaurentPolynomial.C a := by simp [chartInf]

variable (σR : R →+* R)

/-- Frobenius on the overlap: `σR` on coefficients, `T n ↦ T n`.
Built with `AddMonoidAlgebra.liftNCRingHom` (`LaurentPolynomial R` is an abbrev for
`AddMonoidAlgebra R ℤ`). -/
def frobL : LaurentPolynomial R →+* LaurentPolynomial R :=
  -- CHECK: `AddMonoidAlgebra.liftNCRingHom (f : k →+* R) (g : Multiplicative G →* R) (h_comm)`
  -- CHECK: `AddMonoidAlgebra.of k G : Multiplicative G →* k[G]`
  AddMonoidAlgebra.liftNCRingHom ((LaurentPolynomial.C : R →+* LaurentPolynomial R).comp σR)
    (AddMonoidAlgebra.of R ℤ) (fun _ _ => Commute.all _ _)

theorem frobL_apply (x : LaurentPolynomial R) :
    frobL σR x = AddMonoidAlgebra.liftNC
      ((LaurentPolynomial.C : R →+* LaurentPolynomial R).comp σR) (AddMonoidAlgebra.of R ℤ) x :=
  rfl

@[simp] theorem frobL_C (a : R) :
    frobL σR (LaurentPolynomial.C a) = LaurentPolynomial.C (σR a) := by
  rw [frobL_apply, ← mul_one (LaurentPolynomial.C a), ← LaurentPolynomial.T_zero,
    ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.liftNC_single]
  simp

@[simp] theorem frobL_T (n : ℤ) : frobL σR (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
  have h : (LaurentPolynomial.T n : LaurentPolynomial R) = LaurentPolynomial.C 1 * LaurentPolynomial.T n := by
    rw [map_one, one_mul]
  rw [frobL_apply]
  conv_lhs => rw [h, ← LaurentPolynomial.single_eq_C_mul_T]
  rw [AddMonoidAlgebra.liftNC_single]
  simp [LaurentPolynomial.single_eq_C_mul_T]

/-- Frobenius commutes with `eval₂ C x` as soon as it fixes `x`. -/
theorem frobL_comp_eval₂ (x : LaurentPolynomial R) (hx : frobL σR x = x) :
    (frobL σR).comp
        (Polynomial.eval₂RingHom (LaurentPolynomial.C : R →+* LaurentPolynomial R) x) =
      (Polynomial.eval₂RingHom (LaurentPolynomial.C : R →+* LaurentPolynomial R) x).comp
        (tau σR) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [tau]
  · simp [tau, hx]

theorem chart0_comm : (frobL σR).comp (chart0 R) = (chart0 R).comp (tau σR) :=
  frobL_comp_eval₂ σR _ (frobL_T σR 1)

theorem chartInf_comm : (frobL σR).comp (chartInf R) = (chartInf R).comp (tau σR) :=
  frobL_comp_eval₂ σR _ (frobL_T σR (-1))

/-- `t · s = 1` on the overlap. -/
theorem chart0_X_mul_chartInf_X : chart0 R X * chartInf R X = 1 := by
  -- CHECK: `LaurentPolynomial.T_add : T (m + n) = T m * T n`, `LaurentPolynomial.T_zero`
  rw [chart0_X, chartInf_X, ← LaurentPolynomial.T_add]
  norm_num [LaurentPolynomial.T_zero]

end Charts

/-- Frobenius data on ℙ¹: Frobenius on each chart and on the overlap, compatible with the
chart maps. -/
structure P1Frob (R : Type u) [CommRing R] where
  frob0 : R[X] →+* R[X]
  frobInf : R[X] →+* R[X]
  frobL : LaurentPolynomial R →+* LaurentPolynomial R
  comm0 : frobL.comp (chart0 R) = (chart0 R).comp frob0
  commInf : frobL.comp (chartInf R) = (chartInf R).comp frobInf

/-- The Frobenius `Frob_R ⊗ id` on ℙ¹_R induced by `σR`. -/
def P1Frob.ofBase {R : Type u} [CommRing R] (σR : R →+* R) : P1Frob R where
  frob0 := tau σR
  frobInf := tau σR
  frobL := Shtuka.Mod.frobL σR
  comm0 := chart0_comm σR
  commInf := chartInf_comm σR

/-! ## Base change of shtuka data to the overlap -/

section BaseChange

variable {A L : Type u} [CommRing A] [CommRing L]

/-- `extendScalars f ≅ extendScalars g` (on objects) for equal ring maps. -/
def extendScalarsCongr {f g : A →+* L} (h : f = g) (M : ModuleCat.{u} A) :
    (ModuleCat.extendScalars f).obj M ≅ (ModuleCat.extendScalars g).obj M := by
  subst h
  exact CategoryTheory.Iso.refl _

/-- Base change of the linearized `t` along a chart map `i : A → L` that intertwines the
Frobenii: `τL^*(i^* E) ≅ (τL ∘ i)^* E = (i ∘ τ)^* E ≅ i^*(τ^* E) ⟶ i^* E'`. -/
def baseChangeTLin {τ : A →+* A} {τL : L →+* L} (i : A →+* L) (h : τL.comp i = i.comp τ)
    (S : ShtukaData τ) :
    (ModuleCat.extendScalars τL).obj ((ModuleCat.extendScalars i).obj S.E) ⟶
      (ModuleCat.extendScalars i).obj S.E' :=
  -- CHECK: `ModuleCat.extendScalarsComp f₁₂ f₂₃ :
  --   extendScalars (f₂₃.comp f₁₂) ≅ extendScalars f₁₂ ⋙ extendScalars f₂₃`
  ((ModuleCat.extendScalarsComp i τL).app S.E).inv ≫
    (extendScalarsCongr h S.E).hom ≫
    ((ModuleCat.extendScalarsComp τ i).app S.E).hom ≫
    (ModuleCat.extendScalars i).map S.tLin

end BaseChange

/-! ## Shtuka data on ℙ¹ -/

section P1

variable {R : Type u} [CommRing R]

/-- Shtuka data on ℙ¹_R: data on each chart, and gluing isomorphisms of the base changes to
the overlap, compatible with `j` and (linearized, base-changed) `t`. -/
structure P1ShtukaData (F : P1Frob R) where
  S0 : ShtukaData F.frob0
  SInf : ShtukaData F.frobInf
  /-- gluing of `E` on the overlap -/
  φ : (ModuleCat.extendScalars (chart0 R)).obj S0.E ≅
    (ModuleCat.extendScalars (chartInf R)).obj SInf.E
  /-- gluing of `E'` on the overlap -/
  φ' : (ModuleCat.extendScalars (chart0 R)).obj S0.E' ≅
    (ModuleCat.extendScalars (chartInf R)).obj SInf.E'
  comm_j : (ModuleCat.extendScalars (chart0 R)).map S0.j ≫ φ'.hom =
    φ.hom ≫ (ModuleCat.extendScalars (chartInf R)).map SInf.j
  comm_t : (ModuleCat.extendScalars F.frobL).map φ.hom ≫
      baseChangeTLin (chartInf R) F.commInf SInf =
    baseChangeTLin (chart0 R) F.comm0 S0 ≫ φ'.hom

/-- Zero leg on chart 0: `t - θ₀`. -/
def zero0 (θ₀ : R) : R[X] := X - C θ₀

/-- Zero leg on chart ∞: `1 - θ₀ s` (since `t - θ₀ = t (1 - θ₀ s)`). -/
def zeroInf (θ₀ : R) : R[X] := 1 - C θ₀ * X

/-- Pole on chart ∞: `s`. -/
def poleInf : R[X] := X

@[simp] theorem zeroInf_zero : zeroInf (0 : R) = 1 := by simp [zeroInf]

/-- The zero legs agree on the overlap up to the unit `t`:
`(1 - θ₀ T⁻¹) · T = T - θ₀`. -/
theorem zero_legs_overlap (θ₀ : R) :
    chartInf R (zeroInf θ₀) * chart0 R X = chart0 R (zero0 θ₀) := by
  simp only [zeroInf, zero0, map_sub, map_one, map_mul, chartInf_C, chartInf_X,
    chart0_X, chart0_C]
  rw [sub_mul, one_mul, mul_assoc, ← LaurentPolynomial.T_add]
  norm_num [LaurentPolynomial.T_zero]

/-- Shtuka conditions on ℙ¹ with zero `θ₀` and pole `∞`, chart by chart:
chart 0 has zero `t - θ₀` and no pole (`j` iso); chart ∞ has pole `s` and zero `1 - θ₀ s`. -/
structure P1ShtukaData.IsShtuka {F : P1Frob R} (S : P1ShtukaData F) (r : ℕ) (θ₀ : R) :
    Prop where
  on0 : S.S0.IsShtuka r (zero0 θ₀) 1
  onInf : S.SInf.IsShtuka r (zeroInf θ₀) poleInf

/-- A rank-`r` Drinfeld shtuka on ℙ¹_R with zero `θ₀` and pole at `∞`. -/
structure P1Shtuka (F : P1Frob R) (r : ℕ) where
  θ₀ : R
  data : P1ShtukaData F
  isShtuka : data.IsShtuka r θ₀

variable {F : P1Frob R} {r : ℕ}

/-- On chart 0 (no pole) `j` is bijective. -/
theorem P1ShtukaData.IsShtuka.j_bijective_chart0 {S : P1ShtukaData F} {θ₀ : R}
    (h : S.IsShtuka r θ₀) : Function.Bijective S.S0.j.hom :=
  ⟨h.on0.j_injective, surjective_of_isLineOn_one _ h.on0.coker_j⟩

/-- On chart ∞, if the zero does not reach it (`θ₀ = 0`), the linearized `t` is bijective. -/
theorem P1ShtukaData.IsShtuka.tLin_bijective_chartInf {S : P1ShtukaData F}
    (h : S.IsShtuka r 0) : Function.Bijective S.SInf.tLin.hom := by
  refine ⟨h.onInf.t_injective, surjective_of_isLineOn_one _ ?_⟩
  have h' := h.onInf.coker_t
  rwa [zeroInf_zero] at h'

end P1

/-! # General affine curves over `𝔽_q`

The curve is `Spec A` for any `𝔽_q`-algebra `A` (for a smooth affine curve: `A` a
finitely generated Dedekind domain), the base is `Spec R`, and the product is
`Spec (A ⊗_{𝔽_q} R)` with `τ = id_A ⊗ σR`. Legs are `R`-points `χ : A →ₐ R`; the
graph of `χ` is the kernel of `a ⊗ r ↦ χ(a) r`. -/

section Curve

variable (Fq : Type u) [Field Fq] [Fintype Fq]
variable (A : Type u) [CommRing A] [Algebra Fq A]
variable {R : Type u} [CommRing R] [Algebra Fq R] (σR : R →+* R) [IsQFrobenius Fq R σR]

/-- `τ = id_A ⊗ σR` on `A ⊗_{𝔽_q} R`. -/
def tauCurve : A ⊗[Fq] R →+* A ⊗[Fq] R :=
  (Algebra.TensorProduct.map (AlgHom.id Fq A) (frobAlgHom Fq σR)).toRingHom

variable {A}

/-- Graph of the `R`-point `χ` of the curve: kernel of `a ⊗ r ↦ χ(a) r`. -/
def legIdeal (χ : A →ₐ[Fq] R) : Ideal (A ⊗[Fq] R) :=
  RingHom.ker (Algebra.TensorProduct.productMap χ (AlgHom.id Fq R)).toRingHom

end Curve

section Ideals

/-- `Q` is a line bundle on `V(I)`: annihilator exactly `I`, locally cyclic. -/
def IsLineOnIdeal {B : Type u} [CommRing B] (Q : Type*) [AddCommGroup Q] [Module B Q]
    (I : Ideal B) : Prop :=
  Module.annihilator B Q = I ∧
    ∀ p : PrimeSpectrum B, ∃ m : LocalizedModule p.asIdeal.primeCompl Q,
      Submodule.span (Localization.AtPrime p.asIdeal) {m} = ⊤

theorem isLineOnIdeal_span_singleton {B : Type u} [CommRing B] (Q : Type*) [AddCommGroup Q]
    [Module B Q] (z : B) : IsLineOnIdeal Q (Ideal.span {z}) ↔ IsLineOn Q z :=
  Iff.rfl

/-- Shtuka conditions with legs given by ideals (graphs of points of a general curve). -/
structure ShtukaData.IsShtukaAt {B : Type u} [CommRing B] {τ : B →+* B} (S : ShtukaData τ)
    (r : ℕ) (zero pole : Ideal B) : Prop where
  rank_E : IsLocallyFreeOfRank B S.E r
  rank_E' : IsLocallyFreeOfRank B S.E' r
  j_injective : Function.Injective S.j.hom
  t_injective : Function.Injective S.tLin.hom
  coker_j : IsLineOnIdeal (S.E' ⧸ LinearMap.range S.j.hom) pole
  coker_t : IsLineOnIdeal (S.E' ⧸ LinearMap.range S.tLin.hom) zero

/-- Principal legs recover the earlier definition. -/
theorem ShtukaData.isShtuka_iff_isShtukaAt {B : Type u} [CommRing B] {τ : B →+* B}
    (S : ShtukaData τ) (r : ℕ) (zero pole : B) :
    S.IsShtuka r zero pole ↔ S.IsShtukaAt r (Ideal.span {zero}) (Ideal.span {pole}) :=
  ⟨fun h => ⟨h.rank_E, h.rank_E', h.j_injective, h.t_injective, h.coker_j, h.coker_t⟩,
    fun h => ⟨h.rank_E, h.rank_E', h.j_injective, h.t_injective, h.coker_j, h.coker_t⟩⟩

end Ideals

section CurveShtuka

variable (Fq : Type u) [Field Fq] [Fintype Fq]
variable (A : Type u) [CommRing A] [Algebra Fq A]
variable {R : Type u} [CommRing R] [Algebra Fq R] (σR : R →+* R) [IsQFrobenius Fq R σR]

/-- Rank-`r` Drinfeld shtuka on the smooth affine curve `Spec A` (`A` a finitely generated
Dedekind `𝔽_q`-algebra) over `Spec R`, with zero `χ₀` and pole `χinf`. -/
structure AffineCurveShtuka [IsDedekindDomain A] [Algebra.FiniteType Fq A] (r : ℕ) where
  χ₀ : A →ₐ[Fq] R
  χinf : A →ₐ[Fq] R
  data : ShtukaData (tauCurve Fq A σR)
  isShtuka : data.IsShtukaAt r (legIdeal Fq χ₀) (legIdeal Fq χinf)
  legs_disjoint : legIdeal Fq χ₀ ⊔ legIdeal Fq χinf = ⊤

end CurveShtuka

/-- Drinfeld shtuka on `ℙ¹_R` with the `𝔽_q`-Frobenius of `R` on both charts. -/
structure P1DrinfeldShtuka (Fq : Type u) [Field Fq] [Fintype Fq] {R : Type u} [CommRing R]
    [Algebra Fq R] (σR : R →+* R) [IsQFrobenius Fq R σR] (r : ℕ) where
  sht : P1Shtuka (P1Frob.ofBase σR) r

/-! # Shtukas on `X ×_{𝔽_q} S` via an affine cover (general curves, general bases)

Chart-based (descent-data) definition. `X ×_{𝔽_q} S` is given by an affine cover `{Spec Bᵢ}`
with affine double overlaps `Spec Bᵢₖ` and triple overlaps `Spec Bᵢₖₗ` (true for any
separated `X ×_{𝔽_q} S`), a Frobenius `id_X × Frob_S` on each chart compatible with the
restriction maps, and on each chart shtuka data glued by isomorphisms on double overlaps
satisfying the cocycle condition on triple overlaps. This covers any curve `X` (projective or
not) and any separated base `S`; `ℙ¹` above is the two-chart case. Not formalized here:
building a `FrobCover` from an `AlgebraicGeometry.Scheme`, and the equivalence with the
sheaf-theoretic definition. -/

section Glued

/-- `g^* f^* M ≅ g'^* f'^* M` whenever `g ∘ f = g' ∘ f'`. -/
def reBase {A B B' C : Type u} [CommRing A] [CommRing B] [CommRing B'] [CommRing C]
    {f : A →+* B} {g : B →+* C} {f' : A →+* B'} {g' : B' →+* C}
    (h : g.comp f = g'.comp f') (M : ModuleCat.{u} A) :
    (ModuleCat.extendScalars g).obj ((ModuleCat.extendScalars f).obj M) ≅
      (ModuleCat.extendScalars g').obj ((ModuleCat.extendScalars f').obj M) :=
  ((ModuleCat.extendScalarsComp f g).app M).symm ≪≫ extendScalarsCongr h M ≪≫
    (ModuleCat.extendScalarsComp f' g').app M

/-- An affine cover of `X ×_{𝔽_q} S` with affine double/triple overlaps and a compatible
Frobenius `id_X × Frob_S` on charts and double overlaps. -/
structure FrobCover (ι : Type*) where
  B : ι → CommRingCat.{u}
  B2 : ι → ι → CommRingCat.{u}
  B3 : ι → ι → ι → CommRingCat.{u}
  /-- restriction `Uᵢ ⊇ Uᵢ ∩ Uₖ` -/
  left : ∀ i k, B i →+* B2 i k
  /-- restriction `Uₖ ⊇ Uᵢ ∩ Uₖ` -/
  right : ∀ i k, B k →+* B2 i k
  p12 : ∀ i k l, B2 i k →+* B3 i k l
  p23 : ∀ i k l, B2 k l →+* B3 i k l
  p13 : ∀ i k l, B2 i l →+* B3 i k l
  tri_i : ∀ i k l, (p13 i k l).comp (left i l) = (p12 i k l).comp (left i k)
  tri_k : ∀ i k l, (p12 i k l).comp (right i k) = (p23 i k l).comp (left k l)
  tri_l : ∀ i k l, (p23 i k l).comp (right k l) = (p13 i k l).comp (right i l)
  frob : ∀ i, B i →+* B i
  frob2 : ∀ i k, B2 i k →+* B2 i k
  frob_left : ∀ i k, (frob2 i k).comp (left i k) = (left i k).comp (frob i)
  frob_right : ∀ i k, (frob2 i k).comp (right i k) = (right i k).comp (frob k)

variable {ι : Type*}

/-- Shtuka data on each chart, glued on double overlaps (compatibly with `j` and `t`),
with the cocycle condition on triple overlaps for `E` and `E'`. -/
structure GluedShtukaData (F : FrobCover.{u} ι) where
  S : ∀ i, ShtukaData (F.frob i)
  φ : ∀ i k, (ModuleCat.extendScalars (F.left i k)).obj (S i).E ≅
    (ModuleCat.extendScalars (F.right i k)).obj (S k).E
  φ' : ∀ i k, (ModuleCat.extendScalars (F.left i k)).obj (S i).E' ≅
    (ModuleCat.extendScalars (F.right i k)).obj (S k).E'
  comm_j : ∀ i k, (ModuleCat.extendScalars (F.left i k)).map (S i).j ≫ (φ' i k).hom =
    (φ i k).hom ≫ (ModuleCat.extendScalars (F.right i k)).map (S k).j
  comm_t : ∀ i k, (ModuleCat.extendScalars (F.frob2 i k)).map (φ i k).hom ≫
      baseChangeTLin (F.right i k) (F.frob_right i k) (S k) =
    baseChangeTLin (F.left i k) (F.frob_left i k) (S i) ≫ (φ' i k).hom
  cocycle : ∀ i k l,
    reBase (F.tri_i i k l) (S i).E ≪≫ (ModuleCat.extendScalars (F.p12 i k l)).mapIso (φ i k) ≪≫
      reBase (F.tri_k i k l) (S k).E ≪≫ (ModuleCat.extendScalars (F.p23 i k l)).mapIso (φ k l) ≪≫
      reBase (F.tri_l i k l) (S l).E =
    (ModuleCat.extendScalars (F.p13 i k l)).mapIso (φ i l)
  cocycle' : ∀ i k l,
    reBase (F.tri_i i k l) (S i).E' ≪≫ (ModuleCat.extendScalars (F.p12 i k l)).mapIso (φ' i k) ≪≫
      reBase (F.tri_k i k l) (S k).E' ≪≫ (ModuleCat.extendScalars (F.p23 i k l)).mapIso (φ' k l) ≪≫
      reBase (F.tri_l i k l) (S l).E' =
    (ModuleCat.extendScalars (F.p13 i k l)).mapIso (φ' i l)

/-- Zero and pole as ideals on each chart (graphs of `S`-points of `X`), agreeing on
overlaps, and disjoint. -/
structure GluedLegs (F : FrobCover.{u} ι) where
  zero : ∀ i, Ideal (F.B i)
  pole : ∀ i, Ideal (F.B i)
  zero_compat : ∀ i k, Ideal.map (F.left i k) (zero i) = Ideal.map (F.right i k) (zero k)
  pole_compat : ∀ i k, Ideal.map (F.left i k) (pole i) = Ideal.map (F.right i k) (pole k)
  disjoint : ∀ i, zero i ⊔ pole i = ⊤

/-- Rank-`r` Drinfeld shtuka on `X ×_{𝔽_q} S`, given on the affine cover `F`. -/
structure GluedShtuka (F : FrobCover.{u} ι) (r : ℕ) where
  legs : GluedLegs F
  data : GluedShtukaData F
  isShtuka : ∀ i, (data.S i).IsShtukaAt r (legs.zero i) (legs.pole i)

end Glued

/-! ## Axiom audit -/

#print axioms Hom.comp
#print axioms Iso.trans
#print axioms ofMatrices
#print axioms isLocallyFreeOfRank_pi
#print axioms toLin'_injective_of_mul_eq_smul
#print axioms ofMatrices_j_injective
#print axioms twistFwd_injective
#print axioms linOfMatrix_eq
#print axioms ofMatrices_t_injective
#print axioms isLineOn_coker_of_minuscule
#print axioms chart0_comm
#print axioms P1ShtukaData.IsShtuka.j_bijective_chart0
#print axioms P1ShtukaData.IsShtuka.tLin_bijective_chartInf
#print axioms zero_legs_overlap
#print axioms frobL_C
#print axioms frobL_T
#print axioms IsQFrobenius.map_algebraMap
#print axioms ShtukaData.isShtuka_iff_isShtukaAt

end Shtuka.Mod

end
