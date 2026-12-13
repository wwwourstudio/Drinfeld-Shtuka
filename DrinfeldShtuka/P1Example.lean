import DrinfeldShtuka.Scheme

universe u

/-! # Part IV. Free base change as an isomorphism, matrix morphisms, and an explicit
rank-2 shtuka on `ℙ¹` (chart level) -/

noncomputable section

open CategoryTheory Polynomial
open scoped Matrix

namespace Shtuka.Mod

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

section FreeIso

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

/-- `twistFwd (1 ⊗ v) = f(v)`. -/
theorem twistFwd_unit (r : ℕ) (v : Fin r → R) :
    (twistFwd f r).hom (toTw f ((unitFree f r).hom v)) = fun i => f (v i) := by
  have h : (ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _ (twistFwd f r) =
      semilinearOfMatrix f 1 := by
    simp only [twistFwd, linOfMatrix, Equiv.apply_symm_apply]
  rw [Adjunction.homEquiv_unit] at h
  have h1 := congrArg (fun φ => ModuleCat.Hom.hom φ v) h
  have h2 : ((semilinearOfMatrix f 1).hom v : Fin r → S) = fun i => f (v i) := by
    show (1 : Matrix (Fin r) (Fin r) S) *ᵥ (fun i => f (v i)) = _
    rw [Matrix.one_mulVec]
  exact h1.trans h2

theorem map_single_one {r : ℕ} (k : Fin r) :
    (fun i => f ((Pi.single k (1 : R) : Fin r → R) i)) = (Pi.single k (1 : S) : Fin r → S) := by
  funext i
  by_cases h : i = k
  · subst h; simp
  · simp [h]

theorem twistBwd_comp_twistFwd (r : ℕ) : twistBwd f r ≫ twistFwd f r = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  show (twistFwd f r).hom
      (∑ k, w k • toTw f ((unitFree f r).hom (Pi.single k (1 : R) : Fin r → R))) = w
  have hk : ∀ k : Fin r,
      (twistFwd f r).hom (toTw f ((unitFree f r).hom (Pi.single k (1 : R) : Fin r → R))) =
        (Pi.single k (1 : S) : Fin r → S) :=
    fun k => (twistFwd_unit f r _).trans (map_single_one f k)
  rw [map_sum]
  simp only [map_smul]
  refine (Finset.sum_congr rfl fun k _ => congrArg (fun y => w k • y) (hk k)).trans ?_
  exact (pi_eq_sum_single (R := S) w).symm

/-- `f*(R^r) ≅ S^r`. -/
def extendScalarsFreeIso (r : ℕ) : TwistFree f r ≅ ModuleCat.of S (Fin r → S) where
  hom := twistFwd f r
  inv := twistBwd f r
  hom_inv_id := twistFwd_comp_twistBwd f r
  inv_hom_id := twistBwd_comp_twistFwd f r

end FreeIso

section MatrixRange

variable {A : Type u} [CommRing A] (τ : A →+* A)

/-- For the free model, `range tLin = range T`. -/
theorem ofMatrices_tLin_range {r : ℕ} (J T : Matrix (Fin r) (Fin r) A) :
    LinearMap.range (ofMatrices τ J T).tLin.hom = LinearMap.range (Matrix.toLin' T) := by
  rw [show (ofMatrices τ J T).tLin = linOfMatrix τ T from rfl, linOfMatrix_eq]
  have hsurj : LinearMap.range (twistFwd τ r).hom = ⊤ :=
    LinearMap.range_eq_top.mpr fun w =>
      ⟨(twistBwd τ r).hom w, congrArg (fun φ => ModuleCat.Hom.hom φ w) (twistBwd_comp_twistFwd τ r)⟩
  exact LinearMap.range_comp_of_range_eq_top (Matrix.toLin' T) hsurj

end MatrixRange

section MatrixMorphisms

variable {A : Type u} [CommRing A] (τ : A →+* A)

/-- An intertwining matrix `H` (`J H = H J`, `H T = T τ(H)`) is an endomorphism of the
free shtuka data. -/
def homOfMatrix {r : ℕ} (J T H : Matrix (Fin r) (Fin r) A)
    (hJ : J * H = H * J) (hT : H * T = T * H.map τ) :
    Hom (ofMatrices τ J T) (ofMatrices τ J T) where
  mat := ModuleCat.ofHom (Matrix.toLin' H)
  mat' := ModuleCat.ofHom (Matrix.toLin' H)
  comm_j := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro (v : Fin r → A)
    show H *ᵥ (J *ᵥ v) = J *ᵥ (H *ᵥ v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hJ]
  comm_t := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro (v : Fin r → A)
    show H *ᵥ (T *ᵥ fun i => τ (v i)) = T *ᵥ fun i => τ ((H *ᵥ v) i)
    have hmap : (fun i => τ ((H *ᵥ v) i)) = H.map τ *ᵥ fun i => τ (v i) := by
      funext i
      simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
    rw [hmap, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hT]

/-- An invertible intertwining matrix is an automorphism of the free shtuka data. -/
def isoOfMatrix {r : ℕ} (J T H Hinv : Matrix (Fin r) (Fin r) A)
    (hJ : J * H = H * J) (hT : H * T = T * H.map τ)
    (h1 : H * Hinv = 1) (h2 : Hinv * H = 1) :
    Iso (ofMatrices τ J T) (ofMatrices τ J T) where
  hom := homOfMatrix τ J T H hJ hT
  inv := homOfMatrix τ J T Hinv
    (by
      calc J * Hinv = (Hinv * H) * J * Hinv := by rw [h2, Matrix.one_mul]
        _ = Hinv * (H * J) * Hinv := by simp only [Matrix.mul_assoc]
        _ = Hinv * (J * H) * Hinv := by rw [← hJ]
        _ = Hinv * J * (H * Hinv) := by simp only [Matrix.mul_assoc]
        _ = Hinv * J := by rw [h1, Matrix.mul_one])
    (by
      have h1' : H.map τ * Hinv.map τ = 1 := by
        rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero τ) (map_one τ)]
      calc Hinv * T = Hinv * T * (H.map τ * Hinv.map τ) := by rw [h1', Matrix.mul_one]
        _ = Hinv * (T * H.map τ) * Hinv.map τ := by simp only [Matrix.mul_assoc]
        _ = Hinv * (H * T) * Hinv.map τ := by rw [← hT]
        _ = (Hinv * H) * T * Hinv.map τ := by simp only [Matrix.mul_assoc]
        _ = T * Hinv.map τ := by rw [h2, Matrix.one_mul])
  hom_inv := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro (v : Fin r → A)
    show Hinv *ᵥ (H *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  hom_inv' := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro (v : Fin r → A)
    show Hinv *ᵥ (H *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  inv_hom := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro (v : Fin r → A)
    show H *ᵥ (Hinv *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  inv_hom' := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro (v : Fin r → A)
    show H *ᵥ (Hinv *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]

end MatrixMorphisms

section CompanionLineBundles

variable {A : Type u} [CommRing A]

/-- Cokernel of the companion matrix `[[0, -z], [1, c]]` is a line bundle on `V(z)`. -/
theorem companion_isLineOn (c z : A) (hz : z ∈ nonZeroDivisors A) :
    IsLineOn ((Fin 2 → A) ⧸ LinearMap.range (Matrix.toLin' !![(0 : A), -z; 1, c])) z := by
  have hJB : !![(0 : A), -z; 1, c] * !![c, z; -1, (0 : A)] =
      z • (1 : Matrix (Fin 2) (Fin 2) A) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hBJ : !![c, z; -1, (0 : A)] * !![(0 : A), -z; 1, c] =
      z • (1 : Matrix (Fin 2) (Fin 2) A) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hdet : ∃ w : Aˣ, (!![(0 : A), -z; 1, c]).det = w * z :=
    ⟨1, by simp [Matrix.det_fin_two]⟩
  have hcok : CokerRankOne !![(0 : A), -z; 1, c] z := by
    unfold CokerRankOne
    rw [eq_top_iff]
    intro x _
    have hneg1 : (-1 : A) ∈ Ideal.span
        (insert z (Set.range fun ij : Fin 2 × Fin 2 =>
          (!![(0 : A), -z; 1, c]).adjugate ij.1 ij.2)) := by
      apply Ideal.subset_span
      right
      exact ⟨(1, 0), by simp [Matrix.adjugate_fin_two]⟩
    have h1 : (1 : A) ∈ Ideal.span
        (insert z (Set.range fun ij : Fin 2 × Fin 2 =>
          (!![(0 : A), -z; 1, c]).adjugate ij.1 ij.2)) := by
      simpa using neg_mem hneg1
    simpa using Ideal.mul_mem_left _ x h1
  exact isLineOn_coker_of_minuscule hz hJB hBJ hdet hcok (by decide)

/-- Cokernel of `diag(1, z)` is a line bundle on `V(z)`. -/
theorem diag_one_isLineOn (z : A) (hz : z ∈ nonZeroDivisors A) :
    IsLineOn ((Fin 2 → A) ⧸ LinearMap.range (Matrix.toLin' !![(1 : A), 0; 0, z])) z := by
  have hJB : !![(1 : A), 0; 0, z] * !![z, 0; 0, (1 : A)] =
      z • (1 : Matrix (Fin 2) (Fin 2) A) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hBJ : !![z, 0; 0, (1 : A)] * !![(1 : A), 0; 0, z] =
      z • (1 : Matrix (Fin 2) (Fin 2) A) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hdet : ∃ w : Aˣ, (!![(1 : A), 0; 0, z]).det = w * z :=
    ⟨1, by simp [Matrix.det_fin_two]⟩
  have hcok : CokerRankOne !![(1 : A), 0; 0, z] z := by
    unfold CokerRankOne
    rw [eq_top_iff]
    intro x _
    have h1 : (1 : A) ∈ Ideal.span
        (insert z (Set.range fun ij : Fin 2 × Fin 2 =>
          (!![(1 : A), 0; 0, z]).adjugate ij.1 ij.2)) := by
      apply Ideal.subset_span
      right
      exact ⟨(1, 1), by simp [Matrix.adjugate_fin_two]⟩
    simpa using Ideal.mul_mem_left _ x h1
  exact isLineOn_coker_of_minuscule hz hJB hBJ hdet hcok (by decide)

end CompanionLineBundles

section CompanionP1

variable {R : Type u} [CommRing R] [IsDomain R] (σR : R →+* R) (a θ₀ : R)

/-- Chart 0 (`t`): `j = 1` (no pole), `t = [[0, -(t-θ₀)], [1, a]]`. -/
def compJ0 : Matrix (Fin 2) (Fin 2) R[X] := 1
def compT0 : Matrix (Fin 2) (Fin 2) R[X] := !![0, -(zero0 θ₀); 1, C a]
/-- Chart ∞ (`s = 1/t`): `j = diag(1, s)` (pole at `∞`), `t = [[0, -(1-θ₀s)], [1, a s]]`. -/
def compJInf : Matrix (Fin 2) (Fin 2) R[X] := !![1, 0; 0, poleInf]
def compTInf : Matrix (Fin 2) (Fin 2) R[X] := !![0, -(zeroInf θ₀); 1, C a * X]
/-- Gluing of `E` on the overlap: `diag(1, T)`. -/
def gluePhiMat : Matrix (Fin 2) (Fin 2) (LaurentPolynomial R) := !![1, 0; 0, LaurentPolynomial.T 1]

omit [IsDomain R] in
theorem zero0_mem_nzd : zero0 θ₀ ∈ nonZeroDivisors R[X] :=
  (Polynomial.monic_X_sub_C θ₀).mem_nonZeroDivisors

omit [IsDomain R] in
theorem poleInf_mem_nzd : (poleInf : R[X]) ∈ nonZeroDivisors R[X] :=
  Polynomial.monic_X.mem_nonZeroDivisors

theorem zeroInf_mem_nzd : zeroInf θ₀ ∈ nonZeroDivisors R[X] := by
  apply mem_nonZeroDivisors_of_ne_zero
  intro h
  have h0 := congrArg (fun p : R[X] => p.coeff 0) h
  simp [zeroInf] at h0

theorem compS0_isShtuka :
    (ofMatrices (tau σR) (compJ0 (R := R)) (compT0 a θ₀)).IsShtuka 2 (zero0 θ₀) 1 := by
  have h1_nzd : (1 : R[X]) ∈ nonZeroDivisors R[X] := Submonoid.one_mem _
  have hT_inv : !![C a, zero0 θ₀; -1, (0 : R[X])] * compT0 a θ₀ =
      zero0 θ₀ • (1 : Matrix (Fin 2) (Fin 2) R[X]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [compT0, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨isLocallyFreeOfRank_pi R[X] 2, isLocallyFreeOfRank_pi R[X] 2, ?_, ?_, ?_, ?_⟩
  · exact ofMatrices_j_injective (tau σR) compJ0 (compT0 a θ₀) 1 1 h1_nzd (by simp [compJ0])
  · exact ofMatrices_t_injective (tau σR) compJ0 (compT0 a θ₀)
      !![C a, zero0 θ₀; -1, 0] (zero0 θ₀) (zero0_mem_nzd θ₀) hT_inv
  · change IsLineOn ((Fin 2 → R[X]) ⧸ LinearMap.range (Matrix.toLin' (compJ0 (R := R)))) 1
    rw [compJ0, Matrix.one_fin_two]
    exact diag_one_isLineOn 1 h1_nzd
  · rw [ofMatrices_tLin_range]
    exact companion_isLineOn (C a) (zero0 θ₀) (zero0_mem_nzd θ₀)

theorem compSInf_isShtuka :
    (ofMatrices (tau σR) (compJInf (R := R)) (compTInf a θ₀)).IsShtuka 2
      (zeroInf θ₀) (poleInf (R := R)) := by
  have hJ_inv : !![(poleInf : R[X]), 0; 0, (1 : R[X])] * compJInf (R := R) =
      (poleInf : R[X]) • (1 : Matrix (Fin 2) (Fin 2) R[X]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [compJInf, Matrix.mul_apply, Fin.sum_univ_two]
  have hT_inv : !![C a * X, zeroInf θ₀; -1, (0 : R[X])] * compTInf a θ₀ =
      zeroInf θ₀ • (1 : Matrix (Fin 2) (Fin 2) R[X]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [compTInf, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf
  refine ⟨isLocallyFreeOfRank_pi R[X] 2, isLocallyFreeOfRank_pi R[X] 2, ?_, ?_, ?_, ?_⟩
  · exact ofMatrices_j_injective (tau σR) (compJInf (R := R)) (compTInf a θ₀)
      !![(poleInf : R[X]), 0; 0, (1 : R[X])] (poleInf : R[X]) (poleInf_mem_nzd (R := R)) hJ_inv
  · exact ofMatrices_t_injective (tau σR) (compJInf (R := R)) (compTInf a θ₀)
      !![C a * X, zeroInf θ₀; -1, (0 : R[X])] (zeroInf θ₀) (zeroInf_mem_nzd θ₀) hT_inv
  · change IsLineOn ((Fin 2 → R[X]) ⧸ LinearMap.range (Matrix.toLin' (compJInf (R := R))))
      (poleInf : R[X])
    rw [compJInf]
    exact diag_one_isLineOn (poleInf : R[X]) (poleInf_mem_nzd (R := R))
  · rw [ofMatrices_tLin_range]
    exact companion_isLineOn (C a * X) (zeroInf θ₀) (zeroInf_mem_nzd θ₀)

omit [IsDomain R] in
theorem T_neg_one_mul_T_one :
    (LaurentPolynomial.T (-1) : LaurentPolynomial R) * LaurentPolynomial.T 1 = 1 := by
  rw [← LaurentPolynomial.T_add]
  norm_num [LaurentPolynomial.T_zero]

omit [IsDomain R] in
theorem chartInf_zeroInf_mul_T (θ : R) :
    chartInf R (zeroInf θ) * LaurentPolynomial.T 1 = chart0 R (zero0 θ) := by
  rw [← chart0_X]
  exact zero_legs_overlap θ

omit [IsDomain R] in
/-- Gluing of `j` on the overlap: `J₀ = J∞ · φ`. -/
theorem comp_gluing_j :
    (compJ0 (R := R)).map (chart0 R) =
      (compJInf (R := R)).map (chartInf R) * gluePhiMat (R := R) := by
  have hJ0 : (compJ0 (R := R)).map (chart0 R) =
      !![(1 : LaurentPolynomial R), 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [compJ0]
  have hJInf : (compJInf (R := R)).map (chartInf R) =
      !![(1 : LaurentPolynomial R), 0; 0, LaurentPolynomial.T (-1)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [compJInf, poleInf]
  rw [hJ0, hJInf, gluePhiMat, Matrix.mul_fin_two]
  simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, T_neg_one_mul_T_one]

omit [IsDomain R] in
/-- Gluing of `t` on the overlap: `T₀ = T∞ · τ(φ)`. -/
theorem comp_gluing_t :
    (compT0 a θ₀).map (chart0 R) =
      (compTInf a θ₀).map (chartInf R) * (gluePhiMat (R := R)).map (frobL σR) := by
  have hT0 : (compT0 a θ₀).map (chart0 R) =
      !![(0 : LaurentPolynomial R), -chart0 R (zero0 θ₀); 1, LaurentPolynomial.C a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [compT0]
  have hTInf : (compTInf a θ₀).map (chartInf R) =
      !![(0 : LaurentPolynomial R), -chartInf R (zeroInf θ₀);
        1, LaurentPolynomial.C a * LaurentPolynomial.T (-1)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [compTInf]
  have hPhi : (gluePhiMat (R := R)).map (frobL σR) =
      !![(1 : LaurentPolynomial R), 0; 0, LaurentPolynomial.T 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gluePhiMat]
  rw [hT0, hTInf, hPhi, Matrix.mul_fin_two]
  simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, neg_mul, mul_assoc,
    T_neg_one_mul_T_one, chartInf_zeroInf_mul_T]

end CompanionP1

#print axioms extendScalarsFreeIso
#print axioms ofMatrices_tLin_range
#print axioms isoOfMatrix
#print axioms compS0_isShtuka
#print axioms compSInf_isShtuka
#print axioms comp_gluing_j
#print axioms comp_gluing_t

end Shtuka.Mod

end
