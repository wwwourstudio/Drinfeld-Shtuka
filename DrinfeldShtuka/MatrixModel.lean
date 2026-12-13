import Mathlib

/-! # Part I -/

/-!
# Drinfeld Shtukas in Lean 4 (affine, matrix model)

Setting.
* Base ring `R` of characteristic `p` with a `q`-Frobenius `σR : R →+* R`,
  `σR x = x ^ q`, `q = pⁿ`, `n > 0`.
* Coefficient curve: the affine line `A = 𝔽_q[t]`, so `A ⊗ R = R[t] = R[X]`.
* `τ = Frob_R ⊗ id` on `R[t]`: Frobenius on coefficients, **fixes `t`** (`tau_X`).
* Legs are graphs of points `θ : R`, i.e. the divisors `t − θ`.

Contents.
1. Frobenius twist on matrices; base change of the twist.
2. Rank-1 cokernel condition (`CokerRankOne`): `z` and the `(r−1)`-minors
   (= adjugate entries) generate the unit ideal.
3. One-leg effective A-motives `EffAMotive` over any `(S, σ)`:
   `Φ : σ*E → E`, `Φ Ψ = Ψ Φ = z • 1`; minuscule = `det Φ = unit · z` + rank-1 cokernel.
   Morphisms, isomorphisms, gauge action, base change.
4. Two-leg shtukas `TwoLegShtuka` (Drinfeld's definition): `E →j E' ←t σ*E`,
   `coker j` at the pole, `coker t` at the zero. Morphisms, isomorphisms, base change;
   embedding of one-leg A-motives.
5. Over `R[t]`: `DrinfeldAMotive` (one leg) and `DrinfeldShtuka` (zero + pole).
6. Examples: Carlitz motive; motive of the rank-2 Drinfeld module `φ_t = θ + g τ + Δ τ²`.
7. Concrete case over `𝔽₂[θ]` with `θ ↦ θ²` (`t` fixed).

Conventions: column convention, so a morphism `g` satisfies `g Φ₁ = Φ₂ σ(g)`.
Scope: free modules (matrices) on the affine line; no projective curve, no stacks.
-/

noncomputable section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Polynomial

namespace Shtuka

/-! ## 1. Frobenius twist on matrices -/

section Twist

variable {S : Type*} [CommRing S] (σ : S →+* S)

/-- `σ*` on matrices: apply `σ` entrywise. -/
def frobMat {r : ℕ} (A : Matrix (Fin r) (Fin r) S) : Matrix (Fin r) (Fin r) S :=
  A.map σ

lemma frobMat_mul {r : ℕ} (A B : Matrix (Fin r) (Fin r) S) :
    frobMat σ (A * B) = frobMat σ A * frobMat σ B := by
  unfold frobMat
  exact Matrix.map_mul

lemma frobMat_one (r : ℕ) : frobMat σ (1 : Matrix (Fin r) (Fin r) S) = 1 := by
  unfold frobMat
  exact Matrix.map_one σ (map_zero σ) (map_one σ)

lemma frobMat_smul {r : ℕ} (c : S) (A : Matrix (Fin r) (Fin r) S) :
    frobMat σ (c • A) = σ c • frobMat σ A := by
  ext i j
  simp [frobMat]

lemma frobMat_det {r : ℕ} (A : Matrix (Fin r) (Fin r) S) :
    (frobMat σ A).det = σ A.det := by
  simpa [frobMat] using (σ.map_det A).symm

/-- If `A B = c • 1` then `det A · det B = c ^ r`. -/
lemma det_mul_det_of_mul_eq_smul {r : ℕ} {A B : Matrix (Fin r) (Fin r) S} {c : S}
    (h : A * B = c • (1 : Matrix (Fin r) (Fin r) S)) :
    A.det * B.det = c ^ r := by
  rw [← Matrix.det_mul, h, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

variable {S' : Type*} [CommRing S']

/-- `(c • 1).map f = f c • 1`. -/
lemma map_smul_one {r : ℕ} (f : S →+* S') (c : S) :
    (c • (1 : Matrix (Fin r) (Fin r) S)).map f = f c • (1 : Matrix (Fin r) (Fin r) S') := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-- Base change commutes with the Frobenius twist when `f ∘ σ = σ' ∘ f`. -/
lemma frobMat_map {r : ℕ} {σ' : S' →+* S'} (f : S →+* S')
    (hf : ∀ x, f (σ x) = σ' (f x)) (A : Matrix (Fin r) (Fin r) S) :
    frobMat σ' (A.map f) = (frobMat σ A).map f := by
  ext i j
  simp [frobMat, hf]

end Twist

/-! ## 2. Rank-1 cokernel condition -/

section CokerRankOne

variable {S : Type*} [CommRing S]

/-- `coker A` is locally free of rank 1 on `V(z)`: the leg `z` together with the
`(r−1)`-minors of `A` (the adjugate entries) generate the unit ideal, i.e. `A mod z`
has rank exactly `r − 1` at every point. -/
def CokerRankOne {r : ℕ} (A : Matrix (Fin r) (Fin r) S) (z : S) : Prop :=
  Ideal.span (insert z (Set.range fun ij : Fin r × Fin r => A.adjugate ij.1 ij.2)) = ⊤

lemma cokerRankOne_of_isUnit_adjugate {r : ℕ} {A : Matrix (Fin r) (Fin r) S} {z : S}
    (i j : Fin r) (h : IsUnit (A.adjugate i j)) : CokerRankOne A z :=
  Ideal.eq_top_of_isUnit_mem _
    (Ideal.subset_span (Set.mem_insert_of_mem z ⟨(i, j), rfl⟩)) h

lemma cokerRankOne_of_isUnit_leg {r : ℕ} {A : Matrix (Fin r) (Fin r) S} {z : S}
    (hz : IsUnit z) : CokerRankOne A z :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert z _)) hz

end CokerRankOne

/-! ## 3. One-leg effective A-motives over `(S, σ)` -/

section OneLeg

variable {S : Type*} [CommRing S] (σ : S →+* S)

/-- Effective rank-`r` A-motive with one leg `z`:
`Φ : σ*E → E` injective, an isomorphism after inverting `z`. -/
structure EffAMotive (σ : S →+* S) (r : ℕ) (z : S) where
  phi : Matrix (Fin r) (Fin r) S
  psi : Matrix (Fin r) (Fin r) S
  phi_mul_psi : phi * psi = z • (1 : Matrix (Fin r) (Fin r) S)
  psi_mul_phi : psi * phi = z • (1 : Matrix (Fin r) (Fin r) S)

variable {σ}

/-- Minuscule bound at the leg: `det Φ = unit · z` and `coker Φ` is locally free of
rank 1 over `S/(z)`. -/
def EffAMotive.IsMinuscule {r : ℕ} {z : S} (M : EffAMotive σ r z) : Prop :=
  (∃ w : Sˣ, M.phi.det = w * z) ∧ CokerRankOne M.phi z

theorem EffAMotive.det_mul_det {r : ℕ} {z : S} (M : EffAMotive σ r z) :
    M.phi.det * M.psi.det = z ^ r :=
  det_mul_det_of_mul_eq_smul M.phi_mul_psi

theorem EffAMotive.det_dvd_leg_pow {r : ℕ} {z : S} (M : EffAMotive σ r z) :
    M.phi.det ∣ z ^ r :=
  ⟨M.psi.det, M.det_mul_det.symm⟩

/-- Away from the leg, `Φ` is invertible. -/
theorem EffAMotive.isUnit_det_of_isUnit_leg {r : ℕ} {z : S} (M : EffAMotive σ r z)
    (hz : IsUnit z) : IsUnit M.phi.det := by
  have h := hz.pow r
  rw [← M.det_mul_det] at h
  exact isUnit_of_mul_isUnit_left h

/-- Morphism `g : M₁ → M₂`: `g Φ₁ = Φ₂ σ(g)`. -/
structure AMotiveHom {r : ℕ} {z : S} (M₁ M₂ : EffAMotive σ r z) where
  mat : Matrix (Fin r) (Fin r) S
  comm : mat * M₁.phi = M₂.phi * frobMat σ mat

def AMotiveHom.id {r : ℕ} {z : S} (M : EffAMotive σ r z) : AMotiveHom M M where
  mat := 1
  comm := by rw [frobMat_one, Matrix.one_mul, Matrix.mul_one]

def AMotiveHom.comp {r : ℕ} {z : S} {M₁ M₂ M₃ : EffAMotive σ r z}
    (g : AMotiveHom M₂ M₃) (f : AMotiveHom M₁ M₂) : AMotiveHom M₁ M₃ where
  mat := g.mat * f.mat
  comm := by
    calc
      (g.mat * f.mat) * M₁.phi = g.mat * (f.mat * M₁.phi) := by rw [Matrix.mul_assoc]
      _ = g.mat * (M₂.phi * frobMat σ f.mat) := by rw [f.comm]
      _ = (g.mat * M₂.phi) * frobMat σ f.mat := by rw [Matrix.mul_assoc]
      _ = (M₃.phi * frobMat σ g.mat) * frobMat σ f.mat := by rw [g.comm]
      _ = M₃.phi * (frobMat σ g.mat * frobMat σ f.mat) := by rw [Matrix.mul_assoc]
      _ = M₃.phi * frobMat σ (g.mat * f.mat) := by rw [frobMat_mul]

/-- `det(g) · det(Φ₁) = det(Φ₂) · σ(det g)`. -/
theorem AMotiveHom.det_compat {r : ℕ} {z : S} {M₁ M₂ : EffAMotive σ r z}
    (f : AMotiveHom M₁ M₂) :
    f.mat.det * M₁.phi.det = M₂.phi.det * σ f.mat.det := by
  have h := congrArg Matrix.det f.comm
  simpa [Matrix.det_mul, frobMat_det] using h

structure AMotiveIso {r : ℕ} {z : S} (M₁ M₂ : EffAMotive σ r z) where
  hom : AMotiveHom M₁ M₂
  inv : AMotiveHom M₂ M₁
  hom_inv : hom.mat * inv.mat = 1
  inv_hom : inv.mat * hom.mat = 1

/-- Gauge transform by `U` (inverse `V`): `Φ ↦ U Φ σ(V)`, `Ψ ↦ σ(U) Ψ V`. -/
def EffAMotive.gauge {r : ℕ} {z : S} (M : EffAMotive σ r z)
    (U V : Matrix (Fin r) (Fin r) S) (hUV : U * V = 1) (hVU : V * U = 1) :
    EffAMotive σ r z where
  phi := U * M.phi * frobMat σ V
  psi := frobMat σ U * M.psi * V
  phi_mul_psi := by
    have h1 : frobMat σ V * frobMat σ U = 1 := by
      rw [← frobMat_mul, hVU, frobMat_one]
    calc
      U * M.phi * frobMat σ V * (frobMat σ U * M.psi * V)
          = U * M.phi * (frobMat σ V * frobMat σ U) * M.psi * V := by
            simp only [Matrix.mul_assoc]
      _ = U * (M.phi * M.psi) * V := by
            rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = z • (U * V) := by
            rw [M.phi_mul_psi, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = z • 1 := by rw [hUV]
  psi_mul_phi := by
    calc
      frobMat σ U * M.psi * V * (U * M.phi * frobMat σ V)
          = frobMat σ U * M.psi * (V * U) * M.phi * frobMat σ V := by
            simp only [Matrix.mul_assoc]
      _ = frobMat σ U * (M.psi * M.phi) * frobMat σ V := by
            rw [hVU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = z • (frobMat σ U * frobMat σ V) := by
            rw [M.psi_mul_phi, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = z • 1 := by rw [← frobMat_mul, hUV, frobMat_one]

/-- A gauge transform is an isomorphism. -/
def EffAMotive.gaugeIso {r : ℕ} {z : S} (M : EffAMotive σ r z)
    (U V : Matrix (Fin r) (Fin r) S) (hUV : U * V = 1) (hVU : V * U = 1) :
    AMotiveIso M (M.gauge U V hUV hVU) where
  hom :=
    { mat := U
      comm := by
        show U * M.phi = U * M.phi * frobMat σ V * frobMat σ U
        rw [Matrix.mul_assoc, ← frobMat_mul, hVU, frobMat_one, Matrix.mul_one] }
  inv :=
    { mat := V
      comm := by
        show V * (U * M.phi * frobMat σ V) = M.phi * frobMat σ V
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hVU, Matrix.one_mul] }
  hom_inv := hUV
  inv_hom := hVU

/-- Base change along `f : S →+* S'`. -/
def EffAMotive.baseChange {S' : Type*} [CommRing S'] (σ' : S' →+* S') (f : S →+* S')
    {r : ℕ} {z : S} (M : EffAMotive σ r z) : EffAMotive σ' r (f z) where
  phi := M.phi.map f
  psi := M.psi.map f
  phi_mul_psi := by rw [← Matrix.map_mul, M.phi_mul_psi, map_smul_one]
  psi_mul_phi := by rw [← Matrix.map_mul, M.psi_mul_phi, map_smul_one]

end OneLeg

/-! ## 4. Two-leg shtukas (Drinfeld's definition) -/

section TwoLeg

variable {S : Type*} [CommRing S] {σ : S →+* S}

/-- `E →j E' ←t σ*E`: `j` is a modification at the pole, `t` at the zero. -/
structure TwoLegShtuka (σ : S →+* S) (r : ℕ) (zero pole : S) where
  j : Matrix (Fin r) (Fin r) S
  jInv : Matrix (Fin r) (Fin r) S
  t : Matrix (Fin r) (Fin r) S
  tInv : Matrix (Fin r) (Fin r) S
  j_mul_jInv : j * jInv = pole • (1 : Matrix (Fin r) (Fin r) S)
  jInv_mul_j : jInv * j = pole • (1 : Matrix (Fin r) (Fin r) S)
  t_mul_tInv : t * tInv = zero • (1 : Matrix (Fin r) (Fin r) S)
  tInv_mul_t : tInv * t = zero • (1 : Matrix (Fin r) (Fin r) S)

/-- Both modifications are minuscule: `coker j`, `coker t` locally free of rank 1
on the pole and the zero. -/
def TwoLegShtuka.IsMinuscule {r : ℕ} {zero pole : S} (M : TwoLegShtuka σ r zero pole) :
    Prop :=
  ((∃ w : Sˣ, M.j.det = w * pole) ∧ CokerRankOne M.j pole) ∧
    ((∃ w : Sˣ, M.t.det = w * zero) ∧ CokerRankOne M.t zero)

theorem TwoLegShtuka.det_j {r : ℕ} {zero pole : S} (M : TwoLegShtuka σ r zero pole) :
    M.j.det * M.jInv.det = pole ^ r :=
  det_mul_det_of_mul_eq_smul M.j_mul_jInv

theorem TwoLegShtuka.det_t {r : ℕ} {zero pole : S} (M : TwoLegShtuka σ r zero pole) :
    M.t.det * M.tInv.det = zero ^ r :=
  det_mul_det_of_mul_eq_smul M.t_mul_tInv

/-- Morphism `(g : E₁ → E₂, g' : E₁' → E₂')` commuting with `j` and `t`. -/
structure TwoLegHom {r : ℕ} {zero pole : S} (M₁ M₂ : TwoLegShtuka σ r zero pole) where
  mat : Matrix (Fin r) (Fin r) S
  mat' : Matrix (Fin r) (Fin r) S
  comm_j : mat' * M₁.j = M₂.j * mat
  comm_t : mat' * M₁.t = M₂.t * frobMat σ mat

def TwoLegHom.id {r : ℕ} {zero pole : S} (M : TwoLegShtuka σ r zero pole) :
    TwoLegHom M M where
  mat := 1
  mat' := 1
  comm_j := by rw [Matrix.one_mul, Matrix.mul_one]
  comm_t := by rw [frobMat_one, Matrix.one_mul, Matrix.mul_one]

def TwoLegHom.comp {r : ℕ} {zero pole : S} {M₁ M₂ M₃ : TwoLegShtuka σ r zero pole}
    (g : TwoLegHom M₂ M₃) (f : TwoLegHom M₁ M₂) : TwoLegHom M₁ M₃ where
  mat := g.mat * f.mat
  mat' := g.mat' * f.mat'
  comm_j := by
    calc
      (g.mat' * f.mat') * M₁.j = g.mat' * (f.mat' * M₁.j) := by rw [Matrix.mul_assoc]
      _ = g.mat' * (M₂.j * f.mat) := by rw [f.comm_j]
      _ = (g.mat' * M₂.j) * f.mat := by rw [Matrix.mul_assoc]
      _ = (M₃.j * g.mat) * f.mat := by rw [g.comm_j]
      _ = M₃.j * (g.mat * f.mat) := by rw [Matrix.mul_assoc]
  comm_t := by
    calc
      (g.mat' * f.mat') * M₁.t = g.mat' * (f.mat' * M₁.t) := by rw [Matrix.mul_assoc]
      _ = g.mat' * (M₂.t * frobMat σ f.mat) := by rw [f.comm_t]
      _ = (g.mat' * M₂.t) * frobMat σ f.mat := by rw [Matrix.mul_assoc]
      _ = (M₃.t * frobMat σ g.mat) * frobMat σ f.mat := by rw [g.comm_t]
      _ = M₃.t * (frobMat σ g.mat * frobMat σ f.mat) := by rw [Matrix.mul_assoc]
      _ = M₃.t * frobMat σ (g.mat * f.mat) := by rw [frobMat_mul]

/-- Isomorphism of two-leg shtukas: both `g` and `g'` invertible. -/
structure TwoLegIso {r : ℕ} {zero pole : S} (M₁ M₂ : TwoLegShtuka σ r zero pole) where
  hom : TwoLegHom M₁ M₂
  inv : TwoLegHom M₂ M₁
  hom_inv : hom.mat * inv.mat = 1
  hom_inv' : hom.mat' * inv.mat' = 1
  inv_hom : inv.mat * hom.mat = 1
  inv_hom' : inv.mat' * hom.mat' = 1

def TwoLegIso.refl {r : ℕ} {zero pole : S} (M : TwoLegShtuka σ r zero pole) :
    TwoLegIso M M where
  hom := TwoLegHom.id M
  inv := TwoLegHom.id M
  hom_inv := Matrix.mul_one 1
  hom_inv' := Matrix.mul_one 1
  inv_hom := Matrix.mul_one 1
  inv_hom' := Matrix.mul_one 1

def TwoLegIso.symm {r : ℕ} {zero pole : S} {M₁ M₂ : TwoLegShtuka σ r zero pole}
    (e : TwoLegIso M₁ M₂) : TwoLegIso M₂ M₁ where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  hom_inv' := e.inv_hom'
  inv_hom := e.hom_inv
  inv_hom' := e.hom_inv'

/-- `(A B)(C D) = 1` from `B C = 1` and `A D = 1`. -/
lemma mul_mul_mul_eq_one {r : ℕ} {A B C D : Matrix (Fin r) (Fin r) S}
    (hBC : B * C = 1) (hAD : A * D = 1) : (A * B) * (C * D) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hBC, Matrix.one_mul, hAD]

def TwoLegIso.trans {r : ℕ} {zero pole : S} {M₁ M₂ M₃ : TwoLegShtuka σ r zero pole}
    (e : TwoLegIso M₁ M₂) (e' : TwoLegIso M₂ M₃) : TwoLegIso M₁ M₃ where
  hom := e'.hom.comp e.hom
  inv := e.inv.comp e'.inv
  hom_inv := mul_mul_mul_eq_one e.hom_inv e'.hom_inv
  hom_inv' := mul_mul_mul_eq_one e.hom_inv' e'.hom_inv'
  inv_hom := mul_mul_mul_eq_one e'.inv_hom e.inv_hom
  inv_hom' := mul_mul_mul_eq_one e'.inv_hom' e.inv_hom'

variable {S' : Type*} [CommRing S']

/-- Base change along `f : S →+* S'` (legs map to `f zero`, `f pole`). -/
def TwoLegShtuka.baseChange (σ' : S' →+* S') (f : S →+* S') {r : ℕ} {zero pole : S}
    (M : TwoLegShtuka σ r zero pole) : TwoLegShtuka σ' r (f zero) (f pole) where
  j := M.j.map f
  jInv := M.jInv.map f
  t := M.t.map f
  tInv := M.tInv.map f
  j_mul_jInv := by rw [← Matrix.map_mul, M.j_mul_jInv, map_smul_one]
  jInv_mul_j := by rw [← Matrix.map_mul, M.jInv_mul_j, map_smul_one]
  t_mul_tInv := by rw [← Matrix.map_mul, M.t_mul_tInv, map_smul_one]
  tInv_mul_t := by rw [← Matrix.map_mul, M.tInv_mul_t, map_smul_one]

/-- Base change of morphisms, given `f ∘ σ = σ' ∘ f`. -/
def TwoLegHom.baseChange {σ' : S' →+* S'} (f : S →+* S') (hf : ∀ x, f (σ x) = σ' (f x))
    {r : ℕ} {zero pole : S} {M₁ M₂ : TwoLegShtuka σ r zero pole} (g : TwoLegHom M₁ M₂) :
    TwoLegHom (M₁.baseChange σ' f) (M₂.baseChange σ' f) where
  mat := g.mat.map f
  mat' := g.mat'.map f
  comm_j := by
    show g.mat'.map f * M₁.j.map f = M₂.j.map f * g.mat.map f
    rw [← Matrix.map_mul, g.comm_j, Matrix.map_mul]
  comm_t := by
    show g.mat'.map f * M₁.t.map f = M₂.t.map f * frobMat σ' (g.mat.map f)
    rw [← Matrix.map_mul, g.comm_t, Matrix.map_mul, frobMat_map σ f hf]

/-- One-leg A-motive as a two-leg shtuka with trivial pole (`j = 1`). -/
def EffAMotive.toTwoLeg {r : ℕ} {z : S} (M : EffAMotive σ r z) : TwoLegShtuka σ r z 1 where
  j := 1
  jInv := 1
  t := M.phi
  tInv := M.psi
  j_mul_jInv := by rw [Matrix.mul_one, one_smul]
  jInv_mul_j := by rw [Matrix.mul_one, one_smul]
  t_mul_tInv := M.phi_mul_psi
  tInv_mul_t := M.psi_mul_phi

theorem EffAMotive.toTwoLeg_isMinuscule {r : ℕ} {z : S} (M : EffAMotive σ r z)
    (h : M.IsMinuscule) : M.toTwoLeg.IsMinuscule :=
  ⟨⟨⟨1, by simp [EffAMotive.toTwoLeg]⟩, cokerRankOne_of_isUnit_leg isUnit_one⟩, h⟩

end TwoLeg

/-! ## 5. Over `R[t]` -/

section Drinfeld

variable {R : Type*} [CommRing R]

/-- `σR` is the `q`-Frobenius of `R`, with `q = pⁿ`, `n > 0`, `char R = p`. -/
class IsFrobenius (σR : R →+* R) (q : ℕ) : Prop where
  pow_eq : ∀ x, σR x = x ^ q
  exists_char : ∃ p n : ℕ, p.Prime ∧ 0 < n ∧ q = p ^ n ∧ CharP R p

variable (σR : R →+* R)

/-- `τ = Frob_R ⊗ id` on `R[t]`. -/
def tau : R[X] →+* R[X] := Polynomial.mapRingHom σR

@[simp] lemma tau_X : tau σR (X : R[X]) = X := by simp [tau]

@[simp] lemma tau_C (a : R) : tau σR (C a) = C (σR a) := by simp [tau]

/-- `τ` moves the leg `t = θ` to `t = σR θ`. -/
lemma tau_leg (θ : R) : tau σR (X - C θ) = X - C (σR θ) := by simp [tau]

/-- Effective A-motive over `R[t]` with one minuscule leg at `t = θ`. -/
structure DrinfeldAMotive (q : ℕ) [IsFrobenius σR q] (r : ℕ) where
  θ : R
  toEff : EffAMotive (tau σR) r (X - C θ)
  minuscule : toEff.IsMinuscule

/-- Drinfeld shtuka: zero at `t = θ₀`, pole at `t = θinf`, both minuscule, legs disjoint. -/
structure DrinfeldShtuka (q : ℕ) [IsFrobenius σR q] (r : ℕ) where
  θ₀ : R
  θinf : R
  toTwoLeg : TwoLegShtuka (tau σR) r (X - C θ₀) (X - C θinf)
  minuscule : toTwoLeg.IsMinuscule
  legs_disjoint : IsUnit (θ₀ - θinf)

end Drinfeld

/-! ## 6. Examples -/

section Examples

variable {S : Type*} [CommRing S] (σ : S →+* S)

/-- Rank 1: `Φ = z`, `Ψ = 1`. -/
def rank1 (z : S) : EffAMotive σ 1 z where
  phi := z • 1
  psi := 1
  phi_mul_psi := by rw [Matrix.mul_one]
  psi_mul_phi := by rw [Matrix.one_mul]

theorem rank1_isMinuscule (z : S) : (rank1 σ z).IsMinuscule :=
  ⟨⟨1, by simp [rank1]⟩,
    cokerRankOne_of_isUnit_adjugate 0 0 (by simp [rank1, Matrix.adjugate_fin_one])⟩

/-- Rank 2, companion form (column convention): `Φ = [[0, u z], [1, a]]`, `u v = 1`. -/
def companion2 (z u v a : S) (huv : u * v = 1) : EffAMotive σ 2 z where
  phi := !![0, u * z; 1, a]
  psi := !![-(v * a), z; v, 0]
  phi_mul_psi := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
      | ring1
      | linear_combination z * huv
      | linear_combination -z * huv
      | linear_combination z * a * huv
      | linear_combination -(z * a) * huv
  psi_mul_phi := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
      | ring1
      | linear_combination z * huv
      | linear_combination -z * huv
      | linear_combination z * a * huv
      | linear_combination -(z * a) * huv

theorem companion2_isMinuscule (z u v a : S) (huv : u * v = 1) :
    (companion2 σ z u v a huv).IsMinuscule :=
  ⟨⟨⟨-u, -v, by rw [neg_mul_neg, huv], by rw [neg_mul_neg, mul_comm, huv]⟩, by
      show Matrix.det !![0, u * z; 1, a] = -u * z
      rw [Matrix.det_fin_two_of]
      ring⟩,
    cokerRankOne_of_isUnit_adjugate 1 0 (by
      show IsUnit (Matrix.adjugate !![(0 : S), u * z; 1, a] 1 0)
      rw [Matrix.adjugate_fin_two_of]
      simp)⟩

variable {R : Type*} [CommRing R] (σR : R →+* R) (q : ℕ) [IsFrobenius σR q]

/-- Carlitz motive: `Φ = t − θ`. -/
def carlitz (θ : R) : DrinfeldAMotive σR q 1 where
  θ := θ
  toEff := rank1 (tau σR) (X - C θ)
  minuscule := rank1_isMinuscule (tau σR) (X - C θ)

/-- Motive of the rank-2 Drinfeld module `φ_t = θ + g τ + Δ τ²`, `Δ ∈ Rˣ`:
`τ² = Δ⁻¹ (t − θ) − Δ⁻¹ g τ`. -/
def drinfeldModuleRank2 (θ g : R) (Δ : Rˣ) : DrinfeldAMotive σR q 2 where
  θ := θ
  toEff :=
    companion2 (tau σR) (X - C θ) (C (↑Δ⁻¹ : R)) (C (↑Δ : R)) (-C ((↑Δ⁻¹ : R) * g))
      (by rw [← Polynomial.C_mul, Units.inv_mul, Polynomial.C_1])
  minuscule :=
    companion2_isMinuscule (tau σR) (X - C θ) (C (↑Δ⁻¹ : R)) (C (↑Δ : R))
      (-C ((↑Δ⁻¹ : R) * g)) _

end Examples

/-! ## 7. Concrete case: base `𝔽₂[θ]`, curve variable `t` fixed by `τ` -/

section F2

/-- Base ring `𝔽₂[θ]`. -/
abbrev Base := Polynomial (ZMod 2)

instance : ExpChar Base 2 := ExpChar.prime Nat.prime_two

/-- `θ ↦ θ²` on the base. -/
def frob2 : Base →+* Base := frobenius Base 2

theorem frob2_apply (x : Base) : frob2 x = x ^ 2 := rfl

instance : IsFrobenius frob2 2 :=
  ⟨frob2_apply, ⟨2, 1, Nat.prime_two, Nat.one_pos, by norm_num, inferInstance⟩⟩

/-- The characteristic `θ`. -/
def θ₀ : Base := Polynomial.X

/-- Carlitz motive over `𝔽₂[θ][t]`, `Φ = t − θ`. -/
def carlitzF2 : DrinfeldAMotive frob2 2 1 := carlitz frob2 2 θ₀

/-- Motive of `φ_t = θ + τ + τ²` over `𝔽₂[θ]`. -/
def drinfeldF2 : DrinfeldAMotive frob2 2 2 := drinfeldModuleRank2 frob2 2 θ₀ 1 1

/-- `τ` fixes `t` and squares `θ`: the leg `t − θ` moves to `t − θ²`. -/
theorem tau_leg_F2 : tau frob2 (X - C θ₀) = X - C (θ₀ ^ 2) := by
  rw [tau_leg, frob2_apply]

theorem drinfeldF2_minuscule : drinfeldF2.toEff.IsMinuscule := drinfeldF2.minuscule

end F2

/-! ## 8. Axiom audit -/

#print axioms EffAMotive.det_mul_det
#print axioms EffAMotive.isUnit_det_of_isUnit_leg
#print axioms AMotiveHom.comp
#print axioms AMotiveHom.det_compat
#print axioms EffAMotive.gaugeIso
#print axioms EffAMotive.baseChange
#print axioms TwoLegHom.comp
#print axioms TwoLegIso.trans
#print axioms TwoLegHom.baseChange
#print axioms EffAMotive.toTwoLeg_isMinuscule
#print axioms rank1_isMinuscule
#print axioms companion2_isMinuscule
#print axioms tau_leg_F2
#print axioms drinfeldF2_minuscule

end Shtuka

end
