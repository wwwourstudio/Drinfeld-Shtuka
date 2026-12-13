import Mathlib

/-!
# Drinfeld shtukas in Lean 4 — combined development

* Part I (`Shtuka`): matrix model — `EffAMotive`, `TwoLegShtuka` (Drinfeld's `E →j E' ←t τ*E`),
  minuscule = `det = unit · leg` + rank-1 cokernel, isomorphisms, base change,
  `IsFrobenius` (`q = pⁿ`), Carlitz and rank-2 Drinfeld-module motives, `𝔽₂[θ]` example.
* Part II (`Shtuka.Mod`): module version — finite projective modules of rank `r`, `IsShtuka`,
  free model proved to satisfy all conditions (injectivity, line-bundle cokernels,
  `τ*(A^r) ≅ A^r`), `𝔽_q`-Frobenius, `ℙ¹` charts and gluing, smooth affine curves,
  `GluedShtuka` for any curve over any separated base (affine cover + cocycle).
* Part III (`Shtuka.Scheme`): sheaf-theoretic `SchemeShtuka` on Mathlib schemes
  (`X` smooth proper of relative dimension 1 over `𝔽_q`, `τ = id × Frob_S`, vector bundles,
  cokernels = line bundles on graphs of the legs, disjoint legs).
* Part IV: `f*(R^r) ≅ S^r` as an isomorphism, intertwining-matrix morphisms, and an
  explicit rank-2 shtuka on `ℙ¹` at chart level (both charts satisfy `IsShtuka`; gluing
  matrix identities proved).
* Part V: the `q`-Frobenius constructed (`qFrob` on any `𝔽_q`-algebra, `specFrob` on
  `Spec R`), Drinfeld shtukas over an affine base with the constructed Frobenius, and the
  category of shtukas over `S` (its isomorphisms form the fibre of the moduli stack at `S`).
* Part VI: affine step of `GluedShtuka ↔ SchemeShtuka`: `B`-modules ≃ quasi-coherent
  sheaves on `Spec B` (Mathlib's `tildeEquiv`), `Spec(φ)^* M̃ ≅ (S ⊗_R M)~`, and module
  shtuka data ↦ sheaf shtuka data on `Spec B` with `j`, `t` recovered.

Not formalized: the gluing half of `GluedShtuka ↔ SchemeShtuka` (Zariski descent for
quasi-coherent sheaves), pullback of shtukas along `S' → S` and the moduli stack itself (Mathlib has no algebraic stacks).
-/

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

/-! # Part III -/

/-!
# Drinfeld shtukas on `X ×_{𝔽_q} S` with vector bundles as sheaves (global definition)

* `𝔽_q` a finite field, `X`, `S` schemes over `Spec 𝔽_q`, `X` smooth proper of relative
  dimension 1 (`SmoothOfRelativeDimension 1`) (a smooth projective curve), geometrically connected (`IsGeomConnected`).
* `Frob_S` the absolute `q`-Frobenius of `S` (`AbsFrob`), `τ = id_X × Frob_S` on `X ×_{𝔽_q} S`.
* `E, E'` rank-`r` vector bundles (`𝒪`-modules locally isomorphic to `𝒪^r`),
  `j : E ↪ E'`, `t : τ*E ↪ E'`, with `coker j` (resp. `coker t`) the pushforward of a line
  bundle on `S` along the graph of the pole (resp. zero), and the legs disjoint.

This is the sheaf-theoretic definition. Its equivalence with the chart-based `GluedShtuka`
of Part II is in progress: the affine step (modules ↔ quasi-coherent sheaves on each chart,
compatible with `τ*`) is Part VI; Zariski gluing of quasi-coherent sheaves is not yet done.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace Shtuka.Scheme

variable (Fq : Type u) [Field Fq] [Fintype Fq]

/-- An endomorphism of `S` over `𝔽_q` (the data `τ` is built from). -/
structure EndoOver (S : Scheme.{u}) (sS : S ⟶ Spec (CommRingCat.of Fq)) where
  frob : S ⟶ S
  frob_over : frob ≫ sS = sS

/-- The absolute `q`-Frobenius of an `𝔽_q`-scheme `S`: an endomorphism over `𝔽_q` acting as
`x ↦ x ^ q` on sections over every open. -/
structure AbsFrob (S : Scheme.{u}) (sS : S ⟶ Spec (CommRingCat.of Fq)) extends
    EndoOver Fq S sS where
  le_preimage : ∀ U : S.Opens, U ≤ frob ⁻¹ᵁ U
  pow : ∀ (U : S.Opens) (x : Γ(S, U)),
    (frob.appLE U U (le_preimage U)).hom x = x ^ Fintype.card Fq

variable {Fq}
variable {X S : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of Fq)}
  {sS : S ⟶ Spec (CommRingCat.of Fq)}

/-- `τ = id_X × Frob_S` on `X ×_{𝔽_q} S`. -/
def tauMap (F : EndoOver Fq S sS) : pullback sX sS ⟶ pullback sX sS :=
  pullback.map sX sS sX sS (𝟙 X) F.frob (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
    (by rw [F.frob_over, Category.comp_id])

/-- Graph `S → X ×_{𝔽_q} S` of an `S`-point `x : S → X` over `𝔽_q`. -/
def graph (x : S ⟶ X) (hx : x ≫ sX = sS) : S ⟶ pullback sX sS :=
  pullback.lift x (𝟙 S) (by rw [hx, Category.id_comp])

/-- `M` is a vector bundle of rank `r`: locally on an open cover isomorphic to `𝒪^r`. -/
def IsVectorBundle {Y : Scheme.{u}} (M : Y.Modules) (r : ℕ) : Prop :=
  ∃ (ι : Type u) (U : ι → Y.Opens), (⨆ i, U i) = ⊤ ∧
    ∀ i, Nonempty ((Scheme.Modules.pullback (U i).ι).obj M ≅
      (SheafOfModules.free (ULift.{u} (Fin r)) : (U i : Scheme.{u}).Modules))

/-- `X` is geometrically connected over `𝔽_q`: `X ×_{𝔽_q} 𝔽̄_q` is connected. -/
def IsGeomConnected (sX : X ⟶ Spec (CommRingCat.of Fq)) : Prop :=
  ConnectedSpace (show Scheme.{u} from
    pullback sX (Spec.map (CommRingCat.ofHom (algebraMap Fq (AlgebraicClosure Fq)))))

/-- Rank-`r` Drinfeld shtuka on `X ×_{𝔽_q} S` (sheaf-theoretic). -/
structure SchemeShtuka (sX : X ⟶ Spec (CommRingCat.of Fq)) (sS : S ⟶ Spec (CommRingCat.of Fq))
    (F : EndoOver Fq S sS) [IsProper sX] [SmoothOfRelativeDimension 1 sX]
    [Fact (IsGeomConnected sX)] (r : ℕ) where
  zero : S ⟶ X
  pole : S ⟶ X
  zero_over : zero ≫ sX = sS
  pole_over : pole ≫ sX = sS
  E : (pullback sX sS).Modules
  E' : (pullback sX sS).Modules
  j : E ⟶ E'
  t : (Scheme.Modules.pullback (tauMap F)).obj E ⟶ E'
  vb_E : IsVectorBundle E r
  vb_E' : IsVectorBundle E' r
  j_mono : Mono j
  t_mono : Mono t
  coker_j : ∃ L : S.Modules, IsVectorBundle L 1 ∧
    Nonempty (cokernel j ≅ (Scheme.Modules.pushforward (graph pole pole_over)).obj L)
  coker_t : ∃ L : S.Modules, IsVectorBundle L 1 ∧
    Nonempty (cokernel t ≅ (Scheme.Modules.pushforward (graph zero zero_over)).obj L)
  legs_disjoint : IsEmpty
    (show Scheme.{u} from pullback (graph zero zero_over) (graph pole pole_over))

end Shtuka.Scheme

end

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

/-! # Part V. The Frobenius of the base, constructed; the category of shtukas over `S` -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace Shtuka.Scheme

variable {Fq : Type u} [Field Fq] [Fintype Fq]
variable {X S : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of Fq)}
  {sS : S ⟶ Spec (CommRingCat.of Fq)}

/-- Drinfeld shtuka on `X ×_{𝔽_q} S`, with `τ` built from the absolute Frobenius of `S`. -/
abbrev DrinfeldSchemeShtuka (sX : X ⟶ Spec (CommRingCat.of Fq))
    (sS : S ⟶ Spec (CommRingCat.of Fq)) (F : AbsFrob Fq S sS) [IsProper sX]
    [SmoothOfRelativeDimension 1 sX] [Fact (IsGeomConnected sX)] (r : ℕ) :=
  SchemeShtuka sX sS F.toEndoOver r

/-! ## Affine base: the Frobenius of `Spec R` is constructed, not assumed -/

section AffineBase

variable (Fq) (R : Type u) [CommRing R] [Algebra Fq R]

/-- Structure map `Spec R → Spec 𝔽_q`. -/
def specStr : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of Fq) :=
  Spec.map (CommRingCat.ofHom (algebraMap Fq R))

/-- The `q`-Frobenius of `Spec R`: `Spec` of `x ↦ x ^ q`, an endomorphism over `𝔽_q`. -/
def specFrob : EndoOver Fq (Spec (CommRingCat.of R)) (specStr Fq R) where
  frob := Spec.map (CommRingCat.ofHom (Shtuka.Mod.qFrob Fq R))
  frob_over := by
    rw [specStr, ← Spec.map_comp]
    congr 1
    ext x
    change Shtuka.Mod.qFrob Fq R (algebraMap Fq R x) = algebraMap Fq R x
    exact Shtuka.Mod.IsQFrobenius.map_algebraMap Fq (Shtuka.Mod.qFrob Fq R) x

/-- Drinfeld shtuka over the affine base `Spec R`, with `τ = id_X × Spec(x ↦ x ^ q)`. -/
abbrev AffineDrinfeldShtuka (sX : X ⟶ Spec (CommRingCat.of Fq)) [IsProper sX]
    [SmoothOfRelativeDimension 1 sX] [Fact (IsGeomConnected sX)] (r : ℕ) :=
  SchemeShtuka sX (specStr Fq R) (specFrob Fq R) r

end AffineBase

/-! ## Morphisms: the category of shtukas over `S`

Its isomorphisms form the groupoid of shtukas over `S`, i.e. the fibre at `S` of the moduli
stack of shtukas. -/

section Morphisms

variable {F : EndoOver Fq S sS} [IsProper sX] [SmoothOfRelativeDimension 1 sX]
  [Fact (IsGeomConnected sX)] {r : ℕ}

namespace SchemeShtuka

/-- A morphism of shtukas with the same legs: maps `E → E'`-compatible with `j` and `t`. -/
@[ext]
structure Hom (A B : SchemeShtuka sX sS F r) where
  zero_eq : A.zero = B.zero
  pole_eq : A.pole = B.pole
  fE : A.E ⟶ B.E
  fE' : A.E' ⟶ B.E'
  comm_j : A.j ≫ fE' = fE ≫ B.j
  comm_t : A.t ≫ fE' = (Scheme.Modules.pullback (tauMap (sX := sX) F)).map fE ≫ B.t

/-- Identity morphism. -/
def Hom.id (A : SchemeShtuka sX sS F r) : Hom A A where
  zero_eq := rfl
  pole_eq := rfl
  fE := 𝟙 _
  fE' := 𝟙 _
  comm_j := by simp
  comm_t := by simp

/-- Composition of morphisms. -/
def Hom.comp {A B C : SchemeShtuka sX sS F r} (f : Hom A B) (g : Hom B C) : Hom A C where
  zero_eq := f.zero_eq.trans g.zero_eq
  pole_eq := f.pole_eq.trans g.pole_eq
  fE := f.fE ≫ g.fE
  fE' := f.fE' ≫ g.fE'
  comm_j := by
    simp only [Category.assoc]
    rw [reassoc_of% f.comm_j, g.comm_j]
  comm_t := by
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [reassoc_of% f.comm_t, g.comm_t]

instance category : Category (SchemeShtuka sX sS F r) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The groupoid of shtukas over `S`: the fibre at `S` of the moduli stack. -/
abbrev ShtukaGroupoid := CategoryTheory.Core (SchemeShtuka sX sS F r)

end SchemeShtuka

end Morphisms

end Shtuka.Scheme

end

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
