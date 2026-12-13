import DrinfeldShtuka.P1Example

universe u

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
