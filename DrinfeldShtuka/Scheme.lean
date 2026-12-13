import DrinfeldShtuka.Module

universe u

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
