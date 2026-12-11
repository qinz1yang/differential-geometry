module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Dual
public import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.L2

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Elliptic.Operator



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

lemma innerSL_H1Compl_isCoercive (g : SmoothRiemannianMetric I M) :
    IsCoercive (innerSL ℝ : Regularity.H1Compl g →L[ℝ] Regularity.H1Compl g →L[ℝ] ℝ) := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro u
  rw [one_mul]
  rw [show (innerSL ℝ : Regularity.H1Compl g →L[ℝ] Regularity.H1Compl g →L[ℝ] ℝ) u u = ⟪u, u⟫_ℝ from rfl]
  rw [real_inner_self_eq_norm_sq]
  ring_nf
  exact le_refl _

noncomputable def lpFunctionalCLM (g : SmoothRiemannianMetric I M) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ]
      (Regularity.H1Compl g →L[ℝ] ℝ) :=
  let applyL : (Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ] ℝ) →L[ℝ]
      (Regularity.H1Compl g →L[ℝ]
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) →L[ℝ]
        (Regularity.H1Compl g →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ (Regularity.H1Compl g)
      (Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) ℝ
  ((applyL.flip) (Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g)).comp
    (innerSL ℝ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ] ℝ)

@[simp] lemma lpFunctionalCLM_apply (g : SmoothRiemannianMetric I M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (v : Regularity.H1Compl g) :
    lpFunctionalCLM (I := I) (M := M) g f v =
      ⟪Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g v, f⟫_ℝ := by
  change (innerSL ℝ f) (Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g v) =
    ⟪Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g v, f⟫_ℝ
  rw [innerSL_apply_apply]
  exact real_inner_comm (Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g v) f

noncomputable def H1ComplLaxMilgramEquiv (g : SmoothRiemannianMetric I M) :
    Regularity.H1Compl g ≃L[ℝ] Regularity.H1Compl g :=
  IsCoercive.continuousLinearEquivOfBilin
    (innerSL_H1Compl_isCoercive (I := I) (M := M) g)

noncomputable def H1ComplRieszRepr (g : SmoothRiemannianMetric I M) :
    (Regularity.H1Compl g →L[ℝ] ℝ) →L[ℝ] Regularity.H1Compl g :=
  LinearMap.mkContinuous
    { toFun := fun φ => (InnerProductSpace.toDual ℝ (Regularity.H1Compl g)).symm φ
      map_add' := fun φ ψ => by
        exact (InnerProductSpace.toDual ℝ (Regularity.H1Compl g)).symm.map_add φ ψ
      map_smul' := fun c φ => by
        change (InnerProductSpace.toDual ℝ (Regularity.H1Compl g)).symm (c • φ) =
          c • (InnerProductSpace.toDual ℝ (Regularity.H1Compl g)).symm φ
        rw [LinearIsometryEquiv.map_smulₛₗ
          (InnerProductSpace.toDual ℝ (Regularity.H1Compl g)).symm c φ]
        rfl }
    1 (fun φ => by
      change ‖(InnerProductSpace.toDual ℝ (Regularity.H1Compl g)).symm φ‖ ≤ 1 * ‖φ‖
      rw [one_mul]
      exact le_of_eq ((InnerProductSpace.toDual ℝ (Regularity.H1Compl g)).symm.norm_map φ))

lemma H1ComplRieszRepr_inner (g : SmoothRiemannianMetric I M)
    (φ : Regularity.H1Compl g →L[ℝ] ℝ) (w : Regularity.H1Compl g) :
    ⟪H1ComplRieszRepr (I := I) (M := M) g φ, w⟫_ℝ = φ w := by
  change ⟪(InnerProductSpace.toDual ℝ (Regularity.H1Compl g)).symm φ, w⟫_ℝ = φ w
  exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Regularity.H1Compl g) (x := w) (y := φ)

protected noncomputable def resolvent (g : SmoothRiemannianMetric I M) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ] Regularity.H1Compl g :=
  (H1ComplRieszRepr (I := I) (M := M) g).comp
    (lpFunctionalCLM (I := I) (M := M) g)

theorem resolvent_inner_eq_lpFunctional
    (g : SmoothRiemannianMetric I M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (v : Regularity.H1Compl g) :
    ⟪Operator.resolvent (I := I) (M := M) g f, v⟫_ℝ =
      ⟪Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g v, f⟫_ℝ := by
  unfold Operator.resolvent
  rw [ContinuousLinearMap.comp_apply, H1ComplRieszRepr_inner,
    lpFunctionalCLM_apply]

theorem resolvent_bilin_eq_lpFunctional
    (g : SmoothRiemannianMetric I M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (v : Regularity.H1Compl g) :
    (innerSL ℝ : Regularity.H1Compl g →L[ℝ] Regularity.H1Compl g →L[ℝ] ℝ)
        (Operator.resolvent (I := I) (M := M) g f) v =
      ⟪Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g v, f⟫_ℝ := by
  rw [innerSL_apply_apply]
  exact resolvent_inner_eq_lpFunctional (I := I) (M := M) g f v



end DifferentialGeometry.Analysis.Elliptic.Operator

end
