module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
public import DifferentialGeometry.Geometry.Geodesic.Equation.Basic

public section



noncomputable section

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open _root_.Bundle Manifold
open DifferentialGeometry.Geometry.Geodesic.Equation
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [NeZero (Module.finrank ℝ E)] in
theorem correction_eq_contr
    (g : SmoothRiemannianMetric I M) (a x : M) (Y : E)
    (v : TangentSpace I x) :
    christoffelCorrection (I := I) g a x Y v =
      chartChristoffelContraction (I := I) g a
        (trivToE (I := I) a x v) Y (extChartAt I a x) := by
  classical
  rw [christoffelCorrection_apply, chartChristoffelContraction_def]
  set F : Fin (Module.finrank Real E) → Fin (Module.finrank Real E) →
      Fin (Module.finrank Real E) → E :=
    fun i j k ↦
      (ChartBridge.Christoffel.chartChristoffel (I := I) g a i j k (extChartAt I a x) *
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (trivToE (I := I) a x v) i *
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr Y j) • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k with hF
  have hLHS :
      (∑ i, ∑ j, ∑ k,
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (trivToE (I := I) a x v) i *
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr Y j *
                ChartBridge.Christoffel.chartChristoffel (I := I) g a i j k (extChartAt I a x)) •
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) =
        ∑ i, ∑ j, ∑ k, F i j k := by
    refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦
      Finset.sum_congr rfl (fun k _ ↦ ?_)))
    rw [hF]
    congr 1
    ring
  have hRHS :
      (∑ k,
          (∑ i, ∑ j,
              ChartBridge.Christoffel.chartChristoffel (I := I) g a i j k (extChartAt I a x) *
                chartCoord (E := E) i (trivToE (I := I) a x v) *
                chartCoord (E := E) j Y) •
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) =
        ∑ i, ∑ j, ∑ k, F i j k := by
    have hstep :
        (∑ k,
            (∑ i, ∑ j,
                ChartBridge.Christoffel.chartChristoffel (I := I) g a i j k (extChartAt I a x) *
                  chartCoord (E := E) i (trivToE (I := I) a x v) *
                  chartCoord (E := E) j Y) •
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) =
          ∑ k, ∑ i, ∑ j, F i j k := by
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      rw [hF, chartCoord_def, chartCoord_def]
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [Finset.sum_comm]
  rw [hLHS, hRHS]

omit [NeZero (Module.finrank ℝ E)] in
theorem const_cov_eq_contr
    (g : SmoothRiemannianMetric 𝓘(Real, E) E) (a z v w : E) :
    tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z
        ((leviCivitaConnection (I := 𝓘(Real, E)) g
          (fun p : E ↦
            (tangentSpaceModelContinuousLinearEquiv
              (I := 𝓘(Real, E)) p).symm w) z)
          ((tangentSpaceModelContinuousLinearEquiv
            (I := 𝓘(Real, E)) z).symm v)) =
      chartChristoffelContraction (I := 𝓘(Real, E)) g a v w z := by
  let W : (p : E) → TangentSpace 𝓘(Real, E) p := fun p ↦
    (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) p).symm w
  have hzgood : z ∈ chartLeviCivitaGoodSet (I := 𝓘(Real, E)) a := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source,
      extChartAt_source, chartAt_self_eq]
    exact Set.mem_univ z
  have hfield :
      DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := 𝓘(Real, E)) z ((trivializationAt E (TangentSpace 𝓘(Real, E)) z).continuousLinearMapAt Real z ((tangentSpaceModelContinuousLinearEquiv
            (I := 𝓘(Real, E)) z).symm w)) = W := by
    funext p
    unfold TensorNabla.tangentConstInChart
    rw [TangentBundle.symmL_trivializationAt_eq_core
      (I := 𝓘(Real, E)) (b₀ := z) (b := p) (by
        rw [chartAt_self_eq]
        exact Set.mem_univ p)]
    rw [TangentBundle.coordChange_model_space,
      TangentBundle.continuousLinearMapAt_model_space]
    exact (tangentSpaceModelContinuousLinearEquiv
      (I := 𝓘(Real, E)) p).symm_apply_apply w
  have hrepr :
      chartESectionRepr (I := 𝓘(Real, E)) a W =
        fun _ : E ↦ w := by
    funext p
    rw [chartE_section_repr_eq_trivToE]
    unfold trivToE W
    rw [
      TangentBundle.continuousLinearMapAt_model_space]
    exact (tangentSpaceModelContinuousLinearEquiv
      (I := 𝓘(Real, E)) p).apply_symm_apply w
  change tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z
    ((leviCivitaConnection (I := 𝓘(Real, E)) g).toFun W z
      ((tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(Real, E)) z).symm v)) = _
  rw [← hfield]
  rw [leviCivitaConnection_chart_apply (I := 𝓘(Real, E)) g a hzgood
    (DifferentialGeometry.Geometry.Connection.mdifferentiableAt_tangentConstInChart_self (I := 𝓘(Real, E)) z
      ((tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(Real, E)) z).symm w))
    ((tangentSpaceModelContinuousLinearEquiv
      (I := 𝓘(Real, E)) z).symm v)]
  rw [hfield]
  rw [chartLeviCivita_apply (I := 𝓘(Real, E)) g a
    W hzgood ((tangentSpaceModelContinuousLinearEquiv
      (I := 𝓘(Real, E)) z).symm v)]
  rw [hrepr]
  rw [show ((fun _ : E ↦ w) ∘ (extChartAt 𝓘(Real, E) a).symm) =
    (fun _ : E ↦ w) from rfl]
  rw [fderiv_const_apply, zero_apply, zero_add]
  rw [correction_eq_contr]
  simp only [trivFromE, trivToE, TangentBundle.symmL_model_space,
    TangentBundle.continuousLinearMapAt_model_space,
    tangentSpaceModelContinuousLinearEquiv_apply,
    tangentSpaceModelContinuousLinearEquiv_symm_apply,
    extChartAt_self_apply, modelWithCornersSelf_coe, id_eq]
  change chartChristoffelContraction (I := 𝓘(Real, E)) g a v w z = _
  rfl

end Connection
end Geometry
end DifferentialGeometry
