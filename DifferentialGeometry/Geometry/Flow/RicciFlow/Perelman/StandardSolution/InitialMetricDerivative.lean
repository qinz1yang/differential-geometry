module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Metric.Family.Curvature

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

variable [CompleteSpace E]

theorem initial_metric_derivative
    {a b : ℝ} (hab : a < b)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen a b hab))
    (hS : IsSolutionOn S) (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt (fun t => (S.base.metric t).inner x v w)
      (-2 * ricciTensor (S.base.metric a) x v w) (Ici a) a := by
  apply hasDerivWithinAt_metric_inner_right_of_continuousOn_of_hasDerivAt_Ioo hab S.base.metric
  · exact hS.smoothMetric.coeff_cont
  · intro y u z
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun t : Ico a b => ricciTensor (S.base.metric t.val) y u z)
    have h := hS.ricciCont.eval_continuous
      (P := Ico a b) (τ := Subtype.val) (b := fun _ => y)
      continuous_subtype_val (fun t => t.property) continuous_const
      (v := fun i _ => vec2 u z i) (fun _ => continuous_const)
    simpa only [SolutionOn.ricci, SolutionFamily.ricci_apply, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using h
  · intro t ht y u z
    have h := metricDerivAt S hS ⟨t, ht⟩ y u z
    change HasDerivAt (fun s => (S.base.metric s).inner y u z)
      (-2 * metricRicciAt (S.base.metric t) y (vec2 u z)) t at h
    rw [metricRicciAt_apply_eq_ricciTensor] at h
    exact h
end DifferentialGeometry.RicciFlow
