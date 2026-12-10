module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Analysis.ODE.EnergyUniqueness

public section

noncomputable section

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open Set
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

theorem uhlenbeck_section_eq_and_inner_eq_of_ricciSharp_eq_zero
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) {J : Set ℝ} (hJ : J.OrdConnected)
    (hJreg : J ⊆ D.regular)
    (x : M) (Z : ℝ → TangentSpace I x)
    (hZ : ∀ t ∈ J,
      HasDerivWithinAt Z
        (ricciSharp (I := I) (S.metric t) x (Z t)) J t)
    (hzero : ∀ t ∈ J,
      ricciSharp (I := I) (S.metric t) x (Z t) = 0) :
    (∀ s ∈ J, ∀ t ∈ J, Z s = Z t) ∧
      (∀ s ∈ J, ∀ t ∈ J, ∀ w : TangentSpace I x,
        (S.metric s).inner x (Z s) w =
          (S.metric t).inner x (Z t) w) := by
  refine DifferentialGeometry.Analysis.ODE.const_and_inner_eq_of_hasDerivWithinAt_eq_zero
    hJ ?_ hZ hzero
  intro t ht v w
  have h := (metricDerivAt S hS ⟨t, hJreg ht⟩ x v w).hasDerivWithinAt (s := J)
  have hricci : ((S.metric t).inner x)
      (ricciSharp (I := I) (S.metric t) x v) w =
        ricciTensor (I := I) (S.metric t) x v w :=
    inner_ricciSharp (I := I) (S.metric t) x v w
  refine h.congr_deriv ?_
  rw [show S.metric t = S.metric t from rfl, hricci]
  rw [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, metricRicciAt_apply_eq_ricciTensor]

end DifferentialGeometry.RicciFlow
