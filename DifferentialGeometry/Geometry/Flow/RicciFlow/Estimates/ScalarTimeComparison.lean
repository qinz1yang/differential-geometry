module

public import DifferentialGeometry.Analysis.ODE.QuadraticBackwardBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic

public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow

open Set
open scoped _root_.Manifold ContDiff NNReal _root_.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {D : Analysis.TimeInterval.RealTimeInterval}
  {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}

theorem IsSolutionOn.lipschitzOnWith_inv_max_scalar_Icc
    (hS : IsSolutionOn S D) {a b q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (hsub : Icc a b ⊆ D.carrier) (x : M)
    (hbound : ∀ v ∈ Ioo a b, q < S.scalar v x →
      |derivWithin (fun w => S.scalar w x) (Iic v) v| ≤ C * S.scalar v x ^ 2) :
    LipschitzOnWith C (fun v => (max q (S.scalar v x))⁻¹) (Icc a b) := by
  apply DifferentialGeometry.Analysis.lipschitzOnWith_inv_max_of_quadratic_deriv_bound_Icc
    (r' := fun v => derivWithin (fun w => S.scalar w x) (Iic v) v) hq
  · intro v hv
    exact (hS.scalarTime hv hsub x).continuousWithinAt
  · intro v hv _
    have hd : DifferentiableAt ℝ (fun w => S.scalar w x) v :=
      (hS.scalarTime (K := Ioo a b) hv (Ioo_subset_Icc_self.trans hsub) x).differentiableAt
        (Ioo_mem_nhds hv.1 hv.2)
    rw [hd.derivWithin (uniqueDiffWithinAt_Iic v)]
    exact hd.hasDerivAt
  · exact hbound

theorem IsSolutionOn.scalar_le_of_quadratic_time_bound
    (hS : IsSolutionOn S D) {a b q A B t : ℝ} {C : ℝ≥0}
    (hA : 0 < A) (hB : 0 < B) (hqA : q ≤ A)
    (hsub : Icc a b ⊆ D.carrier) (x : M)
    (hbound : ∀ v ∈ Ioo a b, q < S.scalar v x →
      |derivWithin (fun w => S.scalar w x) (Iic v) v| ≤ C * S.scalar v x ^ 2)
    (hend : S.scalar b x ≤ A) (ht : t ∈ Icc a b)
    (htime : C * (b - t) ≤ A⁻¹ - B⁻¹) : S.scalar t x ≤ B := by
  apply DifferentialGeometry.Analysis.ODE.le_of_quadratic_deriv_bound
    (r' := fun v => derivWithin (fun w => S.scalar w x) (Iic v) v)
    hA hB hqA ?_ ?_ hbound hend ht htime
  · intro v hv
    exact (hS.scalarTime hv hsub x).continuousWithinAt
  · intro v hv _
    have hd : DifferentiableAt ℝ (fun w => S.scalar w x) v :=
      (hS.scalarTime (K := Ioo a b) hv (Ioo_subset_Icc_self.trans hsub) x).differentiableAt
        (Ioo_mem_nhds hv.1 hv.2)
    rw [hd.derivWithin (uniqueDiffWithinAt_Iic v)]
    exact hd.hasDerivAt

theorem IsSolutionOn.scalar_le_two_mul_of_quadratic_time_bound
    (hS : IsSolutionOn S D) {a b q A t : ℝ} {C : ℝ≥0}
    (hA : 0 < A) (hqA : q ≤ A) (hsub : Icc a b ⊆ D.carrier) (x : M)
    (hbound : ∀ v ∈ Ioo a b, q < S.scalar v x →
      |derivWithin (fun w => S.scalar w x) (Iic v) v| ≤ C * S.scalar v x ^ 2)
    (hend : S.scalar b x ≤ A) (ht : t ∈ Icc a b)
    (htime : C * A * (b - t) ≤ 1 / 2) : S.scalar t x ≤ 2 * A := by
  apply hS.scalar_le_of_quadratic_time_bound hA (by positivity) hqA hsub x hbound hend ht
  have hhalf : C * (b - t) ≤ (2 * A)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (by positivity : 0 < 2 * A)]
    nlinarith only [htime]
  have htwo : A⁻¹ = 2 * (2 * A)⁻¹ := by field_simp
  linarith only [hhalf, htwo]

end DifferentialGeometry.RicciFlow
