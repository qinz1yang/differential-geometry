module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Thurston.SurfaceFlowShiEstimate

public section


set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]

theorem surfaceFlow_shi_iterCov_bound (hdim : Module.finrank ℝ E = 2) {T : ℝ} {hT : 0 < T}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (hscal : ∀ x, 0 < S.scalar 0 x) :
    ∀ t₀ ∈ Ioo 0 T, ∀ q : ℕ, ∃ B : ℝ, ∀ t ∈ Ico t₀ T, ∀ x,
      normSq0S (S.metric t) x (4 + q)
          (iterCov (S.metric t) 4 (metricRm04 (S.metric t)) q x) ≤
        B * (surfaceArea (S.metric 0) / totalScalarCurvature (S.metric 0) - t) ^
          (-(2 + q : ℝ)) := by
  intro t₀ ht₀ q
  obtain ⟨C, hC⟩ := surfaceFlow_normalized_curvatureDerivative_bound hdim hT S hS hscal ht₀.1 q
  set Tst := surfaceArea (S.metric 0) / totalScalarCurvature (S.metric 0)
  have hTT : T ≤ Tst := surfaceFlow_le_extinctionTime hT S hS hdim hscal
  refine ⟨max C 0 / 2 ^ (q + 2), fun t ht x => ?_⟩
  have hd : 0 < Tst - t := by linarith [ht.2]
  have hN : normSq0S (S.metric t) x (4 + q)
      (iterCov (S.metric t) 4 (metricRm04 (S.metric t)) q x) =
      nablaKRm04NormSqIntrinsic S q t x := by
    rw [nablaKRm04NormSqIntrinsic, DifferentialGeometry.Geometry.Metric.Family.nablaKRm_eq_iterCov]
    rfl
  rw [hN]
  have hpos : 0 < (2 * (Tst - t)) ^ (q + 2) := by positivity
  have hN' : nablaKRm04NormSqIntrinsic S q t x ≤ max C 0 / (2 * (Tst - t)) ^ (q + 2) := by
    rw [le_div_iff₀ hpos, mul_comm]
    exact (hC t ht x).trans (le_max_left _ _)
  have hexp : (Tst - t) ^ (-(2 + q : ℝ)) = ((Tst - t) ^ (q + 2))⁻¹ := by
    rw [Real.rpow_neg hd.le, show (2 + q : ℝ) = ((q + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [hexp]
  calc nablaKRm04NormSqIntrinsic S q t x ≤ max C 0 / (2 * (Tst - t)) ^ (q + 2) := hN'
    _ = max C 0 / 2 ^ (q + 2) * ((Tst - t) ^ (q + 2))⁻¹ := by
      rw [mul_pow]
      field_simp

end DifferentialGeometry.Geometry
