module

public import DifferentialGeometry.Analysis.Real.Inequalities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessParabolicTransport
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Curvature.OperatorScaling
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

theorem parabolicTime_mem_recenteredWindow {Hd s B u : ℝ} (hB : 0 < B)
    (hs : s ≤ 0) (hu : u ∈ Set.Icc (-(B * (Hd + s))) 0) :
    parabolicTime s B u ∈ Set.Icc (-Hd) 0 := by
  have hlo : -(Hd + s) ≤ u / B := by
    apply (le_div_iff₀ hB).2
    nlinarith [hu.1]
  have hhi : u / B ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu.2 hB.le
  change -Hd ≤ s + u / B ∧ s + u / B ≤ 0
  constructor <;> linarith

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] {D : Analysis.TimeInterval.RealTimeInterval}

theorem isGoodPoint_recentered_of_two_le
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {Hd s B eps kappa : ℝ} (hB : 1 ≤ B) (hs : s ≤ 0)
    (hts : s ∈ D.carrier)
    (hgood : ∀ (x : M) (t : ℝ), t ∈ Set.Icc (-Hd) 0 →
      2 ≤ S.scalar t x → IsGoodPoint.{u, uE, uH} (I := I) eps kappa S D x t)
    {x : M} {u : ℝ} (hu : u ∈ Set.Icc (-(B * (Hd + s))) 0)
    (hR : 2 ≤ (parabolicSolution S s B (lt_of_lt_of_le zero_lt_one hB)).scalar u x) :
    IsGoodPoint.{u, uE, uH} (I := I) eps kappa
      (parabolicSolution S s B (lt_of_lt_of_le zero_lt_one hB)) (parabolicInterval D s B hts) x u := by
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  apply (isGoodPoint_paraSolution_iff S s B hBpos hts u x eps kappa).2
  apply hgood x (parabolicTime s B u) (parabolicTime_mem_recenteredWindow hBpos hs hu)
  have hdiv : 2 ≤ S.scalar (parabolicTime s B u) x / B := by
    simpa only [parabolicSolution_scalar, div_eq_mul_inv, mul_comm] using hR
  have hmul := (le_div_iff₀ hBpos).1 hdiv
  linarith

theorem recenteredSource_inputs [T2Space M] [SigmaCompactSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {Hd s B eps kappa rho : ℝ} (hB : 2 < B)
    (hs : s ∈ Set.Icc (-Hd) 0)
    (hwindow : Set.Icc (-Hd) 0 ⊆ D.carrier)
    {Phi : ℝ → ℝ}
    (hpinch : PhiAlmostNonnegative (I := I) (M := M) S (Set.Icc (-Hd) 0) Phi)
    (hnc : SpatiallyKappaNoncollapsedBelowScale (I := I) S D kappa rho)
    (hgood : ∀ (x : M) (t : ℝ), t ∈ Set.Icc (-Hd) 0 →
      2 ≤ S.scalar t x → IsGoodPoint.{u, uE, uH} (I := I) eps kappa S D x t)
    {w : M} (hw : S.scalar s w = B) :
    let hBpos : 0 < B := lt_trans (by norm_num : (0 : ℝ) < 2) hB
    let SR := parabolicSolution S s B hBpos
    SR.scalar 0 w = 1 ∧
      IsGoodPoint.{u, uE, uH} (I := I) eps kappa SR (parabolicInterval D s B (hwindow hs)) w 0 ∧
      Set.Icc (-(B * (Hd + s))) 0 ⊆ (parabolicInterval D s B (hwindow hs)).carrier ∧
      (∀ (x : M) (u : ℝ), u ∈ Set.Icc (-(B * (Hd + s))) 0 →
        2 ≤ SR.scalar u x → IsGoodPoint.{u, uE, uH} (I := I) eps kappa SR (parabolicInterval D s B (hwindow hs)) x u) ∧
      PhiAlmostNonnegative (I := I) (M := M) SR (Set.Icc (-(B * (Hd + s))) 0)
        (DifferentialGeometry.Analysis.rescalePinchingFunction B Phi) ∧
      SpatiallyKappaNoncollapsedBelowScale (I := I) SR (DifferentialGeometry.RicciFlow.parabolicInterval D s B (hwindow hs)) kappa (Real.sqrt B * rho) := by
  dsimp only
  have hBpos : 0 < B := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [parabolicSolution_scalar, parabolicTime_zero, hw]
    exact inv_mul_cancel₀ hBpos.ne'
  · apply (isGoodPoint_paraSolution_iff S s B hBpos (hwindow hs) 0 w eps kappa).2
    rw [parabolicTime_zero]
    exact hgood w s hs (by rw [hw]; exact hB.le)
  · intro u hu
    exact hwindow (parabolicTime_mem_recenteredWindow hBpos hs.2 hu)
  · intro x u hu hR
    exact isGoodPoint_recentered_of_two_le S (by linarith) hs.2 (hwindow hs)
      hgood hu hR
  · have htransport := phiAlmostNonnegative_paraSolution (tau := s) S hBpos hpinch
    intro u hu x
    exact htransport u (parabolicTime_mem_recenteredWindow hBpos hs.2 hu) x
  · exact parabolic_spatial_noncollapse S s B hBpos (hwindow hs) kappa rho hnc

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

section NormalizedPinching
noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations

universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

theorem NormalizedSequence.curvatureOperatorLowerBoundAt_scaleMetric
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (i : ℕ)
    {Q : ℝ} (hQ : 0 < Q) (t : ℝ) (ht : t / Q ∈ (X.interval i).carrier)
    (y : (X.term i).M) :
    let g := scaleMetric Q hQ ((X.term i).S.metric (t / Q))
    curvatureOperatorLowerBoundAt g y (metricAlgebraicCurvatureTensorAt g y)
      (DifferentialGeometry.Analysis.rescalePinchingFunction (Q * X.scale i) Phi (metricScalarAt g y)) := by
  let g := (X.term i).S.metric (t / Q)
  have hbase := X.pinching i (t / Q) ht y
  have hp : curvatureOperatorLowerBoundAt g y (metricAlgebraicCurvatureTensorAt g y)
      (DifferentialGeometry.Analysis.rescalePinchingFunction (X.scale i) Phi (metricScalarAt g y)) := by
    exact hbase
  dsimp only
  rw [curvatureOperatorLowerBoundAt_scaleMetric_iff]
  have hcoefficient : Q * DifferentialGeometry.Analysis.rescalePinchingFunction (Q * X.scale i) Phi
      (metricScalarAt (scaleMetric Q hQ g) y) =
      DifferentialGeometry.Analysis.rescalePinchingFunction (X.scale i) Phi (metricScalarAt g y) := by
    rw [metricScalarAt_scaleMetric, DifferentialGeometry.Analysis.rescalePinchingFunction, DifferentialGeometry.Analysis.rescalePinchingFunction]
    rw [show Q * X.scale i * (Q⁻¹ * metricScalarAt g y) =
      X.scale i * metricScalarAt g y by field_simp]
    rw [mul_inv]
    field_simp
  change curvatureOperatorLowerBoundAt g y (metricAlgebraicCurvatureTensorAt g y) _
  rw [hcoefficient]
  exact hp

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end NormalizedPinching
