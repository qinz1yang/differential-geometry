module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.ChartEquation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped BigOperators ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

namespace DifferentialGeometry.Geometry.Riemannian

section Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space (TangentBundle I M)]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space (TangentBundle I M)] in
private theorem inv_mem_ball_of_mem_target {p : M}
    (c : NormalCoordinates.NormalBallChart (I := I) p) {y : M}
    (hy : y ∈ c.restrictBall.target) :
    c.inv y ∈ Metric.ball (0 : E) c.radius := by
  rcases hy with ⟨z, hz, hzy⟩
  rw [← hzy]
  rw [show c.inv (c.hom z) = z from c.hom.left_inv (c.ball_subset hz)]
  exact hz

end Chart

section Equation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M] [T3Space M]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

omit [CompleteSpace E] [T2Space (TangentBundle I M)] [ConnectedSpace M] [T3Space M] in
theorem center_of_mass_normal_chart_equation
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (p : M) (c : NormalCoordinates.NormalBallChart (I := I) p)
    (B : Exponential.DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (μ : ι → ℝ) (points : ι → M) (y : M)
    (hy : y ∈ c.restrictBall.target)
    (hpts : ∀ i, points i ∈ c.restrictBall.target)
    (hdom : ∀ i,
      (c.hom (c.inv y), c.hom (c.inv (points i))) ∈ B.chartCoordinateDomain c)
    (hzero : ∑ i, μ i •
      (show TangentSpace I (c.hom (c.inv y)) from
        (B.inv (c.hom (c.inv y), c.hom (c.inv (points i)))).snd) = 0) :
    y ∈ c.restrictBall.target ∧
      c.inv y ∈ Metric.ball (0 : E) c.radius ∧
      (∀ i, c.inv (points i) ∈ Metric.ball (0 : E) c.radius) ∧
      (∀ i, (c.hom (c.inv y), c.hom (c.inv (points i))) ∈
        B.chartCoordinateDomain c) ∧
      CheegerGromovCompactness.chartCenterOfMassEquation (I := I) g hEnorm p c B
        (c.inv y) (μ, fun i => c.inv (points i)) = 0 := by
  classical
  have hzBall := inv_mem_ball_of_mem_target (I := I) c hy
  have hxiBall (i : ι) := inv_mem_ball_of_mem_target (I := I) c (hpts i)
  exact ⟨hy, hzBall, hxiBall, hdom,
    CheegerGromovCompactness.chartCenterOfMassEquation_zero_of_sum (I := I) g hEnorm
      p c B (c.inv y) μ (fun i => c.inv (points i)) hzBall hdom hzero⟩

end Equation

end DifferentialGeometry.Geometry.Riemannian

end
