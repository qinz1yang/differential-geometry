module

public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Geometry.Exponential.Isometry
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.Sequences.EventualDiagonal

public section

set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

section Transport

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I' x)] [IsRiemannianManifold I' N] [CompleteSpace N]

theorem inner_le_of_finiteMinimizingDirectionsTo_of_isometry
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {r' : ℕ∞} (G : ContMDiffRiemannianMetric I' ((r' : ℕ∞ω) + 1) E' (TangentSpace I' : N → Type _))
    (hr' : 2 ≤ r')
    (hGnorm : ∀ (x : N) (w : TangentSpace I' x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    {F : N → M} (hF : ∀ y, MDifferentiableAt I' I F y) (hFi : Isometry F)
    (hinner : ∀ (y : N) (v w : TangentSpace I' y),
      G.inner y v w = g.inner (F y) (mfderiv I' I F y v) (mfderiv I' I F y w))
    (X : (x : M) → TangentSpace I x) (W : (y : N) → TangentSpace I' y)
    (hWX : ∀ y, mfderiv I' I F y (W y) = X (F y)) (n : N) {A κ : ℝ}
    (hX : ∀ q, A ≤ dist (F n) q → ∀ u ∈ g.finiteMinimizingDirectionsTo {F n} q,
      g.inner q (X q) u ≤ -κ) :
    ∀ y, A ≤ dist n y → ∀ v ∈ G.finiteMinimizingDirectionsTo {n} y, G.inner y (W y) v ≤ -κ := by
  intro y hy v hv
  have hmem := DifferentialGeometry.Geometry.Exponential.mfderiv_mem_finiteMinimizingDirectionsTo_of_isometry g hr
    hnorm G hr' hGnorm hF hFi hinner hv
  rw [image_singleton] at hmem
  rw [hinner, hWX]
  exact hX (F y) (by rw [hFi.dist_eq]; exact hy) _ hmem

end Transport

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
