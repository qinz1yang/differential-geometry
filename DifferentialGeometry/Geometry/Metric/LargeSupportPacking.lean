import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Data.Set.Card
import Mathlib.Tactic
import DifferentialGeometry.Analysis.InnerProductSpace.AffineProjectionDistance
import DifferentialGeometry.Analysis.InnerProductSpace.ProjectionPacking
import DifferentialGeometry.Geometry.Metric.Covering.SupportPacking

set_option autoImplicit false
noncomputable section
open Set Metric
namespace DifferentialGeometry.MetricGeometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem large_support_packing_of_local_scale_control
    (I : Set H) (hI : I.Finite) (r : H → ℝ)
    (P : Submodule ℝ H) [FiniteDimensional ℝ P]
    (x₀ : H) (r₀ b B δ : ℝ) (hr₀ : 0 < r₀) (hb : 1 ≤ b) (hB : 1 ≤ B)
    (hr : ∀ i ∈ I, 0 < r i)
    (hdisjoint : I.PairwiseDisjoint (fun i => ball i (r i)))
    (hscale : ∀ i ∈ I, dist i x₀ ≤ 128 * b * max (r i) r₀ →
      r₀ / B ≤ r i ∧ r i ≤ B * r₀)
    (hflat : ∀ i ∈ I, dist i x₀ < r₀ / δ →
      infDist i (AffineSubspace.mk' x₀ P : Set H) ≤ δ * r₀)
    (hδ : 0 < δ) (hinterior : δ * (80 * B + 31) * b < 1) :
    let D : ℝ := 80 * B + 31
    let J : Set H := I ∩ {i | (closedBall i (80 * b * r i) ∩ ball x₀ (30 * b * r₀)).Nonempty}
    (∀ i ∈ J, r₀ / B ≤ r i ∧ r i ≤ B * r₀ ∧ dist i x₀ < D * b * r₀) ∧
      (J.ncard : ℝ) ≤ (1 + 2 * B * D * b) ^ Module.finrank ℝ P := by
  dsimp only
  let D : ℝ := 80 * B + 31
  let J : Set H := I ∩ {i | (closedBall i (80 * b * r i) ∩ ball x₀ (30 * b * r₀)).Nonempty}
  have hlocal : ∀ i ∈ J, r₀ / B ≤ r i ∧ r i ≤ B * r₀ ∧ dist i x₀ < D * b * r₀ :=
    DifferentialGeometry.Geometry.Metric.selected_center_geometry_of_local_scale_control
      I r x₀ r₀ b B hr₀ hb hscale
  refine ⟨hlocal, ?_⟩
  exact
    DifferentialGeometry.Geometry.Metric.ncard_le_pow_finrank_of_pairwiseDisjoint_balls
      I hI r P x₀ r₀ b B δ hr₀ hb hB hr hdisjoint hscale hflat hδ hinterior

end DifferentialGeometry.MetricGeometry
