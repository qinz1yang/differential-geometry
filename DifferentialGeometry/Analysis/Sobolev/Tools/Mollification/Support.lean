module

public import Mathlib.Topology.MetricSpace.Thickening
public import DifferentialGeometry.Analysis.Sobolev.Tools.Mollification.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Algebra.Order.Star.Real

public section

section

noncomputable section

open MeasureTheory Metric Set
open scoped Convolution Pointwise

namespace DifferentialGeometry.Analysis.Sobolev.Tools.Mollification

theorem tsupport_convolution_subset_cthickening
    {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G]
    {μ : Measure G} {f g : G → ℝ} {ε : ℝ}
    (hg : tsupport g ⊆ Metric.closedBall 0 ε) :
    tsupport (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) ⊆
      Metric.cthickening ε (tsupport f) := by
  apply closure_minimal _ Metric.isClosed_cthickening
  intro x hx
  have hx' : x ∈ Function.support g + Function.support f :=
    MeasureTheory.support_convolution_subset_swap
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (f := f) (g := g) (μ := μ) hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx'
  refine Metric.mem_cthickening_of_dist_le (a + b) b ε (tsupport f)
    (subset_closure hb) ?_
  have ha' : a ∈ Metric.closedBall (0 : G) ε := hg (subset_closure ha)
  simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right, sub_zero] using ha'

end DifferentialGeometry.Analysis.Sobolev.Tools.Mollification
end
end

noncomputable section

namespace DifferentialGeometry.Analysis.Sobolev

open MeasureTheory Metric Set
open scoped Pointwise

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem mollifyEps_nonneg {ε : ℝ} (hε : 0 < ε)
    {u : E → ℝ} (hu : ∀ x, 0 ≤ u x) (x : E) :
    0 ≤ mollifyEps hε u x := by
  rw [mollifyEps_apply]
  exact integral_nonneg fun y => mul_nonneg (mollifierEps_nonneg hε y) (hu (x - y))

theorem tsupport_mollifyEps_subset_cthickening {ε : ℝ} (hε : 0 < ε) (u : E → ℝ) :
    tsupport (mollifyEps hε u) ⊆ cthickening ε (tsupport u) := by
  have heq : mollifyEps hε u =
      MeasureTheory.convolution u (mollifierEps hε)
        (ContinuousLinearMap.lsmul ℝ ℝ) (volume : Measure E) :=
    funext (mollifyEps_eq_convolution_swap hε u)
  rw [heq]
  exact DifferentialGeometry.Analysis.Sobolev.Tools.Mollification.tsupport_convolution_subset_cthickening
    (μ := (volume : Measure E)) (f := u) (g := mollifierEps hε)
    (mollifierEps_tsupport_subset_closedBall_eps hε)

theorem exists_isCompact_tsupport_mollifyEps_subset
    {u : E → ℝ} (hu : HasCompactSupport u)
    {Ω : Set E} (hΩ : IsOpen Ω) (huΩ : tsupport u ⊆ Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : Set E, IsCompact K ∧ K ⊆ Ω ∧
      tsupport u ⊆ K ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ε ≤ δ →
        tsupport (mollifyEps hε u) ⊆ K := by
  obtain ⟨δ, hδ, hδΩ⟩ := hu.exists_cthickening_subset_open hΩ huΩ
  refine ⟨δ, hδ, cthickening δ (tsupport u), hu.cthickening, hδΩ,
    self_subset_cthickening _, ?_⟩
  intro ε hε hεδ
  exact (tsupport_mollifyEps_subset_cthickening hε u).trans
    (cthickening_mono hεδ (tsupport u))

end DifferentialGeometry.Analysis.Sobolev
