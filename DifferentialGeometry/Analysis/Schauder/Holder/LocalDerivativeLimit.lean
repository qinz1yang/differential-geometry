import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.MetricSpace.Cauchy
import DifferentialGeometry.Analysis.Schauder.Holder.Interpolation
import DifferentialGeometry.Analysis.Calculus.UniformLimitsDeriv

noncomputable section

open Set Filter
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis.Schauder

theorem tendstoUniformlyOn_fderiv_ball_of_holderOnWith
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {l : Filter ι} [NeBot l] {f : ι → E → F} {u : E → F} {C α : ℝ≥0}
    {center : E} {r R : ℝ} (hrR : r < R)
    (hα : 0 < α)
    (hf : ∀ i, ∀ x ∈ Metric.ball center R, DifferentiableAt ℝ (f i) x)
    (hD : ∀ i, HolderOnWith C α (fderiv ℝ (f i)) (Metric.ball center R))
    (hu : TendstoUniformlyOn f u l (Metric.ball center R)) :
    TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ u) l
      (Metric.ball center r) :=
  (DifferentialGeometry.Analysis.Calculus.differentiableOn_and_tendstoUniformlyOn_fderiv_of_holderOnWith_ball
    hrR hα hf hD hu).2

theorem differentiableOn_ball_of_tendstoUniformlyOn_of_holder_fderiv
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {l : Filter ι} [NeBot l] {f : ι → E → F} {u : E → F} {C α : ℝ≥0}
    {center : E} {R : ℝ} (hα : 0 < α)
    (hf : ∀ i, ∀ x ∈ Metric.ball center R, DifferentiableAt ℝ (f i) x)
    (hD : ∀ i, HolderOnWith C α (fderiv ℝ (f i)) (Metric.ball center R))
    (hu : TendstoUniformlyOn f u l (Metric.ball center R)) :
    DifferentiableOn ℝ u (Metric.ball center R) := by
  intro x hx
  let r := (dist x center + R) / 2
  have hrR : r < R := by
    dsimp only [r]
    linarith [Metric.mem_ball.mp hx]
  have hxr : x ∈ Metric.ball center r := by
    rw [Metric.mem_ball]
    dsimp only [r]
    linarith [Metric.mem_ball.mp hx]
  obtain ⟨f', hf'⟩ :=
    (DifferentialGeometry.Analysis.Calculus.differentiableOn_and_tendstoUniformlyOn_fderiv_of_holderOnWith_ball
      (center := center) (r := r) (R := R) hrR hα hf hD hu).1 x hxr
  exact (hf'.differentiableWithinAt.differentiableAt
    (Metric.isOpen_ball.mem_nhds hxr)).differentiableWithinAt

end DifferentialGeometry.Analysis.Schauder
