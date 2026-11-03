module

public import DifferentialGeometry.Geometry.Metric.Distance.Ball

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_lt_radius_of_mem_riemannianBall (g : SmoothRiemannianMetric I M) (c z : M)
    {ρ : ℝ} (hz : z ∈ riemannianBallOf g c ρ) :
    ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' < ρ ∧ z ∈ riemannianBallOf g c ρ' := by
  obtain ⟨ρ', hρ'0, hzρ', hρ'ρ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hz
  have hpos : 0 < ENNReal.ofReal ρ' := lt_of_le_of_lt zero_le hzρ'
  have hρ'pos : 0 < ρ' := ENNReal.ofReal_pos.mp hpos
  have hρpos : 0 < ρ := ENNReal.ofReal_pos.mp (hpos.trans hρ'ρ)
  exact ⟨ρ', hρ'pos, (ENNReal.ofReal_lt_ofReal_iff hρpos).mp hρ'ρ, hzρ'⟩

end DifferentialGeometry.Geometry.Metric
