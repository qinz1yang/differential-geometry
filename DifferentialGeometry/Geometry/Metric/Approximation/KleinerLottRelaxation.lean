module

public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Metric.Approximation

universe u v

section Relax

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] {p : X} {q : Y} {δ β : ℝ}

def KleinerLottApproximation.KleinerLottApprox.relax (f : KleinerLottApprox p q δ) (hβ : 2 * δ ≤ β)
    (hβ1 : β < 1) : KleinerLottApprox p q β where
  error_pos := by linarith [f.error_pos]
  error_lt_one := hβ1
  toFun := f.toFun
  basepoint := f.basepoint
  distortion x hx x' hx' := by
    have hδβ : δ ≤ β := by linarith [f.error_pos]
    have hsub : Metric.ball p β⁻¹ ⊆ Metric.ball p δ⁻¹ :=
      Metric.ball_subset_ball (inv_anti₀ f.error_pos hδβ)
    exact (f.distortion x (hsub hx) x' (hsub hx')).trans hδβ
  coverage y hy := by
    have hδβ : δ ≤ β := by linarith [f.error_pos]
    have hinv : β⁻¹ ≤ δ⁻¹ := inv_anti₀ f.error_pos hδβ
    have hsub : Metric.ball p β⁻¹ ⊆ Metric.ball p δ⁻¹ := Metric.ball_subset_ball hinv
    have hy' : dist y q < δ⁻¹ - δ := by linarith
    set s : ℝ := β⁻¹ - β - dist y q with hs
    have hspos : 0 < s := by rw [hs]; linarith
    set ε : ℝ := min (s / 2) δ with hε
    have hε1 : ε ≤ s / 2 := min_le_left _ _
    have hε2 : ε ≤ δ := min_le_right _ _
    have hεpos : 0 < ε := lt_min (by linarith) f.error_pos
    have hlt : Metric.infDist y (f.toFun '' Metric.ball p δ⁻¹) < δ + ε :=
      lt_of_le_of_lt (f.coverage y hy') (by linarith)
    obtain ⟨z, ⟨x, hx, rfl⟩, hz⟩ := (Metric.infDist_lt_iff f.image_nonempty).mp hlt
    have hrad := (abs_le.mp (f.radial_error x hx)).1
    have htri := dist_triangle (f.toFun x) y q
    rw [dist_comm (f.toFun x) y] at htri
    have hxball : x ∈ Metric.ball p β⁻¹ := by
      rw [Metric.mem_ball]
      linarith
    have hmem : f.toFun x ∈ f.toFun '' Metric.ball p β⁻¹ := ⟨x, hxball, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hmem).trans (by linarith)

def KleinerLottApproximation.KleinerLottApprox.relaxOfThreeMulLe (f : KleinerLottApprox p q δ) (hβ : 3 * δ ≤ β)
    (hβ1 : β < 1) : KleinerLottApprox p q β :=
  f.relax (by linarith [f.error_pos]) hβ1

end Relax

section Splitting

variable {X : Type u} [MetricSpace X] {p : X} {k : ℕ} {δ β : ℝ}

theorem SplittingRank.HasEuclideanSplitting.relax (h : HasEuclideanSplitting.{u, v} p k δ)
    (hβ : 2 * δ ≤ β) (hβ1 : β < 1) : HasEuclideanSplitting.{u, v} p k β := by
  obtain ⟨Y, mY, q, ⟨f⟩⟩ := h
  exact ⟨Y, mY, q, ⟨f.relax hβ hβ1⟩⟩

theorem SplittingRank.HasEuclideanSplitting.relax_three (h : HasEuclideanSplitting.{u, v} p k δ)
    (hβ : 3 * δ ≤ β) (hβ1 : β < 1) : HasEuclideanSplitting.{u, v} p k β := by
  obtain ⟨Y, mY, q, ⟨f⟩⟩ := h
  exact ⟨Y, mY, q, ⟨f.relaxOfThreeMulLe hβ hβ1⟩⟩

end Splitting

end DifferentialGeometry.Geometry.Metric.Approximation
