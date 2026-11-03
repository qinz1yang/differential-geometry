module

public import DifferentialGeometry.Analysis.Parabolic.Euclidean.Covering.Quantitative
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.EarlyTime.Flux
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.EarlyTime.FluxSeries
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Carleson

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [MeasurableSpace V]
  [BorelSpace V] in
theorem fluxShell_cover {t : ℝ} (ht : 0 < t) (x : V) (k : ℕ) :
    ∃ s : Finset V,
      s.card ≤ (5 * (k + 1)) ^ Module.finrank ℝ V ∧
        fluxShell t x k ⊆ ⋃ c ∈ s, Metric.ball c (heatScale t) := by
  obtain ⟨s, hcard, hcover⟩ :=
    exists_shell_cover x (heatScale_pos ht) k
  refine ⟨s, hcard, fun y hy ↦ hcover ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  exact hy.2.le

theorem KochLammSourceOne.earlyFlux_norm {T t : ℝ} {A₂ Aₚ : ℝ≥0}
    (ht : 0 < t) (htT : t ≤ T) (w : V) (f : ℝ × V → F) (x : V)
    (h : KochLammSourceOne T A₂ Aₚ f) :
    ‖heatEarly1 t w f x‖ₑ ≤
      ENNReal.ofReal ‖w‖ * earlyFluxC V * (A₂ : ℝ≥0∞) *
        fluxShellSeries (Module.finrank ℝ V) := by
  have hsum :
      (∑' k : ℕ, ENNReal.ofReal
        ((5 * ((k + 1 : ℕ) : ℝ)) ^ Module.finrank ℝ V *
          ((k + 1 : ℕ) : ℝ) *
            Real.exp (-(4 : ℝ)⁻¹ * (k : ℝ)))) ≤
        fluxShellSeries (Module.finrank ℝ V) := by
    rfl
  have hb := heatEarly1_norm ht htT w f x
    (fluxShell_cover ht x) hsum (kochLammSourceOne_gradientCarlesonBound h)
  have hsqrt :
      (((A₂ : ℝ≥0∞) ^ 2) ^ ((1 : ℝ) / 2)) = (A₂ : ℝ≥0∞) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hsqrt] at hb
  exact hb

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end
