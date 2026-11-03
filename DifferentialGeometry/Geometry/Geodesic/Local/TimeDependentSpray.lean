module

public import DifferentialGeometry.Analysis.ODE.Flow.Nonautonomous

@[expose] public section

noncomputable section
open Set Filter
open scoped ContDiff _root_.Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_curve_of_metricFamily_spray
    {F : ℝ → E → E} (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (t₀ : ℝ) (z₀ : E) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ z : ℝ → E,
      z t₀ = z₀ ∧
      ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
        HasDerivAt z (F t (z t)) t := by
  obtain ⟨ε, hε, hlocal⟩ :=
    DifferentialGeometry.Analysis.ODE.exists_timeDependentFlow_on
      (Ω := Set.univ) isOpen_univ hF.contDiffOn isCompact_singleton
      (by simp)
  obtain ⟨U, _hU, hzU, Φ, hΦ0, _hΦsm, hΦd, _hΦmem⟩ := hlocal z₀ (mem_singleton z₀)
  exact ⟨ε, hε, fun t => Φ (z₀, t), hΦ0 z₀ hzU, fun t ht => hΦd z₀ hzU t ht⟩

end Geodesic
end Riemannian
end Geometry
end DifferentialGeometry
