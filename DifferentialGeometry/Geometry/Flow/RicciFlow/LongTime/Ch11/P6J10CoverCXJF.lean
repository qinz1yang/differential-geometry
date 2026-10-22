import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6J10FinalSlabCeilingCXJF

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

universe u

theorem activeStage_lt_last_of_eventInterior_CXJF (H : ObservedHistory.{u})
    (σ : Icc (0 : ℝ) H.horizon)
    (hj : ∃ j : Fin H.eventCount, H.time j.castSucc < (σ : ℝ) ∧ (σ : ℝ) < H.time j.succ) :
    H.activeStage σ < Fin.last H.eventCount ∧ (σ : ℝ) < H.horizon := by
  obtain ⟨j, h1, h2⟩ := hj
  have hact : H.activeStage σ = j.castSucc :=
    (H.mem_stageDomain_iff σ j.castSucc).mp (by
      simpa only [ObservedHistory.stageDomain, Fin.lastCases_castSucc] using
        (show (σ : ℝ) ∈ Ico (H.time j.castSucc) (H.time j.succ) from ⟨h1.le, h2⟩))
  refine ⟨hact ▸ Fin.castSucc_lt_last j, h2.trans_le ?_⟩
  exact (H.time_strictMono.monotone (Fin.le_last _)).trans H.time_le_horizon

end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory
