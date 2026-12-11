module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Dist.Protection

public section

set_option autoImplicit false


open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_trace_of_cap_scale_and_birth_bounds :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {H : EventData.ObservedHistory.{u}} {params : Surgery.Topology.CutoffParameters}
        (records : ∀ j, Surgery.Topology.GeometricCutoffRecord H j params),
        params.modelAccuracy ≤ ε₀ → 2 ≤ params.modelOrder →
        (∀ j b, ((records j).static b).hasCanonicalWindow) →
        DifferentialGeometry.Geometry.Neck.transitionEnd < params.modelRadius →
        ∀ {first last : Fin (H.eventCount + 1)} (hle : first ≤ last)
          (x : (H.stage last).Carrier) (M : ℝ),
        (∀ (j : Fin H.eventCount), first ≤ j.castSucc → j.succ ≤ last →
          ∀ b, 4 * M < ((records j).static b).neck.scale) →
        (∀ (j : Fin H.eventCount), first ≤ j.castSucc → ∀ hl : j.succ ≤ last,
          ∀ B : Surgery.Topology.BackwardPointTrace H j.succ last hl x,
            metricScalarAt (H.stageMetric j.succ (H.time j.succ))
              (B.point j.succ le_rfl hl) ≤ 2 * M) →
        Nonempty (Surgery.Topology.BackwardPointTrace H first last hle x) := by
  obtain ⟨ε₀, hε₀, hlow⟩ := LongTime.Dist.exists_capWindow_scalar_lower.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro H params records hacc hord hcan hrad first last hle x M hscale hbound
  by_contra hnone
  have hempty : IsEmpty (Surgery.Topology.BackwardPointTrace H first last hle x) := not_nonempty_iff.mp hnone
  obtain ⟨j, hf, hl, B, b, _z, z, _hno, _hcap, hnorm, hpoint⟩ :=
    H.exists_cap_capture records hcan hle x hempty
  have hR := hbound j hf hl B
  rw [H.stageMetric_succ_time, hpoint] at hR
  have := hlow (H.event j) hacc hord ((records j).static b) (hcan j b) z
    (hnorm.trans_lt hrad)
  linarith [hscale j hf hl b]

end DifferentialGeometry.RicciFlow.LongTime
