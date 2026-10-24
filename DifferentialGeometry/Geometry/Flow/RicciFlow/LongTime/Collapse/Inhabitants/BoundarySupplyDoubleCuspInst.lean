import DifferentialGeometry.Geometry.Collapse.BoundarySequenceSupply
import DifferentialGeometry.Geometry.Collapse.Inhabitants.DoubleCuspStandingSequenceInstApplications
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundarySequenceSupply

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

theorem exists_boundarySupply_doubleCusp_BQ3 (K : ℕ) (hK : 10 ≤ K) :
    ∃ A : ℝ → ℝ, (∀ w, 0 < A w) ∧ ∃ D : BoundaryEarlyData,
      ∃ (W : ℕ → CompactCarrier.{0}) (_ : ∀ n, ConnectedSpace (W n).Carrier)
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K
          (boundaryCounterexampleRatio D.δStar (n + 1))),
        (∀ n, (B n).count = 2) ∧ ∃ S : BoundaryAnalyticSupply K A D W g B,
          ∃ R : BoundaryRegisterV2 D S.thresholds, ∃ N : ℕ, R.tail ≤ N ∧ ∀ n : ℕ, N ≤ n →
            letI := (S.models n).connected₀
            ∃ Pk : BoundaryExportPacket (S.models n).W₀ (S.models n).g₀ K A
                (boundaryCounterexampleRatio D.δStar (n + 1))
                (cuspTolerance (closedβV3 R.later.split.β₁ R.later.excl 1) R.cuspQuality
                  R.cuspQuality),
              Pk.cusp = (S.models n).B₀ := by
  obtain ⟨A, hA, hseq⟩ := exists_doubleCusp_standing_sequence_ratio K
  obtain ⟨D, hD⟩ := boundarySupply_holds.{0} K hK A (fun w _ _ => hA w)
  obtain ⟨W, hW, g, B, hc, hvol, hder⟩ := hseq D.δStar D.δStar_pos
  obtain ⟨S⟩ := hD W g B (fun n => ⟨hvol n, hder n⟩)
  obtain ⟨R⟩ := exists_boundaryRegisterV2 D S.thresholds
  obtain ⟨N, hN, hn⟩ := S.exists_packet_rest R
  refine ⟨A, hA, D, W, hW, g, B, hc, S, R, N, hN, fun n hNn => ?_⟩
  obtain ⟨Pk, hPk, -⟩ := hn n hNn
  exact ⟨Pk, hPk⟩

end DifferentialGeometry.Geometry.Collapse
