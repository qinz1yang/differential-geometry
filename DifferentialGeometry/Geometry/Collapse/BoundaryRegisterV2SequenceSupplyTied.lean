import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterV2SequenceSupply

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

def PartialBoundaryFamilyAtSeqTied_BQ (K : ℕ) (A : ℝ → ℝ) {δStar : ℝ}
    (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
    (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
    (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δStar (n + 1)))
    {D : BoundaryEarlyData} (T : BoundaryThresholdsV2 D) : Prop :=
  ∃ εrF δ'F ΛzF : ClosedStage D.toClosedEarlyData → ClosedCircleRequestsV2 → ClosedExclusions →
      ClosedErrorsV2 → ClosedScales → ℝ → ℝ → ℝ,
    ∀ R : BoundaryRegisterV2 D T,
      PartialBoundaryFamilyOnSeqV2_BQ K A W g B R R.cuspQuality R.cuspQuality
        (εrF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)
        (δ'F R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)
        (ΛzF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)

variable {K : ℕ} {A : ℝ → ℝ} {δStar : ℝ} {W : ℕ → CompactCarrier.{0}}
  [∀ n, ConnectedSpace (W n).Carrier] {g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier}
  {B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δStar (n + 1))}
  {D : BoundaryEarlyData} {T : BoundaryThresholdsV2 D}

theorem PartialBoundaryFamilyAtSeqV2_BQ.toTied_BQ
    (h : PartialBoundaryFamilyAtSeqV2_BQ K A W g B T) :
    PartialBoundaryFamilyAtSeqTied_BQ K A W g B T := by
  obtain ⟨εrF, δ'F, ΛzF, h⟩ := h
  exact ⟨εrF, δ'F, ΛzF, fun R => h R R.cuspQuality R.cuspQuality_pos⟩

theorem PartialBoundaryFamilyAtSeqTied_BQ.exists_tail_BQ
    (h : PartialBoundaryFamilyAtSeqTied_BQ K A W g B T) (R : BoundaryRegisterV2 D T) :
    ∃ N : ℕ, R.tail ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃ P : BoundaryExportPacket (W n) (g n) K A (boundaryCounterexampleRatio δStar (n + 1))
        (cuspTolerance_BCUSP1 (closedβV3 R.later.split.β₁ R.later.excl 1) R.cuspQuality
          R.cuspQuality), P.cusp = B n := by
  obtain ⟨εrF, δ'F, ΛzF, h⟩ := h
  exact (h R).exists_tail_BQ

end DifferentialGeometry.Geometry.Collapse
