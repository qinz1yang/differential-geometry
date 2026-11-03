module

public import DifferentialGeometry.Geometry.Collapse.PartialBoundaryFamilySequence

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

def PartialBoundaryFamilyAtSeqTied (K : ℕ) (A : ℝ → ℝ) {δStar : ℝ}
    (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
    (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
    (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δStar (n + 1)))
    {D : BoundaryEarlyData} (T : BoundaryThresholdsWithDetailedErrors D) : Prop :=
  ∃ εrF δ'F ΛzF : ClosedStage D.toClosedEarlyData → ClosedCircleParameters → ClosedExclusions →
      ClosedErrorParameters → ClosedScales → ℝ → ℝ → ℝ,
    ∀ R : BoundaryRegisterWithRefinedErrors D T,
      PartialBoundaryFamilyOnSeq K A W g B R R.cuspQuality R.cuspQuality
        (εrF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)
        (δ'F R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)
        (ΛzF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)

variable {K : ℕ} {A : ℝ → ℝ} {δStar : ℝ} {W : ℕ → CompactCarrier.{0}}
  [∀ n, ConnectedSpace (W n).Carrier] {g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier}
  {B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δStar (n + 1))}
  {D : BoundaryEarlyData} {T : BoundaryThresholdsWithDetailedErrors D}

theorem PartialBoundaryFamilyAtSeq.toTied
    (h : PartialBoundaryFamilyAtSeq K A W g B T) :
    PartialBoundaryFamilyAtSeqTied K A W g B T := by
  obtain ⟨εrF, δ'F, ΛzF, h⟩ := h
  exact ⟨εrF, δ'F, ΛzF, fun R => h R R.cuspQuality R.cuspQuality_pos⟩

theorem PartialBoundaryFamilyAtSeqTied.exists_tail
    (h : PartialBoundaryFamilyAtSeqTied K A W g B T) (R : BoundaryRegisterWithRefinedErrors D T) :
    ∃ N : ℕ, R.tail ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃ P : BoundaryCollarWithProductOrSeparation (W n) (g n) K A (boundaryCounterexampleRatio δStar (n + 1))
        (cuspTolerance (closedBetaByDimension R.later.split.β₁ R.later.excl 1) R.cuspQuality
          R.cuspQuality), P.cusp = B n := by
  obtain ⟨εrF, δ'F, ΛzF, h⟩ := h
  exact (h R).exists_tail

end DifferentialGeometry.Geometry.Collapse
