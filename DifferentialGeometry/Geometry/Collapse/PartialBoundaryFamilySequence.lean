module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCollarCompletion
public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterWithDetailedErrors
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterRealization

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

def PartialBoundaryFamilyOnSeq (K : ℕ) (A : ℝ → ℝ) {δStar : ℝ}
    (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
    (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
    (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δStar (n + 1)))
    {D : BoundaryEarlyData} {T : BoundaryThresholdsWithDetailedErrors D} (R : BoundaryRegisterWithRefinedErrors D T)
    (βd εN εr δ' Λz : ℝ) : Prop :=
  0 < εr ∧ εr < 1 / 4 ∧ εr < R.later.err.co.ε₀ ∧ 0 < δ' ∧ 0 < Λz ∧
    20 * Λz ≤ (T.toClosed R.ϑ R.shortErr R.bcgErr).T₀Low R.stage R.later.circle R.later.excl
      R.later.err R.later.scale R.later.split.b R.later.split.β₁ ∧
    ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧ ∀ n : ℕ, R.tail ≤ n →
      BoundaryCollarCompletion (W n) (g n) K A (boundaryCounterexampleRatio δStar (n + 1)) (B n)
        ((n + 1 : ℕ) : ℝ) R.later.scale.Λ R.later.scale.w
        (closedBetaByDimension R.later.split.β₁ R.later.excl) R.later.excl.Δ R.later.err.co.qs
        R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s R.later.err.wk.b'
        R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc R.later.circle.βc R.later.Lmax
        R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀ R.later.split.T₀
        R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz βd εN

def PartialBoundaryFamilyAtSeq (K : ℕ) (A : ℝ → ℝ) {δStar : ℝ}
    (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
    (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
    (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δStar (n + 1)))
    {D : BoundaryEarlyData} (T : BoundaryThresholdsWithDetailedErrors D) : Prop :=
  ∃ εrF δ'F ΛzF : ClosedStage D.toClosedEarlyData → ClosedCircleParameters → ClosedExclusions →
      ClosedErrorParameters → ClosedScales → ℝ → ℝ → ℝ,
    ∀ (R : BoundaryRegisterWithRefinedErrors D T) (εN : ℝ), 0 < εN →
      PartialBoundaryFamilyOnSeq K A W g B R R.cuspQuality εN
        (εrF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)
        (δ'F R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)
        (ΛzF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)

namespace PartialBoundaryFamilyOnSeq

variable {K : ℕ} {A : ℝ → ℝ} {δStar : ℝ} {W : ℕ → CompactCarrier.{0}}
  [∀ n, ConnectedSpace (W n).Carrier] {g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier}
  {B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δStar (n + 1))}
  {D : BoundaryEarlyData} {T : BoundaryThresholdsWithDetailedErrors D} {R : BoundaryRegisterWithRefinedErrors D T}
  {βd εN εr δ' Λz : ℝ}

theorem exists_tail (h : PartialBoundaryFamilyOnSeq K A W g B R βd εN εr δ' Λz) :
    ∃ N : ℕ, R.tail ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃ P : BoundaryCollarWithProductOrSeparation (W n) (g n) K A (boundaryCounterexampleRatio δStar (n + 1))
        (cuspTolerance (closedBetaByDimension R.later.split.β₁ R.later.excl 1) βd εN), P.cusp = B n := by
  obtain ⟨δ, hδ⟩ := h.2.2.2.2.2.2
  refine ⟨R.tail, le_rfl, fun n hN => ?_⟩
  exact (hδ.2.2 n hN).imp fun P hP => hP.1

theorem ratio_le (h : PartialBoundaryFamilyOnSeq K A W g B R βd εN εr δ' Λz) (n : ℕ)
    (hn : R.tail ≤ n) : boundaryCounterexampleRatio δStar (n + 1) ≤ βd ^ 2 / 1000 := by
  obtain ⟨-, -, -, -, -, -, δ, -, -, hseq⟩ := h
  obtain ⟨P, -, hle, -⟩ := hseq n hn
  exact hle

end PartialBoundaryFamilyOnSeq

end DifferentialGeometry.Geometry.Collapse
