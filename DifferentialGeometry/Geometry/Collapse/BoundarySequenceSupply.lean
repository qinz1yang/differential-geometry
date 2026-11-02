import DifferentialGeometry.Geometry.Collapse.BoundaryMemberModel
import DifferentialGeometry.Geometry.Collapse.BoundaryCollarResidual
import DifferentialGeometry.Geometry.Collapse.BoundaryCollarCompletionIndex
import DifferentialGeometry.Geometry.Collapse.BoundarySequenceStageOrder
import DifferentialGeometry.Geometry.Collapse.BoundarySequenceRealization

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

structure BoundaryAnalyticSupply (K : ℕ) (A : ℝ → ℝ) (D : BoundaryEarlyData)
    (W : ℕ → CompactCarrier.{u}) (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
    (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio D.δStar (n + 1)))
    where
  models : ∀ n, BoundaryCuspModel (W n) (g n) (B n)
  thresholds : BoundaryThresholdsWithDetailedErrors D
  valid : PartialBoundaryThresholdValidityWithCollarBounds K D thresholds
  outputs : BoundaryOutputParameters D
  family : @PartialBoundaryFamilyWithOutputParameters K A D (fun n => (models n).W₀)
    (fun n => (models n).connected₀) (fun n => (models n).g₀) (fun n => (models n).B₀) thresholds
    outputs

def boundarySupply (K : ℕ) (A : ℝ → ℝ) : Prop :=
  ∃ D : BoundaryEarlyData,
    ∀ (W : ℕ → CompactCarrier.{u}) [∀ n, ConnectedSpace (W n).Carrier]
      (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
      (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K
        (boundaryCounterexampleRatio D.δStar (n + 1))),
      (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio D.δStar (n + 1)) ∧
        curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio D.δStar (n + 1))) →
      Nonempty (BoundaryAnalyticSupply K A D W g B)

namespace BoundaryAnalyticSupply

variable {K : ℕ} {A : ℝ → ℝ} {D : BoundaryEarlyData} {W : ℕ → CompactCarrier.{u}}
  {g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier}
  {B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio D.δStar (n + 1))}

theorem standing_models (S : BoundaryAnalyticSupply K A D W g B)
    (hs : ∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio D.δStar (n + 1)) ∧
      curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio D.δStar (n + 1)))
    (n : ℕ) :
    boundaryVolumeCollapsed (S.models n).W₀ (S.models n).g₀
        (boundaryCounterexampleRatio D.δStar (n + 1)) ∧
      curvatureDerivativesControlled (S.models n).g₀ K A
        (boundaryCounterexampleRatio D.δStar (n + 1)) :=
  ⟨BoundaryModel.boundaryVolumeCollapsed_iff.mpr (hs n).1,
    BoundaryModel.curvatureDerivativesControlled_iff.mpr (hs n).2⟩

theorem exists_tail_boundaryCollarCompletionResidual (S : BoundaryAnalyticSupply K A D W g B)
    (R : BoundaryRegisterWithRefinedErrors D S.thresholds) :
    ∃ N : ℕ, R.tail ≤ N ∧ ∀ n : ℕ, N ≤ n →
      letI := (S.models n).connected₀
      ∃ Pk : BoundaryCollarWithProductOrSeparation (S.models n).W₀ (S.models n).g₀ K A
          (boundaryCounterexampleRatio D.δStar (n + 1))
          (cuspTolerance (closedBetaByDimension R.later.split.β₁ R.later.excl 1) R.cuspQuality
            R.cuspQuality),
        Pk.cusp = (S.models n).B₀ ∧
        BoundaryCollarCompletionResidual (S.models n).W₀ (S.models n).g₀ K A
          (boundaryCounterexampleRatio D.δStar (n + 1)) ((n + 1 : ℕ) : ℝ) R.later.scale.Λ
          R.later.scale.w (closedBetaByDimension R.later.split.β₁ R.later.excl) R.later.excl.Δ
          R.later.err.co.qs R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
          R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc
          R.later.circle.βc R.later.Lmax R.later.err.bd.τ R.later.circle.γ
          (S.outputs.δF R.stage R.later.circle R.later.excl R.later.err R.later.scale
            R.later.split.b R.later.split.β₁ R.later.split.T₀)
          (S.outputs.εrF R.stage R.later.circle R.later.excl R.later.err R.later.scale
            R.later.split.b R.later.split.β₁)
          R.later.err.co.e₀ R.later.split.T₀ R.later.split.V R.later.err.co.ve R.later.err.co.ζ
          (S.outputs.ΛzF R.stage R.later.circle R.later.excl R.later.err R.later.scale
            R.later.split.b R.later.split.β₁)
          R.cuspQuality R.cuspQuality Pk := by
  obtain ⟨-, -, -, -, -, -, -, -, hn⟩ := S.family R
  refine ⟨R.tail, le_rfl, fun n hN => ?_⟩
  have : ConnectedSpace (S.models n).W₀.Carrier := (S.models n).connected₀
  exact boundaryCollarCompletion_iff_residual.mp (hn n hN)

end BoundaryAnalyticSupply

end DifferentialGeometry.Geometry.Collapse
