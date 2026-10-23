import DifferentialGeometry.Geometry.Collapse.BoundaryMemberModel
import DifferentialGeometry.Geometry.Collapse.BoundaryPacketRestBFR
import DifferentialGeometry.Geometry.Collapse.BoundaryPacketsOutBFRSeqIdx
import DifferentialGeometry.Geometry.Collapse.BoundarySequenceStageOrder
import DifferentialGeometry.Geometry.Collapse.BoundarySequenceRealization

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

structure BoundaryAnalyticSupplyV3_BQ3 (K : ℕ) (A : ℝ → ℝ) (D : BoundaryEarlyData)
    (W : ℕ → CompactCarrier.{u}) (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
    (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio D.δStar (n + 1)))
    where
  models : ∀ n, BoundaryModelV2_BQ3 (W n) (g n) (B n)
  thresholds : BoundaryThresholdsV2 D
  valid : PartialBoundaryThresholdValidityV3_BQ2 K D thresholds
  outputs : BoundaryProducerOutputs_BQ2 D
  family : @PartialBoundaryFamilyAtSeqV3_BQ2 K A D (fun n => (models n).W₀)
    (fun n => (models n).connected₀) (fun n => (models n).g₀) (fun n => (models n).B₀) thresholds
    outputs

def BoundarySupplyV3_BQ3 (K : ℕ) (A : ℝ → ℝ) : Prop :=
  ∃ D : BoundaryEarlyData,
    ∀ (W : ℕ → CompactCarrier.{u}) [∀ n, ConnectedSpace (W n).Carrier]
      (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
      (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K
        (boundaryCounterexampleRatio D.δStar (n + 1))),
      (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio D.δStar (n + 1)) ∧
        curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio D.δStar (n + 1))) →
      Nonempty (BoundaryAnalyticSupplyV3_BQ3 K A D W g B)

theorem boundarySupplyV3_holds_BQ3 (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    BoundarySupplyV3_BQ3.{u} K A := by
  obtain ⟨δ, hδ, h⟩ := exists_sourced_boundary_sequence_supply_BQ3 K hK A hA
  refine ⟨boundaryEarlyDataSrc_BQ2 K δ hδ, fun W _ g B hs => ?_⟩
  obtain ⟨M, hM⟩ := exists_boundaryModelsV2_standing_BQ3 K A _ W g B hs
  have : ∀ n, ConnectedSpace (M n).W₀.Carrier := fun n => (M n).connected₀
  obtain ⟨P, T, hv, hF⟩ := h (fun n => (M n).W₀) (fun n => (M n).g₀) (fun n => (M n).B₀) hM
  exact ⟨{ models := M, thresholds := T, valid := hv, outputs := P, family := hF }⟩

namespace BoundaryAnalyticSupplyV3_BQ3

variable {K : ℕ} {A : ℝ → ℝ} {D : BoundaryEarlyData} {W : ℕ → CompactCarrier.{u}}
  {g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier}
  {B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio D.δStar (n + 1))}

theorem standing_models_BQ3 (S : BoundaryAnalyticSupplyV3_BQ3 K A D W g B)
    (hs : ∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio D.δStar (n + 1)) ∧
      curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio D.δStar (n + 1)))
    (n : ℕ) :
    boundaryVolumeCollapsed (S.models n).W₀ (S.models n).g₀
        (boundaryCounterexampleRatio D.δStar (n + 1)) ∧
      curvatureDerivativesControlled (S.models n).g₀ K A
        (boundaryCounterexampleRatio D.δStar (n + 1)) :=
  ⟨BoundaryModel.boundaryVolumeCollapsed_iff_BQ3.mpr (hs n).1,
    BoundaryModel.curvatureDerivativesControlled_iff_BQ3.mpr (hs n).2⟩

theorem exists_packet_rest_BQ3 (S : BoundaryAnalyticSupplyV3_BQ3 K A D W g B)
    (R : BoundaryRegisterV2 D S.thresholds) :
    ∃ N : ℕ, R.tail ≤ N ∧ ∀ n : ℕ, N ≤ n →
      letI := (S.models n).connected₀
      ∃ Pk : BoundaryExportPacket (S.models n).W₀ (S.models n).g₀ K A
          (boundaryCounterexampleRatio D.δStar (n + 1))
          (cuspTolerance_BCUSP1 (closedβV3 R.later.split.β₁ R.later.excl 1) R.cuspQuality
            R.cuspQuality),
        Pk.cusp = (S.models n).B₀ ∧
        BoundaryPacketRestBFR_BQ2 (S.models n).W₀ (S.models n).g₀ K A
          (boundaryCounterexampleRatio D.δStar (n + 1)) ((n + 1 : ℕ) : ℝ) R.later.scale.Λ
          R.later.scale.w (closedβV3 R.later.split.β₁ R.later.excl) R.later.excl.Δ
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
  exact boundaryPacketsOutBFR_iff_rest_BQ2.mp (hn n hN)

end BoundaryAnalyticSupplyV3_BQ3

end DifferentialGeometry.Geometry.Collapse
