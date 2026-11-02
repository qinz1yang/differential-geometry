import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.ZeroModelFamilyWithCarrier
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightSlim
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedCloudKernel
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesLocalizationCircle
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesStageRank
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesStageSubmersionSlim
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspSplitting
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspTaylor
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceCoresSat
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorBudget
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorLocalModel
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorRanks
import DifferentialGeometry.Geometry.Collapse.BoundaryWeakEdgeEligibility
import DifferentialGeometry.Geometry.Collapse.BoundaryJointConstruction
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryValueOscillation
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryValueEstimates
import DifferentialGeometry.Geometry.Collapse.ZeroModel.SolidTorusZeroModel
import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryInteriorAtlasMetric
import DifferentialGeometry.Geometry.Fibration.CloudPlaneCoherenceApplications
import DifferentialGeometry.Geometry.Fibration.StageChainLater
import DifferentialGeometry.Geometry.Fibration.StageCloudBudget
import DifferentialGeometry.Geometry.Fibration.StageFirstPruning
import DifferentialGeometry.Geometry.Fibration.StageFirstTest
import DifferentialGeometry.Geometry.Fibration.StageMean
import DifferentialGeometry.Geometry.Fibration.StageMeanInterior
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.MixedBoundary
import DifferentialGeometry.Topology.VectorBundle.FrameTrivializationApplications
import DifferentialGeometry.Topology.VectorBundle.LineOrientedSurfaceRows
import DifferentialGeometry.Topology.VectorBundle.SphereBundleEndsApplications
import DifferentialGeometry.Topology.VectorBundle.UnitOrientation
import DifferentialGeometry.Geometry.Boundary.BoundaryInteriorAnalytic
import DifferentialGeometry.Topology.VectorBundle.CircleBase.SolidTorusZeroModelApplications
import DifferentialGeometry.Geometry.Fibration.FirstCloudPlaneField

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

theorem slimKappa_boundaryOriginalMap (j : S.SlimIdx) (q : W.pieceInterior ⊤) :
    S.slimKappa j (S.boundaryOriginalMap q.val) =
      S.slimCutoffW j q.val * S.slimEta j.1 q := by
  have hblk := (S.slimBlock_boundaryOriginalMap j q.val).1
  rw [S.slimCoordW_val] at hblk
  have hr := S.rho_pos j.1
  change (S.rho j.1)⁻¹ • (EuclideanSpace.proj (0 : Fin 2)) (S.slimVector j
    (S.boundaryOriginalMap q.val)) = _
  rw [hblk, map_smul, planeAxis_apply, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    S.slimEta_eq_coord j q]
  have hp : (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ)
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 := by simp
  rw [hp]
  field_simp

end BoundarySupplyCore

section Stage

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM}

theorem marker_stageProj_own (m : S.MarkerIdx)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    S.markerCLM m ((actualSlots S).stageProj (S.markerStage m) y) =
      S.markerCLM m y := by
  rw [markerCLM_stageProj, ite_eq_left (S.markerTag_mem_stageTags m)]

end Stage

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

private theorem slim_ratioPiece_transfer_BBP {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (kappa marker : H →L[ℝ] ℝ) {y z : H} {rho ell : ℝ}
    (hm : marker y = marker z) (hk : kappa y = kappa z)
    (hy : y ∈ ratioPiece kappa marker rho ell) :
    z ∈ ratioPiece kappa marker rho ell := by
  change 9 / 10 * rho < marker y ∧
    rho * ‖kappa y‖ < 39 / 10 * ell * marker y at hy
  change 9 / 10 * rho < marker z ∧
    rho * ‖kappa z‖ < 39 / 10 * ell * marker z
  simpa only [hm, hk] using hy

include C in
theorem slim_loc (j : S.SlimIdx) {p : W.Carrier}
    (hp : C.toChain.stageMap 2 p ∈ ratioPiece (S.slimKappa j) (S.slimMarker j)
      (S.rho j.1) (10 ^ 5 * Δ)) :
    ∃ q : W.pieceInterior ⊤, q.val = p ∧
      (letI := inducedMetricSpace S.completion.metric;
        dist q j.1 < 1000000 * Δ * S.rho j.1) ∧
      |S.slimEta j.1 q| < 401 / 100 * (10 ^ 5 * Δ) := by
  obtain ⟨-, hΔ, -, -, -, -, -, -, -, hΔ1, -⟩ := C.std
  have hℓ : 1 ≤ 10 ^ 5 * Δ := by nlinarith only [hΔ1]
  have hm : S.slimMarker j ((actualSlots S).stageProj 2 (C.toChain.E p)) =
      S.slimMarker j (C.toChain.E p) := by
    simpa only [BoundarySupplyCore.markerCLM, BoundarySupplyCore.markerTag,
      BoundarySupplyCore.markerStage, BoundarySupplyCore.slimMarker] using
      marker_stageProj_own (S := S) (Sum.inr (Sum.inl j)) (C.toChain.E p)
  have hk : S.slimKappa j ((actualSlots S).stageProj 2 (C.toChain.E p)) =
      S.slimKappa j (C.toChain.E p) := slimKappa_stageProj j _
  have hy : C.toChain.E p ∈ ratioPiece (S.slimKappa j) (S.slimMarker j)
      (S.rho j.1) (10 ^ 5 * Δ) :=
    slim_ratioPiece_transfer_BBP (S.slimKappa j) (S.slimMarker j) hm hk hp
  have hζ : 0 < S.markerCutoffW (Sum.inr (Sum.inl j)) p :=
    C.marker_pos (Sum.inr (Sum.inl j)) hy.1
  have herr := C.err_le (Sum.inr (Sum.inl j)) hζ
  obtain ⟨q, rfl⟩ := S.interior_of_markerCutoffW_pos (Sum.inr (Sum.inl j)) hζ
  have hζ' : 0 < S.slimCutoffW j q.val := hζ
  have hR := S.rho_pos j.1
  have hzk : ‖S.slimKappa j (S.boundaryOriginalMap q.val)‖ =
      S.slimCutoffW j q.val * |S.slimEta j.1 q| := by
    rw [S.slimKappa_boundaryOriginalMap j q, Real.norm_eq_abs, abs_mul, abs_of_pos hζ']
  have hzv : S.slimMarker j (S.boundaryOriginalMap q.val) =
      S.rho j.1 * S.slimCutoffW j q.val :=
    (S.slimBlock_boundaryOriginalMap j q.val).2
  have hv1 : ‖(S.slimMarker j :
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ)‖ ≤ 1 :=
    norm_blockMarkerCLM_le _
  obtain ⟨-, ha⟩ := loc_of_piece hR hℓ (S.norm_slimKappa_le j) hv1 herr hzv hzk hy
  refine ⟨q, rfl, ?_, ha⟩
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hpos : 0 < S.family.slim.cutoff j.1 q := by
    rw [← S.slimCutoffW_val]; exact hζ'
  exact S.mem_ball_of_mem_tsupport_slim hΔ j (subset_tsupport _ hpos.ne')

include C in
theorem slim_orig_piece (j : S.SlimIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 1000000 * Δ * S.rho j.1)
    (hη : |S.slimEta j.1 q| ≤ 7 / 2 * (10 ^ 5 * Δ)) :
    C.toChain.stageMap 2 q.val ∈ ratioPiece (S.slimKappa j) (S.slimMarker j)
      (S.rho j.1) (10 ^ 5 * Δ) := by
  obtain ⟨-, hΔ, -, -, -, -, -, -, -, hΔ1, -⟩ := C.std
  have hℓ : 1 ≤ 10 ^ 5 * Δ := by nlinarith only [hΔ1]
  have hone : S.slimCutoffW j q.val = 1 :=
    S.markerCutoffW_eq_one_of_core7 hΔ (Sum.inr (Sum.inl j))
      ⟨hq, by nlinarith only [hη, hΔ]⟩
  have hζ : 0 < S.markerCutoffW (Sum.inr (Sum.inl j)) q.val := by
    change 0 < S.slimCutoffW j q.val
    rw [hone]; exact one_pos
  have herr := C.err_le (Sum.inr (Sum.inl j)) hζ
  have hR := S.rho_pos j.1
  have hzk : ‖S.slimKappa j (S.boundaryOriginalMap q.val)‖ =
      1 * |S.slimEta j.1 q| := by
    rw [S.slimKappa_boundaryOriginalMap j q, hone, one_mul, Real.norm_eq_abs, one_mul]
  have hzv : S.slimMarker j (S.boundaryOriginalMap q.val) = S.rho j.1 * 1 := by
    rw [(S.slimBlock_boundaryOriginalMap j q.val).2, hone]
  have hv1 : ‖(S.slimMarker j :
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ)‖ ≤ 1 :=
    norm_blockMarkerCLM_le _
  have hy := piece_of_orig hR hℓ (S.norm_slimKappa_le j) hv1 herr hzv hzk hη
  obtain ⟨h1, h2⟩ := hy
  have hm : S.slimMarker j ((actualSlots S).stageProj 2 (C.toChain.E q.val)) =
      S.slimMarker j (C.toChain.E q.val) :=
    marker_stageProj_own (Sum.inr (Sum.inl j)) (C.toChain.E q.val)
  have hk : S.slimKappa j ((actualSlots S).stageProj 2 (C.toChain.E q.val)) =
      S.slimKappa j (C.toChain.E q.val) := slimKappa_stageProj j _
  change 9 / 10 * S.rho j.1 < S.slimMarker j
      ((actualSlots S).stageProj 2 (C.toChain.E q.val)) ∧
    S.rho j.1 * ‖S.slimKappa j ((actualSlots S).stageProj 2 (C.toChain.E q.val))‖ <
      39 / 10 * (10 ^ 5 * Δ) * S.slimMarker j
        ((actualSlots S).stageProj 2 (C.toChain.E q.val))
  rw [hm, hk]
  exact ⟨h1, h2⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
