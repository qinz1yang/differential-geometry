import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesEdgeParentData
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCircleChart
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimFibreLevel

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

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

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem slim_adjusted1_contMDiff (j : S.SlimIdx) :
    ContMDiff (𝓡 3) (𝓡 1) ∞
      (fun q : W.pieceInterior ⊤ => S.slimKappa1 j (C.toChain.stageMap 2 q.val)) :=
  ((S.slimKappa1 j).comp ((actualSlots S).stageProj 2)).contDiff.comp_contMDiff
    ((C.stage_smooth 3).comp (isLocalDiffeomorph_pieceInterior_val W ⊤).contMDiff)

theorem slim_submersion_interior (j : S.SlimIdx) (x : W.pieceInterior ⊤)
    (hx : C.toChain.stageMap 2 x.val ∈
      ratioPiece (S.slimKappa j) (S.slimMarker j) (S.rho j.1) (10 ^ 5 * Δ)) :
    Surjective (mfderiv (𝓡 3) (𝓡 1)
      (fun x : W.pieceInterior ⊤ => S.slimKappa1 j (C.toChain.stageMap 2 x.val)) x) := by
  obtain ⟨-, hΔ, -⟩ := C.std
  obtain ⟨q, hq, hd, hη⟩ := C.slim_loc j hx
  have hqx : q = x := Subtype.ext hq
  subst hqx
  have hfd : MDifferentiableAt W.model 𝓘(ℝ, ℝ)
      (fun p => S.slimKappa j (C.toChain.stageMap 2 p)) q.val :=
    ((S.slimKappa j).comp ((actualSlots S).stageProj 2)).differentiableAt
      |>.comp_mdifferentiableAt (((C.stage_smooth 3) q.val).mdifferentiableAt (by simp))
  have h1 := surjective_mfderiv_clm_comp realToFin1 hfd
    (C.stage_submersion_slim j hd (by nlinarith))
  have hfd1 : MDifferentiableAt W.model 𝓘(ℝ, ℝ¹)
      (fun p => S.slimKappa1 j (C.toChain.stageMap 2 p)) q.val := by
    simpa only [BoundarySupplyCore.slimKappa1, ContinuousLinearMap.comp_apply,
      Function.comp_def] using
      (realToFin1 : ℝ →L[ℝ] ℝ¹).differentiableAt.comp_mdifferentiableAt hfd
  exact surjective_mfderiv_comp_val q hfd1 h1

theorem isOpen_slim_source_interior :
    IsOpen ((Subtype.val : W.pieceInterior ⊤ → W.Carrier) ⁻¹' C.baseSource 2) := by
  have h : IsOpen (C.baseSource 2) := by
    rw [C.baseSource_two_eq]
    exact (S.isOpen_ratioSet 2).preimage (C.continuous_stageMap 2)
  exact h.preimage continuous_subtype_val

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
