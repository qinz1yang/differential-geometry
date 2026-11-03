module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCircleFibreLevel
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimLevelChain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.HornComponents

@[expose] public section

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

def realToFin1 : ℝ ≃L[ℝ] ℝ¹ :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).symm

instance connectedSpace_closureSphere : ConnectedSpace ClosureSphere.{0} :=
  Homeomorph.ulift.symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous

theorem surjective_mfderiv_clm_comp {EM HM M F G : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M]
    [ChartedSpace HM M] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (L : F ≃L[ℝ] G) {f : M → F} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, F) f x)
    (hs : Surjective (mfderiv I 𝓘(ℝ, F) f x)) :
    Surjective (mfderiv I 𝓘(ℝ, G) (fun y => L (f y)) x) := by
  intro v
  obtain ⟨w, hw⟩ := hs (L.symm v)
  refine ⟨w, (mvfderiv_clm_comp_BDFB (L : F →L[ℝ] G) hf w).trans ?_⟩
  change L (mfderiv I 𝓘(ℝ, F) f x w) = v
  rw [hw]
  exact L.apply_symm_apply (v : G)

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

def slimKappa1 (j : S.SlimIdx) :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ¹ :=
  (realToFin1 : ℝ →L[ℝ] ℝ¹).comp (S.slimKappa j)

theorem slimKappa1_apply (j : S.SlimIdx)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    S.slimKappa1 j y = realToFin1 (S.slimKappa j y) :=
  rfl

end BoundarySupplyCore

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem slim_localInverse
    (O : CloudManifold (gafStageDim 2) Kj (Ξ 2) (cw 2)
      ((actualSlots S).stageCloud 2) ((actualSlots S).stageCloudEnlarged 2)
      (DP.stageRadius 2 (Sg 2)) (DP.stagePlane 2))
    (hO : C.toChain.slot 2 = .active O) (j : S.SlimIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 1000000 * Δ * S.rho j.1)
    (hη : |S.slimEta j.1 q| < 6 * (10 ^ 5 * Δ)) :
    ∃ (V : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) (δ : ℝ)
      (ζ : ℝ¹ → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
      IsOpen V ∧ C.toChain.nativeStageMap 2 q.val ∈ V ∧ 0 < δ ∧
      ContDiffOn ℝ ∞ ζ (ball (S.slimKappa1 j (C.toChain.nativeStageMap 2 q.val)) δ) ∧
      (∀ b ∈ ball (S.slimKappa1 j (C.toChain.nativeStageMap 2 q.val)) δ,
        ζ b ∈ O.zeroSet ∩ V ∧ S.slimKappa1 j (ζ b) = b) ∧
      (∀ w ∈ O.zeroSet ∩ V,
        S.slimKappa1 j w ∈ ball (S.slimKappa1 j (C.toChain.nativeStageMap 2 q.val))
          δ ∧ ζ (S.slimKappa1 j w) = w) := by
  have hnd : MDifferentiableAt W.model 𝓘(ℝ, ℝ)
      (fun p => S.slimKappa j (C.toChain.nativeStageMap 2 p)) q.val :=
    ((S.slimKappa j).comp ((actualSlots S).stageProj 2)).differentiableAt
      |>.comp_mdifferentiableAt (((C.stage_smooth 3) q.val).mdifferentiableAt (by simp))
  exact C.native_localInverse 2 (S.slimKappa1 j)
    (fun y => congrArg realToFin1 (slimKappa_stageProj j y)) (by simp [gafStageDim])
    O hO (S.slim_plateau_mem_nhds j hq hη)
    (fun q' hq' => C.slim_plateau_cutoff j hq'.1 hq'.2)
    (surjective_mfderiv_clm_comp realToFin1 hnd (C.stage_submersion_slim j hq hη))

include C in
theorem slim_mem_Y_of_piece (j : S.SlimIdx) {p : W.Carrier}
    (hp : C.toChain.stageMap 2 p ∈
      ratioPiece (S.slimKappa j) (S.slimMarker j) (S.rho j.1) (10 ^ 5 * Δ)) :
    ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ S.slimY j := by
  obtain ⟨-, hΔ, -⟩ := C.std
  obtain ⟨q, hq, hd, hη⟩ := C.slim_loc j hp
  exact ⟨q, hq, hd, by nlinarith⟩

include C in
theorem slim_norm_kappa_lt (j : S.SlimIdx) {p : W.Carrier}
    (hp : C.toChain.stageMap 2 p ∈
      ratioPiece (S.slimKappa j) (S.slimMarker j) (S.rho j.1) (10 ^ 5 * Δ)) :
    |S.slimKappa j (C.toChain.stageMap 2 p)| < 4 * (10 ^ 5 * Δ) := by
  obtain ⟨-, hΔ, -⟩ := C.std
  have hm : S.slimMarker j ((actualSlots S).stageProj 2 (C.toChain.E p)) =
      S.slimMarker j (C.toChain.E p) :=
    marker_stageProj_own (Sum.inr (Sum.inl j)) (C.toChain.E p)
  have hk : S.slimKappa j ((actualSlots S).stageProj 2 (C.toChain.E p)) =
      S.slimKappa j (C.toChain.E p) := slimKappa_stageProj j _
  have hy : C.toChain.E p ∈ ratioPiece (S.slimKappa j) (S.slimMarker j)
      (S.rho j.1) (10 ^ 5 * Δ) := by
    obtain ⟨h1, h2⟩ := hp
    change 9 / 10 * S.rho j.1 < S.slimMarker j
      ((actualSlots S).stageProj 2 (C.toChain.E p)) at h1
    change S.rho j.1 * ‖S.slimKappa j ((actualSlots S).stageProj 2 (C.toChain.E p))‖ <
      39 / 10 * (10 ^ 5 * Δ) * S.slimMarker j
        ((actualSlots S).stageProj 2 (C.toChain.E p)) at h2
    rw [hm] at h1 h2
    rw [hk] at h2
    exact ⟨h1, h2⟩
  have hζ : 0 < S.markerCutoffW (Sum.inr (Sum.inl j)) p :=
    C.marker_pos (Sum.inr (Sum.inl j)) hy.1
  have herr := C.err_le (Sum.inr (Sum.inl j)) hζ
  have hv1 : ‖(S.slimMarker j :
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ)‖ ≤ 1 :=
    norm_blockMarkerCLM_le _
  have h := norm_kappa_lt_four_of_piece (S.rho_pos j.1) (by positivity) hv1 herr
    (S.slimBlock_boundaryOriginalMap j p).2 (S.slimCutoffW_mem_Icc j p).2 hy
  change |S.slimKappa j ((actualSlots S).stageProj 2 (C.toChain.E p))| < _
  rw [hk, ← Real.norm_eq_abs]
  exact h

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
