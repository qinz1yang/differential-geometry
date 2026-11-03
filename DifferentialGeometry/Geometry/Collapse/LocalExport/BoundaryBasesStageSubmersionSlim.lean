module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesStageSubmersion

@[expose] public section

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

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem slim_plateau_cutoff (j : S.SlimIdx) {q' : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q' j.1 < 1000000 * Δ * S.rho j.1)
    (hη : |S.slimEta j.1 q'| < 6 * (10 ^ 5 * Δ)) :
    (actualSlots S).cutoff 2 (C.toChain.stage (2 : Fin 3).castSucc q'.val) = 1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj : j.1 ∈ S.family.slim.centres := (Set.Finite.mem_toFinset _).mp j.2
  have h := C.toChain.cutoff_bindings.2.2.2.2.1 q' ⟨j.1, hj, hq, hη⟩
  have e1 : C.toChain.stage (2 : Fin 3).castSucc q'.val = C.toChain.g₂ q'.val := rfl
  have e2 := (C.toChain.g₂_apply_of_augmentedPlane q'.val).trans
    (congrArg ((actualSlots S).adjust 1 (C.toChain.slot 1).map)
      (C.toChain.g₁_apply_of_augmentedPlane q'.val))
  exact (congrArg ((actualSlots S).cutoff 2) (e1.trans e2)).trans h

include C in
theorem chain_c_one_nonneg : 0 ≤ c 1 := by
  have hN := C.toChain.numbers
  have h0 : 0 < 5 / 3 * Ξ 0 * Sg 0 := by
    have := (hN.1 0).1; have := (hN.1 0).2.1; positivity
  have h1 : 0 ≤ 5 / 3 * Ξ 1 * Sg 1 + (1 + Ξ 1) * c 0 := by
    have := (hN.1 1).1; have := (hN.1 1).2.1
    have : 0 < c 0 := lt_trans h0 hN.2.1
    positivity
  linarith only [h0, h1, hN.2.1, hN.2.2.2.2.2.2.1]

theorem slim_stage_tube (j : S.SlimIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 1000000 * Δ * S.rho j.1)
    (hη : |S.slimEta j.1 q| < 6 * (10 ^ 5 * Δ)) :
    (actualSlots S).stageProj 2 (C.toChain.stage (2 : Fin 3).castSucc q.val) ∈
      ball ((actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val))
        (DP.stageRadius 2 (Sg 2)
          ((actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val))) := by
  have hcore := slim_plateau_mem_core j hq hη C.std.2.1.le
  have hN := C.toChain.numbers
  have hyv : ‖C.toChain.stage (2 : Fin 3).castSucc q.val - S.boundaryOriginalMap q.val‖ ≤
      c 1 * S.rho q.val := (C.stage_error_lt 1 q.val).le
  exact C.stage_tube 2 hcore C.chain_c_one_nonneg hN.2.2.2.2.2.2.2.2.2.2.1 hyv

theorem slimKappa_stageProj (j : S.SlimIdx)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    S.slimKappa j ((actualSlots S).stageProj 2 y) = S.slimKappa j y := by
  unfold BoundarySupplyCore.slimKappa
  simp only [smul_apply, ContinuousLinearMap.comp_apply]
  unfold BoundarySupplyCore.slimVector
  rw [blockVector_stageProj S 2 (S.slimTag_mem_stageTags 2 j)]

theorem slim_native_mvfderiv (j : S.SlimIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 1000000 * Δ * S.rho j.1)
    (hη : |S.slimEta j.1 q| < 6 * (10 ^ 5 * Δ)) (u : TangentSpace (𝓡 3) q) :
    mvfderiv W.model (fun p => S.slimKappa j (C.toChain.nativeStageMap 2 p)) q.val
        (mfderiv (𝓡 3) W.model Subtype.val q u) =
      S.slimKappa j (fderiv ℝ (C.toChain.slot 2).map
          ((actualSlots S).stageProj 2
            (C.toChain.stage (2 : Fin 3).castSucc q.val))
        ((actualSlots S).stageProj 2
          (mvfderiv W.model (C.toChain.stage (2 : Fin 3).castSucc)
            q.val (mfderiv (𝓡 3) W.model Subtype.val q u)))) := by
  have hcore := slim_plateau_mem_core j hq hη C.std.2.1.le
  have hx : (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) ∈
      (actualSlots S).stageCloud 2 := ⟨q, hcore, rfl⟩
  have hball := C.slim_stage_tube j hq hη
  have hda : DifferentiableAt ℝ (C.toChain.slot 2).map ((actualSlots S).stageProj 2
      (C.toChain.stage (2 : Fin 3).castSucc q.val)) :=
    ((C.toChain.slot 2).map_contDiffAt hx hball).differentiableAt (by simp)
  exact C.native_mvfderiv 2 (S.slimKappa j) (slimKappa_stageProj j)
    (S.slim_plateau_mem_nhds j hq hη) (fun q' hq' => C.slim_plateau_cutoff j hq'.1 hq'.2)
    hda u

include C in
theorem slim_budget {Hd : ℝ} (hHd : Hd < c 1) (q : W.Carrier) :
    Ξ 2 * (bder + Hd) + Hd + eg 2 < 1 / 512 := by
  have hN := C.toChain.numbers
  have hΞ2 := (hN.1 2).1
  have hbcut := C.bcut_nonneg q
  have hbder := C.bder_nonneg q
  have h0 : 0 < 5 / 3 * Ξ 0 * Sg 0 := by
    have := (hN.1 0).1; have := (hN.1 0).2.1; positivity
  have hc0 : 0 < c 0 := lt_trans h0 hN.2.1
  have hc1 := C.chain_c_one_nonneg
  have h1 : 0 ≤ (5 / 3 * Ξ 2 * Sg 2 + (1 + Ξ 2) * c 1) * bcut * (bder + c 1) := by
    have := (hN.1 2).2.1
    positivity
  have h2 : Ξ 2 * Hd ≤ Ξ 2 * c 1 := mul_le_mul_of_nonneg_left hHd.le hΞ2.le
  linarith only [hc1, h1, h2, hHd, hN.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hN.2.2.2.2.2.2.2.2.2.2.2.2.2]

theorem slim_deriv_close (j : S.SlimIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 1000000 * Δ * S.rho j.1)
    (hη : |S.slimEta j.1 q| < 6 * (10 ^ 5 * Δ)) (v : TangentSpace W.model q.val)
    (hv : Real.sqrt (g.inner q.val v v) = S.rho j.1) :
    ‖S.slimKappa j (fderiv ℝ (C.toChain.slot 2).map
          ((actualSlots S).stageProj 2 (C.toChain.stage (2 : Fin 3).castSucc q.val))
        ((actualSlots S).stageProj 2
          (mvfderiv W.model (C.toChain.stage (2 : Fin 3).castSucc) q.val v))) -
      S.slimKappa j ((actualSlots S).stageProj 2
        (mvfderiv W.model S.boundaryOriginalMap q.val v))‖ ≤ 1 / 512 := by
  have hcore := slim_plateau_mem_core j hq hη C.std.2.1.le
  have hball := C.slim_stage_tube j hq hη
  obtain ⟨Hd, hHd, hHdb⟩ := C.stage_derivative_lt 1
  have hH : ∀ w : TangentSpace W.model q.val,
      ‖mvfderiv W.model (C.toChain.stage (2 : Fin 3).castSucc) q.val w -
        mvfderiv W.model S.boundaryOriginalMap q.val w‖ ≤ Hd * Real.sqrt (g.inner q.val w w) :=
    fun w => hHdb q.val w
  have hcl := C.stage_deriv_close 2 (S.slimKappa j) (S.norm_slimKappa_le j) hcore
    hball hH v
  have hbud := C.slim_budget hHd q.val
  have hr := S.rho_pos j.1
  have hcl' : (S.rho j.1)⁻¹ * ((Ξ 2 * (bder + Hd) + Hd + eg 2) *
      Real.sqrt (g.inner q.val v v)) = Ξ 2 * (bder + Hd) + Hd + eg 2 := by
    rw [hv]
    field_simp
  exact (hcl.trans (le_of_eq hcl')).trans hbud.le

include C in
theorem slim_unit_norm (j : S.SlimIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 1000000 * Δ * S.rho j.1)
    (hη : |S.slimEta j.1 q| < 6 * (10 ^ 5 * Δ)) (u : TangentSpace (𝓡 3) q)
    (hu : (S.rho j.1)⁻¹ ^ 2 * S.completion.metric.inner q u u = 1) :
    Real.sqrt (g.inner q.val (mfderiv (𝓡 3) W.model Subtype.val q u)
      (mfderiv (𝓡 3) W.model Subtype.val q u)) = S.rho j.1 := by
  have hs := C.std
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hD4 := S.four_le_distanceToBoundary_of_slim_plateau
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1
    hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1 j hq hη
  have heq : ∀ y : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g y →
      S.completion.metric.inner y = (pieceInteriorMetric W g ⊤).inner y := fun y hy =>
    S.completion.inner_eq_on_agree y (S.completion.far_subset_agree hy)
  have hr := S.rho_pos j.1
  have hgv := inner_mfderiv_val W g S.completion.metric heq q hD4 u u
  have hI : S.completion.metric.inner q u u = S.rho j.1 ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero hr.ne'))
    rw [hu, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
  rw [hgv, hI, Real.sqrt_sq hr.le]

theorem stage_submersion_slim (j : S.SlimIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 1000000 * Δ * S.rho j.1)
    (hη : |S.slimEta j.1 q| < 6 * (10 ^ 5 * Δ)) :
    Surjective (mfderiv W.model 𝓘(ℝ, ℝ)
      (fun p => S.slimKappa j (C.toChain.nativeStageMap 2 p)) q.val) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  obtain ⟨u, hu1, hu2⟩ := S.slim_derivative_lower j hq hη C.std.2.1.le
  have hsq := C.slim_unit_norm j hq hη u hu1
  have hcl := C.slim_deriv_close j hq hη (mfderiv (𝓡 3) W.model Subtype.val q u) hsq
  have hmain : S.slimKappa j ((actualSlots S).stageProj 2
      (mvfderiv W.model S.boundaryOriginalMap q.val (mfderiv (𝓡 3) W.model Subtype.val q u))) =
      mvfderiv (𝓡 3) (S.slimEta j.1) q u :=
    (slimKappa_stageProj j _).trans (C.slimKappa_mvfderiv_eq j hq hη u)
  have hval := C.slim_native_mvfderiv j hq hη u
  refine surjective_of_apply_ne_zero ((mvfderiv W.model
    (fun p => S.slimKappa j (C.toChain.nativeStageMap 2 p)) q.val :
      TangentSpace W.model q.val →L[ℝ] ℝ) : TangentSpace W.model q.val →ₗ[ℝ] ℝ)
    (v := mfderiv (𝓡 3) W.model Subtype.val q u) ?_
  change mvfderiv W.model (fun p => S.slimKappa j (C.toChain.nativeStageMap 2 p)) q.val
    (mfderiv (𝓡 3) W.model Subtype.val q u) ≠ 0
  rw [hval]
  rw [hmain] at hcl
  rw [Real.norm_eq_abs, abs_le] at hcl
  intro h0
  rw [h0] at hcl
  linarith only [hcl.1, hu2]

theorem stageMap_slimKappa_surjective_mfderiv (j : S.SlimIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 1000000 * Δ * S.rho j.1)
    (hη : |S.slimEta j.1 q| < 6 * (10 ^ 5 * Δ)) :
    Surjective (mfderiv W.model 𝓘(ℝ, ℝ)
      (fun p => S.slimKappa j (C.toChain.stageMap 2 p)) q.val) :=
  C.stage_submersion_slim j hq hη

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
