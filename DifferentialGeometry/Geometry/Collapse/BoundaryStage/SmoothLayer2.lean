module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.SmoothLayer1
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryChainEDerivative
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgePieceCompact
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeRimBlocks
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRowsOfSourceBufferedDecomposition
public import DifferentialGeometry.Analysis.Calculus.AdjustmentStepPointwise

@[expose] public section

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Collapse.connectedSpace_pieceInterior_top

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g}
  {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : Slots P M F}

local notation "BI" => BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)
local notation "BA" => BoundaryAmbient BI (Fin P.cusp.count)

/-! ### Edge marker and slot membership -/

namespace BoundarySupplyCore

theorem edgeBMarker_eq_one (hΔ : 0 < Δ) (j : EdgeIdx (M := M) (Bscale := Bscale) (F := F))
    (q : W.pieceInterior ⊤)
    (hd : letI := inducedMetricSpace M.metric; dist q j.1 < 100 * Δ * Bscale.rho j.1)
    (hη : |edgeEta M Bscale F j.1 q| < 8 * Δ) (ht3 : 3 / 10 * Δ ≤ edgeHeightRaw M Bscale F q)
    (ht : edgeHeightRaw M Bscale F q ≤ 8 * Δ) :
    (letI := inducedMetricSpace M.metric
     letI := M.complete
     F.edgeBMarker q) = 1 := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have hζ := edgeCutoff_eq_one hΔ j q hd hη ht
  rw [edgeCutoffW_val] at hζ
  have hsum : 1 ≤ F.edgeBSum q := by
    unfold LocalChartFamilyWithEdgeFamilyOn.edgeBSum
    have h := Finset.single_le_sum
      (f := fun i : F.edgeB.finite_centres.toFinset => F.edgeB.cutoff i.1 q)
      (fun i _ => (F.edgeB.cutoff_mem_Icc hΔ i.1 q).1) (Finset.mem_univ j)
    rw [hζ] at h
    exact h
  have h3 : 3 / 10 ≤ F.edgeBHeight q / Δ := by
    rw [le_div_iff₀ hΔ]
    exact ht3
  have hH : cgpEdgeH (F.edgeBHeight q / Δ) = 1 := by
    rw [cgpEdgeH_eq_of_le h3]
    have h0 : cfsRamp edgeTransition 8 9 (F.edgeBHeight q / Δ) = 0 := by
      refine cfsRamp_eq_zero (fun y hy => edgeTransition_eq_zero hy) (by norm_num) ?_
      rw [div_le_iff₀ hΔ]
      exact ht
    rw [h0, sub_zero]
  unfold LocalChartFamilyWithEdgeFamilyOn.edgeBMarker
  rw [hH, one_mul]
  exact cfsRamp_eq_one (fun y hy => edgeTransition_eq_one hy) (by norm_num) hsum

end BoundarySupplyCore

theorem mem_markerStageSlotsWithScale_stageCore_circle {j q : W.pieceInterior ⊤}
    (hj : j ∈ stageCentres M Bscale F 0)
    (hd : letI := inducedMetricSpace M.metric; dist q j < 200 * Bscale.rho j)
    (hη : ‖circleEta M Bscale F j q‖ ≤ 7) :
    q ∈ (markerStageSlotsWithScale P M Bscale F).stageCore 0 := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have hj' : j ∈ F.circle.centres := hj
  exact markerCore7_subset_actualSlots_stageCore (P := P)
    (.inl ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩) ⟨hd, hη⟩

theorem mem_markerStageSlotsWithScale_stageCore_edge {j q : W.pieceInterior ⊤}
    (hj : j ∈ stageCentres M Bscale F 1)
    (hd : letI := inducedMetricSpace M.metric; dist q j < 100 * Δ * Bscale.rho j)
    (hη : |edgeEta M Bscale F j q| ≤ 7 * Δ) (ht : edgeHeightRaw M Bscale F q ≤ 7 * Δ) :
    q ∈ (markerStageSlotsWithScale P M Bscale F).stageCore 1 := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have hj' : j ∈ F.edgeB.centres := hj
  exact markerCore7_subset_actualSlots_stageCore (P := P)
    (.inr (.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩)) ⟨hd, hη, ht⟩

theorem mem_markerStageSlotsWithScale_stageCore_slim {j q : W.pieceInterior ⊤}
    (hj : j ∈ stageCentres M Bscale F 2)
    (hd : letI := inducedMetricSpace M.metric; dist q j < 1000000 * Δ * Bscale.rho j)
    (hη : |slimEta M Bscale F j q| ≤ 7 * (100000 * Δ)) :
    q ∈ (markerStageSlotsWithScale P M Bscale F).stageCore 2 := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have hj' : j ∈ F.slim.centres := hj
  exact markerCore7_subset_actualSlots_stageCore (P := P)
    (.inr (.inl ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩)) ⟨hd, hη⟩

theorem mem_actualSlots_stageCore_circle {j q : W.pieceInterior ⊤}
    (hj : j ∈ stageCentres M Bscale F 0)
    (hd : letI := inducedMetricSpace M.metric; dist q j < 200 * Bscale.rho j)
    (hη : ‖circleEta M Bscale F j q‖ ≤ 7) : q ∈ (actualSlots P M Bscale F).stageCore 0 :=
  mem_markerStageSlotsWithScale_stageCore_circle (P := P) hj hd hη

theorem mem_actualSlots_stageCore_edge {j q : W.pieceInterior ⊤}
    (hj : j ∈ stageCentres M Bscale F 1)
    (hd : letI := inducedMetricSpace M.metric; dist q j < 100 * Δ * Bscale.rho j)
    (hη : |edgeEta M Bscale F j q| ≤ 7 * Δ) (ht : edgeHeightRaw M Bscale F q ≤ 7 * Δ) :
    q ∈ (actualSlots P M Bscale F).stageCore 1 :=
  mem_markerStageSlotsWithScale_stageCore_edge (P := P) hj hd hη ht

theorem mem_actualSlots_stageCore_slim {j q : W.pieceInterior ⊤}
    (hj : j ∈ stageCentres M Bscale F 2)
    (hd : letI := inducedMetricSpace M.metric; dist q j < 1000000 * Δ * Bscale.rho j)
    (hη : |slimEta M Bscale F j q| ≤ 7 * (100000 * Δ)) :
    q ∈ (actualSlots P M Bscale F).stageCore 2 :=
  mem_markerStageSlotsWithScale_stageCore_slim (P := P) hj hd hη

theorem zeroTag_mem_stageTags (st : Fin 3) (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) :
    zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ (actualSlots P M Bscale F).stageTags st := by
  rw [actualSlots_stageTags]
  fin_cases st
  · exact Finset.mem_univ _
  · exact (mem_stageTags_one M Bscale F).mpr rfl
  · exact (mem_stageTags_two M Bscale F).mpr rfl

/-! ### Scale marker and cutoffs along a chain -/

theorem scaleMarker_adjust {st : Fin 3}
    (hst : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags st)
    (a : BA → BA) (z : BA) :
    scaleMarker M Bscale F P (Φ.adjust st a z) = scaleMarker M Bscale F P z := by
  have hnot : (Sum.inl (scaleTag (M := M) (Bscale := Bscale) (F := F)) :
      BI ⊕ Fin P.cusp.count) ∉ Φ.stageTagsAug st := by
    intro h
    exact hst (Finset.inl_mem_disjSum.mp h)
  have h0 : ∀ y, scaleMarker M Bscale F P (Φ.stageProj st y) = 0 := by
    intro y
    simp only [scaleMarker, blockMarkerCLM_apply, Slots.stageProj, blockRestrict_apply, hnot,
      ite_false]
    rfl
  have hP := stageQ_starProjection (Φ := Φ) st
  simp only [Slots.adjust, adjustmentMap_apply, hP, map_add, map_smul, map_sub, h0, sub_self,
    smul_zero, add_zero]

section ChainP02b

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ}

namespace BoundaryStageChain

theorem stageCloud_two_of_tsupport (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (p : W.Carrier) (h : C.g₂ p ∈ tsupport (Φ.cutoff 2))
    (hg : C.g₂ p = Φ.adjust 1 (C.slot 1).map (Φ.adjust 0 (C.slot 0).map (Φ.stageMap p))) :
    Φ.stageProj 2 (Φ.stageMap p) ∈ Φ.stageCloud 2 := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  rw [hg] at h
  obtain ⟨q, hq, j, hj, hd, hη⟩ := C.cutoff_bindings.2.2.2.2.2.1 p h
  have hη' : |slimEta M Bscale F j q| ≤ 7 * (100000 * Δ) := by
    rw [show (100000 : ℝ) = 10 ^ 5 by norm_num]
    exact hη.le
  have hq_core : q ∈ ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
      markerStage (M := M) (Bscale := Bscale) (F := F) m = 2}, markerCore7 M Bscale F m :=
    mem_markerStageSlotsWithScale_stageCore_slim (P := P) hj hd hη'
  exact ⟨q, hcore 2 hq_core, congrArg (fun y => Φ.stageProj 2 (Φ.stageMap y)) hq⟩

theorem scale_eq_g₁ (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (h1 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 1)
    (h2 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 2) (p : W.Carrier) :
    C.scale p = scaleMarker M Bscale F P (C.g₁ p) := by
  change scaleMarker M Bscale F P (C.E p) = _
  rw [e_apply_of_augmented_plane_model, scaleMarker_adjust h2, g₂_apply_of_augmentedPlane,
    scaleMarker_adjust h1]

theorem cutoff_deriv (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F) (st : Fin 3) (p : W.Carrier) :
    DifferentiableAt ℝ (Φ.cutoff st) (C.stage st.castSucc p) ∧
      ‖fderiv ℝ (Φ.cutoff st) (C.stage st.castSucc p)‖ ≤ bcut / Bscale.rho p := by
  fin_cases st
  · change DifferentiableAt ℝ _ (boundaryOriginalMap P M Bscale F p) ∧
      ‖fderiv ℝ _ (boundaryOriginalMap P M Bscale F p)‖ ≤ _
    rw [← hmap]
    exact cutoff_deriv_zero C p
  · change DifferentiableAt ℝ _ (C.g₁ p) ∧ ‖fderiv ℝ _ (C.g₁ p)‖ ≤ _
    rw [g₁_apply_of_augmentedPlane, ← hmap]
    exact cutoff_deriv_one C p
  · change DifferentiableAt ℝ _ (C.g₂ p) ∧ ‖fderiv ℝ _ (C.g₂ p)‖ ≤ _
    rw [g₂_apply_of_augmentedPlane, g₁_apply_of_augmentedPlane, ← hmap]
    exact cutoff_deriv_two C p

end BoundaryStageChain

namespace BoundaryStageChainWithBounds

theorem bcut_nonneg (C : Chain D Kj Ξ Sg eg c cw bcut bder κ) (p : W.Carrier) : 0 ≤ bcut := by
  have h := (norm_nonneg _).trans (BoundaryStageChain.cutoff_deriv_zero C p).2
  have h2 := mul_nonneg h (Bscale.rho_pos p).le
  rwa [div_mul_cancel₀ _ (Bscale.rho_pos p).ne'] at h2

end BoundaryStageChainWithBounds

end ChainP02b

/-! ### Derivative of one stage -/

theorem deriv_step_tube {Γ Sg eg : Fin 3 → ℝ} (DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg)
    {st : Fin 3} {Ξs : ℝ} (hΞ : 0 ≤ Ξs) (hsg : 0 < Sg st)
    (y : BA) (q : W.pieceInterior ⊤) (hcore : q ∈ Φ.stageCore st)
    {E : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ 3 * Sg st / 10)
    (hyv : ‖y - Φ.stageMap q.val‖ ≤ E * Bscale.rho q.val) :
    ‖(Φ.stageQ st).starProjection y - Φ.stageProj st (Φ.stageMap q.val)‖ ≤
        E * Bscale.rho q.val ∧
      (Φ.stageQ st).starProjection y ∈
        ball (Φ.stageProj st (Φ.stageMap q.val))
          (DP.stageRadius st (Sg st) (Φ.stageProj st (Φ.stageMap q.val))) ∧
      Ξs * DP.stageRadius st (Sg st) (Φ.stageProj st (Φ.stageMap q.val)) +
          E * Bscale.rho q.val ≤ (5 / 3 * Ξs * Sg st + (1 + Ξs) * E) * Bscale.rho q.val := by
  have hr := stageRadius_bounds DP hsg.le hcore
  have hρ := Bscale.rho_pos q.val
  have hπy : (Φ.stageQ st).starProjection y = Φ.stageProj st y :=
    DFunLike.congr_fun (stageQ_starProjection (Φ := Φ) st) y
  have hwx : ‖(Φ.stageQ st).starProjection y - Φ.stageProj st (Φ.stageMap q.val)‖ ≤
      E * Bscale.rho q.val :=
    (congrArg (fun u => ‖u - Φ.stageProj st (Φ.stageMap q.val)‖) hπy).trans_le
      ((norm_stageProj_sub_le (Φ := Φ) st _ _).trans hyv)
  have hpos : 0 < Sg st * Bscale.rho q.val := mul_pos hsg hρ
  refine ⟨hwx, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm]
    have h3 := mul_le_mul_of_nonneg_right hE hρ.le
    have h4 : 3 * Sg st / 10 * Bscale.rho q.val = 3 / 10 * (Sg st * Bscale.rho q.val) := by ring
    linarith [hr.1]
  · have h5 : Ξs * DP.stageRadius st (Sg st) (Φ.stageProj st (Φ.stageMap q.val)) ≤
        Ξs * (5 / 3 * (Sg st * Bscale.rho q.val)) := mul_le_mul_of_nonneg_left hr.2 hΞ
    have h6 : (5 / 3 * Ξs * Sg st + (1 + Ξs) * E) * Bscale.rho q.val =
        Ξs * (5 / 3 * (Sg st * Bscale.rho q.val)) + E * Bscale.rho q.val +
          Ξs * (E * Bscale.rho q.val) := by
      ring
    have h7 : 0 ≤ Ξs * (E * Bscale.rho q.val) := mul_nonneg hΞ (mul_nonneg hE0 hρ.le)
    linarith

theorem deriv_step_core {Γ Sg eg : Fin 3 → ℝ} (DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg)
    {st : Fin 3} {Kj : ℕ} {Ξs cws : ℝ}
    (σ : StageSlot DP.toAugmentedData st Kj Ξs (Sg st) cws)
    (hΞ : 0 ≤ Ξs) (hsg : 0 < Sg st)
    (hψI : ∀ z, Φ.cutoff st z ∈ Icc (0 : ℝ) 1)
    (y : W.Carrier → BA)
    (q : W.pieceInterior ⊤) (hcore : q ∈ Φ.stageCore st)
    (hy : MDifferentiableAt W.model 𝓘(ℝ, BA) y q.val)
    {E : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ 3 * Sg st / 10)
    (hyv : ‖y q.val - Φ.stageMap q.val‖ ≤ E * Bscale.rho q.val)
    (hψd : DifferentiableAt ℝ (Φ.cutoff st) (y q.val)) {bcut : ℝ}
    (hbcut : 0 ≤ bcut)
    (hcut : ‖fderiv ℝ (Φ.cutoff st) (y q.val)‖ ≤ bcut / Bscale.rho q.val)
    {L : ℝ} (hL : 0 ≤ L)
    (hfirst : ∀ v : TangentSpace W.model q.val,
      ‖mvfderiv W.model Φ.stageMap q.val v‖ ≤ L * Real.sqrt (g.inner q.val v v))
    {H₀ : ℝ} (hH₀ : 0 ≤ H₀)
    (hprior : ∀ v : TangentSpace W.model q.val,
      ‖mvfderiv W.model y q.val v - mvfderiv W.model Φ.stageMap q.val v‖ ≤
        H₀ * Real.sqrt (g.inner q.val v v))
    (v : TangentSpace W.model q.val) :
    ‖mvfderiv W.model (Φ.adjust st σ.map ∘ y) q.val v -
        mvfderiv W.model Φ.stageMap q.val v‖ ≤
      ((5 / 3 * Ξs * Sg st + (1 + Ξs) * E) * bcut * (L + H₀) + Ξs * (L + H₀) + eg st +
        2 * H₀) * Real.sqrt (g.inner q.val v v) := by
  dsimp only [Slots.adjust]
  have hx : Φ.stageProj st (Φ.stageMap q.val) ∈ Φ.stageCloud st := ⟨q, hcore, rfl⟩
  have htube := deriv_step_tube (st := st) (E := E) DP hΞ hsg (y q.val) q hcore hE0 hE hyv
  have hwx := htube.1
  have hball := htube.2.1
  have ha' := htube.2.2
  have hk := adjust_step_deriv_abstract
    (H := BA)
    (Φ.stageQ st)
    (DP.stagePlane st (Φ.stageProj st (Φ.stageMap q.val)))
    (BoundaryAugmentedPlaneModel.plane_le_stageQ (DP := DP) st _ hx) σ.map (Φ.cutoff st)
    (y q.val) (Φ.stageProj st (Φ.stageMap q.val))
    (σ.map_value hx hball) ((σ.map_contDiffAt hx hball).differentiableAt (by simp))
    (BoundaryStageSlot.map_deriv σ hx hball) hwx ha' hψd (hψI _) hcut hbcut hΞ hL hH₀
    (Bscale.rho_pos q.val) (Real.sqrt_nonneg _) (mvfderiv W.model y q.val v)
    (mvfderiv W.model Φ.stageMap q.val v) (hfirst v)
    (deriv_step_normal (st := st) DP q hcore v) (hprior v)
  have hΨd := hk.1
  have hc := mvfderiv_comp_apply_of_differentiableAt
    (H := BA) (H' := BA) (I := W.model) (M := W.Carrier) hy hΨd v
  rw [hc]
  exact hk.2

theorem circle_cutoff_one_of_window (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (h0 : Φ.stageTags 0 = Finset.univ)
    {Γ Sg eg : Fin 3 → ℝ} (DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg)
    {Ξ₀ : ℝ} (hΞ : 0 < Ξ₀) (hsg : 0 ≤ Sg 0) (hsgΞ : Sg 0 ≤ Ξ₀ / 10000)
    (j : CircleIdx (M := M) (Bscale := Bscale) (F := F)) (q : W.pieceInterior ⊤)
    (hq7 : q ∈ markerCore7 M Bscale F (.inl j))
    {i : BA} (hi : i ∈ Φ.stageCloud 0)
    (hwin : (closedBall i (80 * Ξ₀⁻¹ * DP.stageRadius 0 (Sg 0) i) ∩
      ball (Φ.stageProj 0 (Φ.stageMap q.val))
        (8 * Ξ₀⁻¹ * DP.stageRadius 0 (Sg 0) (Φ.stageProj 0 (Φ.stageMap q.val)))).Nonempty)
    (qi : W.pieceInterior ⊤) (hqi : Φ.stageProj 0 (Φ.stageMap qi.val) = i) :
    BoundarySupplyCore.circleCutoffW j qi.val = 1 := by
  have h := (DP.circle_spec.full_marker Ξ₀ (Sg 0) hΞ hsg hsgΞ (Classical.arbitrary _) (.inl j) rfl
    q hq7 i hi hwin).1
  rw [← hqi, Slots.stageProj_zero h0, ContinuousLinearMap.id_apply, hmap,
    BoundarySupplyCore.markerCLM_boundaryOriginalMap] at h
  have hR := Bscale.rho_pos (markerCentre (M := M) (Bscale := Bscale) (F := F) (.inl j))
  have h2 : Bscale.rho (markerCentre (M := M) (Bscale := Bscale) (F := F) (.inl j)) *
      BoundarySupplyCore.markerCutoffW (.inl j) qi.val =
      Bscale.rho (markerCentre (M := M) (Bscale := Bscale) (F := F) (.inl j)) * 1 := by
    rw [h, mul_one]
  exact mul_left_cancel₀ hR.ne' h2

/-! ### Circle faces -/

section CircleFaces

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {Γ : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg}
  {bcut bder κ cadj : ℝ}
  (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)

namespace BoundaryStageChainWithBounds

theorem fibre_subset_circleFace_of_mem {Bs : Bases C.toChain}
    (h0 : Φ.stageTags 0 = Finset.univ)
    {Kc : CompactSlimChoice Bs} {y : BA}
    (hM : Bs.fibre 0 y ⊆ Kc.M₂) (f : CircleFaceLabel Kc) {p : W.Carrier}
    (hp : p ∈ Bs.fibre 0 y) (hpf : p ∈ circleFaceSet Kc f) :
    Bs.fibre 0 y ⊆ circleFaceSet Kc f := by
  rcases f with ℓ | u
  · intro q hq
    have hE : C.toChain.E q = C.toChain.E p := by
      rw [← C.toChain.stageMap_zero_eq_E h0, ← C.toChain.stageMap_zero_eq_E h0]
      exact (hq.2 : C.toChain.stageMap 0 q = y).trans (hp.2 : C.toChain.stageMap 0 p = y).symm
    exact (edgeFaceSet_iff_of_E_eq hE).mpr hpf
  · exact fibre_subset_verticalFace C h0 hM hp hpf

theorem fibre_disjoint_faces_of_labels_empty {Bs : Bases C.toChain}
    (h0 : Φ.stageTags 0 = Finset.univ)
    {Kc : CompactSlimChoice Bs} {y : BA}
    (hM : Bs.fibre 0 y ⊆ Kc.M₂) (hL : circleLabelsAt Kc y = ∅) (f : CircleFaceLabel Kc) :
    Disjoint (Bs.fibre 0 y) (circleFaceSet Kc f) := by
  refine Set.disjoint_left.mpr fun p hp hpf => ?_
  have hf : f ∈ circleLabelsAt Kc y :=
    mem_circleLabelsAt.mpr (fibre_subset_circleFace_of_mem C h0 hM f hp hpf)
  rw [hL] at hf
  exact Finset.notMem_empty f hf

end BoundaryStageChainWithBounds

end CircleFaces

/-! ### The edge piece and the remainder -/

section Pieces

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ}

namespace CompactSlimChoice

theorem remainder_subset_source {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
    (Z : BoundaryZeroDomains C Bs) (Kc : CompactSlimChoice Bs)
    (hM₁ : C.zeroDomainCuspCoreInteriorComplement ⊆
      {p | ENNReal.ofReal 35 ≤ distanceToBoundary W g p})
    (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hμ : μ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100) (hγ34 : γ ≤ 3 / 4)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) :
    Kc.remainder ⊆ Bs.source 0 := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  intro p hp
  obtain ⟨hpM, hpR⟩ := hp
  have h35 : ENNReal.ofReal 35 ≤ distanceToBoundary W g p := M₂_subset Kc hM₁ hpM
  have hpos : 0 < distanceToBoundary W g p :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) h35
  have hpi := mem_interior_of_distanceToBoundary_pos W g hpos
  rw [← DifferentialGeometry.Geometry.Boundary.coe_pieceInterior_top W] at hpi
  let q : W.pieceInterior ⊤ := ⟨p, hpi⟩
  have hqM : q.val ∈ Kc.M₂ := hpM
  have hU : {x : W.pieceInterior ⊤ | ENNReal.ofReal 35 ≤ distanceToBoundary W g x} ⊆
      {x : W.pieceInterior ⊤ | ENNReal.ofReal 10 < distanceToBoundary W g x} := fun y hy =>
    lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)) hy
  let _ := F.instMetricN
  let _ := F.instChartedN
  let _ := F.instMetricC
  have hcov :=
    F.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.fourFamilyCover
      hU q h35
  rcases hcov with ⟨z, hz, hqz⟩ | ⟨j, hj, hqj⟩ | ⟨j, hj, hqj⟩ | ⟨j, hj, hqj⟩
  · exfalso
    have hex := zero_exclusion_of_mem_M₂ Z Kc q hqM z hz
    have hqz' : dist q z < (F.zero.zero z hz).radius / 10 := mem_ball.mp hqz
    have hrad := (F.zero.zero z hz).radius_pos
    linarith
  · exact Bs.circle_original_subset q j hj
      (by
        have h2 : dist q j < 2 * Bscale.rho j := mem_ball.mp hqj
        have hr := Bscale.rho_pos j
        linarith)
      (by
        have h2 : dist q j < 2 * Bscale.rho j := mem_ball.mp hqj
        have := BoundarySupply.circleEta_norm_lt hj h2
        linarith)
  · exfalso
    have hr := Bscale.rho_pos j
    have hj' : j ∈ F.slim.centres := hj
    have hqj' : dist q j < 2 * (Δ * Bscale.rho j) := mem_ball.mp hqj
    have hd9 : dist q j < 9 * Δ * Bscale.rho j := by nlinarith [mul_pos hΔ hr]
    have hex := slim_exclusion_of_mem_M₂ Kc hΔ.le hσs q hqM j hj' hd9
    have hcoord := (F.slim.centre j hj').abs_coord_sub_le hσs q j
    rw [(F.slim.centre j hj').coord_self, sub_zero] at hcoord
    have h1 : (1 + σs) * (Bscale.rho j)⁻¹ * dist q j ≤
        (1 + σs) * (Bscale.rho j)⁻¹ * (2 * (Δ * Bscale.rho j)) :=
      mul_le_mul_of_nonneg_left hqj'.le (by positivity)
    have h2 : (1 + σs) * (Bscale.rho j)⁻¹ * (2 * (Δ * Bscale.rho j)) = 2 * (1 + σs) * Δ := by
      field_simp
    nlinarith
  · exfalso
    have hint := edge_ball_subset_interior (Bs := Bs) hΔ hΛ hμ hσc hLΛ hj (q := q) hqj
    refine hpR ⟨⟨p, hpM⟩, ?_, rfl⟩
    refine mem_interior.mpr ⟨Subtype.val ⁻¹' interior (Bs.source 1), ?_, ?_, hint⟩
    · rintro ⟨y, hyM⟩ hy
      exact ⟨hyM, interior_subset hy⟩
    · exact isOpen_interior.preimage continuous_subtype_val

theorem isCompact_edgePiece {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
    (Z : BoundaryZeroDomains C Bs) (Kc : CompactSlimChoice Bs)
    (hM₁ : C.zeroDomainCuspCoreInteriorComplement ⊆
      {p | ENNReal.ofReal 35 ≤ distanceToBoundary W g p})
    {n : ℕ} (hnρ : ∀ p, 0 < distanceToBoundary W g p →
      (n : ℝ) * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / Bscale.rho p)
    (hΔ : 2 ≤ Δ) (hΛ : 0 ≤ Λ) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000)
    (hn : 1140 * Δ ≤ 35 * (n : ℝ)) (hT : 1000 * Δ ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hb : b < 1 / 1000000) (hs : s < 1 / 1000000) (hβ2 : β 2 < 1 / 1000000)
    (hσL : (edgeReplacementScale Δ)⁻¹ ≤ Lmax) (hbη : b ≤ edgeReplacementCutoff Δ)
    (h3b : 3 * b ≤ edgeReplacementScale Δ) (hbH : b * (2 * (20 * Δ + 1)) ≤ 1)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hμΔ : μ * Δ < 1 / 10000) :
    IsCompact Kc.edgePiece := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  obtain ⟨-, -, -, hR⟩ := constants_spec hΔ
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8 := by linarith only [hLΛ]
  have heta : ∀ j (hj : j ∈ F.edgeB.centres) (p : W.pieceInterior ⊤),
      edgeEta M Bscale F j p = F.edgeB.coord j p := by
    intro j hj p
    unfold edgeEta
    rw [dite_eq_left hj, F.edgeB.coord_eq_coordOfMem_of_mem hj]
  have hht : ∀ p : W.pieceInterior ⊤,
      edgeHeightRaw M Bscale F p = F.edgeB.smoothing p / Bscale.rho p := fun p => rfl
  have hM : IsClosed (Subtype.val ⁻¹' Kc.M₂ : Set (W.pieceInterior ⊤)) :=
    (isClosed_M₂ Kc).preimage continuous_subtype_val
  have hV : IsClosed (Subtype.val ⁻¹' {p | C.heightRatio p ≤ 4 * Δ} :
      Set (W.pieceInterior ⊤)) :=
    (isClosed_le Bs.heightRatio_continuous continuous_const).preimage continuous_subtype_val
  have hbase : ∀ x ∈ (Subtype.val ⁻¹' Kc.edgePiece : Set (W.pieceInterior ⊤)),
      x ∈ (Subtype.val ⁻¹' Kc.M₂ : Set (W.pieceInterior ⊤)) ∧
      x ∈ (Subtype.val ⁻¹' {p | C.heightRatio p ≤ 4 * Δ} : Set (W.pieceInterior ⊤)) ∧
      ∃ i ∈ F.edgeB.centres, x ∈ {p | dist p i ≤ 6 * Δ * Bscale.rho i ∧
        |F.edgeB.coord i p| ≤ 401 / 100 * Δ ∧
        F.edgeB.smoothing p / Bscale.rho p ≤ 401 / 100 * Δ} := by
    intro x hx
    obtain ⟨hxM, hxX⟩ := hx
    have hxX' := hxX
    rw [Bs.edge_source_eq] at hxX'
    obtain ⟨q, hqx, i, hi, hqi, hηi, hti⟩ := Bs.edge_localization x.val hxX
    have hqx' : q = x := Subtype.ext hqx
    subst hqx'
    have hic : i ∈ F.edgeB.centres := hi
    rw [heta i hic] at hηi
    rw [hht] at hti
    have henc := (F.toLocalChartFamilyWithEdgeFamilyOn.edgeB_enclosure hΔ0 hμ hτ hlam hic
      (a := 401 / 100) (by norm_num) (by norm_num) (mem_ball.mpr hqi) hηi.le hti.le).2
      (by norm_num)
    exact ⟨hxM, hxX'.2, i, hic, henc.le, hηi.le, hti.le⟩
  have hre : ∀ x ∈ (Subtype.val ⁻¹' Kc.M₂ : Set (W.pieceInterior ⊤)),
      x ∈ (Subtype.val ⁻¹' {p | C.heightRatio p ≤ 4 * Δ} : Set (W.pieceInterior ⊤)) →
      ∀ i ∈ F.edgeB.centres, x ∈ {p | dist p i ≤ 6 * Δ * Bscale.rho i ∧
        |F.edgeB.coord i p| ≤ 401 / 100 * Δ ∧
        F.edgeB.smoothing p / Bscale.rho p ≤ 401 / 100 * Δ} →
      x ∈ (Subtype.val ⁻¹' Kc.edgePiece : Set (W.pieceInterior ⊤)) := by
    rintro x hxM hxV i hi ⟨hxi, hηi, hti⟩
    have hri := Bscale.rho_pos i
    have hxi' : dist x i < 100 * Δ * Bscale.rho i :=
      hxi.trans_lt (mul_lt_mul_of_pos_right (by linarith only [hΔ0]) hri)
    have h35 : ENNReal.ofReal 35 ≤ distanceToBoundary W g x := M₂_subset Kc hM₁ hxM
    have hS := slim_exclusion_of_mem_M₂ Kc hΔ0.le hσs x hxM
    have hZ := zero_exclusion_of_mem_M₂ Z Kc x hxM
    obtain ⟨j, hj, hxj, hηj, -⟩ := hR W g M.metric M.inner_le Bscale.rho
      Bscale.rho_pos hnρ hΛ hμ hτ hσc hn hT hσs hσs1 hb hs hβ2 hσL hbη h3b hbH hLΛ
      hμΔ oM F i hi x hxi' hηi hti h35 hZ hS
    refine ⟨hxM, Bs.edge_entry x j hj (mem_ball.mp hxj) ?_ ?_ hxV⟩
    · rw [heta j hj]
      linarith only [hηj, hΔ0]
    · rw [hht]
      linarith only [hti, hΔ0]
  obtain ⟨-, hcl⟩ := isClosed_of_finite_cover F.edgeB.finite_centres hM hV
    (fun i hi => F.toLocalChartFamilyWithEdgeFamilyOn.isClosed_edgeOriginalDomain hi _ _)
    hbase hre
  have hK := DifferentialGeometry.Geometry.Boundary.isCompact_le_distanceToBoundary W g
    (by norm_num : (0 : ℝ) < 35)
  have hPc : IsCompact (Subtype.val ⁻¹' Kc.edgePiece : Set (W.pieceInterior ⊤)) :=
    hK.of_isClosed_subset hcl fun x hx => M₂_subset Kc hM₁ hx.1
  have himg : Subtype.val '' (Subtype.val ⁻¹' Kc.edgePiece : Set (W.pieceInterior ⊤)) =
      Kc.edgePiece := by
    refine Subset.antisymm (image_preimage_subset _ _) fun p hp => ?_
    have h35 := M₂_subset Kc hM₁ hp.1
    have hpos : 0 < distanceToBoundary W g p :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) h35
    have hpi := mem_interior_of_distanceToBoundary_pos W g hpos
    rw [← DifferentialGeometry.Geometry.Boundary.coe_pieceInterior_top W] at hpi
    exact ⟨⟨p, hpi⟩, hp, rfl⟩
  rw [← himg]
  exact hPc.image continuous_subtype_val

theorem isClosed_edgePiece {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
    (Z : BoundaryZeroDomains C Bs) (Kc : CompactSlimChoice Bs)
    (hM₁ : C.zeroDomainCuspCoreInteriorComplement ⊆
      {p | ENNReal.ofReal 35 ≤ distanceToBoundary W g p})
    {n : ℕ} (hnρ : ∀ p, 0 < distanceToBoundary W g p →
      (n : ℝ) * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / Bscale.rho p)
    (hΔ : 2 ≤ Δ) (hΛ : 0 ≤ Λ) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000)
    (hn : 1140 * Δ ≤ 35 * (n : ℝ)) (hT : 1000 * Δ ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hb : b < 1 / 1000000) (hs : s < 1 / 1000000) (hβ2 : β 2 < 1 / 1000000)
    (hσL : (edgeReplacementScale Δ)⁻¹ ≤ Lmax) (hbη : b ≤ edgeReplacementCutoff Δ)
    (h3b : 3 * b ≤ edgeReplacementScale Δ) (hbH : b * (2 * (20 * Δ + 1)) ≤ 1)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hμΔ : μ * Δ < 1 / 10000) :
    IsClosed Kc.edgePiece :=
  (isCompact_edgePiece Z Kc hM₁ hnρ hΔ hΛ hμ hτ hσc hn hT hσs hσs1 hb hs hβ2 hσL hbη h3b hbH
    hLΛ hμΔ).isClosed

end CompactSlimChoice

end Pieces

/-! ### Rows of a buffered decomposition -/

section Rows

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ}

def BoundaryLandingExitsOfBufferedDecomposition.geometry
    {C : Chain D Kj Ξ Sg eg c cw bcut bder κ}
    {dec : BoundaryDecompositionSourceBufferedFive C}
    (X : BoundaryLandingExitsOfBufferedDecomposition C dec) :
    CutGeometry X.stages.stageGeometry X.stages.cut where
  rows := ⟨X.slim, X.edgeFacts, X.circleFacts, X.edgeModels⟩
  cover := X.cover
  faces := X.faces
  rims := X.rims
  corners := X.corners

theorem boundary_rows_of_decomposition74b_of_assembler
    (hJ1 : ∀ (Et : BoundaryTori W P.cusp.count) (Ag : SmoothDecompositionGeometry W Et)
      (Dc : CutChoice Ag), CutGeometry Ag Dc →
      ∃ Rw : Rows W Et, RowsDecompositionLink Ag Dc Rw)
    (C : Chain D Kj Ξ Sg eg c cw bcut bder κ) (dec : BoundaryDecompositionSourceBufferedFive C)
    (geom : BoundaryGeometricExportsSourceBufferedFive C dec)
    (X : BoundaryLandingExitsOfBufferedDecomposition C dec) :
    ∃ Et : BoundaryTori W P.cusp.count,
      (∀ i, range (Et.torusMap i) = P.cusp.component i) ∧
      ∃ Rw : Rows W Et, BoundaryRowsLinkSourceBufferedFive C dec Et Rw := by
  obtain ⟨Rw, L⟩ := hJ1 X.zc.Et X.stages.stageGeometry X.stages.cut X.geometry
  refine ⟨X.zc.Et, X.zc.labels, Rw, ?_⟩
  have hz : ∃ σ : Fin Rw.zero.count ≃ ZeroIdx (M := M) (Bscale := Bscale) (F := F), ∀ k,
      range (Rw.zero.piece k).map = C.actualZeroDomain (σ k) ∧
        Rw.zero.ratio k = dec.zero.defFn (σ k) := by
    rw [L.zeroSlim.zero_eq]
    exact X.zc.zero_link
  have hc : ∀ i, range (Rw.cusp.piece i).map = C.cuspCore i ∧
      (range fun t => (Rw.cusp.piece i).map (Rw.cusp.product i (t, iccEnd true))) =
        C.cuspFront i ∧
      ∀ x ∈ Rw.cusp.near i,
        Rw.cusp.cuspFn i x = chainBoundaryU C.E i x - 40 * chainBoundaryV C.E i x := by
    rw [L.zeroSlim.cusp_eq]
    exact X.zc.cusp_link
  have hslim := slimLinkSrc_of_stage L.zeroSlim X.stages.slim_ident X.stages.cut_D₃
    X.stages.comp X.stages.comp_eq
  have hedge := edgeLinkSrc_of_stage L.edge X.stages.edge_ident X.stages.edge_height
    X.stages.edge_level X.stages.edge_range dec.bases.parent.edgeParent_cut X.stages.cut_C₂
    X.stages.edgePiece_eq
  have hsat : dec.slim.remainder =
      dec.bases.source 0 ∩ C.stageMap 0 ⁻¹' (C.stageMap 0 '' dec.slim.remainder) :=
    geom.pieces.2.2.2.2.2.2.1
  have hcircle := circleLinkSrc_of_stage L.circle X.stages.circle_ident
    X.stages.circle_range (remB := dec.slim.remainder) X.stages.cut_C₁
    (by rw [X.stages.cut_C₁]; exact hsat)
  have hM1 : zeroCuspComplement X.zc.zero X.zc.cusp = C.zeroDomainCuspCoreInteriorComplement :=
    regionM1_eq X.zc
  have hS : X.stages.cut.slimSet = dec.slim.piece :=
    BoundaryStageChainWithBounds.cut_slimSet_eq X.stages
  have hE : X.stages.cut.edgeSet = dec.slim.edgePiece :=
    BoundaryStageChainWithBounds.cut_edgeSet_eq X.stages
  have hreg := regionsLinkSrc_of_stage L.regions hM1 hS hE (M₂c := dec.slim.M₂)
    (M₃c := dec.slim.remainder) rfl rfl
  exact ⟨hz, hc, hslim, hedge, hcircle, hreg.1, hreg.2.1, hreg.2.2.1⟩

end Rows

/-! ### Boundary blocks along one adjustment step -/

section SlotSteps

variable {Γ Sg eg : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg} {Kj : ℕ}

namespace BoundaryStageSlot

theorem stage_step_iso_V3_BGR (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    {st : Fin 3} {Ξs cws : ℝ}
    (sl : StageSlot DP.toAugmentedData st Kj Ξs (Sg st) cws)
    (hΞ : 0 < Ξs) (hsg : 0 < Sg st) (hSgΞ : Sg st ≤ Ξs / 10000)
    (hψ : ∀ z, Φ.cutoff st z ∈ Icc (0 : ℝ) 1) {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (i : Fin P.cusp.count) (p : W.Carrier) (z : BA)
    (hloc : z ∈ tsupport (Φ.cutoff st) → ∃ q : W.pieceInterior ⊤, q.val = p ∧
      Φ.stageProj st (Φ.stageMap p) ∈ Φ.stageCloud st)
    (hz : ‖z - Φ.stageMap p‖ < 3 / 5 * (Sg st * Bscale.rho p)) :
    20 * rd < Bscale.rho p → boundaryBlockCLM (M := M) (Bscale := Bscale) (F := F) i z = 0 →
      boundaryBlockCLM (M := M) (Bscale := Bscale) (F := F) i (Φ.adjust st sl.map z) = 0 := by
  cases sl with
  | inactive hcore henl =>
    have hid : Φ.adjust st (StageSlot.map (.inactive hcore henl :
        StageSlot DP.toAugmentedData st Kj Ξs (Sg st) cws)) = id :=
      Φ.adjust_id st
    rw [hid]
    intro _ hz0
    exact hz0
  | active O =>
    have hmap' : Φ.adjust st (StageSlot.map (.active O :
        StageSlot DP.toAugmentedData st Kj Ξs (Sg st) cws)) =
        adjustmentMap (Φ.stageQ st) (fun y => (Φ.stageQ st).starProjection (O.ambient y))
          (Φ.cutoff st) := rfl
    rw [hmap']
    have hπ := Φ.starProjection_stageQ st
    have hloc' : z ∈ tsupport (Φ.cutoff st) →
        Φ.stageProj st (Φ.stageMap p) ∈ Φ.stageCloud st := fun h => by
      obtain ⟨-, -, hx⟩ := hloc h
      exact hx
    have hrx : z ∈ tsupport (Φ.cutoff st) →
        3 / 5 * (Sg st * Bscale.rho p) ≤
            DP.stageRadius st (Sg st) (Φ.stageProj st (Φ.stageMap p)) ∧
          DP.stageRadius st (Sg st) (Φ.stageProj st (Φ.stageMap p)) ≤
            5 / 3 * (Sg st * Bscale.rho p) := fun h => by
      obtain ⟨q, hq, hx⟩ := hloc h
      have hc := BoundaryAugmentedPlaneModel.stageRadius_cmp (DP := DP) st hsg.le hx (q := q)
        (by rw [hq])
      rw [hq] at hc
      exact hc
    intro hρ hJ
    have h := CloudManifold.adjustmentMap_step_estimates_of_radius_comparison
      (H := BA) O (Φ.stageQ st)
      (Φ.stageProj st) (fun v => DFunLike.congr_fun hπ v) (Φ.cutoff st) hψ
      (boundaryBlockCLM (M := M) (Bscale := Bscale) (F := F) i) (Φ.orthogonal_stageQ_le_ker st i)
      (Φ.stageMap p) z 0 hloc' hrx hz
      (fun h0 y hyI hwin => by
        obtain ⟨q, hq, hx⟩ := hloc h0
        have hρq : 20 * rd < Bscale.rho q := by
          have e : Bscale.rho q = Bscale.rho p := by rw [hq]
          rw [e]
          exact hρ
        exact BoundaryAugmentedPlaneModel.contributor_zero_window (DP := DP) hmap hcusp hΞ st hsg
          hSgΞ hrd hprem hΛ hΔ hΛΔ hρq hx (by rw [hq]) (O.I_subset hyI) hwin i)
    exact h.2 hJ

theorem adjustment_step (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    {st : Fin 3} {Ξs cws : ℝ}
    (sl : StageSlot DP.toAugmentedData st Kj Ξs (Sg st) cws)
    (hΞ : 0 < Ξs) (hsg : 0 < Sg st) (hSgΞ : Sg st ≤ Ξs / 10000)
    (hψ : ∀ z, Φ.cutoff st z ∈ Icc (0 : ℝ) 1) {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (i : Fin P.cusp.count)
    (p : W.Carrier) (z : BA)
    (hloc : z ∈ tsupport (Φ.cutoff st) → ∃ q : W.pieceInterior ⊤, q.val = p ∧
      Φ.stageProj st (Φ.stageMap p) ∈ Φ.stageCloud st)
    (hz : ‖z - Φ.stageMap p‖ < 3 / 5 * (Sg st * Bscale.rho p)) :
    ‖Φ.adjust st sl.map z - z‖ ≤
        ‖z - Φ.stageMap p‖ + Ξs * (5 / 3 * (Sg st * Bscale.rho p)) ∧
      (20 * rd < Bscale.rho p → boundaryBlockCLM (M := M) (Bscale := Bscale) (F := F) i z = 0 →
        boundaryBlockCLM (M := M) (Bscale := Bscale) (F := F) i (Φ.adjust st sl.map z) = 0) :=
  ⟨stage_step_value_V3_BGR (DP := DP) sl hΞ hsg hψ p z hloc hz,
    stage_step_iso_V3_BGR (DP := DP) hmap hcusp sl hΞ hsg hSgΞ hψ hrd hprem hΛ hΔ hΛΔ i p z
      hloc hz⟩

end BoundaryStageSlot

end SlotSteps

/-! ### Marker windows -/

namespace BoundaryStageReferences

variable {st : Fin 3} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E}
  {row : W.pieceInterior ⊤ → Fin P.cusp.count → E →L[ℝ] ℝ}
  (R : References P M Bscale F Φ st E eta row)

theorem contributor_marker_window (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    {Γ sg eg : ℝ} (hR : BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg)
    (hBA : letI := inducedMetricSpace M.metric
      ∀ a ∈ stageCentres M Bscale F st, ∀ i ∈ boundaryList P Bscale (Δ := Δ) st a,
        ∀ y : W.pieceInterior ⊤, dist y a < boundaryStageDomain Δ st * Bscale.rho a →
        |(P.height i y - P.height i a) / Bscale.rho a - row a i (eta a y - eta a a)| < θ)
    (x₀ : W.pieceInterior ⊤) {Ξs : ℝ} (hΞ : 0 < Ξs) (hsg : 0 < sg) (hsgΞ : sg ≤ Ξs / 10000)
    (hθ : θ < 1 / 100) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) (hΛC : Λ * boundaryStageDomain Δ st ≤ 1 / 2) {i : Fin P.cusp.count}
    {q : W.pieceInterior ⊤} (hp : q.val ∈ P.toBoundaryCollar.safeBand i)
    (hρq : Bscale.rho q < rd)
    {x y : BA} (hx : x ∈ Φ.stageCloud st) (hqx : Φ.stageProj st (Φ.stageMap q.val) = x)
    (hy : y ∈ Φ.stageCloud st)
    (hwin : (closedBall y (80 * Ξs⁻¹ * (sg * Bscale.rho (R.planes.rsel x₀ y).val)) ∩
      ball x (8 * Ξs⁻¹ * (sg * Bscale.rho (R.planes.rsel x₀ x).val))).Nonempty) :
    boundaryMarkerCLM (M := M) (Bscale := Bscale) (F := F) i y = 1 ∧
      R.planes.plane y ≤ LinearMap.ker ((boundaryMarkerCLM (M := M) (Bscale := Bscale) (F := F) i :
        BA →L[ℝ] ℝ) : BA →ₗ[ℝ] ℝ) := by
  obtain ⟨u, hu1, hu2⟩ := hwin
  have h1 := mem_closedBall.mp hu1
  have h2 := (mem_ball.mp hu2).le
  have h3 := dist_triangle_left y x u
  have hd : dist y x ≤ 88 * Ξs⁻¹ * max (sg * Bscale.rho (R.planes.rsel x₀ y).val)
      (sg * Bscale.rho (R.planes.rsel x₀ x).val) := by
    have ha : 0 ≤ Ξs⁻¹ := (inv_pos.mpr hΞ).le
    have hleft := mul_le_mul_of_nonneg_left
      (le_max_left (sg * Bscale.rho (R.planes.rsel x₀ y).val)
        (sg * Bscale.rho (R.planes.rsel x₀ x).val))
      (show 0 ≤ 80 * Ξs⁻¹ from mul_nonneg (by norm_num) ha)
    have hright := mul_le_mul_of_nonneg_left
      (le_max_right (sg * Bscale.rho (R.planes.rsel x₀ y).val)
        (sg * Bscale.rho (R.planes.rsel x₀ x).val))
      (show 0 ≤ 8 * Ξs⁻¹ from mul_nonneg (by norm_num) ha)
    have hsum : 80 * Ξs⁻¹ * max (sg * Bscale.rho (R.planes.rsel x₀ y).val)
          (sg * Bscale.rho (R.planes.rsel x₀ x).val) +
        8 * Ξs⁻¹ * max (sg * Bscale.rho (R.planes.rsel x₀ y).val)
          (sg * Bscale.rho (R.planes.rsel x₀ x).val) =
        88 * Ξs⁻¹ * max (sg * Bscale.rho (R.planes.rsel x₀ y).val)
          (sg * Bscale.rho (R.planes.rsel x₀ x).val) := by ring
    linarith only [h1, h2, h3, hleft, hright, hsum]
  have hrw := (radius_window R hR x₀ hΞ hsgΞ hx hy hd).2
  have hcx := (rsel_cmp R hR x₀ hx hqx).2
  have ha : Ξs⁻¹ * sg ≤ 1 / 10000 := by
    rw [inv_mul_le_iff₀ hΞ]
    linarith
  have hdist : dist y x < rd / 40 := by
    have hΞi : 0 ≤ Ξs⁻¹ := (inv_pos.mpr hΞ).le
    have hρx0 : 0 ≤ Bscale.rho (R.planes.rsel x₀ x).val := (Bscale.rho_pos _).le
    have s1 : Ξs⁻¹ * (sg * Bscale.rho (R.planes.rsel x₀ y).val) ≤
        Ξs⁻¹ * (5 / 3 * (sg * Bscale.rho (R.planes.rsel x₀ x).val)) :=
      mul_le_mul_of_nonneg_left hrw hΞi
    have s2 : Ξs⁻¹ * (5 / 3 * (sg * Bscale.rho (R.planes.rsel x₀ x).val)) =
        5 / 3 * ((Ξs⁻¹ * sg) * Bscale.rho (R.planes.rsel x₀ x).val) := by ring
    have s3 : Ξs⁻¹ * (sg * Bscale.rho (R.planes.rsel x₀ x).val) =
        (Ξs⁻¹ * sg) * Bscale.rho (R.planes.rsel x₀ x).val := by ring
    have s4 : (Ξs⁻¹ * sg) * Bscale.rho (R.planes.rsel x₀ x).val ≤
        1 / 10000 * Bscale.rho (R.planes.rsel x₀ x).val := mul_le_mul_of_nonneg_right ha hρx0
    have e1 : dist y x ≤ 80 * (Ξs⁻¹ * (sg * Bscale.rho (R.planes.rsel x₀ y).val)) +
        8 * (Ξs⁻¹ * (sg * Bscale.rho (R.planes.rsel x₀ x).val)) := by
      have e2 : 80 * Ξs⁻¹ * (sg * Bscale.rho (R.planes.rsel x₀ y).val) =
          80 * (Ξs⁻¹ * (sg * Bscale.rho (R.planes.rsel x₀ y).val)) := by ring
      have e3 : 8 * Ξs⁻¹ * (sg * Bscale.rho (R.planes.rsel x₀ x).val) =
          8 * (Ξs⁻¹ * (sg * Bscale.rho (R.planes.rsel x₀ x).val)) := by ring
      linarith only [h1, h2, h3, e2, e3]
    have hsgpos : 0 ≤ sg := hsg.le
    linarith only [e1, s1, s2, s3, s4, hcx, hρq, hrd, hsgpos]
  have hyx : dist y (Φ.stageProj st (Φ.stageMap q.val)) < rd / 40 := hqx ▸ hdist
  exact contributor_boundary_marker_slot R hmap hcusp hR.prune_slot hBA hθ hrd hrd4 hprem hΛ hΛC
    hp hy (by linarith only [hrd4]) hyx

end BoundaryStageReferences

namespace BoundaryAugmentedPlaneModel

theorem contributor_marker_window {Γ Sg eg : Fin 3 → ℝ}
    {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg}
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    {Ξs : ℝ} (hΞ : 0 < Ξs) (st : Fin 3) (hsg : 0 < Sg st)
    (hsgΞ : Sg st ≤ Ξs / 10000) (hθ : θ < 1 / 100) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    {i : Fin P.cusp.count} {q : W.pieceInterior ⊤}
    (hp : q.val ∈ P.toBoundaryCollar.safeBand i) (hρq : Bscale.rho q < rd)
    {x y : BA} (hx : x ∈ Φ.stageCloud st) (hqx : Φ.stageProj st (Φ.stageMap q.val) = x)
    (hy : y ∈ Φ.stageCloud st)
    (hwin : (closedBall y (80 * Ξs⁻¹ * DP.stageRadius st (Sg st) y) ∩
      ball x (8 * Ξs⁻¹ * DP.stageRadius st (Sg st) x)).Nonempty) :
    boundaryMarkerCLM (M := M) (Bscale := Bscale) (F := F) i y = 1 ∧
      DP.stagePlane st y ≤ LinearMap.ker ((boundaryMarkerCLM (M := M) (Bscale := Bscale) (F := F) i :
        BA →L[ℝ] ℝ) : BA →ₗ[ℝ] ℝ) := by
  have hΛC := lambda_mul_stageDomain_le hΛ hΔ hΛΔ st
  fin_cases st
  · exact BoundaryStageReferences.contributor_marker_window DP.circle hmap hcusp DP.circle_spec
      (fun _ ha _ hi y hy => by
        rw [hrow0]
        exact BoundarySupplyCore.circleRow_value_bound ha hcircle hi y hy)
      _ hΞ hsg hsgΞ hθ hrd hrd4 hprem hΛ hΛC hp hρq hx hqx hy hwin
  · exact BoundaryStageReferences.contributor_marker_window DP.edge hmap hcusp DP.edge_spec
      (fun _ ha _ hi y hy => by
        rw [hrow1]
        exact (BoundarySupplyCore.edgeRow_value_and_deriv_bounds ha hedge hi).1 y hy)
      _ hΞ hsg hsgΞ hθ hrd hrd4 hprem hΛ hΛC hp hρq hx hqx hy hwin
  · exact BoundaryStageReferences.contributor_marker_window DP.slim hmap hcusp DP.slim_spec
      (fun _ ha _ hi y hy => by
        rw [hrow2]
        exact (BoundarySupplyCore.slimRow_value_and_deriv_bounds ha hslim hi).1 y hy)
      _ hΞ hsg hsgΞ hθ hrd hrd4 hprem hΛ hΛC hp hρq hx hqx hy hwin

end BoundaryAugmentedPlaneModel

end DifferentialGeometry.Geometry.Collapse.BoundaryStage
