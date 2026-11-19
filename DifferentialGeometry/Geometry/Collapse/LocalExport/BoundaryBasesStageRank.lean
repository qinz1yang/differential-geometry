module

public import DifferentialGeometry.Geometry.Metric.CloudManifoldTangent
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesSubmersion
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesStageSubmersionSlim
public import DifferentialGeometry.Geometry.Fibration.StageChainSubmersionInputs
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorSlotsProjection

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

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

omit [ConnectedSpace W.Carrier] in
theorem finrank_le_finrank_range_of_comp_surjective {V H E : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup H] [Module ℝ H] [AddCommGroup E]
    [Module ℝ E] (L : V →ₗ[ℝ] H) (κ : H →ₗ[ℝ] E) (hs : Function.Surjective (κ ∘ₗ L)) :
    Module.finrank ℝ E ≤ Module.finrank ℝ (LinearMap.range L) := by
  have h1 : LinearMap.range (κ ∘ₗ L) = ⊤ := LinearMap.range_eq_top.mpr hs
  have h2 : Module.finrank ℝ E = Module.finrank ℝ (LinearMap.range (κ ∘ₗ L)) := by
    rw [h1, finrank_top]
  rw [h2, LinearMap.range_comp]
  exact Submodule.finrank_map_le κ (LinearMap.range L)

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem stageProj_idem (st : Fin 3)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    (actualSlots S).stageProj st ((actualSlots S).stageProj st y) =
      (actualSlots S).stageProj st y := by
  have h := fun z => DFunLike.congr_fun
    (BoundaryInteriorSlots.starProjection_stageQ (Φ := actualSlots S) st) z
  rw [← h ((actualSlots S).stageProj st y), ← h y]
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)

theorem finrank_stagePlane (st : Fin 3) {x : BoundaryAmbient S.IntTag
    (Fin S.boundaryCollar.cusp.count)} (hx : x ∈ (actualSlots S).stageCloud st) :
    Module.finrank ℝ (DP.stagePlane st x) = gafStageDim st := by
  fin_cases st
  · exact (DP.circle_spec.dimension x hx).1
  · exact (DP.edge_spec.dimension x hx).1
  · exact (DP.slim_spec.dimension x hx).1

include C in
theorem native_mvfderiv_full (st : Fin 3) {q : W.pieceInterior ⊤}
    {U : Set (W.pieceInterior ⊤)} (hU : U ∈ 𝓝 q)
    (hψ : ∀ q' ∈ U, (actualSlots S).cutoff st (C.toChain.stage st.castSucc q'.val) = 1)
    (hda : DifferentiableAt ℝ (C.toChain.slot st).map
      ((actualSlots S).stageProj st (C.toChain.stage st.castSucc q.val)))
    (u : TangentSpace (𝓡 3) q) :
    mvfderiv W.model (C.toChain.nativeStageMap st) q.val
        (mfderiv (𝓡 3) W.model Subtype.val q u) =
      (actualSlots S).stageProj st (fderiv ℝ (C.toChain.slot st).map
          ((actualSlots S).stageProj st (C.toChain.stage st.castSucc q.val))
        ((actualSlots S).stageProj st (mvfderiv W.model (C.toChain.stage st.castSucc)
          q.val (mfderiv (𝓡 3) W.model Subtype.val q u)))) := by
  have hfun : (fun p => (actualSlots S).stageProj st (C.toChain.nativeStageMap st p)) =
      C.toChain.nativeStageMap st :=
    funext fun p => stageProj_idem st _
  have hval := C.native_mvfderiv st ((actualSlots S).stageProj st)
    (stageProj_idem st) hU hψ hda u
  exact (congrArg (fun f => mvfderiv W.model f q.val (mfderiv (𝓡 3) W.model Subtype.val q u))
    hfun).symm.trans hval

theorem ambient_range_le (st : Fin 3)
    (O : CloudManifold (gafStageDim st) Kj (Ξ st) (cw st)
      ((actualSlots S).stageCloud st) ((actualSlots S).stageCloudEnlarged st)
      (DP.stageRadius st (Sg st)) (DP.stagePlane st))
    {x : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hx : x ∈ (actualSlots S).stageCloud st)
    {z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hz : z ∈ ball x (DP.stageRadius st (Sg st) x)) :
    ∃ Tm : Submodule ℝ (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
      LinearMap.range (fderiv ℝ O.ambient z :
        BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ]
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ≤ Tm ∧
        Module.finrank ℝ Tm = gafStageDim st := by
  have hid : ‖ContinuousLinearMap.id ℝ (BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hmm : ∀ v ∈ DP.stagePlane st x, (1 : ℝ) * ‖v‖ ≤
      ‖(ContinuousLinearMap.id ℝ (BoundaryAmbient S.IntTag
        (Fin S.boundaryCollar.cusp.count))) v‖ := fun v _ => by simp
  have hε : Ξ st / 3 < 1 := by have := O.eps_le; linarith
  obtain ⟨Tm, hTm, hdim, -⟩ := _root_.DifferentialGeometry.MetricGeometry.CloudManifold.ambient_tangent_coframe
    (E := BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) O ⟨x, hx⟩ hz
    (ContinuousLinearMap.id ℝ (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
    hid (m := 1) hmm hε
  exact ⟨Tm, hTm, hdim.trans (finrank_stagePlane st hx)⟩

include C in
theorem native_mdifferentiableAt (st : Fin 3) (p : W.Carrier) :
    MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      (C.toChain.nativeStageMap st) p := by
  have hsd : MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      (C.toChain.stage st.succ) p :=
    ((C.stage_smooth st.succ) p).mdifferentiableAt (by simp)
  exact DifferentiableAt.comp_mdifferentiableAt (g := (actualSlots S).stageProj st)
    (f := C.toChain.stage st.succ) ((actualSlots S).stageProj st).differentiableAt hsd

include C in
theorem mvfderiv_stageMap (st : Fin 3) (p : W.Carrier) (w : TangentSpace W.model p) :
    mvfderiv W.model (C.toChain.stageMap st) p w =
      fderiv ℝ (C.toChain.later st) (C.toChain.nativeStageMap st p)
        (mvfderiv W.model (C.toChain.nativeStageMap st) p w) := by
  have hΘ : DifferentiableAt ℝ (C.toChain.later st)
      (C.toChain.nativeStageMap st p) :=
    (C.toChain.later_contDiffAt st p).differentiableAt (by simp)
  have hfun2 : C.toChain.stageMap st =
      C.toChain.later st ∘ C.toChain.nativeStageMap st :=
    funext (C.toChain.factor st)
  exact (congrArg (fun f => mvfderiv W.model f p w) hfun2).trans
    (mvfderiv_comp_apply_of_differentiableAt (C.native_mdifferentiableAt st p) hΘ w)

include C in
theorem slot_range_le (st : Fin 3)
    {x : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hx : x ∈ (actualSlots S).stageCloud st)
    {z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hz : z ∈ ball x (DP.stageRadius st (Sg st) x)) :
    ∃ Tm : Submodule ℝ (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
      LinearMap.range (fderiv ℝ (C.toChain.slot st).map z :
        BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ]
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ≤ Tm ∧
        Module.finrank ℝ Tm = gafStageDim st := by
  rcases hsl : C.toChain.slot st with O | ⟨hc, he⟩
  · exact ambient_range_le (DP := DP) st O hx hz
  · exfalso
    have h := (BoundaryStageSlot.stageCloud_eq_empty_of_inactive hc he).1
    rw [h] at hx
    exact hx

include C in
theorem stage_range_le_map (st : Fin 3) {q : W.pieceInterior ⊤}
    {U : Set (W.pieceInterior ⊤)} (hU : U ∈ 𝓝 q)
    (hψ : ∀ q' ∈ U, (actualSlots S).cutoff st (C.toChain.stage st.castSucc q'.val) = 1)
    (hda : DifferentiableAt ℝ (C.toChain.slot st).map ((actualSlots S).stageProj st
      (C.toChain.stage st.castSucc q.val)))
    (Tm : Submodule ℝ (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
    (hTm : LinearMap.range (fderiv ℝ (C.toChain.slot st).map
      ((actualSlots S).stageProj st (C.toChain.stage st.castSucc q.val)) :
        BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ]
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ≤ Tm) :
    LinearMap.range
      ((mvfderiv W.model (C.toChain.stageMap st) q.val :
          TangentSpace W.model q.val →L[ℝ]
            BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
        TangentSpace W.model q.val →ₗ[ℝ]
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ≤
      Tm.map ((fderiv ℝ (C.toChain.later st)
        (C.toChain.nativeStageMap st q.val) :
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ]
            BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∘ₗ
        ((actualSlots S).stageProj st :
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ]
            BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) := by
  rintro _ ⟨w, rfl⟩
  obtain ⟨u, rfl⟩ := exists_mfderiv_val_eq q w
  have e1 := C.mvfderiv_stageMap st q.val (mfderiv (𝓡 3) W.model Subtype.val q u)
  have e2 := C.native_mvfderiv_full st hU hψ hda u
  refine ⟨fderiv ℝ (C.toChain.slot st).map
    ((actualSlots S).stageProj st (C.toChain.stage st.castSucc q.val))
    ((actualSlots S).stageProj st (mvfderiv W.model (C.toChain.stage st.castSucc)
      q.val (mfderiv (𝓡 3) W.model Subtype.val q u))), hTm ⟨_, rfl⟩, ?_⟩
  exact (congrArg (fun y => fderiv ℝ (C.toChain.later st)
    (C.toChain.nativeStageMap st q.val) y) e2.symm).trans e1.symm

include C in
theorem stage_rank_le (st : Fin 3) {q : W.pieceInterior ⊤}
    (hcore : q ∈ (actualSlots S).stageCore st)
    (hball : (actualSlots S).stageProj st (C.toChain.stage st.castSucc q.val) ∈
      ball ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val))
        (DP.stageRadius st (Sg st)
          ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val))))
    {U : Set (W.pieceInterior ⊤)} (hU : U ∈ 𝓝 q)
    (hψ : ∀ q' ∈ U, (actualSlots S).cutoff st (C.toChain.stage st.castSucc q'.val) = 1) :
    Module.finrank ℝ (LinearMap.range
      ((mvfderiv W.model (C.toChain.stageMap st) q.val :
          TangentSpace W.model q.val →L[ℝ]
            BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
        TangentSpace W.model q.val →ₗ[ℝ]
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) ≤ gafStageDim st := by
  have hx : (actualSlots S).stageProj st (S.boundaryOriginalMap q.val) ∈
      (actualSlots S).stageCloud st := ⟨q, hcore, rfl⟩
  obtain ⟨Tm, hTm, hdim⟩ := C.slot_range_le st hx hball
  have hda : DifferentiableAt ℝ (C.toChain.slot st).map ((actualSlots S).stageProj st
      (C.toChain.stage st.castSucc q.val)) :=
    ((C.toChain.slot st).map_contDiffAt hx hball).differentiableAt (by simp)
  have hle := C.stage_range_le_map st hU hψ hda Tm hTm
  exact (Submodule.finrank_mono hle).trans ((Submodule.finrank_map_le _ Tm).trans hdim.le)

include C in
theorem stage_rank_ge (st : Fin 3) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (κ : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] F)
    {p : W.Carrier}
    (hs : Function.Surjective (mfderiv W.model 𝓘(ℝ, F)
      (fun x => κ (C.toChain.stageMap st x)) p)) :
    Module.finrank ℝ F ≤ Module.finrank ℝ (LinearMap.range
      ((mvfderiv W.model (C.toChain.stageMap st) p :
          TangentSpace W.model p →L[ℝ]
            BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
        TangentSpace W.model p →ₗ[ℝ]
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) := by
  have hmd : MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      (C.toChain.stageMap st) p :=
    DifferentiableAt.comp_mdifferentiableAt (g := (actualSlots S).stageProj st)
      (f := C.toChain.stage 3) ((actualSlots S).stageProj st).differentiableAt
      (((C.stage_smooth 3) p).mdifferentiableAt (by simp))
  refine finrank_le_finrank_range_of_comp_surjective _ (κ : _ →ₗ[ℝ] F) ?_
  intro y
  obtain ⟨v, hv⟩ := hs y
  exact ⟨v, (DifferentialGeometry.Analysis.mvfderiv_clm_comp κ hmd v).symm.trans hv⟩

theorem circle_stage_tube (j : S.CircleIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1)
    (hη : ‖S.circleEta j.1 q‖ < 6) :
    (actualSlots S).stageProj 0 (C.toChain.stage (0 : Fin 3).castSucc q.val) ∈
      ball ((actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val))
        (DP.stageRadius 0 (Sg 0)
          ((actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val))) := by
  have hcore := circle_plateau_mem_core j hq hη
  have hsg := (C.toChain.numbers.1 0).2.1
  have hyv : ‖C.toChain.stage (0 : Fin 3).castSucc q.val - S.boundaryOriginalMap q.val‖ ≤
      0 * S.rho q.val := by
    have e : C.toChain.stage (0 : Fin 3).castSucc q.val = S.boundaryOriginalMap q.val := rfl
    rw [e, sub_self, norm_zero, zero_mul]
  exact C.stage_tube 0 hcore le_rfl (by linarith) hyv

theorem circle_plateau_cutoff (j : S.CircleIdx) {q' : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric; dist q' j.1 < 200 * S.rho j.1)
    (hη : ‖S.circleEta j.1 q'‖ < 6) :
    (actualSlots S).cutoff 0 (C.toChain.stage (0 : Fin 3).castSucc q'.val) = 1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj : j.1 ∈ S.family.circle.centres := (Set.Finite.mem_toFinset _).mp j.2
  exact C.toChain.cutoff_bindings.1.2.2.1 q' ⟨j.1, hj, hq, hη⟩

theorem stage_rank_eq_circle (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2)
    (j : S.CircleIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1)
    (hη : ‖S.circleEta j.1 q‖ < 6) :
    Module.finrank ℝ (LinearMap.range
      ((mvfderiv W.model (C.toChain.stageMap 0) q.val :
          TangentSpace W.model q.val →L[ℝ]
            BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
        TangentSpace W.model q.val →ₗ[ℝ]
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) = gafStageDim 0 := by
  refine le_antisymm (C.stage_rank_le 0 (circle_plateau_mem_core j hq hη)
    (C.circle_stage_tube j hq hη) (S.circle_plateau_mem_nhds j hq hη)
    (fun q' hq' => C.circle_plateau_cutoff j hq'.1 hq'.2)) ?_
  have h := C.stage_rank_ge 0 (S.circleKappa j)
    (C.submersion_circle hβ2 hγ j hq hη)
  have e : Module.finrank ℝ ℝ² = gafStageDim 0 := by
    simp [gafStageDim]
  exact e.ge.trans h

theorem stage_rank_eq_edge (hσ : σc ≤ 1 / 4) (hb' : b ≤ 1 / (1000 * Δ))
    (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| < 6 * Δ) (hh : S.edgeHeightRaw q < 6 * Δ) :
    Module.finrank ℝ (LinearMap.range
      ((mvfderiv W.model (C.toChain.stageMap 1) q.val :
          TangentSpace W.model q.val →L[ℝ]
            BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
        TangentSpace W.model q.val →ₗ[ℝ]
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) = gafStageDim 1 := by
  refine le_antisymm (C.stage_rank_le 1
    (edge_plateau_mem_core j hq hη hh C.std.2.1.le)
    (C.edge_stage_tube j hq hη hh) (S.edge_plateau_mem_nhds j hq hη hh)
    (fun q' hq' => C.edge_plateau_cutoff j hq'.1 hq'.2.1 hq'.2.2)) ?_
  have h := C.stage_rank_ge 1 (S.edgeKappa j)
    (C.submersion_edge hσ hb' j hq hη hh)
  have e : Module.finrank ℝ ℝ = gafStageDim 1 := by
    simp [gafStageDim]
  exact e.ge.trans h

theorem stage_rank_eq_slim (j : S.SlimIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 1000000 * Δ * S.rho j.1)
    (hη : |S.slimEta j.1 q| < 6 * (10 ^ 5 * Δ)) :
    Module.finrank ℝ (LinearMap.range
      ((mvfderiv W.model (C.toChain.stageMap 2) q.val :
          TangentSpace W.model q.val →L[ℝ]
            BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
        TangentSpace W.model q.val →ₗ[ℝ]
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) = gafStageDim 2 := by
  refine le_antisymm (C.stage_rank_le 2
    (slim_plateau_mem_core j hq hη C.std.2.1.le)
    (C.slim_stage_tube j hq hη) (S.slim_plateau_mem_nhds j hq hη)
    (fun q' hq' => C.slim_plateau_cutoff j hq'.1 hq'.2)) ?_
  have h := C.stage_rank_ge 2 (S.slimKappa j) (C.stageMap_slimKappa_surjective_mfderiv j hq hη)
  have e : Module.finrank ℝ ℝ = gafStageDim 2 := by
    simp [gafStageDim]
  exact e.ge.trans h

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
