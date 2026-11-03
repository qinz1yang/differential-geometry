module

public import DifferentialGeometry.Geometry.Fibration.StageChainE
public import DifferentialGeometry.Geometry.Fibration.StageChainPlateau
public import DifferentialGeometry.Geometry.Fibration.StageChainWitness
public import DifferentialGeometry.Geometry.Fibration.StagePlaneZeroBlock
public import DifferentialGeometry.Geometry.Collapse.ClosedCollapseValidity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem withLp_prod_eq_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {z : WithLp 2 (A × B)} (h1 : z.fst = 0) (h2 : z.snd = 0) : z = 0 := by
  have h : WithLp.ofLp z = 0 := Prod.ext h1 h2
  calc z = WithLp.toLp 2 (WithLp.ofLp z) := (WithLp.toLp_ofLp 2 z).symm
    _ = WithLp.toLp 2 0 := by rw [h]
    _ = 0 := rfl

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem blockProj_eq_zero_of_large (C : StageChain P Kj Ξ Γ S eg c cw) {st : Fin 3}
    {a : RetainedMarkerIndex P.toLocalChartFamily}
    (ha : cgpMarkerTag P.toLocalChartFamily P.zero a ∈ gafStageTags P.toLocalChartFamily P.zero st)
    {i : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hi : i ∈ gafCloud P.toLocalChartFamily P.zero st)
    (hlarge : 25 / 3 * ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ (C.sel st i)) :
    blockProjCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (cgpMarkerTag P.toLocalChartFamily P.zero a) i = 0 := by
  have hΛ : 0 ≤ Λ := C.std.1
  have hΔ : 1 ≤ Δ := C.std.2.1
  have hi' := hi
  obtain ⟨q₀, -, hq₀⟩ := hi
  have hq₀' : (gafStageQ P.toLocalChartFamily P.zero st).starProjection
      (cgpGlobalMap P.toLocalChartFamily P.zero q₀) = i := by
    rw [gafStageQ_starProjection_globalMap]
    exact hq₀
  have hratio := gafCloud_preimage_ratio_two P.toLocalChartFamily P.zero hΔ hΛ C.small st
    (C.sel st) (C.hsel st) i hi' q₀ hq₀'
  have hc := hρ (cgpMarkerCentre P.toLocalChartFamily a)
  have hz : cgpMarkerCutoff P.toLocalChartFamily a q₀ = 0 := by
    by_contra hz
    have hs := cgpMarkerCutoff_scale_lip P.toLocalChartFamily hΔ hΛ C.small a q₀ hz
    linarith only [hs.2, hratio.2, hlarge, hc]
  have hb := markerBlock_projMap P.toLocalChartFamily P.zero ha
    (ContinuousLinearMap.id ℝ ℝ²) q₀
  simp only [hz, mul_zero, zero_smul, hq₀'] at hb
  rw [blockProjCLM_apply]
  exact withLp_prod_eq_zero hb.1 hb.2

end StageChain

namespace StageChainWithPlanes

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem sel_le_of_preimage (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) {st : Fin 3}
    {i : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hi : i ∈ gafCloud P.toLocalChartFamily P.zero st) {q : X}
    (hq : cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st) q =
      i) :
    ρ (C.toChain.sel st i) ≤ 5 / 3 * ρ q := by
  have hΛ : 0 ≤ Λ := C.toChain.std.1
  have hΔ : 1 ≤ Δ := C.toChain.std.2.1
  have hxe := gafCloud_subset_enlarged P.toLocalChartFamily P.zero (by linarith) st hi
  exact (gafCloudEnlarged_preimage_ratio P.toLocalChartFamily P.zero hΔ hΛ C.toChain.small
    st (C.toChain.sel st) (C.toChain.hsel st) i hxe q
    ((gafStageQ_starProjection_globalMap P.toLocalChartFamily P.zero st q).trans hq)).2

theorem ref_scale_zero (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    {i : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hi : i ∈ gafCloud P.toLocalChartFamily P.zero 0) :
    12 / 25 * ρ (C.toChain.sel 0 i) ≤ ρ (C.planes₀.ref ⟨i, hi⟩).1 := by
  have hΛ : 0 ≤ Λ := C.toChain.std.1
  have hΔ : 1 ≤ Δ := C.toChain.std.2.1
  have hsm := C.toChain.small
  have hps := C.planes₀.pre_spec ⟨i, hi⟩
  have hsc := scale_mem_of_dist_lt P.toLocalChartFamily.lipschitz_scale hΛ
    (hρ (C.planes₀.ref ⟨i, hi⟩).1) hps.1 (by nlinarith)
  have hr := C.sel_le_of_preimage hi hps.2.2
  linarith [hsc.2]

theorem ref_scale_one (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    {i : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hi : i ∈ gafCloud P.toLocalChartFamily P.zero 1) :
    12 / 25 * ρ (C.toChain.sel 1 i) ≤ ρ (C.planes₁.ref ⟨i, hi⟩).1 := by
  have hΛ : 0 ≤ Λ := C.toChain.std.1
  have hΔ : 1 ≤ Δ := C.toChain.std.2.1
  have hsm := C.toChain.small
  have hps := C.planes₁.pre_spec ⟨i, hi⟩
  have hsc := scale_mem_of_dist_lt P.toLocalChartFamily.lipschitz_scale hΛ
    (hρ (C.planes₁.ref ⟨i, hi⟩).1) hps.1 (by nlinarith)
  have hr := C.sel_le_of_preimage hi hps.2.2.2
  linarith [hsc.2]

theorem ref_scale_two (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    {i : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hi : i ∈ gafCloud P.toLocalChartFamily P.zero 2) :
    12 / 25 * ρ (C.toChain.sel 2 i) ≤ ρ (C.planes₂.ref ⟨i, hi⟩).1 := by
  have hΛ : 0 ≤ Λ := C.toChain.std.1
  have hΔ : 1 ≤ Δ := C.toChain.std.2.1
  have hsm := C.toChain.small
  have hps := C.planes₂.pre_spec ⟨i, hi⟩
  have hsc := scale_mem_of_dist_lt P.toLocalChartFamily.lipschitz_scale hΛ
    (hρ (C.planes₂.ref ⟨i, hi⟩).1) hps.1 (by norm_num at hsm ⊢; linarith)
  have hr := C.sel_le_of_preimage hi hps.2.2
  linarith [hsc.2]

theorem plane_le_ker_block_zero (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (a : RetainedMarkerIndex P.toLocalChartFamily)
    {i : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hi : i ∈ gafCloud P.toLocalChartFamily P.zero 0)
    (hlarge : 25 / 3 * ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ (C.toChain.sel 0 i)) :
    C.toChain.plane 0 i ≤ LinearMap.ker ((blockProjCLM (V := fun _ : GlobalBlockIndex
        P.toLocalChartFamily P.zero => ℝ²) (cgpMarkerTag P.toLocalChartFamily P.zero a) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] WithLp 2 (ℝ² × ℝ)) :
        BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)) := by
  have href := C.ref_scale_zero hi
  have hc := hρ (cgpMarkerCentre P.toLocalChartFamily a)
  rw [C.plane_eq.1]
  exact C.planes₀.small_block_plane hi a (by linarith)

theorem plane_le_ker_block_one (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (a : RetainedMarkerIndex P.toLocalChartFamily)
    {i : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hi : i ∈ gafCloud P.toLocalChartFamily P.zero 1)
    (hlarge : 25 / 3 * ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ (C.toChain.sel 1 i)) :
    C.toChain.plane 1 i ≤ LinearMap.ker ((blockProjCLM (V := fun _ : GlobalBlockIndex
        P.toLocalChartFamily P.zero => ℝ²) (cgpMarkerTag P.toLocalChartFamily P.zero a) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] WithLp 2 (ℝ² × ℝ)) :
        BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)) := by
  obtain ⟨hΛ, hΔ, -, -, hLΛ, -⟩ := C.toChain.std
  have href := C.ref_scale_one hi
  have hc := hρ (cgpMarkerCentre P.toLocalChartFamily a)
  rw [C.plane_eq.2.1]
  exact C.planes₁.small_block_plane (by linarith) hΛ hLΛ hi a (by linarith)

theorem plane_le_ker_block_two (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (a : RetainedMarkerIndex P.toLocalChartFamily)
    {i : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hi : i ∈ gafCloud P.toLocalChartFamily P.zero 2)
    (hlarge : 25 / 3 * ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ (C.toChain.sel 2 i)) :
    C.toChain.plane 2 i ≤ LinearMap.ker ((blockProjCLM (V := fun _ : GlobalBlockIndex
        P.toLocalChartFamily P.zero => ℝ²) (cgpMarkerTag P.toLocalChartFamily P.zero a) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] WithLp 2 (ℝ² × ℝ)) :
        BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)) := by
  obtain ⟨hΛ, hΔ, -, -, hLΛ, -⟩ := C.toChain.std
  have href := C.ref_scale_two hi
  have hc := hρ (cgpMarkerCentre P.toLocalChartFamily a)
  rw [C.plane_eq.2.2]
  exact C.planes₂.small_block_plane (by linarith) hΛ hLΛ hi a (by linarith)

theorem plane_le_ker_block (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (st : Fin 3)
    (a : RetainedMarkerIndex P.toLocalChartFamily)
    {i : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hi : i ∈ gafCloud P.toLocalChartFamily P.zero st)
    (hlarge : 25 / 3 * ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ (C.toChain.sel st i)) :
    C.toChain.plane st i ≤ LinearMap.ker ((blockProjCLM (V := fun _ : GlobalBlockIndex
        P.toLocalChartFamily P.zero => ℝ²) (cgpMarkerTag P.toLocalChartFamily P.zero a) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] WithLp 2 (ℝ² × ℝ)) :
        BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)) := by
  fin_cases st
  · exact C.plane_le_ker_block_zero a hi hlarge
  · exact C.plane_le_ker_block_one a hi hlarge
  · exact C.plane_le_ker_block_two a hi hlarge

theorem smallBlock_eq_zero (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) {st : Fin 3}
    (O : CloudManifold (gafStageDim st) Kj (Ξ st) (cw st) (gafCloud P.toLocalChartFamily P.zero st)
      (gafCloudEnlarged P.toLocalChartFamily P.zero st) (fun x => S st * ρ (C.toChain.sel st x))
      (C.toChain.plane st))
    {a : RetainedMarkerIndex P.toLocalChartFamily}
    (ha : cgpMarkerTag P.toLocalChartFamily P.zero a ∈ gafStageTags P.toLocalChartFamily P.zero st)
    {y : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)} (hy : y ∈ O.I)
    (hry : ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ (C.toChain.sel st y) / 16)
    {w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)} (hw : w ∈ O.zeroSet)
    (hwy : w ∈ ball y (20 * (Ξ st)⁻¹ * (S st * ρ (C.toChain.sel st y)))) :
    blockProjCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (cgpMarkerTag P.toLocalChartFamily P.zero a) w = 0 := by
  obtain ⟨hΛ, hΔ, hμ, hτ, hLΛ, -, he, -⟩ := C.toChain.std
  obtain ⟨hΞ, hS, hmo, -⟩ := C.toChain.numbers.1 st
  have hin := stage_inputs P.toLocalChartAtlas hΛ hΔ hμ hτ (by linarith) hLΛ st
    (C.toChain.sel st) (C.toChain.hsel st) hΞ hS hmo
  have hc := hρ (cgpMarkerCentre P.toLocalChartFamily a)
  refine DifferentialGeometry.MetricGeometry.CloudSmoothing.linearMap_eq_zero_on_ball O _ hin.1 (fun x hx y hy' h => (hin.2.2.2 x hx y hy' h).2)
    (τ := S st * (25 / 3 * ρ (cgpMarkerCentre P.toLocalChartFamily a)))
    (fun i hi hri => ?_) hy ?_ hw hwy
  · have hl : 25 / 3 * ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ (C.toChain.sel st i) := by
      have : S st * (25 / 3 * ρ (cgpMarkerCentre P.toLocalChartFamily a)) <
          S st * ρ (C.toChain.sel st i) := hri
      exact lt_of_mul_lt_mul_left this hS.le
    exact ⟨C.toChain.blockProj_eq_zero_of_large ha hi hl, C.plane_le_ker_block st a hi hl⟩
  · have h16 : 125 / 9 * ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ (C.toChain.sel st y) := by
      linarith
    change 5 / 3 * (S st * (25 / 3 * ρ (cgpMarkerCentre P.toLocalChartFamily a))) <
      S st * ρ (C.toChain.sel st y)
    nlinarith

theorem block_zeroSet (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) {st : Fin 3}
    {a : RetainedMarkerIndex P.toLocalChartFamily}
    (ha : cgpMarkerTag P.toLocalChartFamily P.zero a ∈ gafStageTags P.toLocalChartFamily P.zero st)
    {w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw : w ∈ (C.toChain.slot st).zeroSet) :
    ∃ y ∈ gafCloud P.toLocalChartFamily P.zero st,
      w ∈ ball y (20 * (Ξ st)⁻¹ * (S st * ρ (C.toChain.sel st y))) ∧
      (blockProjCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero a) w ≠ 0 →
        ρ (C.toChain.sel st y) ≤ 16 * ρ (cgpMarkerCentre P.toLocalChartFamily a)) := by
  cases hO : C.toChain.slot st with
  | active O =>
    rw [hO, StageSlot.zeroSet_active] at hw
    obtain ⟨y, hy, hwy⟩ := exists_selected_mem_ball O hw
    refine ⟨y, O.I_subset hy, hwy, fun hne => ?_⟩
    by_contra hlt
    exact hne (C.smallBlock_eq_zero O ha hy (by linarith [not_le.mp hlt]) hw hwy)
  | inactive h =>
    rw [hO] at hw
    exact absurd hw (Set.notMem_empty w)

theorem circle_block (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (j : P.toLocalChartFamily.circle.finite_centres.toFinset)
    {w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw : w ∈ (C.toChain.slot 0).zeroSet) :
    ∃ y ∈ gafCloud P.toLocalChartFamily P.zero 0,
      w ∈ ball y (20 * (Ξ 0)⁻¹ * (S 0 * ρ (C.toChain.sel 0 y))) ∧
      (blockProjCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inl j)) w ≠ 0 →
        ρ (C.toChain.sel 0 y) ≤ 16 * ρ j.1) :=
  C.block_zeroSet (st := 0) (a := .inl j) (Finset.mem_univ _) hw

theorem edge_block (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (j : P.toLocalChartFamily.edge.finite_centres.toFinset)
    {w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw : w ∈ (C.toChain.slot 1).zeroSet) :
    ∃ y ∈ gafCloud P.toLocalChartFamily P.zero 1,
      w ∈ ball y (20 * (Ξ 1)⁻¹ * (S 1 * ρ (C.toChain.sel 1 y))) ∧
      (blockProjCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr j))) w ≠ 0 →
        ρ (C.toChain.sel 1 y) ≤ 16 * ρ j.1) :=
  C.block_zeroSet (a := .inr (.inr j)) (by
    change cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr j)) ∈
      cgpEdgeProjectionTags P.toLocalChartFamily P.zero
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) hw

theorem slim_block (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (j : P.toLocalChartFamily.slim.finite_centres.toFinset)
    {w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw : w ∈ (C.toChain.slot 2).zeroSet) :
    ∃ y ∈ gafCloud P.toLocalChartFamily P.zero 2,
      w ∈ ball y (20 * (Ξ 2)⁻¹ * (S 2 * ρ (C.toChain.sel 2 y))) ∧
      (blockProjCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl j))) w ≠ 0 →
        ρ (C.toChain.sel 2 y) ≤ 16 * ρ j.1) :=
  C.block_zeroSet (a := .inr (.inl j)) (by
    change cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl j)) ∈
      cgpSlimProjectionTags P.toLocalChartFamily P.zero
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) hw

end StageChainWithPlanes

end DifferentialGeometry.Geometry.Collapse
