module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChain
public import DifferentialGeometry.Geometry.Collapse.Fibration.CloudManifoldMarkedPoint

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

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

def axisCoordCLM : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)

theorem axisCoordCLM_planeAxis (t : ℝ) : axisCoordCLM (planeAxis t) = t := by
  simp [axisCoordCLM, planeAxis_apply]

theorem norm_axisCoordCLM_le : ‖axisCoordCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul, axisCoordCLM]
    exact PiLp.norm_apply_le x 0

section Ratio

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

theorem gafCloudEnlarged_preimage_ratio
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) (st : Fin 3)
    (sel : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) → X)
    (hsel : ∀ x ∈ gafCloudEnlarged L Z st, cgpProjMap L Z (gafStageTags L Z st) (sel x) = x) :
    ∀ x ∈ gafCloudEnlarged L Z st, ∀ q, (gafStageQ L Z st).starProjection (cgpGlobalMap L Z q) = x →
      3 / 5 * ρ q ≤ ρ (sel x) ∧ ρ (sel x) ≤ 5 / 3 * ρ q := by
  intro x hxe q hq
  rw [gafStageQ_starProjection_globalMap] at hq
  have hsx := hsel x hxe
  fin_cases st
  · have huniv := cgpProjMap_univ L Z
    have hq' : cgpGlobalMap L Z q = x := by
      rw [← huniv]
      exact hq
    have hs' : cgpGlobalMap L Z (sel x) = x := by
      rw [← huniv]
      exact hsx
    have hr := (first_cloud_scale L Z (L' := 0) (sg := 1) zero_le_one (by norm_num)).1
    have h1 := hr q
    have h2 := hr (sel x)
    rw [hq'] at h1
    rw [hs'] at h2
    have heq : ρ q = ρ (sel x) := by linarith
    have := hρ q
    rw [← heq]
    constructor <;> linarith
  · have hx8 : x ∈ cgpProjMap L Z (cgpEdgeProjectionTags L Z) '' edgeCloudSet L 8 := hxe
    exact (edge_cloud_scale L Z hΔ hΛ hsmall).2.2.2 0 0 le_rfl le_rfl (by norm_num)
      q (sel x) (by rw [show cgpProjMap L Z (cgpEdgeProjectionTags L Z) q = x from hq]; exact hx8)
      (by rw [show cgpProjMap L Z (cgpEdgeProjectionTags L Z) (sel x) = x from hsx]; exact hx8)
      (by
        rw [show cgpProjMap L Z (cgpEdgeProjectionTags L Z) q = x from hq,
          show cgpProjMap L Z (cgpEdgeProjectionTags L Z) (sel x) = x from hsx, dist_self]
        simp)
  · have hx8 : x ∈ cgpProjMap L Z (cgpSlimProjectionTags L Z) '' slimCloudSet L 8 := hxe
    exact (slim_cloud_scale L Z hΔ hΛ hsmall).2.2.2 0 0 le_rfl le_rfl (by norm_num)
      q (sel x) (by rw [show cgpProjMap L Z (cgpSlimProjectionTags L Z) q = x from hq]; exact hx8)
      (by rw [show cgpProjMap L Z (cgpSlimProjectionTags L Z) (sel x) = x from hsx]; exact hx8)
      (by
        rw [show cgpProjMap L Z (cgpSlimProjectionTags L Z) q = x from hq,
          show cgpProjMap L Z (cgpSlimProjectionTags L Z) (sel x) = x from hsx, dist_self]
        simp)

theorem markerBlock_projMap
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) {st : Fin 3}
    {a : RetainedMarkerIndex L} (ha : cgpMarkerTag L Z a ∈ gafStageTags L Z st) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (κ : ℝ² →L[ℝ] E) (q : X) :
    (κ.comp (blockVectorCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) (cgpMarkerTag L Z a)))
        ((gafStageQ L Z st).starProjection (cgpGlobalMap L Z q)) =
      (ρ (cgpMarkerCentre L a) * cgpMarkerCutoff L a q) • κ (cgpCoord L Z (cgpMarkerTag L Z a) q) ∧
    blockMarkerCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) (cgpMarkerTag L Z a)
        ((gafStageQ L Z st).starProjection (cgpGlobalMap L Z q)) =
      ρ (cgpMarkerCentre L a) * cgpMarkerCutoff L a q := by
  have hkeep : (gafStageQ L Z st).starProjection (cgpGlobalMap L Z q) (cgpMarkerTag L Z a) =
      cgpGlobalMap L Z q (cgpMarkerTag L Z a) := by
    rw [gafStageQ_starProjection_globalMap]
    exact cgpProjMap_apply_of_mem L Z ha q
  have hb := cgpGlobalMap_markerBlock L Z a q
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.comp_apply, blockVectorCLM_apply, hkeep, ← blockVectorCLM_apply,
      hb.1, map_smul]
  · rw [blockMarkerCLM_apply, hkeep, ← blockMarkerCLM_apply, hb.2]

end Ratio

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem plane_le_ker_marker (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3) :
    ∀ x ∈ gafCloud P.toLocalChartFamily P.zero st, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st) q = x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        C.plane st x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ) := by
  fin_cases st
  · exact C.test0.2.2.2.2
  · exact C.test1.2.2.2
  · exact C.test2.2.2.2

theorem small (C : StageChain P Kj Ξ Γ S eg c cw) : Λ * (1000000 * Δ) ≤ 1 / 4 := by
  obtain ⟨hΛ, hΔ, -, -, hLΛ, -⟩ := C.std
  have h' : Λ * (1000000 * Δ) = 1000000 * Δ * Λ := by ring
  linarith

theorem vanish_of_large (C : StageChain P Kj Ξ Γ S eg c cw) {st : Fin 3}
    {a : RetainedMarkerIndex P.toLocalChartFamily}
    (ha : cgpMarkerTag P.toLocalChartFamily P.zero a ∈ gafStageTags P.toLocalChartFamily P.zero st) :
    ∀ i ∈ gafCloud P.toLocalChartFamily P.zero st,
      25 / 3 * ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ (C.sel st i) →
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) i = 0 ∧
        C.plane st i ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ) := by
  obtain ⟨hΛ, hΔ, -⟩ := C.std
  intro i hi hlarge
  have hi' := hi
  obtain ⟨q₀, -, hq₀⟩ := hi
  have hq₀' : (gafStageQ P.toLocalChartFamily P.zero st).starProjection
      (cgpGlobalMap P.toLocalChartFamily P.zero q₀) = i := by
    rw [gafStageQ_starProjection_globalMap]
    exact hq₀
  have hratio := gafCloud_preimage_ratio_two P.toLocalChartFamily P.zero hΔ hΛ C.small st
    (C.sel st) (C.hsel st) i hi' q₀ hq₀'
  have hc := hρ (cgpMarkerCentre P.toLocalChartFamily a)
  have hq₀big : ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q₀ / 5 := by linarith [hratio.2]
  refine ⟨?_, C.plane_le_ker_marker st i hi' q₀ hq₀ a hq₀big⟩
  rw [← hq₀', (markerBlock_projMap P.toLocalChartFamily P.zero ha
    (ContinuousLinearMap.id ℝ ℝ²) q₀).2]
  by_cases hz : cgpMarkerCutoff P.toLocalChartFamily a q₀ = 0
  · rw [hz, mul_zero]
  · exfalso
    have hs := cgpMarkerCutoff_scale_lip P.toLocalChartFamily hΔ hΛ C.small a q₀ hz
    linarith [hs.2]

theorem marker_eq_zero_near_zero_set (C : StageChain P Kj Ξ Γ S eg c cw) {st : Fin 3}
    (O : CloudManifold (gafStageDim st) Kj (Ξ st) (cw st) (gafCloud P.toLocalChartFamily P.zero st)
      (gafCloudEnlarged P.toLocalChartFamily P.zero st) (fun x => S st * ρ (C.sel st x))
      (C.plane st))
    {a : RetainedMarkerIndex P.toLocalChartFamily}
    (ha : cgpMarkerTag P.toLocalChartFamily P.zero a ∈ gafStageTags P.toLocalChartFamily P.zero st)
    {y : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)} (hy : y ∈ O.I)
    (hry : ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ (C.sel st y) / 16)
    {w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)} (hw : w ∈ O.zeroSet)
    (hwy : w ∈ ball y (20 * (Ξ st)⁻¹ * (S st * ρ (C.sel st y)))) :
    blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (cgpMarkerTag P.toLocalChartFamily P.zero a) w = 0 := by
  obtain ⟨hΛ, hΔ, hμ, hτ, hLΛ, -, he, -⟩ := C.std
  obtain ⟨hΞ, hS, hmo, -⟩ := C.numbers.1 st
  have hin := stage_inputs P hΛ hΔ hμ hτ (by linarith only [he]) hLΛ st (C.sel st) (C.hsel st)
    hΞ hS hmo
  have hc := hρ (cgpMarkerCentre P.toLocalChartFamily a)
  refine marker_eq_zero_on_zeroSet O _ hin.1 (fun x hx y hy' h => (hin.2.2.2 x hx y hy' h).2)
    (τ := S st * (25 / 3 * ρ (cgpMarkerCentre P.toLocalChartFamily a)))
    (fun i hi hri => C.vanish_of_large ha i hi (by
      have : S st * (25 / 3 * ρ (cgpMarkerCentre P.toLocalChartFamily a)) <
          S st * ρ (C.sel st i) := hri
      exact lt_of_mul_lt_mul_left this hS.le)) hy ?_ hw hwy
  have h16 : 125 / 9 * ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ (C.sel st y) := by
    linarith only [hry, hc]
  change 5 / 3 * (S st * (25 / 3 * ρ (cgpMarkerCentre P.toLocalChartFamily a))) <
    S st * ρ (C.sel st y)
  nlinarith only [mul_lt_mul_of_pos_left h16 hS]

theorem exists_marker_witness (C : StageChain P Kj Ξ Γ S eg c cw) {st : Fin 3}
    (O : CloudManifold (gafStageDim st) Kj (Ξ st) (cw st) (gafCloud P.toLocalChartFamily P.zero st)
      (gafCloudEnlarged P.toLocalChartFamily P.zero st) (fun x => S st * ρ (C.sel st x))
      (C.plane st))
    {a : RetainedMarkerIndex P.toLocalChartFamily}
    (ha : cgpMarkerTag P.toLocalChartFamily P.zero a ∈ gafStageTags P.toLocalChartFamily P.zero st)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (κ : ℝ² →L[ℝ] E) (hκ : ‖κ‖ ≤ 1)
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    ∀ w ∈ markedPatch O.zeroSet (κ.comp (blockVectorCLM
        (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero a)))
        (blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a))
        (ρ (cgpMarkerCentre P.toLocalChartFamily a)) ℓ,
      ∃ q ∈ gafStageEnlargement P.toLocalChartFamily P.zero st,
        899 / 1000 < cgpMarkerCutoff P.toLocalChartFamily a q ∧
        ‖κ (cgpCoord P.toLocalChartFamily P.zero (cgpMarkerTag P.toLocalChartFamily P.zero a) q)‖ <
          31 / 5 * ℓ ∧
        ‖w - (gafStageQ P.toLocalChartFamily P.zero st).starProjection
            (cgpGlobalMap P.toLocalChartFamily P.zero q)‖ <
          25 / 12 * Ξ st * S st * ρ (cgpMarkerCentre P.toLocalChartFamily a) := by
  obtain ⟨hΛ, hΔ, hμ, hτ, hLΛ, -, he, -⟩ := C.std
  obtain ⟨hΞ, hS, hmo, -⟩ := C.numbers.1 st
  have hin := stage_inputs P hΛ hΔ hμ hτ (by linarith only [he]) hLΛ st (C.sel st) (C.hsel st)
    hΞ hS hmo
  have hSg : S st ≤ Ξ st / 640 := by
    have h1 : 128 * (Ξ st)⁻¹ * S st * Ξ st ≤ 1 / 5 * Ξ st :=
      mul_le_mul_of_nonneg_right hmo hΞ.le
    have h2 : 128 * (Ξ st)⁻¹ * S st * Ξ st = 128 * S st := by
      field_simp
    linarith only [h1, h2]
  have hb := norm_blockVectorCLM_le (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
    (cgpMarkerTag P.toLocalChartFamily P.zero a)
  have hb0 := norm_nonneg (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
    (cgpMarkerTag P.toLocalChartFamily P.zero a))
  have hκ0 := norm_nonneg κ
  have hu : ‖κ.comp (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (cgpMarkerTag P.toLocalChartFamily P.zero a))‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by nlinarith only [hb, hb0, hκ, hκ0])
  exact exists_marked_witness O (fun q => (gafStageQ P.toLocalChartFamily P.zero st).starProjection
      (cgpGlobalMap P.toLocalChartFamily P.zero q))
    (gafStageEnlargement P.toLocalChartFamily P.zero st) _ hu _
    (norm_blockMarkerCLM_le (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) _)
    (fun q => κ (cgpCoord P.toLocalChartFamily P.zero (cgpMarkerTag P.toLocalChartFamily P.zero a) q))
    (cgpMarkerCutoff P.toLocalChartFamily a) (hρ _) hℓ hS hSg hρ
    (fun q => markerBlock_projMap P.toLocalChartFamily P.zero ha κ q)
    (fun q hq => by
      have hs := cgpMarkerCutoff_scale_lip P.toLocalChartFamily hΔ hΛ C.small a q hq
      linarith only [hs.2])
    (fun z hz => by
      obtain ⟨q, hq, rfl⟩ := hz
      exact ⟨q, hq, gafStageQ_starProjection_globalMap _ _ st q⟩)
    (fun z hz q _ hqz => (gafCloudEnlarged_preimage_ratio P.toLocalChartFamily P.zero hΔ hΛ
      C.small st (C.sel st) (C.hsel st) z hz q hqz).2)
    (fun x hx y hy' h => (hin.2.2.2 x hx y hy' h).2) hin.1 (C.vanish_of_large ha)

theorem circle_full (C : StageChain P Kj Ξ Γ S eg c cw)
    (O : CloudManifold (gafStageDim 0) Kj (Ξ 0) (cw 0) (gafCloud P.toLocalChartFamily P.zero 0)
      (gafCloudEnlarged P.toLocalChartFamily P.zero 0) (fun x => S 0 * ρ (C.sel 0 x)) (C.plane 0))
    (j : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    ∀ w ∈ markedPatch O.zeroSet (gafCircleVector P j) (gafCircleMarker P j) (ρ j.1) 1,
      ∃ q ∈ gafStageEnlargement P.toLocalChartFamily P.zero 0,
        q ∈ ball j.1 (200 * ρ j.1) ∧ P.circle.cutoff j.1 q = 1 ∧
        ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) q‖ < 31 / 5 ∧
        3 / 4 * ρ j.1 ≤ ρ q ∧ ρ q ≤ 5 / 4 * ρ j.1 ∧
        gafCircleVector P j (cgpGlobalMap P.toLocalChartFamily P.zero q) =
          ρ j.1 • cgpCoord P.toLocalChartFamily P.zero (.inl j) q ∧
        gafCircleMarker P j (cgpGlobalMap P.toLocalChartFamily P.zero q) = ρ j.1 ∧
        ‖w - cgpGlobalMap P.toLocalChartFamily P.zero q‖ < 25 / 12 * Ξ 0 * S 0 * ρ j.1 := by
  obtain ⟨hΛ, hΔ, -⟩ := C.std
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  intro w hw
  have hw' : w ∈ markedPatch O.zeroSet ((ContinuousLinearMap.id ℝ ℝ²).comp (blockVectorCLM
      (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (cgpMarkerTag P.toLocalChartFamily P.zero (.inl j))))
      (blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inl j)))
      (ρ (cgpMarkerCentre P.toLocalChartFamily (.inl j))) 1 := by
    rw [ContinuousLinearMap.id_comp]
    exact hw
  obtain ⟨q, hqA, hζ, hη, hmw⟩ := C.exists_marker_witness O (a := .inl j) (Finset.mem_univ _)
    (ContinuousLinearMap.id ℝ ℝ²) ContinuousLinearMap.norm_id_le le_rfl w hw'
  have hne : cgpMarkerCutoff P.toLocalChartFamily (.inl j) q ≠ 0 := by linarith only [hζ]
  have hball := cgpMarkerCutoff_ne_zero P.toLocalChartFamily hΔ0 (.inl j) q hne
  have hj : j.1 ∈ P.circle.centres := (Set.Finite.mem_toFinset _).mp j.2
  have h1 := P.circle.coord_lt_of_cutoff_ne_zero j.1 hj q hne
  have hη' : ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) q‖ < 31 / 5 := by
    have h2 := hη
    simp only [ContinuousLinearMap.id_apply, mul_one] at h2
    exact h2
  have hcut : P.circle.cutoff j.1 q = 1 :=
    P.circle.cutoff_eq_one j.1 hj q h1.1 (hη'.le.trans (by norm_num))
  have hs := cgpMarkerCutoff_scale_lip P.toLocalChartFamily hΔ hΛ C.small (.inl j) q hne
  have hb := cgpGlobalMap_markerBlock P.toLocalChartFamily P.zero (.inl j) q
  have hcut' : cgpMarkerCutoff P.toLocalChartFamily (.inl j) q = 1 := hcut
  have hF : (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
      (cgpGlobalMap P.toLocalChartFamily P.zero q) = cgpGlobalMap P.toLocalChartFamily P.zero q := by
    rw [gafStageQ_starProjection_globalMap]
    exact congrFun (cgpProjMap_univ P.toLocalChartFamily P.zero) q
  rw [hF] at hmw
  refine ⟨q, hqA, hball, hcut, hη', ?_, ?_, ?_, ?_, hmw⟩
  · have hs1 : 3 * ρ j.1 / 4 ≤ ρ q := hs.1
    linarith only [hs1]
  · have hs2 : ρ q ≤ 5 * ρ j.1 / 4 := hs.2
    linarith only [hs2]
  · change blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (cgpMarkerTag P.toLocalChartFamily P.zero (.inl j)) (cgpGlobalMap P.toLocalChartFamily P.zero q) = _
    rw [hb.1, hcut', mul_one]
    rfl
  · change blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (cgpMarkerTag P.toLocalChartFamily P.zero (.inl j)) (cgpGlobalMap P.toLocalChartFamily P.zero q) = _
    rw [hb.2, hcut', mul_one]
    rfl

theorem edge_full (C : StageChain P Kj Ξ Γ S eg c cw)
    (O : CloudManifold (gafStageDim 1) Kj (Ξ 1) (cw 1) (gafCloud P.toLocalChartFamily P.zero 1)
      (gafCloudEnlarged P.toLocalChartFamily P.zero 1) (fun x => S 1 * ρ (C.sel 1 x)) (C.plane 1))
    (j : P.edge.finite_centres.toFinset) :
    ∀ w ∈ markedPatch O.zeroSet (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
        (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ,
      ∃ q ∈ gafStageEnlargement P.toLocalChartFamily P.zero 1,
        q ∈ ball j.1 (100 * Δ * ρ j.1) ∧ cgpHeight P.toLocalChartFamily q ≤ 8 * Δ ∧
        P.edge.cutoff j.1 q = 1 ∧ |P.edge.coord j.1 q| < 31 / 5 * Δ ∧
        3 / 4 * ρ j.1 ≤ ρ q ∧ ρ q ≤ 5 / 4 * ρ j.1 ∧
        axisCoordCLM (gafEdgeVector P.toLocalChartFamily P.zero j
            ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
              (cgpGlobalMap P.toLocalChartFamily P.zero q))) = ρ j.1 * P.edge.coord j.1 q ∧
        gafEdgeMarker P.toLocalChartFamily P.zero j
            ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
              (cgpGlobalMap P.toLocalChartFamily P.zero q)) = ρ j.1 ∧
        ‖w - (gafStageQ P.toLocalChartFamily P.zero 1).starProjection
            (cgpGlobalMap P.toLocalChartFamily P.zero q)‖ < 25 / 12 * Ξ 1 * S 1 * ρ j.1 := by
  obtain ⟨hΛ, hΔ, -⟩ := C.std
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have htag : cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr j)) ∈
      gafStageTags P.toLocalChartFamily P.zero 1 := by
    change cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr j)) ∈ cgpEdgeProjectionTags P.toLocalChartFamily P.zero
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  intro w hw
  obtain ⟨q, hqA, hζ, hη, hmw⟩ := C.exists_marker_witness O (a := .inr (.inr j)) htag axisCoordCLM
    norm_axisCoordCLM_le hΔ w hw
  have hη' : |P.edge.coord j.1 q| < 31 / 5 * Δ := by
    have h := hη
    change ‖axisCoordCLM (planeAxis (P.edge.coord j.1 q))‖ < 31 / 5 * Δ at h
    rwa [axisCoordCLM_planeAxis, Real.norm_eq_abs] at h
  have hne : cgpMarkerCutoff P.toLocalChartFamily (.inr (.inr j)) q ≠ 0 := by linarith only [hζ]
  have hball := cgpMarkerCutoff_ne_zero P.toLocalChartFamily hΔ0 (.inr (.inr j)) q hne
  have hj : j.1 ∈ P.edge.centres := (Set.Finite.mem_toFinset _).mp j.2
  have ht : cgpHeight P.toLocalChartFamily q ≤ 8 * Δ := by
    obtain ⟨j', -, -, ht'⟩ := hqA
    exact ht'
  have hcut : P.edge.cutoff j.1 q = 1 :=
    P.edge.cutoff_eq_one_of_le hΔ0 hj hball (by linarith only [hη', hΔ0]) ht
  have hs := cgpMarkerCutoff_scale_lip P.toLocalChartFamily hΔ hΛ C.small
    (.inr (.inr j)) q hne
  have hb := markerBlock_projMap P.toLocalChartFamily P.zero htag axisCoordCLM q
  have hcut' : cgpMarkerCutoff P.toLocalChartFamily (.inr (.inr j)) q = 1 := hcut
  refine ⟨q, hqA, hball, ht, hcut, hη', ?_, ?_, ?_, ?_, hmw⟩
  · have hs1 : 3 * ρ j.1 / 4 ≤ ρ q := hs.1
    linarith only [hs1]
  · have hs2 : ρ q ≤ 5 * ρ j.1 / 4 := hs.2
    linarith only [hs2]
  · have h := hb.1
    rw [hcut', mul_one] at h
    change axisCoordCLM (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr j))) _) = _
    rw [← ContinuousLinearMap.comp_apply, h]
    change ρ j.1 • axisCoordCLM (planeAxis (P.edge.coord j.1 q)) = _
    rw [axisCoordCLM_planeAxis, smul_eq_mul]
  · have h := hb.2
    rw [hcut', mul_one] at h
    exact h

theorem slim_full (C : StageChain P Kj Ξ Γ S eg c cw)
    (O : CloudManifold (gafStageDim 2) Kj (Ξ 2) (cw 2) (gafCloud P.toLocalChartFamily P.zero 2)
      (gafCloudEnlarged P.toLocalChartFamily P.zero 2) (fun x => S 2 * ρ (C.sel 2 x)) (C.plane 2))
    (j : P.slim.finite_centres.toFinset) :
    ∀ w ∈ markedPatch O.zeroSet (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ),
      ∃ q ∈ gafStageEnlargement P.toLocalChartFamily P.zero 2,
        q ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧ P.slim.cutoff j.1 q = 1 ∧
        |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord q| < 31 / 5 * (10 ^ 5 * Δ) ∧
        3 / 4 * ρ j.1 ≤ ρ q ∧ ρ q ≤ 5 / 4 * ρ j.1 ∧
        axisCoordCLM (gafSlimVector P.toLocalChartFamily P.zero j
            ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection
              (cgpGlobalMap P.toLocalChartFamily P.zero q))) =
          ρ j.1 * (P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord q ∧
        gafSlimMarker P.toLocalChartFamily P.zero j
            ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection
              (cgpGlobalMap P.toLocalChartFamily P.zero q)) = ρ j.1 ∧
        ‖w - (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
            (cgpGlobalMap P.toLocalChartFamily P.zero q)‖ < 25 / 12 * Ξ 2 * S 2 * ρ j.1 := by
  obtain ⟨hΛ, hΔ, -⟩ := C.std
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have htag : cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl j)) ∈
      gafStageTags P.toLocalChartFamily P.zero 2 := by
    change cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl j)) ∈ cgpSlimProjectionTags P.toLocalChartFamily P.zero
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hℓ : (1 : ℝ) ≤ 10 ^ 5 * Δ := by nlinarith only [hΔ]
  intro w hw
  obtain ⟨q, hqA, hζ, hη, hmw⟩ := C.exists_marker_witness O (a := .inr (.inl j)) htag axisCoordCLM
    norm_axisCoordCLM_le hℓ w hw
  have hj : j.1 ∈ P.slim.centres := (Set.Finite.mem_toFinset _).mp j.2
  have hη' : |(P.slim.centre j.1 hj).coord q| < 31 / 5 * (10 ^ 5 * Δ) := by
    have h := hη
    change ‖axisCoordCLM (planeAxis ((P.slim.centre j.1 hj).coord q))‖ < 31 / 5 * (10 ^ 5 * Δ)
      at h
    rwa [axisCoordCLM_planeAxis, Real.norm_eq_abs] at h
  have hne : cgpMarkerCutoff P.toLocalChartFamily (.inr (.inl j)) q ≠ 0 := by linarith only [hζ]
  have hball := cgpMarkerCutoff_ne_zero P.toLocalChartFamily hΔ0 (.inr (.inl j)) q hne
  have hball' : q ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1) := by
    have h : q ∈ ball j.1 (1000000 * Δ * ρ j.1) := hball
    norm_num
    exact h
  have hcut : P.slim.cutoff j.1 q = 1 := by
    unfold SlimFamily.cutoff
    rw [dite_eq_left hj]
    exact (P.slim.centre j.1 hj).cutoff_eq_one_of_abs_coord_le hball' (by linarith only [hη', hΔ0])
  have hs := cgpMarkerCutoff_scale_lip P.toLocalChartFamily hΔ hΛ C.small
    (.inr (.inl j)) q hne
  have hb := markerBlock_projMap P.toLocalChartFamily P.zero htag axisCoordCLM q
  have hcut' : cgpMarkerCutoff P.toLocalChartFamily (.inr (.inl j)) q = 1 := hcut
  refine ⟨q, hqA, hball, hcut, hη', ?_, ?_, ?_, ?_, hmw⟩
  · have hs1 : 3 * ρ j.1 / 4 ≤ ρ q := hs.1
    linarith only [hs1]
  · have hs2 : ρ q ≤ 5 * ρ j.1 / 4 := hs.2
    linarith only [hs2]
  · have h := hb.1
    rw [hcut', mul_one] at h
    change axisCoordCLM (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl j))) _) = _
    rw [← ContinuousLinearMap.comp_apply, h]
    change ρ j.1 • axisCoordCLM (planeAxis ((P.slim.centre j.1 hj).coord q)) = _
    rw [axisCoordCLM_planeAxis, smul_eq_mul]
  · have h := hb.2
    rw [hcut', mul_one] at h
    exact h

end StageChain

end DifferentialGeometry.Geometry.Collapse
