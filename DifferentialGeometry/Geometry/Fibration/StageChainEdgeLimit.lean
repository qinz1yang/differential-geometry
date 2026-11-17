module

public import DifferentialGeometry.Topology.Maps.CompactRelativeRemoval
public import DifferentialGeometry.Geometry.Fibration.EdgeHeightFactors
public import DifferentialGeometry.Geometry.Fibration.EdgeWitnessSubsequence
public import DifferentialGeometry.Topology.Sequences.Subsequence
public import DifferentialGeometry.Geometry.Fibration.StageChainEdpBlocks
public import DifferentialGeometry.Topology.Compactness.FiniteWitness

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

theorem edgeTransition_half_eq_three_quarters : edgeTransition (1 / 2) = 3 / 4 := by
  rw [edgeTransition, CutoffProfile.value, CutoffProfile.stem,
    show (1 : ℝ) + 1 / 2 - 1 = 1 / 2 by norm_num,
    DifferentialGeometry.Analysis.smoothTransition_half]
  norm_num

theorem edgeSumRamp_ge {x : ℝ} (hx : 3 / 4 ≤ x) :
    3 / 4 ≤ cfsRamp edgeTransition (1 / 2) 1 x := by
  rw [cfsRamp, ← edgeTransition_half_eq_three_quarters]
  apply edgeTransition_monotone
  rw [le_div_iff₀ (by norm_num)]
  linarith

theorem tangential_numbers {Δ k ζ η : ℝ} (hΔ : 1 ≤ Δ) (hk : k ≤ 10001 / 5120000)
    (hζ : 1 - k < ζ) (hζη : ζ * |η| < 4 * Δ + k) : |η| < 401 / 100 * Δ := by
  by_contra hcon
  push Not at hcon
  have h1 : (1 - k) * (401 / 100 * Δ) ≤ ζ * |η| :=
    mul_le_mul hζ.le hcon (by positivity) (by linarith)
  nlinarith

theorem height_low_numbers {Δ r F A s c₀ c₂ : ℝ} (hΔ : 1 ≤ Δ) (hr : 0 < r)
    (hc₀ : c₀ ≤ 1 / 512) (hc₂ : c₂ ≤ 1 / 512) (hA : F - c₂ * r < A) (hAs : A ≤ 4 * Δ * s)
    (hs : s < (1 + c₀) * r) : F < 401 / 100 * Δ * r := by
  have h1 : 4 * Δ * s ≤ 4 * Δ * ((1 + c₀) * r) :=
    mul_le_mul_of_nonneg_left hs.le (by positivity)
  have h2 : c₀ * r ≤ 1 / 512 * r := mul_le_mul_of_nonneg_right hc₀ hr.le
  have h3 : c₂ * r ≤ 1 / 512 * r := mul_le_mul_of_nonneg_right hc₂ hr.le
  have h4 : r ≤ Δ * r := by nlinarith
  have h5 : Δ * (c₀ * r) ≤ Δ * (1 / 512 * r) := mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith

theorem height_high_numbers {Δ r F A s c₀ c₂ z : ℝ} (hΔ : 1 ≤ Δ) (hr : 0 < r)
    (hc₀ : c₀ ≤ 1 / 512) (hc₂ : c₂ ≤ 1 / 512) (hz : (1 - 10001 / 5120000) * (3 / 4) ≤ z)
    (hF : 8 * Δ * r < F) (hA : z * F - c₂ * r < A) (hAs : A ≤ 4 * Δ * s)
    (hs : s < (1 + c₀) * r) : False := by
  have h1 : 4 * Δ * s ≤ 4 * Δ * ((1 + c₀) * r) :=
    mul_le_mul_of_nonneg_left hs.le (by positivity)
  have h2 : c₀ * r ≤ 1 / 512 * r := mul_le_mul_of_nonneg_right hc₀ hr.le
  have h3 : c₂ * r ≤ 1 / 512 * r := mul_le_mul_of_nonneg_right hc₂ hr.le
  have h4 : r ≤ Δ * r := by nlinarith
  have h5 : Δ * (c₀ * r) ≤ Δ * (1 / 512 * r) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h6 : (1 - 10001 / 5120000) * (3 / 4) * (8 * Δ * r) ≤ z * F :=
    mul_le_mul hz hF.le (by positivity) (by linarith)
  nlinarith

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem isClosed_vertical (C : StageChain P Kj Ξ Γ S eg c cw) :
    IsClosed ({p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p ≤ 4 * Δ}) := by
  have hT := C.contMDiff_height_scale_and_normalized_coordinates.2.2.2.1.continuous
  refine IsClosed.union (isClosed_le (continuous_cgpHeight P.toLocalChartFamily)
    continuous_const) ?_
  have heq : {p | 0 < C.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p ≤ 4 * Δ} = {p |
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p ≤ 4 * Δ} := by
    ext p
    exact ⟨fun h => h.2, fun h => ⟨(C.scale_pos p).2, h⟩⟩
  rw [heq]
  exact isClosed_le hT continuous_const

theorem exact_marker_original (C : StageChain P Kj Ξ Γ S eg c cw)
    (j : P.edge.finite_centres.toFinset) {q : X}
    (hv : blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E q) = ρ j.1)
    (hu : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E q)‖ ≤ 4 * Δ * ρ j.1) :
    q ∈ ball j.1 (100 * Δ * ρ j.1) ∧ 1 - 10001 / 5120000 < P.edge.cutoff j.1 q ∧
      P.edge.cutoff j.1 q * |P.edge.coord j.1 q| < 4 * Δ + 10001 / 5120000 := by
  obtain ⟨hΛ, hΔ, -, -, hLΛ, -⟩ := C.conditions.std
  have hΔ0 : 0 < Δ := by linarith
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hc2, -⟩ := C.conditions.numbers
  have hc2pos : 0 < c 2 := by
    obtain ⟨h0, h1, h2⟩ := C.accuracy_order
    linarith
  have hrj := hρ j.1
  have hζI := cgpEdgeCutoff_mem_Icc P.toLocalChartFamily hΔ0 j.1 q
  have hζ0 : P.edge.cutoff j.1 q ≠ 0 := by
    intro h0
    have h := C.prefix_am0.2.2 (.inr (.inr j)) q h0
    change |blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E q)| ≤ ρ j.1 / 32 at h
    rw [hv, abs_of_pos hrj] at h
    linarith
  have hball : q ∈ ball j.1 (100 * Δ * ρ j.1) :=
    cgpMarkerCutoff_ne_zero P.toLocalChartFamily hΔ0 (.inr (.inr j)) q hζ0
  have hρq : ρ q ≤ (1 + 1 / 10000) * ρ j.1 := by
    have h1 := (abs_le.mp (scale_ratio_ball P hΛ hball)).2
    have h2 : 100 * Δ * Λ ≤ 1 / 10000 := by nlinarith
    have h4 : ρ q / ρ j.1 ≤ 1 + 1 / 10000 := by linarith
    rwa [div_le_iff₀ hrj] at h4
  have hk : c 2 * ρ q ≤ 10001 / 5120000 * ρ j.1 := by
    have h1 := mul_le_mul_of_nonneg_left hρq hc2pos.le
    have h2 : c 2 * ((1 + 1 / 10000) * ρ j.1) ≤ 1 / 512 * ((1 + 1 / 10000) * ρ j.1) :=
      mul_le_mul_of_nonneg_right hc2 (by positivity)
    linarith
  have herr := C.stage_error_lt.2.2 q
  have herr' : ‖C.E q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ <
      10001 / 5120000 * ρ j.1 := lt_of_lt_of_le herr hk
  have hblk := cgpGlobalMap_edgeBlock P.toLocalChartFamily P.zero j q
  have hm0 : blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (cgpGlobalMap P.toLocalChartFamily P.zero q) =
        ρ j.1 * P.edge.cutoff j.1 q := by
    rw [blockMarkerCLM_apply]
    exact hblk.2
  have hv0 : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (cgpGlobalMap P.toLocalChartFamily P.zero q)‖ =
        ρ j.1 * (P.edge.cutoff j.1 q * |P.edge.coord j.1 q|) := by
    rw [blockVectorCLM_apply]
    change ‖(cgpGlobalMap P.toLocalChartFamily P.zero q
      (cgpEdgeBlockTag P.toLocalChartFamily P.zero j)).fst‖ = _
    rw [hblk.1, norm_smul, norm_planeAxis, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hrj.le hζI.1), mul_assoc]
  have hmd : |blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E q) - blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily
        P.zero => ℝ²) (.inr (.inr (.inl j))) (cgpGlobalMap P.toLocalChartFamily P.zero q)| ≤
      ‖C.E q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ := by
    rw [← map_sub, ← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (by simpa using mul_le_mul_of_nonneg_right (norm_blockMarkerCLM_le _) (norm_nonneg _))
  have hvd : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E q) - blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily
        P.zero => ℝ²) (.inr (.inr (.inl j))) (cgpGlobalMap P.toLocalChartFamily P.zero q)‖ ≤
      ‖C.E q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ := by
    rw [← map_sub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (by simpa using mul_le_mul_of_nonneg_right (norm_blockVectorCLM_le _) (norm_nonneg _))
  refine ⟨hball, ?_, ?_⟩
  · rw [hv, hm0] at hmd
    have h1 := (abs_lt.mp (lt_of_le_of_lt hmd herr')).2
    have h2 : ρ j.1 * (1 - 10001 / 5120000) < ρ j.1 * P.edge.cutoff j.1 q := by linarith
    exact lt_of_mul_lt_mul_left h2 hrj.le
  · have htri := norm_le_insert' (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero =>
      ℝ²) (.inr (.inr (.inl j))) (cgpGlobalMap P.toLocalChartFamily P.zero q))
      (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl j))) (C.E q))
    rw [hv0, norm_sub_rev] at htri
    have h2 : ρ j.1 * (P.edge.cutoff j.1 q * |P.edge.coord j.1 q|) <
        ρ j.1 * (4 * Δ + 10001 / 5120000) := by linarith
    exact lt_of_mul_lt_mul_left h2 hrj.le

theorem vertical_height (C : StageChain P Kj Ξ Γ S eg c cw)
    (j : P.edge.finite_centres.toFinset) {q : X} (hball : q ∈ ball j.1 (100 * Δ * ρ j.1))
    (hη8 : |P.edge.coord j.1 q| < 8 * Δ) (hζk : 1 - 10001 / 5120000 < P.edge.cutoff j.1 q)
    (hV : q ∈ {p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p ≤ 4 * Δ}) :
    P.edge.smoothing q / ρ q < 401 / 100 * Δ := by
  obtain ⟨-, hΔ, -⟩ := C.conditions.std
  have hΔ0 : 0 < Δ := by linarith
  obtain ⟨-, -, hc0, -, -, -, -, -, -, -, -, -, hc2, -⟩ := C.conditions.numbers
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hrq := hρ q
  rcases hV with ht | ⟨hs, hT⟩
  · have ht' : P.edge.smoothing q / ρ q ≤ 7 / 20 * Δ := ht
    linarith
  by_cases ht35 : P.edge.smoothing q / ρ q ≤ 7 / 20 * Δ
  · linarith
  push Not at ht35
  have hA := (abs_lt.mp (C.heightAxis_value q).1).1
  have hsρ : C.scale q < (1 + c 0) * ρ q := by
    have := (abs_lt.mp (C.scale_pos q).1).2
    linarith
  have hAs : EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero
      (C.E q)) ≤ 4 * Δ * C.scale q := by
    rwa [div_le_iff₀ hs] at hT
  by_cases ht8 : P.edge.smoothing q / ρ q ≤ 8 * Δ
  · have hz := edgeMarker_eq_one P hΔ0 hj hball hη8 (by linarith) ht8
    rw [hz, one_mul] at hA
    rw [div_lt_iff₀ hrq]
    exact height_low_numbers hΔ hrq hc0 hc2 (by linarith) hAs hsρ
  · exfalso
    push Not at ht8
    have hu3 : 3 / 10 ≤ cgpHeight P.toLocalChartFamily q / Δ := by
      rw [le_div_iff₀ hΔ0]
      change 3 / 10 * Δ ≤ P.edge.smoothing q / ρ q
      linarith
    have hid := edge_identity P.toLocalChartFamily hj hball hη8 hΔ0
    have hsum : 3 / 4 ≤ cgpEdgeSum P.toLocalChartFamily q := by
      have h := le_cgpEdgeSum P.toLocalChartFamily hΔ0 j q
      linarith
    have hz : cgpEdgeMarker P.toLocalChartFamily q = P.edge.cutoff j.1 q *
        cfsRamp edgeTransition (1 / 2) 1 (cgpEdgeSum P.toLocalChartFamily q) := by
      rw [cgpEdgeMarker, cgpEdgeH_eq_of_le hu3, hid]
    have hzlo : (1 - 10001 / 5120000) * (3 / 4) ≤ cgpEdgeMarker P.toLocalChartFamily q := by
      rw [hz]
      exact mul_le_mul hζk.le (edgeSumRamp_ge hsum) (by norm_num) (by linarith)
    have hP8 : 8 * Δ * ρ q < P.edge.smoothing q := by
      rwa [lt_div_iff₀ hrq] at ht8
    exact height_high_numbers hΔ hrq hc0 hc2 hzlo hP8 (by linarith) hAs hsρ

theorem limit_point (C : StageChain P Kj Ξ Γ S eg c cw)
    (j : P.edge.finite_centres.toFinset) {q : X}
    (hv : blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E q) = ρ j.1)
    (hu : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E q)‖ ≤ 4 * Δ * ρ j.1)
    (hV : q ∈ {p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p ≤ 4 * Δ}) :
    q ∈ ball j.1 (100 * Δ * ρ j.1) ∧ |P.edge.coord j.1 q| < 401 / 100 * Δ ∧
      P.edge.smoothing q / ρ q < 401 / 100 * Δ ∧ P.edge.cutoff j.1 q = 1 := by
  obtain ⟨-, hΔ, -⟩ := C.conditions.std
  have hΔ0 : 0 < Δ := by linarith
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  obtain ⟨hball, hζk, hζη⟩ := C.exact_marker_original j hv hu
  have hη := tangential_numbers hΔ le_rfl hζk hζη
  have hη8 : |P.edge.coord j.1 q| < 8 * Δ := by linarith
  have ht := C.vertical_height j hball hη8 hζk hV
  exact ⟨hball, hη, ht, edge_cutoff_eq_one P hΔ0 hj hball hη8 (by linarith)⟩

theorem continuous_edgeMarker (C : StageChain P Kj Ξ Γ S eg c cw)
    (j : P.edge.finite_centres.toFinset) :
    Continuous fun p => blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E p) :=
  (blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
    (.inr (.inr (.inl j)))).continuous.comp C.stage_smooth.2.2.continuous

theorem continuous_edgeVector (C : StageChain P Kj Ξ Γ S eg c cw)
    (j : P.edge.finite_centres.toFinset) :
    Continuous fun p => ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E p)‖ :=
  ((blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
    (.inr (.inr (.inl j)))).continuous.comp C.stage_smooth.2.2.continuous).norm

theorem tendsto_marker_eq_radius (C : StageChain P Kj Ξ Γ S eg c cw)
    (j : P.edge.finite_centres.toFinset) {qs : ℕ → X} {q : X} (hq : Tendsto qs atTop (𝓝 q))
    (hv : ∀ n, blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E (qs n)) = ρ j.1)
    (hu : ∀ n, ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E (qs n))‖ < 4 * Δ * ρ j.1)
    (hV : ∀ n, qs n ∈ {p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p ≤ 4 * Δ}) :
    blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl j))) (C.E q) = ρ j.1 ∧
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl j))) (C.E q)‖ ≤ 4 * Δ * ρ j.1 ∧
      q ∈ {p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
          C.scale p ≤ 4 * Δ} ∧
      q ∈ ball j.1 (100 * Δ * ρ j.1) ∧ |P.edge.coord j.1 q| < 401 / 100 * Δ ∧
      P.edge.smoothing q / ρ q < 401 / 100 * Δ ∧ P.edge.cutoff j.1 q = 1 := by
  have hcl : IsClosed ({p | blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl j))) (C.E p) = ρ j.1} ∩
      {p | ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl j))) (C.E p)‖ ≤ 4 * Δ * ρ j.1} ∩
      ({p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
          C.scale p ≤ 4 * Δ})) :=
    ((isClosed_eq (C.continuous_edgeMarker j) continuous_const).inter
      (isClosed_le (C.continuous_edgeVector j) continuous_const)).inter
      C.isClosed_vertical
  obtain ⟨⟨h1, h2⟩, h3⟩ := hcl.mem_of_tendsto hq
    (Eventually.of_forall fun n => ⟨⟨hv n, (hu n).le⟩, hV n⟩)
  exact ⟨h1, h2, h3, C.limit_point j h1 h2 h3⟩

theorem limit_witness (C : StageChain P Kj Ξ Γ S eg c cw) {qs : ℕ → X} {q : X}
    (hq : Tendsto qs atTop (𝓝 q)) (w : ℕ → P.edge.finite_centres.toFinset)
    (hv : ∀ n, blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl (w n)))) (C.E (qs n)) = ρ (w n).1)
    (hu : ∀ n, ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl (w n)))) (C.E (qs n))‖ < 4 * Δ * ρ (w n).1)
    (hV : ∀ n, qs n ∈ {p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p ≤ 4 * Δ}) :
    ∃ j : P.edge.finite_centres.toFinset,
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl j))) (C.E q) = ρ j.1 ∧
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl j))) (C.E q)‖ ≤ 4 * Δ * ρ j.1 ∧
      q ∈ {p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
          C.scale p ≤ 4 * Δ} ∧
      q ∈ ball j.1 (100 * Δ * ρ j.1) ∧ |P.edge.coord j.1 q| < 401 / 100 * Δ ∧
      P.edge.smoothing q / ρ q < 401 / 100 * Δ ∧ P.edge.cutoff j.1 q = 1 := by
  obtain ⟨j, -, φ, hφ, hφj⟩ := DifferentialGeometry.Topology.Sequences.exists_strict_mono_eq_of_mem_finite Set.finite_univ
    (w := w) (fun n => Set.mem_univ (w n))
  refine ⟨j, C.tendsto_marker_eq_radius j (hq.comp hφ.tendsto_atTop) (fun n => ?_) (fun n => ?_)
    (fun n => hV (φ n))⟩
  · have h := hv (φ n)
    rw [hφj n] at h
    exact h
  · have h := hu (φ n)
    rw [hφj n] at h
    exact h

theorem isCompact (C : StageChain P Kj Ξ Γ S eg c cw) {M₂ Sx : Set X}
    (hM₂ : IsClosed M₂)
    (hSK : Sx ⊆ M₂ ∩ ({p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p ≤ 4 * Δ}))
    (hwit : ∀ x ∈ Sx, ∃ j : P.edge.finite_centres.toFinset,
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl j))) (C.E x) = ρ j.1 ∧
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl j))) (C.E x)‖ < 4 * Δ * ρ j.1)
    (hrepl : ∀ x ∈ M₂ ∩ ({p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p ≤ 4 * Δ}), ∀ j ∈ P.edge.centres, x ∈ ball j (100 * Δ * ρ j) →
      |P.edge.coord j x| ≤ 401 / 100 * Δ → P.edge.smoothing x / ρ x ≤ 401 / 100 * Δ → x ∈ Sx) :
    IsCompact Sx := by
  refine DifferentialGeometry.Topology.isCompact_of_finite_strict_witness (ι := P.edge.finite_centres.toFinset)
    (hM₂.inter C.isClosed_vertical) hSK
    (fun j x => blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E x))
    (fun j x => ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E x)‖)
    C.continuous_edgeMarker C.continuous_edgeVector (fun j => ρ j.1)
    (fun j => 4 * Δ * ρ j.1) (fun x hx => ?_) (fun x hx j h1 h2 => ?_)
  · obtain ⟨j, h1, h2⟩ := hwit x hx
    exact ⟨j, h1, by rwa [abs_norm]⟩
  · rw [abs_norm] at h2
    obtain ⟨hb, hη, ht, -⟩ := C.limit_point j h1 h2 hx.2
    exact hrepl x hx j.1 ((Set.Finite.mem_toFinset _).mp j.2) hb hη.le ht.le

end StageChain

end DifferentialGeometry.Geometry.Collapse
