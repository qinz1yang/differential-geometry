module

public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeBase

@[expose] public section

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem ratio_numbers {Δ k ζ η a u : ℝ} (hΔ : 2 ≤ Δ)
    (hk : k ≤ 10001 / 5120000) (ha : 9 / 10 < a) (hav : a < ζ + k) (hu : u < 4 * Δ * a)
    (hζη : ζ * |η| < u + k) : 898 / 1000 < ζ ∧ |η| < 401 / 100 * Δ := by
  have hζ : 898 / 1000 < ζ := by linarith only [ha, hav, hk]
  refine ⟨hζ, ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 : ζ * (401 / 100 * Δ) ≤ ζ * |η| := mul_le_mul_of_nonneg_left hcon (by linarith only [hζ])
  have h2 : 4 * Δ * a < 4 * Δ * (ζ + k) := mul_lt_mul_of_pos_left hav (by linarith only [hΔ])
  have h3 : 898 / 1000 * Δ < ζ * Δ := mul_lt_mul_of_pos_right hζ (by linarith only [hΔ])
  have h4 : k * Δ ≤ 10001 / 5120000 * Δ := mul_le_mul_of_nonneg_right hk (by linarith only [hΔ])
  linarith only [h1, h2, h3, h4, hζη, hu, hk, hΔ]

private theorem clm_error_bounds_FDC {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →L[ℝ] F) (hf : ‖f‖ ≤ 1) (x y : E) :
    ‖f x - f y‖ ≤ ‖x - y‖ ∧ ‖f y‖ ≤ ‖f x‖ + ‖x - y‖ := by
  have hsub : ‖f x - f y‖ ≤ ‖x - y‖ := by
    rw [← map_sub]
    exact (f.le_opNorm (x - y)).trans
      ((mul_le_mul_of_nonneg_right hf (norm_nonneg (x - y))).trans_eq (one_mul _))
  refine ⟨hsub, ?_⟩
  have htri := norm_le_insert' (f y) (f x)
  rw [norm_sub_rev] at htri
  linarith only [htri, hsub]

private theorem fdc02_ratio_scaled_numbers_FDC {Δ r ζ η v U err : ℝ}
    (hΔ : 2 ≤ Δ) (hr : 0 < r) (hk : err ≤ 10001 / 5120000 * r)
    (hv : 9 / 10 * r < v) (hu : U < 4 * Δ * v)
    (hm : |v - r * ζ| < err) (hU : r * (ζ * |η|) < U + err) :
    898 / 1000 < ζ ∧ |η| < 401 / 100 * Δ := by
  have hav : v / r < ζ + 10001 / 5120000 := by
    rw [div_lt_iff₀ hr]
    have hmarker := (abs_lt.mp hm).2
    linarith only [hmarker, hk]
  have ha : 9 / 10 < v / r := by
    rwa [lt_div_iff₀ hr]
  have hu' : U / r < 4 * Δ * (v / r) := by
    simpa only [mul_div_assoc] using div_lt_div_of_pos_right hu hr
  have hζη : ζ * |η| < U / r + 10001 / 5120000 := by
    have hcancel : r * (U / r) = U := by field_simp [ne_of_gt hr]
    have h2 : r * (ζ * |η|) < r * (U / r + 10001 / 5120000) := by
      linarith only [hU, hk, hcancel]
    exact lt_of_mul_lt_mul_left h2 hr.le
  exact ratio_numbers hΔ le_rfl ha hav hu' hζη

theorem height_high_numbers_weak {Δ r F A s c₀ c₂ z : ℝ} (hΔ : 1 ≤ Δ) (hr : 0 < r)
    (hc₀ : c₀ ≤ 1 / 512) (hc₂ : c₂ ≤ 1 / 512) (hz : 6 / 10 ≤ z)
    (hF : 8 * Δ * r < F) (hA : z * F - c₂ * r < A) (hAs : A ≤ 4 * Δ * s)
    (hs : s < (1 + c₀) * r) : False := by
  have h1 : 4 * Δ * s ≤ 4 * Δ * ((1 + c₀) * r) :=
    mul_le_mul_of_nonneg_left hs.le (by positivity)
  have h2 : c₀ * r ≤ 1 / 512 * r := mul_le_mul_of_nonneg_right hc₀ hr.le
  have h3 : c₂ * r ≤ 1 / 512 * r := mul_le_mul_of_nonneg_right hc₂ hr.le
  have h4 : r ≤ Δ * r := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hΔ hr.le
  have h5 : Δ * (c₀ * r) ≤ Δ * (1 / 512 * r) := mul_le_mul_of_nonneg_left h2 (by linarith only [hΔ])
  have h6 : 6 / 10 * (8 * Δ * r) ≤ z * F := mul_le_mul hz hF.le (by positivity) (by linarith only [hz])
  linarith only [h1, h3, h4, h5, h6, hA, hAs, hr]

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem ratio_original (C : StageChain P Kj Ξ Γ S eg c cw) (hΔ : 2 ≤ Δ)
    (j : P.edge.finite_centres.toFinset) {q : X}
    (hv : 9 / 10 * ρ j.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E q))
    (hu : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E q)‖ < 4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex
        P.toLocalChartFamily P.zero => ℝ²) (.inr (.inr (.inl j))) (C.E q)) :
    q ∈ ball j.1 (100 * Δ * ρ j.1) ∧ 898 / 1000 < P.edge.cutoff j.1 q ∧
      |P.edge.coord j.1 q| < 401 / 100 * Δ := by
  have hstd := by rcases C with ⟨std, _, _, _, _, _, _, _, _⟩; exact std
  obtain ⟨hΛ, -, -, -, hLΛ, -⟩ := hstd
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hnum := by rcases C with ⟨_, numbers, _, _, _, _, _, _, _⟩; exact numbers
  have hc2 : c 2 ≤ 1 / 512 := hnum.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hc2pos : 0 < c 2 := by
    obtain ⟨h0, h1, h2⟩ := C.accuracy_order
    linarith only [h0, h1, h2]
  have hrj := hρ j.1
  have hζI := cgpEdgeCutoff_mem_Icc P.toLocalChartFamily hΔ0 j.1 q
  have hζ0 : P.edge.cutoff j.1 q ≠ 0 := by
    intro h0
    have h := C.prefix_am0.2.2 (.inr (.inr j)) q h0
    change |blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E q)| ≤ ρ j.1 / 32 at h
    have hmarker := (abs_le.mp h).2
    linarith only [hmarker, hv, hrj]
  have hball : q ∈ ball j.1 (100 * Δ * ρ j.1) :=
    cgpMarkerCutoff_ne_zero P.toLocalChartFamily hΔ0 (.inr (.inr j)) q hζ0
  have hρq : ρ q ≤ (1 + 1 / 10000) * ρ j.1 := by
    have h1 := (abs_le.mp (scale_ratio_ball P hΛ hball)).2
    have h2 : 100 * Δ * Λ ≤ 1 / 10000 := by linarith only [hLΛ]
    have h4 : ρ q / ρ j.1 ≤ 1 + 1 / 10000 := by linarith only [h1, h2]
    rwa [div_le_iff₀ hrj] at h4
  have hk : c 2 * ρ q ≤ 10001 / 5120000 * ρ j.1 := by
    have h1 := mul_le_mul_of_nonneg_left hρq hc2pos.le
    have h2 : c 2 * ((1 + 1 / 10000) * ρ j.1) ≤ 1 / 512 * ((1 + 1 / 10000) * ρ j.1) :=
      mul_le_mul_of_nonneg_right hc2 (by positivity)
    linarith only [h1, h2]
  have herr := C.stage_error_lt.2.2 q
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
  have hmd := (clm_error_bounds_FDC
    (blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j)))) (norm_blockMarkerCLM_le _) (C.E q)
    (cgpGlobalMap P.toLocalChartFamily P.zero q)).1
  rw [Real.norm_eq_abs, hm0] at hmd
  have hvd := (clm_error_bounds_FDC
    (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j)))) (norm_blockVectorCLM_le _) (C.E q)
    (cgpGlobalMap P.toLocalChartFamily P.zero q)).2
  rw [hv0] at hvd
  have hvector := lt_of_le_of_lt hvd (add_lt_add_right herr _)
  obtain ⟨h1, h2⟩ := fdc02_ratio_scaled_numbers_FDC hΔ hrj hk hv hu
    (lt_of_le_of_lt hmd herr) hvector
  exact ⟨hball, h1, h2⟩

theorem ratio_height (C : StageChain P Kj Ξ Γ S eg c cw)
    (j : P.edge.finite_centres.toFinset) {q : X} (hball : q ∈ ball j.1 (100 * Δ * ρ j.1))
    (hη8 : |P.edge.coord j.1 q| < 8 * Δ) (hζk : 898 / 1000 < P.edge.cutoff j.1 q)
    (hV : q ∈ {p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p ≤ 4 * Δ}) :
    P.edge.smoothing q / ρ q < 401 / 100 * Δ := by
  have hstd := by rcases C with ⟨std, _, _, _, _, _, _, _, _⟩; exact std
  obtain ⟨-, hΔ, -⟩ := hstd
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hnum := by rcases C with ⟨_, numbers, _, _, _, _, _, _, _⟩; exact numbers
  have hc0 : c 0 ≤ 1 / 512 := hnum.2.2.1
  have hc2 : c 2 ≤ 1 / 512 := hnum.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hrq := hρ q
  rcases hV with ht | ⟨hs, hT⟩
  · have ht' : P.edge.smoothing q / ρ q ≤ 7 / 20 * Δ := ht
    linarith only [ht', hΔ]
  by_cases ht35 : P.edge.smoothing q / ρ q ≤ 7 / 20 * Δ
  · linarith only [ht35, hΔ]
  push Not at ht35
  have hA := (abs_lt.mp (C.heightAxis_value q).1).1
  have hsρ : C.scale q < (1 + c 0) * ρ q := by
    have hscale := (abs_lt.mp (C.scale_pos q).1).2
    linarith only [hscale]
  have hAs : EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero
      (C.E q)) ≤ 4 * Δ * C.scale q := by
    rwa [div_le_iff₀ hs] at hT
  by_cases ht8 : P.edge.smoothing q / ρ q ≤ 8 * Δ
  · have hz := edgeMarker_eq_one P hΔ0 hj hball hη8 (by linarith only [ht35, hΔ]) ht8
    rw [hz, one_mul] at hA
    rw [div_lt_iff₀ hrq]
    exact height_low_numbers hΔ hrq hc0 hc2 (by linarith only [hA]) hAs hsρ
  · exfalso
    push Not at ht8
    have hu3 : 3 / 10 ≤ cgpHeight P.toLocalChartFamily q / Δ := by
      rw [le_div_iff₀ hΔ0]
      change 3 / 10 * Δ ≤ P.edge.smoothing q / ρ q
      linarith only [ht8, hΔ]
    have hid := edge_identity P.toLocalChartFamily hj hball hη8 hΔ0
    have hsum : 3 / 4 ≤ cgpEdgeSum P.toLocalChartFamily q := by
      have h := le_cgpEdgeSum P.toLocalChartFamily hΔ0 j q
      linarith only [h, hζk]
    have hz : cgpEdgeMarker P.toLocalChartFamily q = P.edge.cutoff j.1 q *
        cfsRamp edgeTransition (1 / 2) 1 (cgpEdgeSum P.toLocalChartFamily q) := by
      rw [cgpEdgeMarker, cgpEdgeH_eq_of_le hu3, hid]
    have hzlo : 6 / 10 ≤ cgpEdgeMarker P.toLocalChartFamily q := by
      rw [hz]
      have h := mul_le_mul hζk.le (edgeSumRamp_ge hsum) (by norm_num) (by linarith only [hζk])
      linarith only [h]
    have hP8 : 8 * Δ * ρ q < P.edge.smoothing q := by
      rwa [lt_div_iff₀ hrq] at ht8
    exact height_high_numbers_weak hΔ hrq hc0 hc2 hzlo hP8 (by linarith only [hA]) hAs hsρ

theorem ratio_localization (C : StageChain P Kj Ξ Γ S eg c cw) (hΔ : 2 ≤ Δ)
    (j : P.edge.finite_centres.toFinset) {q : X}
    (hv : 9 / 10 * ρ j.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E q))
    (hu : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E q)‖ < 4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex
        P.toLocalChartFamily P.zero => ℝ²) (.inr (.inr (.inl j))) (C.E q))
    (hV : q ∈ {p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p ≤ 4 * Δ}) :
    q ∈ ball j.1 (100 * Δ * ρ j.1) ∧ |P.edge.coord j.1 q| < 401 / 100 * Δ ∧
      P.edge.smoothing q / ρ q < 401 / 100 * Δ ∧ P.edge.cutoff j.1 q = 1 := by
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have h := C.ratio_original hΔ j hv hu
  have hη8 : |P.edge.coord j.1 q| < 8 * Δ := by linarith only [h.2.2, hΔ]
  have ht := C.ratio_height j h.1 hη8 h.2.1 hV
  exact ⟨h.1, h.2.2, ht, edge_cutoff_eq_one P hΔ0 hj h.1 hη8 (by linarith only [ht, hΔ])⟩

theorem stageTwo_ratio_localization (C : StageChain P Kj Ξ Γ S eg c cw) (hΔ : 2 ≤ Δ)
    (j : P.edge.finite_centres.toFinset) {q : X}
    (hv : 9 / 10 * ρ j.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.E q)))
    (hu : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
        (C.E q))‖ <
      4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl j))) ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
          (C.E q)))
    (hV : q ∈ {p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p ≤ 4 * Δ}) :
    q ∈ ball j.1 (100 * Δ * ρ j.1) ∧ |P.edge.coord j.1 q| < 401 / 100 * Δ ∧
      P.edge.smoothing q / ρ q < 401 / 100 * Δ ∧ P.edge.cutoff j.1 q = 1 := by
  rw [gafStageQ_edgeMarker] at hv hu
  rw [gafStageQ_edgeVector] at hu
  exact C.ratio_localization hΔ j hv hu hV

theorem edgePiece_eq_witnessed (C : StageChain P Kj Ξ Γ S eg c cw) (hΔ : 2 ≤ Δ)
    (M₂ : Set X)
    (hrep : ∀ x ∈ M₂, x ∈ {p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p ≤ 4 * Δ} → ∀ i : P.edge.finite_centres.toFinset,
      x ∈ ball i.1 (100 * Δ * ρ i.1) → |P.edge.coord i.1 x| ≤ 401 / 100 * Δ →
      P.edge.smoothing x / ρ x ≤ 401 / 100 * Δ → ∃ k : P.edge.finite_centres.toFinset,
        blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl k))) (C.E x) = ρ k.1 ∧
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl k))) (C.E x)‖ < 4 * Δ * ρ k.1) :
    M₂ ∩ ({x | (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.E x) ∈
        C.finalBase 1 ∧ ∃ k : P.edge.finite_centres.toFinset,
          9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
            (.inr (.inr (.inl k))) ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
              (C.E x)) ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
            (.inr (.inr (.inl k))) ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
              (C.E x))‖ <
            4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
              (.inr (.inr (.inl k))) ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
                (C.E x))} ∩
      ({p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
          C.scale p ≤ 4 * Δ})) =
    M₂ ∩ ({p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
          C.scale p ≤ 4 * Δ}) ∩
      {x | ∃ k : P.edge.finite_centres.toFinset,
        blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl k))) (C.E x) = ρ k.1 ∧
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl k))) (C.E x)‖ < 4 * Δ * ρ k.1} := by
  ext x
  constructor
  · intro hx
    have hxM := hx.1
    have hxV := hx.2.2
    obtain ⟨i, hvi, hui⟩ := hx.2.1.2
    have hloc := C.stageTwo_ratio_localization hΔ i hvi hui hxV
    exact ⟨⟨hxM, hxV⟩, hrep x hxM hxV i hloc.1 hloc.2.1.le hloc.2.2.1.le⟩
  · intro hx
    obtain ⟨⟨hxM, hxV⟩, k, hv, hu⟩ := hx
    have hb := C.stageTwo_mem_base k hv hu hxV
    exact ⟨hxM, ⟨hb.1, k, hb.2.1, hb.2.2⟩, hxV⟩

end StageChain

end DifferentialGeometry.Geometry.Collapse
