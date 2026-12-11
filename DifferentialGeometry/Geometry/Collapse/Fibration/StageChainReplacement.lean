module

public import DifferentialGeometry.Geometry.Collapse.Fibration.ReplacementIndexApplications
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChain

public section

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

theorem gafStageQ_starProjection_edgeTag
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (j : P.edge.finite_centres.toFinset)
    (z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :
    (gafStageQ P.toLocalChartFamily P.zero 1).starProjection z
        (.inr (.inr (.inl j)) : GlobalBlockIndex P.toLocalChartFamily P.zero) =
      z (.inr (.inr (.inl j)) : GlobalBlockIndex P.toLocalChartFamily P.zero) := by
  classical
  have hmem : (.inr (.inr (.inl j)) : GlobalBlockIndex P.toLocalChartFamily P.zero) ∈
      gafStageTags P.toLocalChartFamily P.zero 1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  rw [gafStageQ_starProjection, DifferentialGeometry.Geometry.Metric.blockRestrict_apply]
  simp only [hmem, ↓reduceIte]

theorem gafStageQ_edgeMarker
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (j : P.edge.finite_centres.toFinset)
    (z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :
    blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inr (.inl j)))
        ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection z) =
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl j))) z := by
  rw [blockMarkerCLM_apply, blockMarkerCLM_apply, gafStageQ_starProjection_edgeTag]

theorem gafStageQ_edgeVector
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (j : P.edge.finite_centres.toFinset)
    (z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :
    blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inr (.inl j)))
        ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection z) =
      blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl j))) z := by
  rw [blockVectorCLM_apply, blockVectorCLM_apply, gafStageQ_starProjection_edgeTag]

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem edge_block_window (C : StageChain P Kj Ξ Γ S eg c cw)
    (j : P.edge.finite_centres.toFinset) {q : X} (hζ : P.edge.cutoff j.1 q = 1)
    (hqj : dist q j.1 < 7 * Δ * ρ j.1) :
    |blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl j)))
        (C.E q) - ρ j.1| <
      5 / 4 * c 2 * ρ j.1 ∧
    ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl j)))
        (C.E q)‖ <
      (|P.edge.coord j.1 q| + 5 / 4 * c 2) * ρ j.1 := by
  obtain ⟨hΛ, hΔ, -, -, hLΛ, -⟩ := C.conditions.std
  have hrj := hρ j.1
  have hrq := hρ q
  have hρq : ρ q < 5 / 4 * ρ j.1 := by
    have h1 := P.lipschitz_scale.dist_le_mul q j.1
    rw [Real.coe_toNNReal _ hΛ, Real.dist_eq] at h1
    have h2 : Λ * dist q j.1 ≤ Λ * (7 * Δ * ρ j.1) := mul_le_mul_of_nonneg_left hqj.le hΛ
    have h3 : Δ * Λ ≤ 1 / 100000000000 := by nlinarith
    have h4 : Λ * (7 * Δ * ρ j.1) ≤ 7 / 100000000000 * ρ j.1 := by
      have := mul_le_mul_of_nonneg_right h3 hrj.le
      nlinarith
    linarith [(abs_le.mp h1).2]
  have herr := C.stage_error_lt.2.2 q
  have hc : 0 < c 2 := by
    have h0 := norm_nonneg (C.E q - cgpGlobalMap P.toLocalChartFamily P.zero q)
    by_contra hc
    have : c 2 * ρ q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) hrq.le
    linarith
  have herr' : ‖C.E q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ < 5 / 4 * c 2 * ρ j.1 := by
    have := mul_lt_mul_of_pos_left hρq hc
    linarith
  have hblk := cgpGlobalMap_edgeBlock P.toLocalChartFamily P.zero j q
  rw [hζ, mul_one] at hblk
  have hm0 : blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (cgpGlobalMap P.toLocalChartFamily P.zero q) = ρ j.1 := by
    rw [blockMarkerCLM_apply]
    exact hblk.2
  have hv0 : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (cgpGlobalMap P.toLocalChartFamily P.zero q)‖ =
        |P.edge.coord j.1 q| * ρ j.1 := by
    rw [blockVectorCLM_apply]
    change ‖(cgpGlobalMap P.toLocalChartFamily P.zero q
      (cgpEdgeBlockTag P.toLocalChartFamily P.zero j)).fst‖ = _
    rw [hblk.1, norm_smul, norm_planeAxis, Real.norm_eq_abs, abs_of_pos hrj]
    ring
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
  refine ⟨?_, ?_⟩
  · rw [hm0] at hmd
    linarith
  · have htri := norm_le_insert' (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero =>
      ℝ²) (.inr (.inr (.inl j))) (C.E q)) (blockVectorCLM (V := fun _ : GlobalBlockIndex
        P.toLocalChartFamily P.zero => ℝ²) (.inr (.inr (.inl j)))
          (cgpGlobalMap P.toLocalChartFamily P.zero q))
    rw [hv0] at htri
    nlinarith

end StageChain

theorem window_numbers {Δ r c₃ η M U : ℝ} (hΔ : 100 ≤ Δ) (hr : 0 < r)
    (hc : c₃ ≤ 1 / 512) (hη : |η| < 2 * Δ) (hM : |M - r| < 5 / 4 * c₃ * r)
    (hU : U < (|η| + 5 / 4 * c₃) * r) :
    9 / 10 * r < M ∧ U < 3 * Δ * r ∧ U < 4 * Δ * M := by
  have hcr : c₃ * r ≤ 1 / 512 * r := mul_le_mul_of_nonneg_right hc hr.le
  have hMlo : (1 - 5 / 2048) * r < M := by
    have := (abs_lt.mp hM).1
    linarith
  have hU' : U < (2 * Δ + 5 / 2048) * r := by
    have h1 : (|η| + 5 / 4 * c₃) * r ≤ (2 * Δ + 5 / 2048) * r :=
      mul_le_mul_of_nonneg_right (by linarith) hr.le
    linarith
  have hΔr : 100 * r ≤ Δ * r := mul_le_mul_of_nonneg_right hΔ hr.le
  have hΔM : Δ * ((1 - 5 / 2048) * r) ≤ Δ * M := mul_le_mul_of_nonneg_left hMlo.le (by linarith)
  refine ⟨by linarith, by linarith, by linarith⟩

theorem chain_replacement {Δ β₂ : ℝ} (hΔ : 100 ≤ Δ) (hβ₂ : 0 < β₂)
    (hβ₂1 : β₂ < 1 / 1000000) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (P : LocalChartFamilyWithWeakEdgeDensity X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz) (Kj : ℕ) (Ξ Γ S eg c cw : Fin 3 → ℝ)
        (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → μ ≤ 1 / 10 ^ 8 → τ ≤ 1 / 10 ^ 8 →
        σc ≤ 1 / 10 ^ 12 → μ * Δ < 1 / 10 ^ 4 → ∀ i ∈ P.edge.centres,
        i ∈ scaledSplittingStratum.{0, 0} ρ hρ β 1 →
        ¬ (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
          Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
          Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox X (WithLp 2 (ℝ × Z))
            (mX.rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))) _ i (WithLp.toLp 2 ((0 : ℝ), z)) (β 1))) →
        ∀ q : X, q ∈ ball i (100 * Δ * ρ i) → |P.edge.coord i q| ≤ 401 / 100 * Δ →
          P.edge.smoothing q / ρ q ≤ 401 / 100 * Δ →
          ∃ j : P.toLocalChartAtlas.edge.finite_centres.toFinset,
            j.1 ∈ egpEdgeList P.toLocalChartFamily i ∧ dist q j.1 < 7 * Δ * ρ j.1 ∧
            |P.edge.coord j.1 q| < 2 * Δ ∧ P.edge.cutoff j.1 q = 1 ∧
            |blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl j)))
                (C.E q) - ρ j.1| < 5 / 4 * c 2 * ρ j.1 ∧
            9 / 10 * ρ j.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex
                P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero => ℝ²)
                (.inr (.inr (.inl j)))
                (C.E q) ∧
            ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl j)))
                (C.E q)‖ < 3 * Δ * ρ j.1 ∧
            ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl j)))
                (C.E q)‖ <
              4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex
                P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero => ℝ²)
                (.inr (.inr (.inl j)))
                (C.E q) := by
  obtain ⟨Lc, η₀, hLc, hη₀, hrep⟩ := replacement_index hΔ hβ₂ hβ₂1
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro X mX _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    Kj Ξ Γ S eg c cw C hb hs hβ1 hLmax hμ hτ hσc hμΔ i hi hstr hns q hq hηq htq
  obtain ⟨hΛ, -, -, -, hLΛ, -⟩ := C.conditions.std
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hc2, -⟩ := C.conditions.numbers
  have h1 := hrep X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P hb
    hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ i hi hstr hns q hq hηq htq
  obtain ⟨j, hj, hlist, hqj, hηj, hζ⟩ := h1
  let jj : P.toLocalChartAtlas.edge.finite_centres.toFinset :=
    ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩
  obtain ⟨hmk, hvec⟩ := C.edge_block_window jj hζ hqj
  obtain ⟨h9, h3, h4⟩ := window_numbers hΔ (hρ j) hc2 hηj hmk hvec
  exact ⟨jj, hlist, hqj, hηj, hζ, hmk, h9, h3, h4⟩

end DifferentialGeometry.Geometry.Collapse
