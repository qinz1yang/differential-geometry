module

public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeRatio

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

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}

theorem ratio_original_ge (C : StageChain P Kj Ξ Γ S eg c cw) (hΔ : 2 ≤ Δ)
    (j : P.edge.finite_centres.toFinset) {q : X}
    (hv : 9 / 10 * ρ j.1 ≤ blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E q))
    (hu : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E q)‖ < 4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex
        P.toLocalChartFamily P.zero => ℝ²) (.inr (.inr (.inl j))) (C.E q)) :
    q ∈ ball j.1 (100 * Δ * ρ j.1) ∧ 898 / 1000 < P.edge.cutoff j.1 q ∧
      |P.edge.coord j.1 q| < 401 / 100 * Δ := by
  obtain ⟨hΛ, -, -, -, hLΛ, -⟩ := C.1
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hc2 : c 2 ≤ 1 / 512 := C.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
    have := (abs_le.mp h).2
    linarith only [this, hv, hrj]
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
  rw [hm0] at hmd
  set v := blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E q) with hvdef
  set U := ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E q)‖ with hUdef
  have hav : v / ρ j.1 < P.edge.cutoff j.1 q + 10001 / 5120000 := by
    rw [div_lt_iff₀ hrj]
    have := (abs_lt.mp (lt_of_le_of_lt hmd herr)).2
    linarith only [this, hk]
  have ha : 9 / 10 ≤ v / ρ j.1 := by
    rw [le_div_iff₀ hrj]
    linarith only [hv]
  have hu' : U / ρ j.1 < 4 * Δ * (v / ρ j.1) := by
    rw [div_lt_iff₀ hrj]
    have : 4 * Δ * (v / ρ j.1) * ρ j.1 = 4 * Δ * v := by field_simp
    linarith only [hu, this]
  have hζη : P.edge.cutoff j.1 q * |P.edge.coord j.1 q| < U / ρ j.1 + 10001 / 5120000 := by
    have htri := norm_le_insert' (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero =>
      ℝ²) (.inr (.inr (.inl j))) (cgpGlobalMap P.toLocalChartFamily P.zero q))
      (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl j))) (C.E q))
    rw [hv0, norm_sub_rev] at htri
    have h2 : ρ j.1 * (P.edge.cutoff j.1 q * |P.edge.coord j.1 q|) <
        ρ j.1 * (U / ρ j.1 + 10001 / 5120000) := by
      have : ρ j.1 * (U / ρ j.1) = U := by field_simp
      linarith only [htri, hvd, herr, hk, this]
    exact lt_of_mul_lt_mul_left h2 hrj.le
  have hΔ0' : 0 < 4 * Δ := by linarith only [hΔ]
  have hav' : 9 / 10 < (v / ρ j.1 + (P.edge.cutoff j.1 q + 10001 / 5120000)) / 2 := by
    linarith only [ha, hav]
  have hav'' : (v / ρ j.1 + (P.edge.cutoff j.1 q + 10001 / 5120000)) / 2 <
      P.edge.cutoff j.1 q + 10001 / 5120000 := by linarith only [hav]
  have hu'' : U / ρ j.1 < 4 * Δ * ((v / ρ j.1 + (P.edge.cutoff j.1 q + 10001 / 5120000)) / 2) :=
    hu'.trans (mul_lt_mul_of_pos_left (by linarith only [hav]) hΔ0')
  obtain ⟨h1, h2⟩ := ratio_numbers hΔ le_rfl hav' hav'' hu'' hζη
  exact ⟨hball, h1, h2⟩

end StageChain

namespace StageChainWithPlanes

theorem marker_eq_of_ratio_ge
    {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz} (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ : 2 ≤ Δ)
    (j : L.toLocalChartFamily.edge.finite_centres.toFinset) {q : X}
    (hv : 9 / 10 * ρ j.1 ≤ blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl j))) (Ĉ.toChain.E q))
    (hu : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl j))) (Ĉ.toChain.E q)‖ < 4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex
        L.toLocalChartFamily L.zero => ℝ²) (.inr (.inr (.inl j))) (Ĉ.toChain.E q))
    (hV : q ∈ {p | L.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
        (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ}) :
    blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl j))) (Ĉ.toChain.E q) = ρ j.1 := by
  obtain ⟨hball, hζ, hη⟩ := Ĉ.toChain.ratio_original_ge hΔ j hv hu
  have hη8 : |L.edge.coord j.1 q| < 8 * Δ := by linarith only [hη, hΔ]
  have ht := Ĉ.toChain.ratio_height j hball hη8 hζ hV
  exact Ĉ.edge_plateau j hball (by linarith only [hη, hΔ])
    (by change L.edge.smoothing q / ρ q < 6 * Δ; linarith only [ht, hΔ])

theorem edgeBase_ge_eq
    {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz} (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ : 2 ≤ Δ) :
    {x | (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x) ∈
        Ĉ.toChain.finalBase 1 ∧
        ∃ k : L.edge.finite_centres.toFinset,
          9 / 10 * ρ k.1 ≤ blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x)) ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x))‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x))} ∩
      ({p | L.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
          (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ}) =
    {x | (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x) ∈
        Ĉ.toChain.finalBase 1 ∧
        ∃ k : L.edge.finite_centres.toFinset,
          9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x)) ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x))‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x))} ∩
      ({p | L.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
          (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ}) := by
  apply Subset.antisymm
  · rintro x ⟨⟨hW, k, hv, hu⟩, hV⟩
    have hv' := hv
    have hu' := hu
    rw [gafStageQ_edgeMarker] at hv' hu'
    rw [gafStageQ_edgeVector] at hu'
    have hm := Ĉ.marker_eq_of_ratio_ge hΔ k hv' hu' hV
    have hrk := hρ k.1
    refine ⟨⟨hW, k, ?_, hu⟩, hV⟩
    rw [gafStageQ_edgeMarker, hm]
    linarith only [hrk]
  · rintro x ⟨⟨hW, k, hv, hu⟩, hV⟩
    exact ⟨⟨hW, k, hv.le, hu⟩, hV⟩

end StageChainWithPlanes

end DifferentialGeometry.Geometry.Collapse
