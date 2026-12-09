module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChain
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainLater
public import DifferentialGeometry.Geometry.Metric.UniformCutoff

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

section
noncomputable section



local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

section Factor

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

variable (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
  (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)

theorem slimTag_mem_stageTags (j : L.slim.finite_centres.toFinset) :
    (.inr (.inl j) : GlobalBlockIndex L Z) ∈ gafStageTags L Z 1 ∧
      (.inr (.inl j) : GlobalBlockIndex L Z) ∈ gafStageTags L Z 2 := by
  constructor
  · change _ ∈ cgpEdgeProjectionTags L Z
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  · change _ ∈ cgpSlimProjectionTags L Z
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

open Classical in
theorem gafSlim_stageQ (j : L.slim.finite_centres.toFinset) {st : Fin 3}
    (hst : st = 1 ∨ st = 2) (z : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) :
    gafSlimVector L Z j ((gafStageQ L Z st).starProjection z) = gafSlimVector L Z j z ∧
      gafSlimMarker L Z j ((gafStageQ L Z st).starProjection z) = gafSlimMarker L Z j z := by
  have hmem : (.inr (.inl j) : GlobalBlockIndex L Z) ∈ gafStageTags L Z st := by
    rcases hst with rfl | rfl
    · exact (slimTag_mem_stageTags L Z j).1
    · exact (slimTag_mem_stageTags L Z j).2
  rw [gafStageQ_starProjection]
  constructor
  · change (blockRestrict (gafStageTags L Z st) z (.inr (.inl j))).fst = (z (.inr (.inl j))).fst
    simp only [blockRestrict_apply, hmem, ↓reduceIte]
  · change (blockRestrict (gafStageTags L Z st) z (.inr (.inl j))).snd = (z (.inr (.inl j))).snd
    simp only [blockRestrict_apply, hmem, ↓reduceIte]

theorem gafStageThreeCutoff_factor :
    gafStageThreeCutoff L Z ∘ (gafStageQ L Z 2).starProjection = gafStageThreeCutoff L Z ∧
      gafStageThreeCutoff L Z ∘ (gafStageQ L Z 1).starProjection = gafStageThreeCutoff L Z :=
  ⟨cfsUniformAxisCutoff_comp_of_factor _ _ _ _ _ _
      (fun j z => (gafSlim_stageQ L Z j (Or.inr rfl) z).1)
      (fun j z => (gafSlim_stageQ L Z j (Or.inr rfl) z).2),
    cfsUniformAxisCutoff_comp_of_factor _ _ _ _ _ _
      (fun j z => (gafSlim_stageQ L Z j (Or.inl rfl) z).1)
      (fun j z => (gafSlim_stageQ L Z j (Or.inl rfl) z).2)⟩

end Factor

namespace StageChain

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem prior_contract (C : StageChain P Kj Ξ Γ S eg c cw) :
    (∀ q, ‖C.g₁ q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 4 * gafKappa / 5 * ρ q) ∧
    (∀ q, ‖C.g₂ q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 4 * gafKappa / 5 * ρ q) ∧
    (∀ (j : P.edge.finite_centres.toFinset) p, P.edge.cutoff j.1 p = 0 →
      |gafEdgeMarker P.toLocalChartFamily P.zero j (C.g₁ p)| ≤ ρ j.1 / 32) ∧
    ∀ (j : P.slim.finite_centres.toFinset) p, P.slim.cutoff j.1 p = 0 →
      |gafSlimMarker P.toLocalChartFamily P.zero j (C.g₂ p)| ≤ ρ j.1 / 32 := by
  obtain ⟨-, -, -, -, hc₀κ, -, -, -, -, hc₁κ, -, -, -, -⟩ := C.conditions.numbers
  obtain ⟨-, -, -, k4, k5, -, -, -, -, -, -, -, k13, k14, -, -⟩ := C.core_analytic
  exact ⟨fun q => (k4 q).le.trans (mul_le_mul_of_nonneg_right hc₀κ (hρ q).le),
    fun q => (k5 q).le.trans (mul_le_mul_of_nonneg_right hc₁κ (hρ q).le),
    (edge_slim_marker_bound_of_cutoff_eq_zero P _ k13).1, (edge_slim_marker_bound_of_cutoff_eq_zero P _ k14).2⟩

theorem uniform_slim_cutoff (C : StageChain P Kj Ξ Γ S eg c cw) :
    (∀ (j : P.slim.finite_centres.toFinset) p,
      gafSlimVector P.toLocalChartFamily P.zero j (cgpGlobalMap P.toLocalChartFamily P.zero p) =
          (ρ j.1 * P.slim.cutoff j.1 p) •
            planeAxis ((P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p) ∧
        gafSlimMarker P.toLocalChartFamily P.zero j (cgpGlobalMap P.toLocalChartFamily P.zero p) =
          ρ j.1 * P.slim.cutoff j.1 p) ∧
    (∀ (j : P.slim.finite_centres.toFinset) p, P.slim.cutoff j.1 p ∈ Icc (0 : ℝ) 1 ∧
      (p ∉ ball j.1 (1000000 * Δ * ρ j.1) → P.slim.cutoff j.1 p = 0)) ∧
    (∀ p, (Finset.univ.filter fun j : P.slim.finite_centres.toFinset =>
      0 < P.slim.cutoff j.1 p).card ≤ gafMultiplicity) ∧
    (∀ (j : P.slim.finite_centres.toFinset) p, 0 < P.slim.cutoff j.1 p →
      3 / 4 * ρ j.1 ≤ ρ p ∧ ρ p ≤ 5 / 4 * ρ j.1 ∧
        |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| ≤ 9 * (10 ^ 5 * Δ)) ∧
    (∀ (j : P.slim.finite_centres.toFinset) p, p ∈ ball j.1 (1000000 * Δ * ρ j.1) →
      |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 6 * (10 ^ 5 * Δ) →
      P.slim.cutoff j.1 p = 1) ∧
    (∀ q, ‖C.g₂ q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 4 * gafKappa / 5 * ρ q) ∧
    (∀ (j : P.slim.finite_centres.toFinset) p, P.slim.cutoff j.1 p = 0 →
      |gafSlimMarker P.toLocalChartFamily P.zero j (C.g₂ p)| ≤ ρ j.1 / 32) ∧
    ContDiff ℝ ∞ (gafStageThreeCutoff P.toLocalChartFamily P.zero) ∧
    (∀ z, (gafStageThreeCutoff P.toLocalChartFamily P.zero) z ∈ Icc (0 : ℝ) 1) ∧
    (∀ p, (∃ j : P.slim.finite_centres.toFinset, p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
        |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 6 * (10 ^ 5 * Δ)) →
      (gafStageThreeCutoff P.toLocalChartFamily P.zero) (C.g₂ p) = 1) ∧
    (∀ p, C.g₂ p ∈ tsupport (gafStageThreeCutoff P.toLocalChartFamily P.zero) →
      ∃ j : P.slim.finite_centres.toFinset, p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
        |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| <
          7 * (10 ^ 5 * Δ)) ∧
    (∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (gafStageThreeCutoff P.toLocalChartFamily P.zero) ((1 - t) • cgpGlobalMap
          P.toLocalChartFamily P.zero p + t • C.g₂ p)‖ ≤ gafCutoffConstant / ρ p) ∧
    (gafStageThreeCutoff P.toLocalChartFamily P.zero ∘
        (gafStageQ P.toLocalChartFamily P.zero 2).starProjection =
      gafStageThreeCutoff P.toLocalChartFamily P.zero) ∧
    (gafStageThreeCutoff P.toLocalChartFamily P.zero ∘
        (gafStageQ P.toLocalChartFamily P.zero 1).starProjection =
      gafStageThreeCutoff P.toLocalChartFamily P.zero) ∧
    gafCutoffConstant = 10 ^ 4 * ((gafMultiplicity : ℝ) + 1) ^ 2 * cgpProfileBound ^ 4 ∧
    gafKappa = 1 / (1000 * ((gafMultiplicity : ℝ) + 1) * cgpProfileBound ^ 2) := by
  obtain ⟨hΛ, hΔ, hμ, hτ, hLΛ, hLmax, he, hT, hσs, hσs1, -, -, -⟩ := C.conditions.std
  have hΔ0 : 0 < Δ := by linarith
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by nlinarith
  obtain ⟨-, hpert, -, hZM⟩ := C.prior_contract
  obtain ⟨-, -, b1, b2, b3, b4, b5⟩ := C.cutoff_bindings
  have hfac := gafStageThreeCutoff_factor P.toLocalChartFamily P.zero
  refine ⟨gafSlim_block P.toLocalChartFamily P.zero, fun j p => ⟨?_, fun hp => ?_⟩,
    gafSlim_count P hΛ hΔ hμ hτ hLΛ hLmax he hT, fun j p hpos => ?_, fun j p hp hη => ?_,
    hpert, hZM, b1, b2, b3, b4, b5, hfac.1, hfac.2, rfl, rfl⟩
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    rw [slimFamily_cutoff_eq P.toLocalChartFamily hj]
    exact (P.slim.centre j.1 hj).cutoff_mem_Icc p
  · by_contra h
    exact hp (cgpMarkerCutoff_ne_zero P.toLocalChartFamily hΔ0 (.inr (.inl j)) p h)
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    obtain ⟨h1, h2⟩ := cgpMarkerCutoff_scale P.toLocalChartFamily P.zero hΔ hσs hσs1 hΛ
      hsmall (.inr (.inl j)) p hpos
    change 3 * ρ j.1 / 4 ≤ ρ p at h1
    change ρ p ≤ 5 * ρ j.1 / 4 at h2
    have hpos' : 0 < (P.slim.centre j.1 hj).cutoff p := by
      rw [← slimFamily_cutoff_eq P.toLocalChartFamily hj]
      exact hpos
    have h3 := (P.slim.centre j.1 hj).abs_coord_le_of_mem_tsupport (subset_tsupport _ hpos'.ne')
    refine ⟨by linarith, by linarith, by linarith⟩
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    rw [slimFamily_cutoff_eq P.toLocalChartFamily hj]
    refine (P.slim.centre j.1 hj).cutoff_eq_one_of_abs_coord_le ?_ (by linarith)
    convert hp using 2
    norm_num

theorem uniform_edge_cutoff (C : StageChain P Kj Ξ Γ S eg c cw) :
    (∀ (j : P.edge.finite_centres.toFinset) p,
      gafEdgeVector P.toLocalChartFamily P.zero j (cgpGlobalMap P.toLocalChartFamily P.zero p) =
          (ρ j.1 * P.edge.cutoff j.1 p) • planeAxis (P.edge.coord j.1 p) ∧
        gafEdgeMarker P.toLocalChartFamily P.zero j (cgpGlobalMap P.toLocalChartFamily P.zero p) =
          ρ j.1 * P.edge.cutoff j.1 p) ∧
    (∀ (j : P.edge.finite_centres.toFinset) p, P.edge.cutoff j.1 p ∈ Icc (0 : ℝ) 1 ∧
      (p ∉ ball j.1 (100 * Δ * ρ j.1) → P.edge.cutoff j.1 p = 0)) ∧
    (∀ p, (Finset.univ.filter fun j : P.edge.finite_centres.toFinset =>
      0 < P.edge.cutoff j.1 p).card ≤ gafMultiplicity) ∧
    (∀ (j : P.edge.finite_centres.toFinset) p, 0 < P.edge.cutoff j.1 p →
      3 / 4 * ρ j.1 ≤ ρ p ∧ ρ p ≤ 5 / 4 * ρ j.1 ∧ |P.edge.coord j.1 p| ≤ 9 * Δ) ∧
    (∀ p, gafScaleMarker P.toLocalChartFamily P.zero (cgpGlobalMap P.toLocalChartFamily P.zero p) =
      ρ p) ∧
    (∀ p, ‖gafHeightVector P.toLocalChartFamily P.zero (cgpGlobalMap P.toLocalChartFamily P.zero p)‖ =
        ρ p * cgpHeight P.toLocalChartFamily p *
          (cgpEdgeH (cgpHeight P.toLocalChartFamily p / Δ) * cfsRamp edgeTransition (1 / 2) 1
            (∑ j : P.toLocalChartFamily.edge.finite_centres.toFinset,
              P.toLocalChartFamily.edge.cutoff j.1 p)) ∧
      gafHeightMarker P.toLocalChartFamily P.zero (cgpGlobalMap P.toLocalChartFamily P.zero p) =
        ρ p * (cgpEdgeH (cgpHeight P.toLocalChartFamily p / Δ) *
          cfsRamp edgeTransition (1 / 2) 1
            (∑ j : P.toLocalChartFamily.edge.finite_centres.toFinset,
              P.toLocalChartFamily.edge.cutoff j.1 p))) ∧
    (∀ (j : P.edge.finite_centres.toFinset) p, p ∈ ball j.1 (100 * Δ * ρ j.1) →
      |P.edge.coord j.1 p| < 8 * Δ →
      P.edge.cutoff j.1 p =
        1 - cfsRamp edgeTransition 8 9 (cgpHeight P.toLocalChartFamily p / Δ)) ∧
    (∀ q, ‖C.g₁ q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 4 * gafKappa / 5 * ρ q) ∧
    (∀ (j : P.edge.finite_centres.toFinset) p, P.edge.cutoff j.1 p = 0 →
      |gafEdgeMarker P.toLocalChartFamily P.zero j (C.g₁ p)| ≤ ρ j.1 / 32) ∧
    ContDiffOn ℝ ∞ (gafStageTwoCutoff P.toLocalChartFamily P.zero)
        {z | 0 < gafScaleMarker P.toLocalChartFamily P.zero z} ∧
    (∀ z, (gafStageTwoCutoff P.toLocalChartFamily P.zero) z ∈ Icc (0 : ℝ) 1) ∧
    (∀ p, (∃ j : P.edge.finite_centres.toFinset, p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
        |P.edge.coord j.1 p| < 6 * Δ ∧ cgpHeight P.toLocalChartFamily p < 6 * Δ) →
      (gafStageTwoCutoff P.toLocalChartFamily P.zero) (C.g₁ p) = 1) ∧
    (∀ p, C.g₁ p ∈ tsupport (gafStageTwoCutoff P.toLocalChartFamily P.zero) →
      ∃ j : P.edge.finite_centres.toFinset, p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
        |P.edge.coord j.1 p| < 7 * Δ ∧ cgpHeight P.toLocalChartFamily p < 7 * Δ) ∧
    (∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < gafScaleMarker P.toLocalChartFamily P.zero ((1 - t) • cgpGlobalMap P.toLocalChartFamily
          P.zero p + t • C.g₁ p) ∧
      ‖fderiv ℝ (gafStageTwoCutoff P.toLocalChartFamily P.zero) ((1 - t) • cgpGlobalMap
          P.toLocalChartFamily P.zero p + t • C.g₁ p)‖ ≤ gafCutoffConstant / ρ p) ∧
    gafCutoffConstant = 10 ^ 4 * ((gafMultiplicity : ℝ) + 1) ^ 2 * cgpProfileBound ^ 4 ∧
    gafKappa = 1 / (1000 * ((gafMultiplicity : ℝ) + 1) * cgpProfileBound ^ 2) := by
  obtain ⟨hΛ, hΔ, hμ, hτ, hLΛ, hLmax, he, hT, hσs, hσs1, -, -, -⟩ := C.conditions.std
  have hΔ0 : 0 < Δ := by linarith
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by nlinarith
  obtain ⟨hpert, -, hZM, -⟩ := C.prior_contract
  obtain ⟨-, ⟨b1, b2, b3, b4, b5⟩, -⟩ := C.cutoff_bindings
  refine ⟨gafEdge_block P.toLocalChartFamily P.zero, fun j p => ⟨cgpEdgeCutoff_mem_Icc
    P.toLocalChartFamily hΔ0 j.1 p, fun hp => ?_⟩,
    gafEdge_count P hΛ hΔ hμ hτ hLΛ hLmax he hT, fun j p hpos => ?_,
    gafScaleMarker_globalMap P.toLocalChartFamily P.zero,
    gafHeight_block P.toLocalChartFamily P.zero,
    fun j p hp hη => edge_identity P.toLocalChartFamily ((Set.Finite.mem_toFinset _).mp j.2)
      hp hη hΔ0, hpert, hZM, b1, b2, b3, b4, b5, rfl, rfl⟩
  · by_contra h
    exact hp (cgpMarkerCutoff_ne_zero P.toLocalChartFamily hΔ0 (.inr (.inr j)) p h)
  · obtain ⟨h1, h2⟩ := cgpMarkerCutoff_scale P.toLocalChartFamily P.zero hΔ hσs hσs1 hΛ
      hsmall (.inr (.inr j)) p hpos
    obtain ⟨-, -, h3, -⟩ := P.edge.mem_of_cutoff_ne_zero hΔ0 hpos.ne'
    change 3 * ρ j.1 / 4 ≤ ρ p at h1
    change ρ p ≤ 5 * ρ j.1 / 4 at h2
    exact ⟨by linarith, by linarith, h3.le⟩

end StageChain

end

end


local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

namespace StageChain

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem stage_neighborhood (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3)
    (ψ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ)
    (f : X → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    {O : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))} (hO : IsOpen O)
    (hfO : ∀ p, f p ∈ O) (hψ : ContDiffOn ℝ ∞ ψ O)
    (hloc : ∀ p, f p ∈ tsupport ψ →
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection
          (cgpGlobalMap P.toLocalChartFamily P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero st ∧
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (f p) ∈
          ball ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
            (cgpGlobalMap P.toLocalChartFamily P.zero p))
            (S st * ρ (C.sel st ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
              (cgpGlobalMap P.toLocalChartFamily P.zero p))))) :
    ∃ W : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen W ∧
      range f ⊆ W ∧ W ⊆ O ∧
      ContDiffOn ℝ ∞ (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero st)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero st).starProjection ((C.slot st).map y))
        ψ) W := by
  classical
  have hh : ContDiffOn ℝ ∞ (fun z => (gafStageQ P.toLocalChartFamily P.zero st).starProjection
      ((C.slot st).map ((gafStageQ P.toLocalChartFamily P.zero st).starProjection z)) -
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection z)
      (O ∩ cfsProjectedTube (gafStageQ P.toLocalChartFamily P.zero st).starProjection
        (cgpGlobalMap P.toLocalChartFamily P.zero)
        {p | (gafStageQ P.toLocalChartFamily P.zero st).starProjection
          (cgpGlobalMap P.toLocalChartFamily P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero st}
        (fun p => S st * ρ (C.sel st ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
          (cgpGlobalMap P.toLocalChartFamily P.zero p))))) := by
    intro z hz
    obtain ⟨p, hpA, hpz⟩ := hz.2
    have hmap : ContDiffAt ℝ ∞ (C.slot st).map
        ((gafStageQ P.toLocalChartFamily P.zero st).starProjection z) :=
      C.slot_contDiffAt st hpA hpz
    have hπ : ContDiffAt ℝ ∞
        (fun y => (gafStageQ P.toLocalChartFamily P.zero st).starProjection y) z :=
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection.contDiff.contDiffAt
    exact (((gafStageQ P.toLocalChartFamily P.zero st).starProjection.contDiff.contDiffAt.comp z
      (hmap.comp z hπ)).sub hπ).contDiffWithinAt
  obtain ⟨W, hW, hKW, hWO, -, hsmooth, hzero, -⟩ :=
    closedSupport_neighborhood (gafStageQ P.toLocalChartFamily P.zero st).starProjection
      (cgpGlobalMap P.toLocalChartFamily P.zero) f _ _ hO hfO hψ (fun p hp => hloc p hp) hh
  refine ⟨W, hW, hKW, hWO, hsmooth.congr fun z hz => ?_⟩
  unfold Set.piecewise
  split_ifs with hzt
  · rfl
  · rw [adjustmentMap_apply, hzero z hz hzt, zero_smul, add_zero, id]

theorem prior (C : StageChain P Kj Ξ Γ S eg c cw) :
    (∀ q, ‖C.g₁ q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 4 * gafKappa / 5 * ρ q ∧
      ‖C.g₁ q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 3 * S 1 / 10 * ρ q) ∧
    (∀ q, ‖C.g₂ q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 4 * gafKappa / 5 * ρ q ∧
      ‖C.g₂ q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 3 * S 2 / 10 * ρ q) ∧
    (∀ (j : P.edge.finite_centres.toFinset) p, P.edge.cutoff j.1 p = 0 →
      |gafEdgeMarker P.toLocalChartFamily P.zero j (C.g₁ p)| ≤ ρ j.1 / 32) ∧
    ∀ (j : P.slim.finite_centres.toFinset) p, P.slim.cutoff j.1 p = 0 →
      |gafSlimMarker P.toLocalChartFamily P.zero j (C.g₂ p)| ≤ ρ j.1 / 32 := by
  obtain ⟨-, -, -, -, hc₀κ, hc₀s, -, -, -, hc₁κ, hc₁s, -, -, -⟩ := C.numbers
  have k4 := C.stage_error_lt.1
  have k5 := C.stage_error_lt.2.1
  obtain ⟨-, -, hZM₁, hZM₂⟩ := C.prior_contract
  exact ⟨fun q => ⟨(k4 q).le.trans (mul_le_mul_of_nonneg_right hc₀κ (hρ q).le),
      (k4 q).le.trans (mul_le_mul_of_nonneg_right hc₀s (hρ q).le)⟩,
    fun q => ⟨(k5 q).le.trans (mul_le_mul_of_nonneg_right hc₁κ (hρ q).le),
      (k5 q).le.trans (mul_le_mul_of_nonneg_right hc₁s (hρ q).le)⟩, hZM₁, hZM₂⟩

theorem tube (C : StageChain P Kj Ξ Γ S eg c cw) :
    (∀ p, C.g₁ p ∈ tsupport (gafStageTwoCutoff P.toLocalChartFamily P.zero) →
      (∃ j : P.edge.finite_centres.toFinset, p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
        |P.edge.coord j.1 p| < 7 * Δ ∧ cgpHeight P.toLocalChartFamily p < 7 * Δ) ∧
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap P.toLocalChartFamily
          P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero 1 ∧
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.g₁ p) ∈ ball ((gafStageQ
          P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap P.toLocalChartFamily P.zero
            p))
        (S 1 * ρ (C.sel 1 ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap
            P.toLocalChartFamily P.zero p))))) ∧
    ∀ p, C.g₂ p ∈ tsupport (gafStageThreeCutoff P.toLocalChartFamily P.zero) →
      (∃ j : P.slim.finite_centres.toFinset, p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
        |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| <
          7 * (10 ^ 5 * Δ)) ∧
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (cgpGlobalMap P.toLocalChartFamily
          P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero 2 ∧
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.g₂ p) ∈ ball ((gafStageQ
          P.toLocalChartFamily P.zero 2).starProjection (cgpGlobalMap P.toLocalChartFamily P.zero
            p))
        (S 2 * ρ (C.sel 2 ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (cgpGlobalMap
            P.toLocalChartFamily P.zero p)))) := by
  have e4 := C.cutoff_bindings.2.1.2.2.2.1
  have s4 := C.cutoff_bindings.2.2.2.2.2.1
  exact ⟨fun p hp => ⟨e4 p hp, (C.stage_input_mem_tube p).2.1 hp⟩,
    fun p hp => ⟨s4 p hp, (C.stage_input_mem_tube p).2.2 hp⟩⟩

theorem smooth (C : StageChain P Kj Ξ Γ S eg c cw) :
    (∃ W : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen W ∧
      range C.g₁ ⊆ W ∧ W ⊆ {z | 0 < gafScaleMarker P.toLocalChartFamily P.zero z} ∧
      ContDiffOn ℝ ∞ C.Ψ₂ W) ∧
    (∃ W : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen W ∧
      range C.g₂ ⊆ W ∧ ContDiffOn ℝ ∞ C.Ψ₃ W) ∧
    ∀ z, (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.Ψ₃ z) =
      C.Ψ₃ ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection z) := by
  have e1 := C.cutoff_bindings.2.1.1
  have e5 := C.cutoff_bindings.2.1.2.2.2.2
  have s1 := C.cutoff_bindings.2.2.1
  have hopen : IsOpen {z : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) |
      0 < gafScaleMarker P.toLocalChartFamily P.zero z} :=
    isOpen_lt continuous_const (gafScaleMarker P.toLocalChartFamily P.zero).continuous
  have hscale : ∀ p, C.g₁ p ∈ {z | 0 < gafScaleMarker P.toLocalChartFamily P.zero z} := by
    intro p
    have h := (e5 p 1 (by norm_num)).1
    simpa using h
  obtain ⟨W₂, hW₂, hK₂, hWO₂, hs₂⟩ := C.stage_neighborhood 1 _ C.g₁ hopen hscale e1
    fun p hp => (C.stage_input_mem_tube p).2.1 hp
  obtain ⟨W₃, hW₃, hK₃, -, hs₃⟩ := C.stage_neighborhood 2 _ C.g₂ isOpen_univ
    (fun _ => mem_univ _) s1.contDiffOn fun p hp => (C.stage_input_mem_tube p).2.2 hp
  refine ⟨⟨W₂, hW₂, hK₂, hWO₂, hs₂⟩, ⟨W₃, hW₃, hK₃, hs₃⟩, fun z => ?_⟩
  have h := starProjection_adjustmentMap_of_le
    (Q := gafStageQ P.toLocalChartFamily P.zero 2)
    (P := fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection ((C.slot 2).map y))
    (gafStageQ_two_le_one P)
    (fun z => Submodule.starProjection_apply_mem _ _)
    (gafStageThreeCutoff P.toLocalChartFamily P.zero) z
  have hfun : gafStageThreeCutoff P.toLocalChartFamily P.zero =
      gafStageThreeCutoff P.toLocalChartFamily P.zero ∘
        (gafStageQ P.toLocalChartFamily P.zero 1).starProjection :=
    funext fun z => (gafStageThreeCutoff_starProjection P z).symm
  rw [← hfun] at h
  exact h

theorem uniform_cutoff_bounds (C : StageChain P Kj Ξ Γ S eg c cw) :
    (∀ q, ‖C.g₁ q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 4 * gafKappa / 5 * ρ q ∧
      ‖C.g₁ q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 3 * S 1 / 10 * ρ q) ∧
    (∀ q, ‖C.g₂ q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 4 * gafKappa / 5 * ρ q ∧
      ‖C.g₂ q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 3 * S 2 / 10 * ρ q) ∧
    (∀ (j : P.edge.finite_centres.toFinset) p, P.edge.cutoff j.1 p = 0 →
      |gafEdgeMarker P.toLocalChartFamily P.zero j (C.g₁ p)| ≤ ρ j.1 / 32) ∧
    (∀ (j : P.slim.finite_centres.toFinset) p, P.slim.cutoff j.1 p = 0 →
      |gafSlimMarker P.toLocalChartFamily P.zero j (C.g₂ p)| ≤ ρ j.1 / 32) ∧
    (∀ p, (∃ j : P.edge.finite_centres.toFinset, p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
        |P.edge.coord j.1 p| < 6 * Δ ∧ cgpHeight P.toLocalChartFamily p < 6 * Δ) →
      (gafStageTwoCutoff P.toLocalChartFamily P.zero) (C.g₁ p) = 1) ∧
    (∀ p, (∃ j : P.slim.finite_centres.toFinset, p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
        |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 6 * (10 ^ 5 * Δ)) →
      (gafStageThreeCutoff P.toLocalChartFamily P.zero) (C.g₂ p) = 1) ∧
    (∀ p, C.g₁ p ∈ tsupport (gafStageTwoCutoff P.toLocalChartFamily P.zero) →
      (∃ j : P.edge.finite_centres.toFinset, p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
        |P.edge.coord j.1 p| < 7 * Δ ∧ cgpHeight P.toLocalChartFamily p < 7 * Δ) ∧
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap P.toLocalChartFamily
          P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero 1 ∧
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.g₁ p) ∈ ball ((gafStageQ
          P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap P.toLocalChartFamily P.zero
            p))
        (S 1 * ρ (C.sel 1 ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap
            P.toLocalChartFamily P.zero p))))) ∧
    (∀ p, C.g₂ p ∈ tsupport (gafStageThreeCutoff P.toLocalChartFamily P.zero) →
      (∃ j : P.slim.finite_centres.toFinset, p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
        |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| <
          7 * (10 ^ 5 * Δ)) ∧
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (cgpGlobalMap P.toLocalChartFamily
          P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero 2 ∧
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.g₂ p) ∈ ball ((gafStageQ
          P.toLocalChartFamily P.zero 2).starProjection (cgpGlobalMap P.toLocalChartFamily P.zero
            p))
        (S 2 * ρ (C.sel 2 ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (cgpGlobalMap
            P.toLocalChartFamily P.zero p))))) ∧
    (∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (gafStageTwoCutoff P.toLocalChartFamily P.zero) ((1 - t) • cgpGlobalMap
          P.toLocalChartFamily P.zero p + t • C.g₁ p)‖ ≤ gafCutoffConstant / ρ p ∧
      ‖fderiv ℝ (gafStageThreeCutoff P.toLocalChartFamily P.zero) ((1 - t) • cgpGlobalMap
          P.toLocalChartFamily P.zero p + t • C.g₂ p)‖ ≤ gafCutoffConstant / ρ p) ∧
    (∃ W : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen W ∧
      range C.g₁ ⊆ W ∧ W ⊆ {z | 0 < gafScaleMarker P.toLocalChartFamily P.zero z} ∧
      ContDiffOn ℝ ∞ C.Ψ₂ W) ∧
    (∃ W : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen W ∧
      range C.g₂ ⊆ W ∧ ContDiffOn ℝ ∞ C.Ψ₃ W) ∧
    (∀ z, (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.Ψ₃ z) =
      C.Ψ₃ ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection z)) ∧
    ((5 / 3 * Ξ 1 * S 1 + (1 + Ξ 1) * c 0) * gafCutoffConstant * (gafDerivativeBound + c 0) +
        Ξ 1 * (gafDerivativeBound + c 0) + eg 1 + 2 * c 0) < c 1 ∧
    ((5 / 3 * Ξ 2 * S 2 + (1 + Ξ 2) * c 1) * gafCutoffConstant * (gafDerivativeBound + c 1) +
        Ξ 2 * (gafDerivativeBound + c 1) + eg 2 + 2 * c 1) < c 2 ∧
    gafCutoffConstant = 10 ^ 4 * ((gafMultiplicity : ℝ) + 1) ^ 2 * cgpProfileBound ^ 4 := by
  obtain ⟨-, -, -, -, -, -, -, -, hd₂, -, -, -, -, hd₃⟩ := C.numbers
  have a := C.prior
  have t := C.tube
  have sm := C.smooth
  have e3 := C.cutoff_bindings.2.1.2.2.1
  have e5 := C.cutoff_bindings.2.1.2.2.2.2
  have s3 := C.cutoff_bindings.2.2.2.2.1
  have s5 := C.cutoff_bindings.2.2.2.2.2.2
  exact ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, e3, s3, t.1, t.2, fun p t ht => ⟨(e5 p t ht).2, s5 p t ht⟩,
    sm.1, sm.2.1, sm.2.2, hd₂, hd₃, rfl⟩

end StageChain

end DifferentialGeometry.Geometry.Collapse
