module

public import DifferentialGeometry.Geometry.Fibration.StageChainEReplacement
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeLimit
public import DifferentialGeometry.Geometry.Fibration.StageChainLater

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

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem stageTwo_mem_finalBase (C : StageChain P Kj Ξ Γ S eg c cw)
    (j : P.edge.finite_centres.toFinset) {q : X} (hq : q ∈ ball j.1 (100 * Δ * ρ j.1))
    (hη : |P.edge.coord j.1 q| < 5 * Δ) (ht : P.edge.smoothing q / ρ q < 5 * Δ) :
    (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.E q) ∈ C.finalBase 1 := by
  rw [C.factor 1 q]
  refine ⟨C.stageMap 1 q, ?_, rfl⟩
  change C.stageMap 1 q ∈ ⋃ k, C.edgePatch k
  exact mem_iUnion.mpr ⟨j, C.edge_mem_patch_of_domain5 j hq hη ht⟩

theorem stageTwo_mem_base (C : StageChain P Kj Ξ Γ S eg c cw)
    (j : P.edge.finite_centres.toFinset) {q : X}
    (hv : blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E q) = ρ j.1)
    (hu : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E q)‖ < 4 * Δ * ρ j.1)
    (hV : q ∈ {p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p ≤ 4 * Δ}) :
    (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.E q) ∈ C.finalBase 1 ∧
      9 / 10 * ρ j.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl j))) ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.E q)) ∧
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl j))) ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
          (C.E q))‖ <
        4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl j))) ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
            (C.E q)) := by
  obtain ⟨hball, hη, ht, -⟩ := C.limit_point j hv hu.le hV
  have hΔ : 0 < Δ := by
    linarith only [abs_nonneg (P.edge.coord j.1 q), hη]
  have hrj := hρ j.1
  refine ⟨C.stageTwo_mem_finalBase j hball (by linarith only [hη, hΔ])
    (by linarith only [ht, hΔ]), ?_, ?_⟩
  · rw [gafStageQ_edgeMarker, hv]
    linarith only [hrj]
  · rw [gafStageQ_edgeMarker, gafStageQ_edgeVector, hv]
    exact hu

end StageChain

namespace StageChainWithPlanes

private theorem fdc01_base_marker_bounds_FDC {d r m u : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hm : m = r) (hu : u / r < 3 * d) :
    9 / 10 * r < m ∧ u < 4 * d * m := by
  rw [hm]
  constructor
  · calc
      9 / 10 * r < 1 * r := mul_lt_mul_of_pos_right (by norm_num) hr
      _ = r := one_mul r
  · exact ((div_lt_iff₀ hr).mp hu).trans
      (mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right (by norm_num : (3 : ℝ) < 4) hd) hr)

variable {vs ζ Λz : ℝ}
  {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem base_clauses (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hΔ : 100 ≤ Δ)
    (k : P.toLocalChartFamily.edge.finite_centres.toFinset) {q : X}
    (hζ : P.edge.cutoff k.1 q = 1) (hqk : dist q k.1 < 7 * Δ * ρ k.1)
    (hηk : |P.edge.coord k.1 q| < 2 * Δ) (ht : P.edge.smoothing q / ρ q ≤ 401 / 100 * Δ) :
    blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl k))) ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
          (C.toChain.E q)) = ρ k.1 ∧
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl k))) ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
          (C.toChain.E q))‖ / ρ k.1 < 3 * Δ ∧
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.toChain.E q) ∈
        C.toChain.finalBase 1 ∧
      9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl k))) ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
          (C.toChain.E q)) ∧
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl k))) ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
          (C.toChain.E q))‖ <
        4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl k))) ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
            (C.toChain.E q)) := by
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 100) hΔ
  have hc2 := C.toChain.c_le 2
  have hrk := hρ k.1
  have hwin := C.toChain.edge_block_window k hζ hqk
  have h3 := (window_numbers hΔ hrk hc2 hηk hwin.1 hwin.2).2.1
  have hv := C.edge_exact_marker k (by rw [hζ]; exact one_ne_zero)
    (by linarith only [hηk, hΔ]) (by linarith only [ht, hΔ])
  have h56 := stageQ_edge_repl P.toLocalChartAtlas k (C.toChain.E q) hv h3
  have hball : q ∈ ball k.1 (100 * Δ * ρ k.1) := by
    rw [mem_ball]
    exact hqk.trans (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (by norm_num : (7 : ℝ) < 100) hΔpos) hrk)
  have hW := C.toChain.stageTwo_mem_finalBase k hball
    (by linarith only [hηk, hΔ]) (by linarith only [ht, hΔ])
  have hbounds := fdc01_base_marker_bounds_FDC hΔpos hrk h56.1 h56.2
  exact ⟨h56.1, h56.2, hW, hbounds.1, hbounds.2⟩

end StageChainWithPlanes

end DifferentialGeometry.Geometry.Collapse
