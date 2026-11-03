module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Fibration.StageChain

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

theorem small_scale_bound (C : StageChain P Kj Ξ Γ S eg c cw) : Λ * (1000000 * Δ) ≤ 1 / 4 := by
  have hstd := by
    rcases C with ⟨hstd0, -, -, -, -, -, -, -, -⟩
    exact hstd0
  obtain ⟨-, -, -, -, hLΛ, -⟩ := hstd
  have h' : Λ * (1000000 * Δ) = 1000000 * Δ * Λ := by ring
  linarith

theorem segment_am0_param (C : StageChain P Kj Ξ Γ S eg c cw)
    (i : RetainedMarkerIndex P.toLocalChartFamily) :
    ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, cgpMarkerCutoff P.toLocalChartFamily i p = 0 →
      |blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero i)
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.E p)| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily i) / 32 := by
  intro p t ht hp
  exact C.segment_am0 i p hp _ ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩

theorem coordinate_lt_of_ratio_on_segment (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (i : RetainedMarkerIndex P.toLocalChartFamily) :
    ∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
      9 / 10 * ρ (cgpMarkerCentre P.toLocalChartFamily i) <
        blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero i)
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.E p) →
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero i)
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.E p)‖ ≤
        4 * ℓ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero i)
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.E p) →
      0 < cgpMarkerCutoff P.toLocalChartFamily i p ∧
        p ∈ ball (cgpMarkerCentre P.toLocalChartFamily i)
          (cgpMarkerDomain P.toLocalChartFamily i * ρ (cgpMarkerCentre P.toLocalChartFamily i)) ∧
        ‖cgpCoord P.toLocalChartFamily P.zero (cgpMarkerTag P.toLocalChartFamily P.zero i) p‖ <
          401 / 100 * ℓ := by
  intro p t ht hmark hratio
  have hstd := by
    rcases C with ⟨hstd0, -, -, -, -, -, -, -, -⟩
    exact hstd0
  obtain ⟨hΛ, hΔ, -, -, -, -, -, -, hσs, hσs1, -, -, -⟩ := hstd
  have hΔ0 : 0 < Δ := by linarith
  obtain ⟨hpos, hη⟩ := segment_localization P.toLocalChartFamilyQ P.zero hΔ hσs hσs1 hΛ
    C.small_scale_bound C.E hc hℓ i (C.segment_am0_param i) C.stage_error_lt.2.2 p t ht hmark
    hratio
  exact ⟨hpos, cgpMarkerCutoff_ne_zero P.toLocalChartFamily hΔ0 i p hpos.ne', hη⟩

theorem circle (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (j : P.circle.finite_centres.toFinset) :
    ∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
      9 / 10 * ρ j.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inl j) ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.E p) →
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl j)
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.E p)‖ ≤
        4 * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl j)
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.E p) →
      p ∈ ball j.1 (200 * ρ j.1) ∧
        ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 401 / 100 ∧
        P.circle.cutoff j.1 p = 1 := by
  intro p t ht hmark hratio
  obtain ⟨-, hdom, hη⟩ := C.coordinate_lt_of_ratio_on_segment hc le_rfl (.inl j) p t ht hmark
    (by rw [mul_one]; exact hratio)
  have hp : p ∈ ball j.1 (200 * ρ j.1) := hdom
  have hη' : ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 401 / 100 := by
    have h1 : ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 401 / 100 * 1 := hη
    linarith
  exact ⟨hp, hη', circle_cutoff_eq_one_of_coord_le P.toLocalChartFamilyQ P.zero j hp
    (by linarith)⟩

theorem slim_cutoff_and_coordinate_of_marker_ratio (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (j : P.slim.finite_centres.toFinset) :
    ∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
      9 / 10 * ρ j.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inl j)) ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.E p) →
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl j))
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.E p)‖ ≤
        4 * (10 ^ 5 * Δ) * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inl j)) ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.E p) →
      p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
        |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| <
          401 / 100 * (10 ^ 5 * Δ) ∧
        P.slim.cutoff j.1 p = 1 := by
  intro p t ht hmark hratio
  have hstd := by
    rcases C with ⟨hstd0, -, -, -, -, -, -, -, -⟩
    exact hstd0
  obtain ⟨-, hΔ, -⟩ := hstd
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hℓ : (1 : ℝ) ≤ 10 ^ 5 * Δ := by nlinarith
  obtain ⟨-, hdom, hη⟩ := C.coordinate_lt_of_ratio_on_segment hc hℓ (.inr (.inl j)) p t ht hmark hratio
  have hp : p ∈ ball j.1 (1000000 * Δ * ρ j.1) := hdom
  change ‖planeAxis ((P.slim.centre j.1 hj).coord p)‖ < 401 / 100 * (10 ^ 5 * Δ) at hη
  rw [norm_planeAxis] at hη
  refine ⟨hp, hη, ?_⟩
  rw [slimFamily_cutoff_eq P.toLocalChartFamily hj]
  refine (P.slim.centre j.1 hj).cutoff_eq_one_of_abs_coord_le ?_ ?_
  · convert hp using 2
    norm_num
  · nlinarith

theorem edge_cutoff_and_coordinate_of_marker_ratio (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (j : P.edge.finite_centres.toFinset) :
    ∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
      9 / 10 * ρ j.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl j))) ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p +
            t • C.E p) →
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl j)))
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.E p)‖ ≤
        4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl j))) ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p +
            t • C.E p) →
      0 < P.edge.cutoff j.1 p ∧ p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
        |P.edge.coord j.1 p| < 401 / 100 * Δ := by
  intro p t ht hmark hratio
  have hstd := by
    rcases C with ⟨hstd0, -, -, -, -, -, -, -, -⟩
    exact hstd0
  obtain ⟨-, hΔ, -⟩ := hstd
  obtain ⟨hpos, hdom, hη⟩ := C.coordinate_lt_of_ratio_on_segment hc hΔ (.inr (.inr j)) p t ht hmark hratio
  change ‖planeAxis (P.edge.coord j.1 p)‖ < 401 / 100 * Δ at hη
  rw [norm_planeAxis] at hη
  exact ⟨hpos, hdom, hη⟩

end StageChain

theorem circle_slim_edge_pointwise_bounds {vs ζ Λz : ℝ} {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000) (p : X) :
    (∀ j : P.circle.finite_centres.toFinset,
      9 / 10 * ρ j.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inl j) (C.E p) →
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl j)
          (C.E p)‖ ≤
        4 * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl j)
          (C.E p) →
      P.circle.cutoff j.1 p = 1) ∧
    (∀ j : P.slim.finite_centres.toFinset,
      9 / 10 * ρ j.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inl j)) (C.E p) →
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl j))
          (C.E p)‖ ≤
        4 * (10 ^ 5 * Δ) * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inl j)) (C.E p) →
      P.slim.cutoff j.1 p = 1) ∧
    ∀ j : P.edge.finite_centres.toFinset,
      9 / 10 * ρ j.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl j))) (C.E p) →
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl j))) (C.E p)‖ ≤
        4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl j))) (C.E p) →
      |P.edge.coord j.1 p| < 401 / 100 * Δ := by
  have h1 : (1 - (1 : ℝ)) • cgpGlobalMap P.toLocalChartFamily P.zero p + (1 : ℝ) • C.E p =
      C.E p := by
    rw [sub_self, zero_smul, zero_add, one_smul]
  have ht : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun j hm hr => ?_, fun j hm hr => ?_, fun j hm hr => ?_⟩
  · exact (C.circle hc j p 1 ht (by rw [h1]; exact hm) (by rw [h1]; exact hr)).2.2
  · exact (C.slim_cutoff_and_coordinate_of_marker_ratio hc j p 1 ht (by rw [h1]; exact hm) (by rw [h1]; exact hr)).2.2
  · exact (C.edge_cutoff_and_coordinate_of_marker_ratio hc j p 1 ht (by rw [h1]; exact hm) (by rw [h1]; exact hr)).2.2

end DifferentialGeometry.Geometry.Collapse
