module

public import DifferentialGeometry.Geometry.Collapse.Fibration.MarkerPlateau
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChain
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainWitness
public import DifferentialGeometry.Analysis.Calculus.LinearPerturbation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem ratio_lt_of_full_block {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (u : H →L[ℝ] W) (v : H →L[ℝ] ℝ) (hu : ‖u‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) {F E : H} {η : W} {R ρ c₃ ℓ : ℝ} (hR : 0 < R) (hℓ : 1 ≤ ℓ)
    (hc₃ : c₃ < 1 / 1000) (huF : u F = R • η) (hvF : v F = R) (hη : ‖η‖ ≤ 7 / 2 * ℓ)
    (hE : ‖E - F‖ < c₃ * ρ) (hρ0 : 0 < ρ) (hρ : ρ ≤ 5 * R / 4) :
    9 / 10 * R < v E ∧ ‖u E‖ < 4 * ℓ * v E := by
  have hc0 : 0 < c₃ := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hρ0.le
    linarith [norm_nonneg (E - F)]
  have hd : ‖E - F‖ < R / 800 := by
    have h1 : c₃ * ρ ≤ c₃ * (5 * R / 4) := mul_le_mul_of_nonneg_left hρ hc0.le
    have h2 : c₃ * (5 * R / 4) < 1 / 1000 * (5 * R / 4) :=
      mul_lt_mul_of_pos_right hc₃ (by linarith)
    linarith
  have hvE : |v E - R| ≤ ‖E - F‖ := by
    rw [← hvF, ← map_sub, ← Real.norm_eq_abs]
    exact (v.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hv)
  have huE : ‖u E - R • η‖ ≤ ‖E - F‖ := by
    rw [← huF, ← map_sub]
    exact (u.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)
  have hv1 : R - ‖E - F‖ ≤ v E := by linarith [neg_abs_le (v E - R)]
  have hu1 : ‖u E‖ ≤ R * (7 / 2 * ℓ) + ‖E - F‖ := by
    have h := norm_le_insert' (u E) (R • η)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR] at h
    have h' : R * ‖η‖ ≤ R * (7 / 2 * ℓ) := mul_le_mul_of_nonneg_left hη hR.le
    linarith
  have hkey : ‖E - F‖ * (1 + 4 * ℓ) < ℓ * R / 2 := by
    have h1 : ‖E - F‖ * (1 + 4 * ℓ) ≤ ‖E - F‖ * (5 * ℓ) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    have h2 : ‖E - F‖ * (5 * ℓ) < R / 800 * (5 * ℓ) :=
      mul_lt_mul_of_pos_right hd (by linarith)
    nlinarith
  refine ⟨by linarith, ?_⟩
  have h4 : 4 * ℓ * (R - ‖E - F‖) ≤ 4 * ℓ * v E :=
    mul_le_mul_of_nonneg_left hv1 (by linarith)
  nlinarith

theorem coordinate_close_of_full_block {H W : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup W] [NormedSpace ℝ W] (u : H →L[ℝ] W) (hu : ‖u‖ ≤ 1)
    {F E : H} {η : W} {R ρ c₃ ℓ : ℝ} (hR : 0 < R) (hℓ : 1 ≤ ℓ) (hc₃ : c₃ < 1 / 1000)
    (huF : u F = R • η) (hE : ‖E - F‖ < c₃ * ρ) (hρ0 : 0 < ρ) (hρ : ρ ≤ 5 * R / 4) :
    ‖R⁻¹ • u E - η‖ < 1 / 800 ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ a : W, ‖a‖ < 4 * ℓ → (1 - τ) • η + τ • (R⁻¹ • u E) = a →
        ‖η‖ < 401 / 100 * ℓ := by
  have hc0 : 0 ≤ c₃ := by
    by_contra h
    have hlt : c₃ < 0 := lt_of_not_ge h
    have := mul_nonpos_of_nonpos_of_nonneg hlt.le hρ0.le
    linarith [norm_nonneg (E - F)]
  have hclose := norm_inv_smul_sub_le_of_linear_perturbation u hu hR huF hE hρ hc0 (by
    have h := mul_lt_mul_of_pos_right hc₃ (by norm_num : (0 : ℝ) < 5 / 4)
    linarith)
  refine ⟨hclose, fun τ hτ a ha hlev => ?_⟩
  have h : η = a - τ • (R⁻¹ • u E - η) := by
    rw [← hlev, smul_sub, sub_smul, one_smul]
    abel
  have h1 : ‖τ • (R⁻¹ • u E - η)‖ ≤ 1 / 800 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
    have := mul_le_mul hτ.2 hclose.le (norm_nonneg _) zero_le_one
    linarith
  rw [h]
  have h2 := norm_sub_le a (τ • (R⁻¹ • u E - η))
  linarith

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

open Classical in
theorem vector_stageQ {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
    [∀ a, MetricSpace (C a)] {o : ∀ a, C a}
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) {st : Fin 3} {t : GlobalBlockIndex L Z}
    (ht : t ∈ gafStageTags L Z st) (y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) :
    blockVectorCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) t ((gafStageQ L Z st).starProjection y) =
      blockVectorCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) t y := by
  simp only [gafStageQ_starProjection L Z st, blockVectorCLM_apply, DifferentialGeometry.Geometry.Metric.blockRestrict_apply,
    ite_eq_left ht]

def circleRatio (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V) : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  ⋃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
    {w | 9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inl i) w ∧
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w‖ <
        4 * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w}

def slimRatio (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V) : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  ⋃ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
    {w | 9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inl i)) w ∧
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i)) w‖ <
        4 * (10 ^ 5 * Δ) * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inl i)) w}

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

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
    rcases C with ⟨-, -, conditions, -⟩
    exact conditions.std
  obtain ⟨hΛ, hΔ, -, -, -, -, -, -, hσs, hσs1, -, -, -⟩ := hstd
  have hΔ0 : 0 < Δ := by linarith
  obtain ⟨hpos, hη⟩ := segment_localization P.toLocalChartFamilyQ P.zero hΔ hσs hσs1 hΛ
    C.small C.E hc hℓ i (C.segment_am0_param i) C.stage_error_lt.2.2 p t ht hmark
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
    rcases C with ⟨-, -, conditions, -⟩
    exact conditions.std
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
    rcases C with ⟨-, -, conditions, -⟩
    exact conditions.std
  obtain ⟨-, hΔ, -⟩ := hstd
  obtain ⟨hpos, hdom, hη⟩ := C.coordinate_lt_of_ratio_on_segment hc hΔ (.inr (.inr j)) p t ht hmark hratio
  change ‖planeAxis (P.edge.coord j.1 p)‖ < 401 / 100 * Δ at hη
  rw [norm_planeAxis] at hη
  exact ⟨hpos, hdom, hη⟩

end StageChain

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem marker_bounds (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000) {ℓ : ℝ}
    (hℓ : 1 ≤ ℓ) (i : RetainedMarkerIndex P.toLocalChartFamily) :
    ∀ p, 9 / 10 * ρ (cgpMarkerCentre P.toLocalChartFamily i) <
        blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero i) (C.E p) →
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero i) (C.E p) <
        (1 + 1 / 800) * ρ (cgpMarkerCentre P.toLocalChartFamily i) ∧
      (‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero i) (C.E p)‖ <
          4 * ℓ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
            (cgpMarkerTag P.toLocalChartFamily P.zero i) (C.E p) →
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero i) (C.E p)‖ <
          11 / 2 * ℓ * ρ (cgpMarkerCentre P.toLocalChartFamily i)) := by
  obtain ⟨hΛ, hΔ, -, -, -, -, -, -, hσs, hσs1, -, -, -⟩ := C.conditions.std
  exact Collapse.marker_bounds P.toLocalChartFamilyQ P.zero hΔ hσs hσs1 hΛ C.small C.E hc
    hℓ i (C.prefix_am0.2.2 i) C.stage_error_lt.2.2

theorem proper (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3)
    (B : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) :
    IsProperMap (B.restrictPreimage
      (fun p => (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p))) ∧
    ∀ Kc : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsCompact Kc →
      IsCompact ((fun p => (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p)) ⁻¹'
        Kc) := by
  have hcont : Continuous
      (fun p => (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p)) :=
    (gafStageQ P.toLocalChartFamily P.zero st).starProjection.continuous.comp
      C.stage_smooth.2.2.continuous
  have hp := hcont.isProperMap
  exact ⟨hp.restrictPreimage B, fun Kc hK => hp.isCompact_preimage hK⟩

theorem circle_full_block (C : StageChain P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (200 * ρ i.1)) (hη : ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ ≤ 8)
        :
    P.circle.cutoff i.1 p = 1 ∧
      blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i)
          (cgpGlobalMap P.toLocalChartFamily P.zero p) =
        ρ i.1 • cgpCoord P.toLocalChartFamily P.zero (.inl i) p ∧
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i)
          (cgpGlobalMap P.toLocalChartFamily P.zero p) = ρ i.1 ∧
      ρ p ≤ 5 * ρ i.1 / 4 := by
  obtain ⟨hΛ, hΔ, -, -, -, -, -, -, hσs, hσs1, -, -, -⟩ := C.conditions.std
  have hcut : P.circle.cutoff i.1 p = 1 :=
    circle_cutoff_eq_one_of_coord_le P.toLocalChartFamilyQ P.zero i hpi hη
  have hcut' : cgpMarkerCutoff P.toLocalChartFamily (.inl i) p = 1 := hcut
  obtain ⟨hu, hv⟩ := cgpGlobalMap_markerBlock P.toLocalChartFamily P.zero (.inl i) p
  rw [hcut', mul_one] at hu hv
  have hsc := cgpMarkerCutoff_scale P.toLocalChartFamily P.zero hΔ hσs hσs1 hΛ
    C.small (.inl i) p (by rw [hcut']; exact one_pos)
  exact ⟨hcut, hu, hv, hsc.2⟩

theorem slim_full_block (C : StageChain P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (1000000 * Δ * ρ i.1))
    (hη : |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤ 8 * (10 ^ 5 * Δ)) :
    P.slim.cutoff i.1 p = 1 ∧
      blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i))
          (cgpGlobalMap P.toLocalChartFamily P.zero p) =
        ρ i.1 • planeAxis ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p) ∧
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i))
          (cgpGlobalMap P.toLocalChartFamily P.zero p) = ρ i.1 ∧
      ρ p ≤ 5 * ρ i.1 / 4 := by
  obtain ⟨hΛ, hΔ, -, -, -, -, -, -, hσs, hσs1, -, -, -⟩ := C.conditions.std
  have hj := (Set.Finite.mem_toFinset _).mp i.2
  have hcut : P.slim.cutoff i.1 p = 1 := by
    rw [slimFamily_cutoff_eq P.toLocalChartFamily hj]
    refine (P.slim.centre i.1 hj).cutoff_eq_one_of_abs_coord_le ?_ ?_
    · convert hpi using 2
      norm_num
    · linarith
  have hcut' : cgpMarkerCutoff P.toLocalChartFamily (.inr (.inl i)) p = 1 := hcut
  obtain ⟨hu, hv⟩ := cgpGlobalMap_markerBlock P.toLocalChartFamily P.zero (.inr (.inl i)) p
  rw [hcut', mul_one] at hu hv
  have hsc := cgpMarkerCutoff_scale P.toLocalChartFamily P.zero hΔ hσs hσs1 hΛ
    C.small (.inr (.inl i)) p (by rw [hcut']; exact one_pos)
  exact ⟨hcut, hu, hv, hsc.2⟩

theorem circle_first_inclusion (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (200 * ρ i.1))
    (hη : ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ ≤ 7 / 2) :
    (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p) ∈ circleRatio P := by
  obtain ⟨-, hu, hv, hsc⟩ := C.circle_full_block i hpi (by linarith)
  have key := ratio_lt_of_full_block
    (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i))
    (blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i))
    (norm_blockVectorCLM_le _) (norm_blockMarkerCLM_le _) (hρ i.1) le_rfl hc hu hv
    (by rw [mul_one]; exact hη) (C.stage_error_lt.2.2 p) (hρ p) hsc
  refine mem_iUnion.mpr ⟨i, ?_⟩
  have hm := marker_stageQ P.toLocalChartFamily P.zero (st := 0) (t := .inl i)
    (Finset.mem_univ _) (C.E p)
  have hw := vector_stageQ P.toLocalChartFamily P.zero (st := 0) (t := .inl i)
    (Finset.mem_univ _) (C.E p)
  rw [mem_ofPred_eq, hm, hw]
  rw [mul_one] at key
  exact key

theorem slim_first_inclusion (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (1000000 * Δ * ρ i.1))
    (hη : |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤
      7 / 2 * (10 ^ 5 * Δ)) :
    (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p) ∈ slimRatio P := by
  obtain ⟨-, hΔ, -⟩ := C.conditions.std
  have hℓ : (1 : ℝ) ≤ 10 ^ 5 * Δ := by nlinarith
  obtain ⟨-, hu, hv, hsc⟩ := C.slim_full_block i hpi (by nlinarith)
  have key := ratio_lt_of_full_block
    (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i)))
    (blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i)))
    (norm_blockVectorCLM_le _) (norm_blockMarkerCLM_le _) (hρ i.1) hℓ hc hu hv
    (by rw [norm_planeAxis]; exact hη) (C.stage_error_lt.2.2 p) (hρ p) hsc
  refine mem_iUnion.mpr ⟨i, ?_⟩
  have hm := marker_stageQ P.toLocalChartFamily P.zero (st := 2) (t := .inr (.inl i))
    (slim_marker_mem_cgpSlimProjectionTags P.toLocalChartFamily P.zero i) (C.E p)
  have hw := vector_stageQ P.toLocalChartFamily P.zero (st := 2) (t := .inr (.inl i))
    (slim_marker_mem_cgpSlimProjectionTags P.toLocalChartFamily P.zero i) (C.E p)
  rw [mem_ofPred_eq, hm, hw]
  exact key

theorem circle_total_subset (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (p : X)
    (hp : (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p) ∈ circleRatio
        P) :
    ∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset, p ∈ ball i.1 (200 * ρ i.1) ∧
      ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ < 401 / 100 ∧
      P.circle.cutoff i.1 p = 1 := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  have hm := marker_stageQ P.toLocalChartFamily P.zero (st := 0) (t := .inl i)
    (Finset.mem_univ _) (C.E p)
  have hw := vector_stageQ P.toLocalChartFamily P.zero (st := 0) (t := .inl i)
    (Finset.mem_univ _) (C.E p)
  rw [mem_ofPred_eq, hm, hw] at hi
  have h1 : (1 - (1 : ℝ)) • cgpGlobalMap P.toLocalChartFamily P.zero p + (1 : ℝ) • C.E p =
      C.E p := by
    rw [sub_self, zero_smul, zero_add, one_smul]
  exact ⟨i, C.circle hc i p 1 ⟨zero_le_one, le_rfl⟩ (by rw [h1]; exact hi.1)
    (by rw [h1]; exact hi.2.le)⟩

theorem slim_total_subset (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (p : X)
    (hp : (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p) ∈ slimRatio P) :
    ∃ i : P.toLocalChartFamily.slim.finite_centres.toFinset, p ∈ ball i.1 (1000000 * Δ * ρ i.1) ∧
      |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| <
        401 / 100 * (10 ^ 5 * Δ) ∧
      P.slim.cutoff i.1 p = 1 := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  have hm := marker_stageQ P.toLocalChartFamily P.zero (st := 2) (t := .inr (.inl i))
    (slim_marker_mem_cgpSlimProjectionTags P.toLocalChartFamily P.zero i) (C.E p)
  have hw := vector_stageQ P.toLocalChartFamily P.zero (st := 2) (t := .inr (.inl i))
    (slim_marker_mem_cgpSlimProjectionTags P.toLocalChartFamily P.zero i) (C.E p)
  rw [mem_ofPred_eq, hm, hw] at hi
  have h1 : (1 - (1 : ℝ)) • cgpGlobalMap P.toLocalChartFamily P.zero p + (1 : ℝ) • C.E p =
      C.E p := by
    rw [sub_self, zero_smul, zero_add, one_smul]
  exact ⟨i, C.slim_cutoff_and_coordinate_of_marker_ratio hc i p 1 ⟨zero_le_one, le_rfl⟩ (by rw [h1]; exact hi.1)
    (by rw [h1]; exact hi.2.le)⟩

theorem circle_coordinate (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (200 * ρ i.1)) (hη : ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ < 5)
        :
    ‖(ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i)
        ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p)) -
      cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ < 1 / 800 ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : ℝ², ‖a‖ < 4 →
      (1 - t) • cgpCoord P.toLocalChartFamily P.zero (.inl i) p + t • ((ρ i.1)⁻¹ •
        blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i)
          ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p))) = a →
      ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ < 401 / 100 := by
  obtain ⟨-, hu, -, hsc⟩ := C.circle_full_block i hpi (by linarith)
  have hw := vector_stageQ P.toLocalChartFamily P.zero (st := 0) (t := .inl i)
    (Finset.mem_univ _) (C.E p)
  rw [hw]
  obtain ⟨k1, k2⟩ := coordinate_close_of_full_block
    (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i))
    (norm_blockVectorCLM_le _) (hρ i.1) le_rfl hc hu (C.stage_error_lt.2.2 p) (hρ p) hsc
  refine ⟨k1, fun t ht a ha hlev => ?_⟩
  have h := k2 t ht a (by linarith) hlev
  linarith

theorem slim_coordinate (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (1000000 * Δ * ρ i.1))
    (hη : |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| < 5 * (10 ^ 5 * Δ)) :
    ‖(ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inl i)) ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p)) -
      planeAxis ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p)‖ < 1 / 800 ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : ℝ², ‖a‖ < 4 * (10 ^ 5 * Δ) →
      (1 - t) • planeAxis ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p) +
          t • ((ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
            (.inr (.inl i)) ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p))) =
        a →
      |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| <
        401 / 100 * (10 ^ 5 * Δ) := by
  obtain ⟨-, hΔ, -⟩ := C.conditions.std
  have hℓ : (1 : ℝ) ≤ 10 ^ 5 * Δ := by nlinarith
  obtain ⟨-, hu, -, hsc⟩ := C.slim_full_block i hpi (by nlinarith)
  have hw := vector_stageQ P.toLocalChartFamily P.zero (st := 2) (t := .inr (.inl i))
    (slim_marker_mem_cgpSlimProjectionTags P.toLocalChartFamily P.zero i) (C.E p)
  rw [hw]
  obtain ⟨k1, k2⟩ := coordinate_close_of_full_block
    (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i)))
    (norm_blockVectorCLM_le _) (hρ i.1) hℓ hc hu (C.stage_error_lt.2.2 p) (hρ p) hsc
  refine ⟨k1, fun t ht a ha hlev => ?_⟩
  have h := k2 t ht a ha hlev
  rwa [norm_planeAxis] at h

theorem circle_interface (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (W : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) :
    (∀ p, (∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
        p ∈ ball i.1 (200 * ρ i.1) ∧ ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ ≤ 7 / 2) →
      (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p) ∈ W →
      (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p) ∈
        W ∩ circleRatio P) ∧
    (∀ p, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p) ∈
        W ∩ circleRatio P →
      ∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset, p ∈ ball i.1 (200 * ρ i.1) ∧
        ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ < 401 / 100 ∧
        P.circle.cutoff i.1 p = 1) ∧
    IsProperMap ((W ∩ circleRatio P).restrictPreimage
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p))) :=
  ⟨fun p hp hW => by
      obtain ⟨i, hpi, hη⟩ := hp
      exact ⟨hW, C.circle_first_inclusion (p := p) hc i hpi hη⟩,
    fun p hp => C.circle_total_subset hc p hp.2, (C.proper 0 _).1⟩

theorem slim_interface (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (W : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) :
    (∀ p, (∃ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
        p ∈ ball i.1 (1000000 * Δ * ρ i.1) ∧
        |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤
          7 / 2 * (10 ^ 5 * Δ)) →
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p) ∈ W →
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p) ∈
        W ∩ slimRatio P) ∧
    (∀ p, (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p) ∈
        W ∩ slimRatio P →
      ∃ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
        p ∈ ball i.1 (1000000 * Δ * ρ i.1) ∧
        |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| <
          401 / 100 * (10 ^ 5 * Δ) ∧
        P.slim.cutoff i.1 p = 1) ∧
    IsProperMap ((W ∩ slimRatio P).restrictPreimage
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p))) :=
  ⟨fun p hp hW => by
      obtain ⟨i, hpi, hη⟩ := hp
      exact ⟨hW, C.slim_first_inclusion (p := p) hc i hpi hη⟩,
    fun p hp => C.slim_total_subset hc p hp.2, (C.proper 2 _).1⟩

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

theorem circle_and_slim_ratio_membership {vs ζ Λz : ℝ} {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (W₁ W₃ : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) :
    (∀ p, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p) ∈
        W₁ ∩ circleRatio P.toLocalChartAtlas →
      ∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
        ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ < 5 ∧ P.circle.cutoff i.1 p = 1) ∧
    (∀ p, (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p) ∈
        W₃ ∩ slimRatio P.toLocalChartAtlas →
      ∃ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
        |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| < 5 * (10 ^ 5 * Δ) ∧
        P.slim.cutoff i.1 p = 1) ∧
    (∀ (i : P.toLocalChartFamily.circle.finite_centres.toFinset) p,
      p ∈ ball i.1 (200 * ρ i.1) → ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ ≤ 7 / 2 →
      (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p) ∈ W₁ →
      (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p) ∈
        W₁ ∩ circleRatio P.toLocalChartAtlas) ∧
    ∀ (i : P.toLocalChartFamily.slim.finite_centres.toFinset) p,
      p ∈ ball i.1 (1000000 * Δ * ρ i.1) →
      |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤ 7 / 2 * (10 ^ 5 * Δ) →
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p) ∈ W₃ →
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p) ∈
        W₃ ∩ slimRatio P.toLocalChartAtlas := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, -, hη, hcut⟩ := C.circle_total_subset hc p hp.2
    exact ⟨i, hη.trans (by norm_num), hcut⟩
  · intro p hp
    obtain ⟨i, -, hη, hcut⟩ := C.slim_total_subset hc p hp.2
    have h0 : (0 : ℝ) ≤ 10 ^ 5 * Δ := by
      nlinarith only [abs_nonneg ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p),
        hη]
    exact ⟨i, hη.trans_le (mul_le_mul_of_nonneg_right (by norm_num) h0), hcut⟩
  · intro i p hpi hη hW
    exact ⟨hW, C.circle_first_inclusion hc i hpi hη⟩
  · intro i p hpi hη hW
    exact ⟨hW, C.slim_first_inclusion hc i hpi hη⟩

end DifferentialGeometry.Geometry.Collapse
