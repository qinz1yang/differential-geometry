module

public import DifferentialGeometry.Geometry.Fibration.StageChainCircleFibration
public import DifferentialGeometry.Geometry.Fibration.SlimLevelSet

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
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace StageChainWithPlanes

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem circle_stage_fibre (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hW : w ∈ C.toChain.finalBase 0)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset)
    (hm : 9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inl i) w)
    (hr : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w‖ <
      4 * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w) :
    ∃ w₀ ∈ C.toChain.circlePatch i, C.toChain.laterTransport 0 w₀ = w ∧
      C.toChain.stageMap 0 ⁻¹' {w₀} =
        (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p)) ⁻¹'
          {w} := by
  have hπ : ∀ y, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection y = y :=
    gafStageQ_zero_starProjection P.toLocalChartAtlas
  have hY : ∀ p, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) = w →
      p ∈ circleChartDomain P.toLocalChartAtlas i := by
    intro p hp
    rw [hπ] at hp
    have h1 : (1 - (1 : ℝ)) • cgpGlobalMap P.toLocalChartFamily P.zero p +
        (1 : ℝ) • C.toChain.E p = w := by
      rw [sub_self, zero_smul, zero_add, one_smul, hp]
    obtain ⟨hpi, hη, -⟩ := C.toChain.circle hc i p 1 ⟨zero_le_one, le_rfl⟩
      (by rw [h1]; exact hm) (by rw [h1]; exact hr.le)
    exact ⟨hpi, by linarith⟩
  obtain ⟨p₀, hp₀⟩ := C.circle_onto w hW
  have hWm := C.mem_circleBase i (hY p₀ hp₀)
  rw [hp₀, C.toChain.finalBase_inter_circle i] at hWm
  obtain ⟨w₀, hw₀, hΘ⟩ := hWm
  have hbij := (C.toChain.circle_chart_one_sheet C.rough i).1
  have hret : ∀ y, ((ρ i.1)⁻¹ • gafCircleVector P.toLocalChartAtlas i) (C.toChain.laterTransport 0 y) =
      ((ρ i.1)⁻¹ • gafCircleVector P.toLocalChartAtlas i) y := fun y => by
    simp only [FunLike.coe_smul, Pi.smul_apply, (C.toChain.theta_retains_circle i y).1]
  refine ⟨w₀, hw₀, hΘ, ?_⟩
  ext p
  constructor
  · intro hp
    have hp' : C.toChain.stageMap 0 p = w₀ := hp
    change (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) = w
    rw [C.toChain.factor 0 p, hp', hΘ]
  · intro hp
    have hp' : (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) = w := hp
    have hpY := hY p hp'
    have hpV := C.toChain.circle_mem_patch_of_domain5 i hpY.1 hpY.2
    change C.toChain.stageMap 0 p = w₀
    refine hbij.injOn hpV hw₀ ?_
    rw [← hret (C.toChain.stageMap 0 p), ← C.toChain.factor 0 p, hp', ← hΘ, hret]

end StageChainWithPlanes

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem slim_submersion (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset) (p : X)
    (hm : 9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inl i)) ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p)))
    (hr : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i))
        ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p))‖ <
      4 * (10 ^ 5 * Δ) * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inl i)) ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p))) :
    p ∈ slimChartDomain P i ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (C.slimChartCoord i) p) := by
  have hj := (Set.Finite.mem_toFinset _).mp i.2
  set cc := P.slim.centre i.1 hj with hcc
  have hri := hρ i.1
  have hstd : 0 ≤ Λ ∧ 1 ≤ Δ ∧ μ ≤ 1 / 100 ∧ τ ≤ 1 / 100 ∧ 1000000 * Δ * Λ < 1 / 100000 ∧
      4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax ∧ e < 1 / 40 ∧ 1600 * (1000000 * Δ) ≤ T ∧
      0 ≤ σs ∧ σs ≤ 1 / 100 ∧ σc ∈ Icc (0 : ℝ) 1 ∧ γc ∈ Icc (0 : ℝ) 1 ∧ εr ∈ Icc (0 : ℝ) 1 := by
    cases C
    assumption
  obtain ⟨-, hΔ1, -⟩ := hstd
  have hball : ball i.1 (1000000 * Δ * ρ i.1) = ball i.1 (10 ^ 6 * Δ * ρ i.1) := by norm_num
  have hmk := marker_stageQ P.toLocalChartFamily P.zero (st := 2) (t := .inr (.inl i))
    (slim_marker_mem_cgpSlimProjectionTags P.toLocalChartFamily P.zero i) (C.E p)
  have hvk := vector_stageQ P.toLocalChartFamily P.zero (st := 2) (t := .inr (.inl i))
    (slim_marker_mem_cgpSlimProjectionTags P.toLocalChartFamily P.zero i) (C.E p)
  rw [hmk] at hm
  rw [hmk, hvk] at hr
  have h1 : (1 - (1 : ℝ)) • cgpGlobalMap P.toLocalChartFamily P.zero p + (1 : ℝ) • C.E p =
      C.E p := by
    rw [sub_self, zero_smul, zero_add, one_smul]
  obtain ⟨hpi, hη, -⟩ := C.slim_cutoff_and_coordinate_of_marker_ratio hc i p 1 ⟨zero_le_one, le_rfl⟩
    (by rw [h1]; exact hm) (by rw [h1]; exact hr.le)
  refine ⟨⟨hpi, by nlinarith only [hη, hΔ1]⟩, ?_⟩
  obtain ⟨H, hH, hder⟩ := C.slim_derivative
  have hyd : dist p i.1 < 91 / 100 * (10 ^ 6 * Δ) * ρ i.1 :=
    cc.dist_lt_of_abs_coord_le (hball ▸ hpi) (by nlinarith only [hη, abs_nonneg (cc.coord p)])
  obtain ⟨w, hw1, hw⟩ := cc.derivative hyd
  set d : ℝ := mvfderiv 𝓘(ℝ, E3) cc.coord p w with hd
  have hd0 : 0 < d := by linarith only [hw]
  refine surjective_of_right_inverse_perturbation_nu
    (show E3 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) cc.coord p)
    (show E3 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (C.slimChartCoord i) p)
    (ContinuousLinearMap.toSpanSingleton ℝ (d⁻¹ • w)) ?_
    (fun v => Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner p v v)) (c := max H 0) (K := 4 / 3)
    (fun t => ?_) (fun v => ?_) (le_max_right _ _) ?_
  · refine ContinuousLinearMap.ext fun t => ?_
    change (mvfderiv 𝓘(ℝ, E3) cc.coord p) (t • d⁻¹ • w) = t
    rw [map_smul, map_smul, ← hd, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hd0.ne', mul_one]
  · change Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner p (t • d⁻¹ • w) (t • d⁻¹ • w)) ≤ 4 / 3 * ‖t‖
    have hsc : g.inner p (t • d⁻¹ • w) (t • d⁻¹ • w) = (t * d⁻¹) ^ 2 * g.inner p w w := by
      rw [smul_smul, map_smul, map_smul]
      simp only [smul_apply, smul_eq_mul]
      ring
    rw [hsc, show (ρ i.1)⁻¹ ^ 2 * ((t * d⁻¹) ^ 2 * g.inner p w w) =
      (t * d⁻¹) ^ 2 * ((ρ i.1)⁻¹ ^ 2 * g.inner p w w) by ring, hw1, mul_one,
      Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hd0), Real.norm_eq_abs]
    have h43 : d⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ hd0 (by norm_num)]
      linarith only [hw]
    calc |t| * d⁻¹ ≤ |t| * (4 / 3) := mul_le_mul_of_nonneg_left h43 (abs_nonneg t)
      _ = 4 / 3 * |t| := by ring
  · rw [Real.norm_eq_abs]
    refine (hder i p hpi (by nlinarith only [hη, hΔ1]) v).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  · have : max H 0 < 1 / 1000 := max_lt (hH.trans hc) (by norm_num)
    linarith only [this]

end StageChain

namespace StageChainWithAdjustmentBound

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}

theorem circle_stage_fibre_connected (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10)
    (w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hW : w ∈ C.toChain.finalBase 0)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset)
    (hm : 9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inl i) w)
    (hr : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w‖ <
      4 * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w) :
    ∃ w₀ ∈ C.toChain.circlePatch i, C.toChain.laterTransport 0 w₀ = w ∧
      IsConnected (C.toChain.stageMap 0 ⁻¹' {w₀}) := by
  obtain ⟨w₀, hw₀, hΘ, heq⟩ := C.toStageChainWithPlanes.circle_stage_fibre C.c_two_lt w hW i hm hr
  refine ⟨w₀, hw₀, hΘ, ?_⟩
  rw [heq]
  exact (C.toStageChainWithPlanes.circle_whole_fibre C.c_two_lt hβ hd w hW i hm hr).2.2.2

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
