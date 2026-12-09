module

public import DifferentialGeometry.Analysis.Calculus.Cutoff.EdgeNetworkProfiles
public import DifferentialGeometry.Analysis.Calculus.Cutoff.IntervalProfiles
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeGraphBlocks
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeZeroComparison
public import DifferentialGeometry.Geometry.Collapse.Fibration.SlimRankTiers
public import DifferentialGeometry.Geometry.Metric.Approximation.EndpointProductLifts

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace


section Marker

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

theorem EdgeFamily.le_of_cutoff_eq_one
    (F : EdgeFamily X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc) (hΔ : 0 < Δ) {j x : X}
    (h : F.cutoff j x = 1) :
    j ∈ F.centres ∧ x ∈ ball j (100 * Δ * ρ j) ∧ |F.coord j x| ≤ 8 * Δ ∧
      F.smoothing x / ρ x ≤ 8 * Δ := by
  obtain ⟨hj, hball, -, -⟩ := F.mem_of_cutoff_ne_zero hΔ (by rw [h]; exact one_ne_zero)
  have hx : x ∈ ball j (100 * Δ * ρ j) := by
    have hh := (inv_mul_lt_iff₀ (hρ j)).mp hball
    rw [mem_ball]
    linarith
  rw [F.cutoff_eq_formula hj hx] at h
  have h1 := intervalPlateauProfile_mem_Icc (-9) (-8) 8 9 (F.coord j x / Δ)
  have h2 := descendingIntervalProfile_mem_Icc 8 9 (F.smoothing x / ρ x / Δ)
  obtain ⟨hf, hg⟩ := eq_one_of_mul_eq_one h1 h2 h
  have hη := abs_le_of_edgeCoordinateProfile_eq_one hf
  have ht := le_of_descendingIntervalProfile_eq_one (by norm_num) hg
  refine ⟨hj, hx, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hΔ, div_le_iff₀ hΔ] at hη
    linarith
  · rw [div_le_iff₀ hΔ] at ht
    linarith

variable (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
  (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)

theorem full_marker (hΔ : 0 < Δ) (j : L.edge.finite_centres.toFinset) {q : X}
    (hq : cgpMarker L Z (.inr (.inr j)) (cgpProjMap L Z (cgpEdgeProjectionTags L Z) q) = ρ j.1) :
    L.edge.cutoff j.1 q = 1 ∧ q ∈ ball j.1 (100 * Δ * ρ j.1) ∧
      |L.edge.coord j.1 q| ≤ 8 * Δ ∧ cgpHeight L q ≤ 8 * Δ := by
  rw [cgpMarker_projMap L Z (edge_marker_mem_cgpEdgeProjectionTags L Z j)] at hq
  have hblk : cgpMarker L Z (.inr (.inr j)) (cgpGlobalMap L Z q) =
      ρ j.1 * L.edge.cutoff j.1 q := (cgpGlobalMap_edgeBlock L Z j q).2
  rw [hblk] at hq
  have hcut : L.edge.cutoff j.1 q = 1 :=
    mul_left_cancel₀ (hρ j.1).ne' (hq.trans (mul_one _).symm)
  obtain ⟨-, hball, hη, ht⟩ := L.edge.le_of_cutoff_eq_one hΔ hcut
  exact ⟨hcut, hball, hη, ht⟩

theorem exact_coordinate (j : L.edge.finite_centres.toFinset) {p q : X}
    (hcut : L.edge.cutoff j.1 p = 1)
    (hpq : cgpProjMap L Z (cgpEdgeProjectionTags L Z) q = cgpProjMap L Z (cgpEdgeProjectionTags L Z) p) :
    L.edge.cutoff j.1 q = 1 ∧ L.edge.coord j.1 q = L.edge.coord j.1 p := by
  have hrj := hρ j.1
  have hblk : cgpGlobalMap L Z q (cgpEdgeBlockTag L Z j) =
      cgpGlobalMap L Z p (cgpEdgeBlockTag L Z j) := by
    have h1 := cgpProjMap_apply_of_mem L Z (edge_marker_mem_cgpEdgeProjectionTags L Z j) q
    have h2 := cgpProjMap_apply_of_mem L Z (edge_marker_mem_cgpEdgeProjectionTags L Z j) p
    rw [hpq] at h1
    exact h1.symm.trans h2
  obtain ⟨hfq, hsq⟩ := cgpGlobalMap_edgeBlock L Z j q
  obtain ⟨hfp, hsp⟩ := cgpGlobalMap_edgeBlock L Z j p
  have hsnd : ρ j.1 * L.edge.cutoff j.1 q = ρ j.1 * L.edge.cutoff j.1 p := by
    rw [← hsq, ← hsp, hblk]
  have hfst : (ρ j.1 * L.edge.cutoff j.1 q) • planeAxis (L.edge.coord j.1 q) =
      (ρ j.1 * L.edge.cutoff j.1 p) • planeAxis (L.edge.coord j.1 p) := by
    rw [← hfq, ← hfp, hblk]
  rw [hcut, mul_one] at hsnd
  have hcutq : L.edge.cutoff j.1 q = 1 :=
    mul_left_cancel₀ hrj.ne' (hsnd.trans (mul_one _).symm)
  rw [hcutq, hcut, mul_one] at hfst
  exact ⟨hcutq, planeAxis_injective (smul_right_injective _ hrj.ne' hfst)⟩

end Marker

section Reference

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {Δ σc μ b s b' s' ε γc βc : ℝ}

theorem reference_budget {b Δ : ℝ} (hΔ : 1 ≤ Δ) (hb0 : 0 < b)
    (hbΔ : b * (1000 * (1000000 * Δ)) ≤ 1) :
    (3 * (7 * b / 4) + 2 * 0) / (400 * Δ - 4 * b) < 1 / 20 := by
  have hbb : b ≤ b * Δ := le_mul_of_one_le_right hb0.le hΔ
  have hb9 : b * 1000000000 ≤ 1 := by nlinarith
  have hD : 1 ≤ 400 * Δ - 4 * b := by linarith
  rw [div_lt_iff₀ (by linarith)]
  linarith

theorem reference_bounds_wide
    (F : EdgeFamily X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc) (hΔ : 1 ≤ Δ)
    (hσ : σc < 1 / 20) (hbL : b ≤ 1 / (1000 * (1000000 * Δ))) {i : X} (hi : i ∈ F.centres)
    {q : X} (hq : q ∈ ball i (100 * Δ * ρ i)) :
    (∃ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 ∧
      9 / 10 < mvfderiv 𝓘(ℝ, E3) (F.coord i) q w) ∧
    ∀ w : TangentSpace 𝓘(ℝ, E3) q,
      |mvfderiv 𝓘(ℝ, E3) (F.coord i) q w| ≤ 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner q w w) := by
  have hΔ0 : 0 < Δ := by linarith
  have hri := hρ i
  refine ⟨?_, fun w => ?_⟩
  · obtain ⟨Bi, mBi, qi, ψ, hψx⟩ := exists_kleinerLottApprox_fst_eq_egpRaw F hi
    have hb0 : 0 < b := @KleinerLottApprox.error_pos X (WithLp 2 (ℝ × Bi))
      (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) _ i _ b ψ
    have hbinv : 1000 * (1000000 * Δ) ≤ b⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hb0]
      simpa only [one_div] using hbL
    have hbΔ : b * (1000 * (1000000 * Δ)) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hbL
      linarith
    have hbb : b ≤ b * Δ := le_mul_of_one_le_right hb0.le hΔ
    have hb1 : 5 * b ≤ Δ := by linarith
    have hqiR : (ρ i)⁻¹ * dist q i < 100 * Δ := inv_mul_dist_lt_of_mem_ball hri hq
    have h400 : |400 * Δ * 1| = 400 * Δ := by
      rw [mul_one, abs_of_pos (by positivity)]
    obtain ⟨y, hyR, hyu, hyd⟩ := @DifferentialGeometry.MetricGeometry.KleinerLottApprox.exists_offset_lift X Bi
      (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) mBi i qi b ψ q (400 * Δ * 1) (by
        change |400 * Δ * 1| + 2 * ((ρ i)⁻¹ * dist q i) + 5 * b < b⁻¹
        rw [h400]
        linarith)
    change (ρ i)⁻¹ * dist y i < |400 * Δ * 1| + 2 * ((ρ i)⁻¹ * dist q i) + 5 * b at hyR
    change abs ((ρ i)⁻¹ * dist q y - |400 * Δ * 1|) < 3 * b at hyd
    rw [hψx, hψx] at hyu
    rw [h400] at hyR hyd
    obtain ⟨d, hd⟩ : ∃ d, d = dist q y := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = (ρ i)⁻¹ * d := ⟨_, rfl⟩
    have hr1 : 400 * Δ - 3 * b < r := by rw [hr, hd]; linarith [(abs_lt.mp hyd).1]
    have hr2 : r < 400 * Δ + 3 * b := by rw [hr, hd]; linarith [(abs_lt.mp hyd).2]
    have hdeq : d = ρ i * r := by rw [hr]; field_simp
    have hA : 400 * Δ - 2 * b < 1 * (egpRaw F i y - egpRaw F i q) := by
      have h := abs_lt.mp hyu
      linarith [h.1]
    obtain ⟨hD, hD1, hD2, hV⟩ := zero_lift_arith hb0 hb1 hr1 hr2 hA
    have hyiR : (ρ i)⁻¹ * dist y i < 601 * Δ := by linarith
    have hyi : dist y i < 601 * Δ * ρ i := by
      rw [inv_mul_lt_iff₀ hri] at hyiR
      linarith
    have hΔρi : 0 < Δ * ρ i := mul_pos hΔ0 hri
    have hy1000 : y ∈ ball i (1000 * Δ * ρ i) := mem_ball.mpr (by linarith)
    have hrd : 399 * Δ < r := by linarith
    have hρΔ : ρ i ≤ Δ * ρ i := le_mul_of_one_le_left hri.le hΔ
    have hd399 : 399 * Δ * ρ i < d := by
      rw [hdeq]
      have h := mul_lt_mul_of_pos_left hrd hri
      linarith only [h]
    have hsep : 100 * Δ * ρ i < dist q y := by rw [← hd]; linarith
    obtain ⟨v, hvv, hgeo⟩ := exists_rescaled_minimizing g hmetric q y
    have Ti := F.test_phys hi hq hy1000 hsep hvv (hgeo (ρ i) hri)
    rw [← hd, ← hr] at Ti
    have hli := lower_i (E := 0) (Or.inl rfl) hD hD1 hD2 le_rfl Ti hV
    have hbud := reference_budget hΔ hb0 hbΔ
    have hd0 : 0 < d := by linarith only [hd399, hΔρi]
    refine ⟨(ρ i / d) • v, ?_, ?_⟩
    · rw [SmoothRiemannianMetric.metric_inner_smul_self, hvv, ← hd]
      field_simp
    · rw [map_smul, smul_eq_mul]
      have hcr : ρ i / d = r⁻¹ := by rw [hr]; field_simp
      rw [hcr]
      linarith
  · have hud : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (F.coord i) q :=
      ((F.contMDiffOn_coord hi).contMDiffAt (isOpen_ball.mem_nhds hq)).mdifferentiableAt
        (by simp)
    have h := Comparison.abs_mvfderiv_le_of_lipschitzOn_riemannianEDistOf g hmetric isOpen_univ (mem_univ q) hud
      (fun y _ z _ => F.coord_lipschitz_max hi y z) w
    rw [DifferentialGeometry.Analysis.Real.sqrt_inv_sq_mul hri]
    have hmax : max (1 + σc) 0 ≤ 2 := max_le (by linarith) (by norm_num)
    have hs := Real.sqrt_nonneg (g.inner q w w)
    have hk : 0 ≤ (ρ i)⁻¹ * Real.sqrt (g.inner q w w) := by positivity
    calc |mvfderiv 𝓘(ℝ, E3) (F.coord i) q w|
        ≤ max (1 + σc) 0 / ρ i * Real.sqrt (g.inner q w w) := h
      _ = max (1 + σc) 0 * ((ρ i)⁻¹ * Real.sqrt (g.inner q w w)) := by ring
      _ ≤ 2 * ((ρ i)⁻¹ * Real.sqrt (g.inner q w w)) := by gcongr

theorem reference_bounds
    (F : EdgeFamily X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc) (hΔ : 1 ≤ Δ)
    (hσ : σc < 1 / 20) (hbL : b ≤ 1 / (1000 * (1000000 * Δ))) {i : X} (hi : i ∈ F.centres)
    {q : X} (hq : q ∈ ball i (20 * Δ * ρ i)) :
    (∃ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 ∧
      9 / 10 < mvfderiv 𝓘(ℝ, E3) (F.coord i) q w) ∧
    ∀ w : TangentSpace 𝓘(ℝ, E3) q,
      |mvfderiv 𝓘(ℝ, E3) (F.coord i) q w| ≤ 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner q w w) := by
  have hΔρi : 0 < Δ * ρ i := mul_pos (by linarith) (hρ i)
  refine reference_bounds_wide F hΔ hσ hbL hi (mem_ball.mpr ?_)
  have := mem_ball.mp hq
  linarith

end Reference


end DifferentialGeometry.Geometry.Collapse
