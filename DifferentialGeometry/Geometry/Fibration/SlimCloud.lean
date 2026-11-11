module

public import DifferentialGeometry.Geometry.Fibration.SlimGraphModelApplications
public import DifferentialGeometry.Geometry.Fibration.SlimRank
public import DifferentialGeometry.Geometry.Metric.Approximation.GraphCoverage
public import Mathlib.Topology.MetricSpace.HausdorffDistance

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

section Generic

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem exists_dist_lt_of_hausdorffDist_closedBall_lt (S : Set H) (x : H) (hx : x ∈ S)
    (T : E →L[ℝ] H) {R d : ℝ} (hR : 0 ≤ R)
    (hH : hausdorffDist (S ∩ closedBall x R)
      ((fun v => x + T v) '' (univ : Set E) ∩ closedBall x R) < d) :
    (∀ y ∈ S ∩ closedBall x R, ∃ v, ‖T v‖ ≤ R ∧ dist y (x + T v) < d) ∧
      ∀ v, ‖T v‖ ≤ R → ∃ y ∈ S ∩ closedBall x R, dist (x + T v) y < d := by
  have hxS : x ∈ S ∩ closedBall x R := ⟨hx, mem_closedBall_self hR⟩
  have hxL : x ∈ (fun v => x + T v) '' (univ : Set E) ∩ closedBall x R :=
    ⟨⟨0, mem_univ _, by simp⟩, mem_closedBall_self hR⟩
  have hfin : hausdorffEDist (S ∩ closedBall x R)
      ((fun v => x + T v) '' (univ : Set E) ∩ closedBall x R) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨x, hxS⟩ ⟨x, hxL⟩
      (isBounded_closedBall.subset inter_subset_right)
      (isBounded_closedBall.subset inter_subset_right)
  refine ⟨fun y hy => ?_, fun v hv => ?_⟩
  · obtain ⟨z, ⟨⟨v, -, rfl⟩, hz⟩, hyz⟩ := exists_dist_lt_of_hausdorffDist_lt hy hH hfin
    refine ⟨v, ?_, hyz⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left] at hz
    exact hz
  · have hmem : x + T v ∈ (fun v => x + T v) '' (univ : Set E) ∩ closedBall x R := by
      refine ⟨⟨v, mem_univ _, rfl⟩, ?_⟩
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact hv
    obtain ⟨y, hy, hdy⟩ := exists_dist_lt_of_hausdorffDist_lt' hmem hH hfin
    exact ⟨y, hy, by rw [dist_comm]; exact hdy⟩

theorem hausdorffEDist_ball_le_of_scaled_coverage (S Sh : Set H) (x : H) (hx : x ∈ S)
    {c : ℝ} (hc : 0 < c) (hSh : Sh = (fun y => c⁻¹ • y) '' S) (T : E →L[ℝ] H)
    {R t δ r d : ℝ} (hR : 0 < R) (ht0 : 0 < t) (ht1 : t < 1)
    (hcovR : hausdorffDist (Sh ∩ closedBall (c⁻¹ • x) R)
      ((fun v => c⁻¹ • x + T v) '' (univ : Set E) ∩ closedBall (c⁻¹ • x) R) < δ / 2)
    (hcovt : hausdorffDist (Sh ∩ closedBall (c⁻¹ • x) (t * R))
      ((fun v => c⁻¹ • x + T v) '' (univ : Set E) ∩ closedBall (c⁻¹ • x) (t * R)) < δ / 2)
    (hslack : (1 - t) * R ≤ δ / 2) (hr : c * R = r) (hd : c * δ = d) :
    hausdorffEDist (S ∩ ball x r) ((AffineSubspace.mk' x T.range : Set H) ∩ ball x r) ≤
      ENNReal.ofReal d := by
  have hxh : c⁻¹ • x ∈ Sh := by rw [hSh]; exact ⟨x, hx, rfl⟩
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  obtain ⟨hA, -⟩ := exists_dist_lt_of_hausdorffDist_closedBall_lt Sh (c⁻¹ • x) hxh T
    hR.le hcovR
  obtain ⟨-, hB⟩ := exists_dist_lt_of_hausdorffDist_closedBall_lt Sh (c⁻¹ • x) hxh T
    (mul_pos ht0 hR).le hcovt
  have hscale : ∀ y z : H, dist y z = c * dist (c⁻¹ • y) (c⁻¹ • z) := by
    intro y z
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hci, ← mul_assoc, mul_inv_cancel₀ hc.ne',
      one_mul]
  refine hausdorffEDist_le_of_mem_edist (fun y hy => ?_) (fun z hz => ?_)
  · have hyS : c⁻¹ • y ∈ Sh ∩ closedBall (c⁻¹ • x) R := by
      refine ⟨by rw [hSh]; exact ⟨y, hy.1, rfl⟩, ?_⟩
      rw [mem_closedBall]
      have h1 := hy.2
      rw [mem_ball, hscale, ← hr] at h1
      exact (lt_of_mul_lt_mul_left h1 hc.le).le
    obtain ⟨v, hv, hdv⟩ := hA _ hyS
    refine ⟨x + T ((c * t) • v), ⟨?_, ?_⟩, ?_⟩
    · rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
      exact LinearMap.mem_range.mpr ⟨_, rfl⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos hc ht0), ← hr]
      have hpos := mul_pos (mul_pos hc hR) (sub_pos.mpr ht1)
      calc c * t * ‖T v‖ ≤ c * t * R := mul_le_mul_of_nonneg_left hv (mul_pos hc ht0).le
        _ < c * R := by nlinarith only [hpos]
    · rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : dist y (x + c • T v) = c * dist (c⁻¹ • y) (c⁻¹ • x + T v) := by
        rw [hscale, smul_add, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      have h2 : dist (x + c • T v) (x + T ((c * t) • v)) = c * (1 - t) * ‖T v‖ := by
        rw [dist_add_left, map_smul, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
          show c - c * t = c * (1 - t) by ring, abs_of_pos (mul_pos hc (sub_pos.mpr ht1))]
      have h3 : c * (1 - t) * ‖T v‖ ≤ c * (δ / 2) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hc.le
        exact (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ht1.le)).trans hslack
      calc dist y (x + T ((c * t) • v)) ≤ dist y (x + c • T v) +
            dist (x + c • T v) (x + T ((c * t) • v)) := dist_triangle _ _ _
        _ ≤ c * (δ / 2) + c * (δ / 2) := by
          rw [h1, h2]
          exact add_le_add (mul_le_mul_of_nonneg_left hdv.le hc.le) h3
        _ = d := by rw [← hd]; ring
  · obtain ⟨hzA, hzr⟩ := hz
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hzA
    obtain ⟨v, hv⟩ := hzA
    have hzv : z = x + T v := by
      have h : T v = z - x := hv
      rw [h]
      abel
    have hTv : ‖T v‖ < c * R := by
      rw [mem_ball, hzv, dist_eq_norm, add_sub_cancel_left, ← hr] at hzr
      exact hzr
    have hTv' : ‖T ((c⁻¹ * t) • v)‖ ≤ t * R := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hci ht0)]
      have : c⁻¹ * ‖T v‖ < R := by
        rw [inv_mul_lt_iff₀ hc]
        exact hTv
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left this.le ht0.le
    obtain ⟨yh, ⟨hyh, hyhB⟩, hdy⟩ := hB _ hTv'
    rw [hSh] at hyh
    obtain ⟨y, hyS, rfl⟩ := hyh
    refine ⟨y, ⟨hyS, ?_⟩, ?_⟩
    · rw [mem_ball, ← hr, hscale]
      rw [mem_closedBall] at hyhB
      have hpos := mul_pos (mul_pos hc hR) (sub_pos.mpr ht1)
      calc c * dist (c⁻¹ • y) (c⁻¹ • x) ≤ c * (t * R) := mul_le_mul_of_nonneg_left hyhB hc.le
        _ < c * R := by nlinarith only [hpos]
    · rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : dist (x + c • T ((c⁻¹ * t) • v)) y =
          c * dist (c⁻¹ • x + T ((c⁻¹ * t) • v)) (c⁻¹ • y) := by
        rw [hscale, smul_add, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      have h2 : dist z (x + c • T ((c⁻¹ * t) • v)) = (1 - t) * ‖T v‖ := by
        rw [hzv, dist_add_left, map_smul, smul_smul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul,
          dist_eq_norm]
        have h : T v - t • T v = (1 - t) • T v := by rw [sub_smul, one_smul]
        rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht1)]
      have h3 : (1 - t) * ‖T v‖ ≤ c * (δ / 2) := by
        calc (1 - t) * ‖T v‖ ≤ (1 - t) * (c * R) :=
              mul_le_mul_of_nonneg_left hTv.le (sub_nonneg.mpr ht1.le)
          _ = c * ((1 - t) * R) := by ring
          _ ≤ c * (δ / 2) := mul_le_mul_of_nonneg_left hslack hc.le
      calc dist z y ≤ dist z (x + c • T ((c⁻¹ * t) • v)) +
            dist (x + c • T ((c⁻¹ * t) • v)) y := dist_triangle _ _ _
        _ ≤ c * (δ / 2) + c * (δ / 2) := by
          rw [h1, h2]
          exact add_le_add h3 (mul_le_mul_of_nonneg_left hdy.le hc.le)
        _ = d := by rw [← hd]; ring

theorem radius {sg ri rs Γ : ℝ} (hsg : 0 ≤ sg) (hri : 0 < ri) (hΓ : 0 < Γ)
    (h1 : 3 * ri / 4 ≤ rs) (h2 : rs ≤ 5 * ri / 4) :
    3 * sg / 4 ≤ sg * rs / ri ∧ sg * rs / ri ≤ 5 * sg / 4 ∧
      ri * (sg * rs / ri / Γ) = sg * rs / Γ ∧ ri * (Γ * (sg * rs / ri)) = Γ * (sg * rs) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hri]
    nlinarith
  · rw [div_le_iff₀ hri]
    nlinarith
  · field_simp
  · field_simp

theorem parameters {Γ sg eg C rh : ℝ} (hΓ : 0 < Γ) (hΓ1 : Γ < 1) (hsg : 0 < sg)
    (hsgΓ : sg < Γ / 200) (hC : 0 < C) (hsgC : sg < Γ ^ 3 / (100 * C))
    (hegΓ : eg < Γ * sg / 100) (hrlo : 3 * sg / 4 ≤ rh) (hrhi : rh ≤ 5 * sg / 4) :
    0 < rh / Γ ∧ rh / Γ < 1 / 100 ∧ 0 < 1 - Γ ^ 2 / 2 ∧ 1 - Γ ^ 2 / 2 < 1 ∧
      0 < (1 - Γ ^ 2 / 2) * (rh / Γ) ∧ (1 - Γ ^ 2 / 2) * (rh / Γ) < 1 / 100 ∧
      3 * (2 * eg + C * (rh / Γ) ^ 2 / 2) < Γ * rh / 2 ∧
      3 * (2 * eg + C * ((1 - Γ ^ 2 / 2) * (rh / Γ)) ^ 2 / 2) < Γ * rh / 2 ∧
      (1 - (1 - Γ ^ 2 / 2)) * (rh / Γ) ≤ Γ * rh / 2 := by
  have hRh : rh / Γ < 1 / 100 := test_radius_lt_of_parameters hΓ hsgΓ hrhi
  have hRh0 : 0 < rh / Γ := div_pos (by linarith only [hsg, hrlo]) hΓ
  have hSC : C * sg < Γ ^ 3 / 100 := by
    rw [lt_div_iff₀ (by positivity)] at hsgC
    nlinarith only [hsgC]
  have hbud := coverage_budget_lt_half hΓ hsg hC hSC hegΓ (by linarith) (by linarith) (r := rh)
  have ht0 : 0 < 1 - Γ ^ 2 / 2 := by nlinarith only [hΓ, hΓ1]
  have ht1 : 1 - Γ ^ 2 / 2 < 1 := by nlinarith only [hΓ]
  have hsq : ((1 - Γ ^ 2 / 2) * (rh / Γ)) ^ 2 ≤ (rh / Γ) ^ 2 := by
    rw [mul_pow]
    have h1 : (1 - Γ ^ 2 / 2) ^ 2 ≤ 1 := by nlinarith only [ht0, ht1]
    have h2 := sq_nonneg (rh / Γ)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 h2
  have hslack : Γ ^ 2 / 2 * (rh / Γ) = Γ * rh / 2 := by field_simp
  refine ⟨hRh0, hRh, ht0, ht1, mul_pos ht0 hRh0, ?_, by linarith only [hbud], ?_, ?_⟩
  · exact (mul_lt_mul_of_pos_right ht1 hRh0).trans (by simpa only [one_mul] using hRh)
  · have hsqC := mul_le_mul_of_nonneg_left hsq hC.le
    linarith only [hbud, hsqC]
  · rw [sub_sub_cancel]
    exact hslack.le

private theorem finrank_range_eq_one_of_norm_le_SGP5 (T : ℝ →L[ℝ] H)
    (hT : ∀ v, ‖v‖ ≤ ‖T v‖) : Module.finrank ℝ T.range = 1 := by
  have hinj : Function.Injective T := by
    intro z w hzw
    have h := hT (z - w)
    rw [map_sub, hzw, sub_self, norm_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have h := LinearMap.finrank_range_of_inj (f := T.toLinearMap) hinj
  rw [Module.finrank_self] at h
  exact h

private theorem hausdorffEDist_ball_le_of_uniform_scaled_coverage_SGP5
    (S Sh : Set H) (x : H) (hx : x ∈ S) {ri rs Γ sg eg C : ℝ} (hri : 0 < ri)
    (hSh : Sh = (fun y => ri⁻¹ • y) '' S) (T : E →L[ℝ] H)
    (hΓ : 0 < Γ) (hΓ1 : Γ < 1) (hsg : 0 < sg) (hsgΓ : sg < Γ / 200) (hC : 0 < C)
    (hsgC : sg < Γ ^ 3 / (100 * C)) (hegΓ : eg < Γ * sg / 100)
    (hAS1 : 3 * ri / 4 ≤ rs) (hAS2 : rs ≤ 5 * ri / 4)
    (hcoverage : ∀ {R : ℝ}, 0 < R → R < 1 / 100 →
      hausdorffDist (Sh ∩ closedBall (ri⁻¹ • x) R)
        ((fun v => ri⁻¹ • x + T v) '' (univ : Set E) ∩ closedBall (ri⁻¹ • x) R) ≤
        3 * (2 * eg + C * R ^ 2 / 2)) :
    hausdorffEDist (S ∩ ball x (sg * rs / Γ))
      ((AffineSubspace.mk' x T.range : Set H) ∩ ball x (sg * rs / Γ)) ≤
      ENNReal.ofReal (Γ * (sg * rs)) := by
  obtain ⟨hrlo, hrhi, hr, hd⟩ := radius hsg.le hri hΓ hAS1 hAS2
  obtain ⟨hRh0, hRh, ht0, ht1, htR0, htR, hbud, hbudt, hslack⟩ :=
    parameters hΓ hΓ1 hsg hsgΓ hC hsgC hegΓ hrlo hrhi
  exact hausdorffEDist_ball_le_of_scaled_coverage S Sh x hx hri hSh T
    hRh0 ht0 ht1 ((hcoverage hRh0 hRh).trans_lt hbud)
    ((hcoverage htR0 htR).trans_lt hbudt) hslack hr hd

end Generic

section Pointwise

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

variable (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
  (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)

theorem exists_coordinate_retraction (i : L.slim.finite_centres.toFinset) (sgn c zsgn zc : X → ℝ) :
    ∃ Pc : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) →L[ℝ] ℝ, (∀ z, ‖Pc z‖ ≤ ‖z‖) ∧
      (∀ u, Pc (sgpFullGraph L Z i sgn c zsgn zc u) = u) ∧
      ∀ q, L.slim.cutoff i.1 q = 1 →
        Pc ((ρ i.1)⁻¹ • cgpProjMap L Z (cgpSlimProjectionTags L Z) q) =
          (L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord q := by
  let f : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) →ₗ[ℝ] ℝ :=
    { toFun := fun z => (z (.inr (.inl i))).fst 0
      map_add' := fun z w => by simp
      map_smul' := fun a z => by simp }
  have hf : ∀ z, ‖f z‖ ≤ 1 * ‖z‖ := by
    intro z
    rw [one_mul]
    calc ‖f z‖ = ‖(z (.inr (.inl i))).fst 0‖ := rfl
      _ ≤ ‖(z (.inr (.inl i))).fst‖ := PiLp.norm_apply_le _ 0
      _ ≤ ‖z (.inr (.inl i))‖ := WithLp.norm_fst_le _ _
      _ ≤ ‖z‖ := PiLp.norm_apply_le _ _
  refine ⟨f.mkContinuous 1 hf, fun z => ?_, fun u => ?_, fun q hq => ?_⟩
  · rw [LinearMap.mkContinuous_apply]
    simpa using hf z
  · rw [LinearMap.mkContinuous_apply]
    change (sgpFullGraph L Z i sgn c zsgn zc u (.inr (.inl i))).fst 0 = u
    rw [sgpFullGraph_own]
    simp [planeAxis_apply]
  · rw [LinearMap.mkContinuous_apply]
    have hi := (Set.Finite.mem_toFinset _).mp i.2
    have h1 : cgpProjMap L Z (cgpSlimProjectionTags L Z) q (.inr (.inl i)) =
        cgpGlobalMap L Z q (.inr (.inl i)) :=
      cgpProjMap_apply_of_mem L Z (slim_marker_mem_cgpSlimProjectionTags L Z i) q
    have h2 : cgpGlobalMap L Z q (.inr (.inl i)) =
        WithLp.toLp 2 ((ρ i.1 * L.slim.cutoff i.1 q) • planeAxis ((L.slim.centre i.1 hi).coord q),
          ρ i.1 * L.slim.cutoff i.1 q) := rfl
    change (((ρ i.1)⁻¹ • cgpProjMap L Z (cgpSlimProjectionTags L Z) q) (.inr (.inl i))).fst 0 = _
    rw [PiLp.smul_apply, h1, h2, hq, mul_one]
    have hc : (ρ i.1)⁻¹ * (ρ i.1 * (L.slim.centre i.1 hi).coord q) =
        (L.slim.centre i.1 hi).coord q := by
      rw [← mul_assoc, inv_mul_cancel₀ (hρ i.1).ne', one_mul]
    simpa [planeAxis_apply] using hc

theorem scaled_coverage (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (i : L.slim.finite_centres.toFinset)
    (sgn c zsgn zc : X → ℝ) (hsgn : ∀ j, |sgn j| ≤ 1) (hzsgn : ∀ k, |zsgn k| ≤ 1)
    (hs0 : ∀ k (hk : k ∈ Z.centres), sgpZeroMeets Z (Δ := Δ) (ρ := ρ) i.1 k hk →
      1 ≤ (Z.zero k hk).radius / ρ i.1)
    (huniq : ∀ k₁ (hk₁ : k₁ ∈ Z.centres) k₂ (hk₂ : k₂ ∈ Z.centres),
      sgpZeroMeets Z (Δ := Δ) (ρ := ρ) i.1 k₁ hk₁ → sgpZeroMeets Z (Δ := Δ) (ρ := ρ) i.1 k₂ hk₂ →
      k₁ = k₂) {eg : ℝ} (heg : 0 ≤ eg)
    (hSG : ∀ x ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1),
      |(L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord x| ≤ 8 * 10 ^ 5 * Δ →
      ‖(ρ i.1)⁻¹ • cgpProjMap L Z (cgpSlimProjectionTags L Z) x - sgpFullGraph L Z i sgn c zsgn zc
        ((L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord x)‖ < eg)
    {p : X} (hp : p ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1))
    (hη : |(L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤
      7 * (10 ^ 5 * Δ))
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1 / 100) :
    hausdorffDist ((fun q => (ρ i.1)⁻¹ • cgpProjMap L Z (cgpSlimProjectionTags L Z) q) '' slimCloudSet L 8 ∩
        closedBall ((ρ i.1)⁻¹ • cgpProjMap L Z (cgpSlimProjectionTags L Z) p) R)
      ((fun v => (ρ i.1)⁻¹ • cgpProjMap L Z (cgpSlimProjectionTags L Z) p +
          fderiv ℝ (sgpFullGraph L Z i sgn c zsgn zc)
            ((L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p) v) ''
          (univ : Set ℝ) ∩
        closedBall ((ρ i.1)⁻¹ • cgpProjMap L Z (cgpSlimProjectionTags L Z) p) R) ≤
      3 * (2 * eg + sgpGraphBound * R ^ 2 / 2) := by
  have hi := (Set.Finite.mem_toFinset _).mp i.2
  have hri := hρ i.1
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hG := four_le_sgpGraphBound
  obtain ⟨Pc, hP, hgraph, hPq⟩ := exists_coordinate_retraction L Z i sgn c zsgn zc
  have h78 : 7 * (10 ^ 5 * Δ) ≤ 8 * 10 ^ 5 * Δ := by nlinarith only [hΔ0]
  have hη8 : |(L.slim.centre i.1 hi).coord p| ≤ 8 * 10 ^ 5 * Δ := hη.trans h78
  have hcutp : L.slim.cutoff i.1 p = 1 := by
    rw [slimFamily_cutoff_eq L hi]
    exact SlimCentre.cutoff_eq_one_of_abs_coord_le _ hp hη8
  have hPx := hPq p hcutp
  obtain ⟨hreg, hsecond⟩ := model_inputs L Z hΔ hΛ hLΛ i sgn c zsgn zc hsgn hzsgn hs0 huniq
    (Pc ((ρ i.1)⁻¹ • cgpProjMap L Z (cgpSlimProjectionTags L Z) p)) R
  have hlocal : ∀ y ∈ (fun q => (ρ i.1)⁻¹ • cgpProjMap L Z (cgpSlimProjectionTags L Z) q) '' slimCloudSet L 8 ∩
      closedBall ((ρ i.1)⁻¹ • cgpProjMap L Z (cgpSlimProjectionTags L Z) p) R,
      ∃ q ∈ {q | q ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1) ∧
        |(L.slim.centre i.1 hi).coord q| ≤ 8 * 10 ^ 5 * Δ},
        (ρ i.1)⁻¹ • cgpProjMap L Z (cgpSlimProjectionTags L Z) q = y ∧
          Pc y = (L.slim.centre i.1 hi).coord q := by
    rintro y ⟨⟨q, -, rfl⟩, hy⟩
    have hdist : dist (cgpProjMap L Z (cgpSlimProjectionTags L Z) q) (cgpProjMap L Z (cgpSlimProjectionTags L Z) p) ≤
        R * ρ i.1 := by
      rw [mem_closedBall, dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hri),
        inv_mul_le_iff₀ hri] at hy
      simpa only [mul_comm] using hy
    obtain ⟨hqb, hcutq, -, hηq⟩ := slim_marker_localization L Z hΔ i hp hη hR0.le hR1 hdist
    exact ⟨q, ⟨hqb, hηq.le⟩, rfl, hPq q hcutq⟩
  have happrox : ∀ q ∈ {q | q ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1) ∧
      |(L.slim.centre i.1 hi).coord q| ≤ 8 * 10 ^ 5 * Δ},
      dist ((ρ i.1)⁻¹ • cgpProjMap L Z (cgpSlimProjectionTags L Z) q)
        (sgpFullGraph L Z i sgn c zsgn zc ((L.slim.centre i.1 hi).coord q)) ≤ eg := by
    intro q hq
    rw [dist_eq_norm]
    exact (hSG q hq.1 hq.2).le
  have hcover : ∀ u ∈ closedBall (Pc ((ρ i.1)⁻¹ • cgpProjMap L Z (cgpSlimProjectionTags L Z) p)) R,
      ∃ q ∈ {q | q ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1) ∧
        |(L.slim.centre i.1 hi).coord q| ≤ 8 * 10 ^ 5 * Δ},
        (L.slim.centre i.1 hi).coord q = u ∧
          (ρ i.1)⁻¹ • cgpProjMap L Z (cgpSlimProjectionTags L Z) q ∈
            (fun q => (ρ i.1)⁻¹ • cgpProjMap L Z (cgpSlimProjectionTags L Z) q) '' slimCloudSet L 8 := by
    intro u hu
    rw [hPx, mem_closedBall, Real.dist_eq] at hu
    have hu8 : |u| ≤ 8 * 10 ^ 5 * Δ := by
      have h1 := abs_sub_abs_le_abs_sub u ((L.slim.centre i.1 hi).coord p)
      have h2 : (1 : ℝ) / 100 ≤ 10 ^ 5 * Δ := by nlinarith only [hΔ]
      linarith only [h1, hu, hη, h2, hR1]
    obtain ⟨q, hq8, hqb, hqu, -⟩ := coordinate_coverage L hΔ0.le i hu8
    exact ⟨q, ⟨hqb, by rw [hqu]; exact hu8⟩, hqu, ⟨q, hq8, rfl⟩⟩
  have hk := hausdorffDist_coordinate_graph_coverage_le
    (fun q => (ρ i.1)⁻¹ • cgpProjMap L Z (cgpSlimProjectionTags L Z) q) (L.slim.centre i.1 hi).coord
    {q | q ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1) ∧ |(L.slim.centre i.1 hi).coord q| ≤ 8 * 10 ^ 5 * Δ}
    (sgpFullGraph L Z i sgn c zsgn zc) Pc hP hgraph
    ((fun q => (ρ i.1)⁻¹ • cgpProjMap L Z (cgpSlimProjectionTags L Z) q) '' slimCloudSet L 8)
    ((ρ i.1)⁻¹ • cgpProjMap L Z (cgpSlimProjectionTags L Z) p) ⟨p, ⟨i, hp, hη8⟩, rfl⟩ hR0
    (by linarith only [hG]) heg hreg hsecond hlocal happrox hcover
  rw [hPx] at hk
  exact hk

theorem point (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (i : L.slim.finite_centres.toFinset)
    (sgn c zsgn zc : X → ℝ) (hsgn : ∀ j, |sgn j| ≤ 1) (hzsgn : ∀ k, |zsgn k| ≤ 1)
    (hs0 : ∀ k (hk : k ∈ Z.centres), sgpZeroMeets Z (Δ := Δ) (ρ := ρ) i.1 k hk →
      1 ≤ (Z.zero k hk).radius / ρ i.1)
    (huniq : ∀ k₁ (hk₁ : k₁ ∈ Z.centres) k₂ (hk₂ : k₂ ∈ Z.centres),
      sgpZeroMeets Z (Δ := Δ) (ρ := ρ) i.1 k₁ hk₁ → sgpZeroMeets Z (Δ := Δ) (ρ := ρ) i.1 k₂ hk₂ →
      k₁ = k₂) {Γ sg eg : ℝ} (hΓ : 0 < Γ) (hΓ1 : Γ < 1) (hsg : 0 < sg) (hsgΓ : sg < Γ / 200)
    (hsgC : sg < Γ ^ 3 / (100 * sgpGraphBound)) (heg : 0 < eg) (hegΓ : eg < Γ * sg / 100)
    (hSG : ∀ x ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1),
      |(L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord x| ≤ 8 * 10 ^ 5 * Δ →
      ‖(ρ i.1)⁻¹ • cgpProjMap L Z (cgpSlimProjectionTags L Z) x - sgpFullGraph L Z i sgn c zsgn zc
        ((L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord x)‖ < eg)
    {p : X} (hp : p ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1))
    (hη : |(L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤
      7 * (10 ^ 5 * Δ)) :
    Module.finrank ℝ (fderiv ℝ (sgpFullGraph L Z i sgn c zsgn zc)
        ((L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p)).range = 1 ∧
      ∀ select : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) → X,
        (∀ x ∈ cgpProjMap L Z (cgpSlimProjectionTags L Z) '' slimCloudSet L 8,
          cgpProjMap L Z (cgpSlimProjectionTags L Z) (select x) = x) →
        hausdorffEDist (cgpProjMap L Z (cgpSlimProjectionTags L Z) '' slimCloudSet L 8 ∩
            ball (cgpProjMap L Z (cgpSlimProjectionTags L Z) p)
              (sg * ρ (select (cgpProjMap L Z (cgpSlimProjectionTags L Z) p)) / Γ))
          ((AffineSubspace.mk' (cgpProjMap L Z (cgpSlimProjectionTags L Z) p)
              (fderiv ℝ (sgpFullGraph L Z i sgn c zsgn zc)
                ((L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p)).range :
                Set (BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))) ∩
            ball (cgpProjMap L Z (cgpSlimProjectionTags L Z) p)
              (sg * ρ (select (cgpProjMap L Z (cgpSlimProjectionTags L Z) p)) / Γ)) ≤
          ENNReal.ofReal (Γ * (sg * ρ (select (cgpProjMap L Z (cgpSlimProjectionTags L Z) p)))) := by
  have hi := (Set.Finite.mem_toFinset _).mp i.2
  let F : X → BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) := cgpProjMap L Z (cgpSlimProjectionTags L Z)
  let Φ : ℝ → BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) := sgpFullGraph L Z i sgn c zsgn zc
  let η : X → ℝ := (L.slim.centre i.1 hi).coord
  let Tp : ℝ →L[ℝ] BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) := fderiv ℝ Φ (η p)
  have hri := hρ i.1
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hΔ
  have hG := four_le_sgpGraphBound
  obtain ⟨hTlow, -⟩ := model_reference L Z hΔ hΛ hLΛ i sgn c zsgn zc hsgn hzsgn hs0 huniq
    (η p)
  refine ⟨?_, fun select hselect => ?_⟩
  · exact finrank_range_eq_one_of_norm_le_SGP5 Tp hTlow
  have h78 : 7 * (10 ^ 5 * Δ) ≤ 8 * 10 ^ 5 * Δ := by
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right (by norm_num : (7 : ℝ) * 10 ^ 5 ≤ 8 * 10 ^ 5) hΔ0.le
  have hη8 : |η p| ≤ 8 * 10 ^ 5 * Δ := hη.trans h78
  have hcutp : L.slim.cutoff i.1 p = 1 := by
    rw [slimFamily_cutoff_eq L hi]
    exact SlimCentre.cutoff_eq_one_of_abs_coord_le _ hp hη8
  have hp8 : p ∈ slimCloudSet L 8 := ⟨i, hp, hη8⟩
  have hsel : F (select (F p)) = F p := hselect (F p) ⟨p, hp8, rfl⟩
  have hmark : 0 < cgpMarker L Z (.inr (.inl i))
      (F (select (F p))) := by
    rw [hsel]
    have h1 : F p (.inr (.inl i)) =
        cgpGlobalMap L Z p (.inr (.inl i)) :=
      cgpProjMap_apply_of_mem L Z (slim_marker_mem_cgpSlimProjectionTags L Z i) p
    change 0 < (F p (.inr (.inl i))).snd
    rw [h1]
    change 0 < ρ i.1 * L.slim.cutoff i.1 p
    rw [hcutp, mul_one]
    exact hri
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by
    calc Λ * (1000000 * Δ) = 1000000 * Δ * Λ := by ring
      _ ≤ 1 / 4 := hLΛ.le.trans (by norm_num)
  obtain ⟨hAS1, hAS2⟩ := (slim_cloud_scale L Z hΔ hΛ hsmall).1 i _ hmark
  have hcoverage := fun {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1 / 100) =>
    scaled_coverage L Z hΔ hΛ hLΛ i sgn c zsgn zc hsgn hzsgn hs0 huniq
      heg.le hSG hp hη hR0 hR1
  exact hausdorffEDist_ball_le_of_uniform_scaled_coverage_SGP5
    (F '' slimCloudSet L 8)
    ((fun q => (ρ i.1)⁻¹ • F q) '' slimCloudSet L 8)
    (F p) ⟨p, hp8, rfl⟩ hri
    (Set.image_image (fun y : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) => (ρ i.1)⁻¹ • y)
      F (slimCloudSet L 8)).symm
    Tp hΓ hΓ1 hsg hsgΓ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4000) hG)
    hsgC hegΓ hAS1 hAS2 hcoverage

end Pointwise

section Row

local instance instMetricNRVZ_SGP5c {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartAtlasWithSlimValueAndZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNRVZ_SGP5c {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartAtlasWithSlimValueAndZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCRVZ_SGP5c {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartAtlasWithSlimValueAndZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

private theorem sgp06_plane_exists
    {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
    [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {Γ sg eg : ℝ}
    {P : LocalChartAtlasWithSlimValueAndZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
      εr e T V vs ζ Λz}
    (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T)
    (hσs : 0 < σs) (hσ1 : σs < 1 / 100)
    (hΓ : 0 < Γ) (hΓ1 : Γ < 1) (hsg : 0 < sg) (hsgΓ : sg < Γ / 200)
    (hsgC : sg < Γ ^ 3 / (100 * sgpGraphBound)) (heg : 0 < eg) (hegΓ : eg < Γ * sg / 100)
    (hrowP : ∀ i : P.toLocalChartFamily.slim.finite_centres.toFinset, ∃ sgn c zsgn zc : X → ℝ,
          (∀ j, |sgn j| ≤ 1) ∧ (∀ k, |zsgn k| ≤ 1) ∧
          (∀ x ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1),
            |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord x| ≤
              8 * 10 ^ 5 * Δ →
            ‖(ρ i.1)⁻¹ • cgpProjMap P.toLocalChartFamily P.zero
                (cgpSlimProjectionTags P.toLocalChartFamily P.zero) x -
              sgpFullGraph P.toLocalChartFamily P.zero i sgn c zsgn zc
                ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord x)‖ < eg ∧
            ∀ w : TangentSpace 𝓘(ℝ, E3) x,
              ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                  (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) x w -
                fderiv ℝ (sgpFullGraph P.toLocalChartFamily P.zero i sgn c zsgn zc)
                  ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord x)
                  (mvfderiv 𝓘(ℝ, E3) (P.slim.centre i.1
                    ((Set.Finite.mem_toFinset _).mp i.2)).coord x w)‖ ≤
                eg * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner x w w)) ∧
          ∀ p ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1),
            |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤
              7 * (10 ^ 5 * Δ) →
            ∀ q, cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) q =
              cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p →
            let Tx := fderiv ℝ (sgpFullGraph P.toLocalChartFamily P.zero i sgn c zsgn zc)
              ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p)
            let Pq := Tx.range.orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q)
            Function.Surjective Pq ∧
            (∀ v, ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q v - (Pq v : BlockSpace _)‖ ≤
              eg * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
            (∀ v, (∀ k, Pq k = 0 → g.inner q v k = 0) →
              1 / 2 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
            ∀ v, ‖Pq v‖ ≤ 3 * sgpGraphBound * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v))
    : ∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) ''
      slimCloudSet P.toLocalChartFamily 7,
      ∃ W : Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
        Module.finrank ℝ W = 1 ∧
        (∀ select : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
          (∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) ''
              slimCloudSet P.toLocalChartFamily 8,
            cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero)
              (select x) = x) →
          hausdorffEDist (cgpProjMap P.toLocalChartFamily P.zero
              (cgpSlimProjectionTags P.toLocalChartFamily P.zero) '' slimCloudSet P.toLocalChartFamily 8 ∩
              ball x (sg * ρ (select x) / Γ))
            ((AffineSubspace.mk' x W :
                Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
              ball x (sg * ρ (select x) / Γ)) ≤ ENNReal.ofReal (Γ * (sg * ρ (select x)))) ∧
        ∃ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
        ∀ q, cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) q =
          x →
        let Pq := W.orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
          (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q)
        Function.Surjective Pq ∧
        (∀ v, ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
            (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q v - (Pq v : BlockSpace _)‖ ≤
          eg * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
        (∀ v, (∀ k, Pq k = 0 → g.inner q v k = 0) →
          1 / 2 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
        ∀ v, ‖Pq v‖ ≤ 3 * sgpGraphBound * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v) := by
    rintro x ⟨p, ⟨i, hp, hηp⟩, rfl⟩
    have hi := (Set.Finite.mem_toFinset _).mp i.2
    have hηp' : |(P.slim.centre i.1 hi).coord p| ≤ 7 * (10 ^ 5 * Δ) := by
      rw [← mul_assoc]
      exact hηp
    have hrowi := hrowP i
    obtain ⟨sgn, c, zsgn, zc, hsgn, hzsgn, hSG, hrk⟩ := hrowi
    have hs01 := slim_comparison_list P.toLocalChartAtlasWithResidual hΛ hΔ hLΛ he hT hσs.le hσ1.le hi
    obtain ⟨-, -, -, huniq, hzero01, -⟩ := hs01
    have hs0 : ∀ k (hk : k ∈ P.zero.centres),
        sgpZeroMeets P.zero (Δ := Δ) (ρ := ρ) i.1 k hk → 1 ≤ (P.zero.zero k hk).radius / ρ i.1 :=
      fun k hk hm => (one_le_div_twenty hΔ hT).trans (hzero01 k hk hm).1
    have hpoint := point P.toLocalChartFamily P.zero hΔ hΛ hLΛ i sgn c zsgn zc hsgn
      hzsgn hs0 huniq hΓ hΓ1 hsg hsgΓ hsgC heg hegΓ (fun y hy hyη => (hSG y hy hyη).1) hp hηp'
    have hrkp := hrk p hp hηp'
    exact ⟨_, hpoint.1, hpoint.2, i, hrkp⟩

theorem exists_rank_one_plane_field {Δ β₂ Γ sg eg : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1) (hΓ : 0 < Γ)
    (hΓ1 : Γ < 1) (hsg : 0 < sg) (hsgΓ : sg < Γ / 200)
    (hsgC : sg < Γ ^ 3 / (100 * sgpGraphBound)) (heg : 0 < eg) (heg1 : eg < 1 / 100)
    (hegΓ : eg < Γ * sg / 100) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (P : LocalChartAtlasWithSlimValueAndZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz),
        β 2 = β₂ → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 →
        e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T →
        0 < σs → σs < θ ^ 2 / 10 ^ 6 → vs < θ / 100 →
        0 < ζ → ζ < θ ^ 2 / 10 ^ 6 → ζ < 1 / (100 * (1000000 * Δ)) →
        εr < θ / (100 * (1000000 * Δ)) →
        ∃ plane : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
            Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
          (∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) ''
              slimCloudSet P.toLocalChartFamily 7, Module.finrank ℝ (plane x) = 1) ∧
          (∀ select : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
            (∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) ''
                slimCloudSet P.toLocalChartFamily 8,
              cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero)
                (select x) = x) →
            ∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) ''
                slimCloudSet P.toLocalChartFamily 7,
              hausdorffEDist (cgpProjMap P.toLocalChartFamily P.zero
                  (cgpSlimProjectionTags P.toLocalChartFamily P.zero) '' slimCloudSet P.toLocalChartFamily 8 ∩
                  ball x (sg * ρ (select x) / Γ))
                ((AffineSubspace.mk' x (plane x) :
                    Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
                  ball x (sg * ρ (select x) / Γ)) ≤ ENNReal.ofReal (Γ * (sg * ρ (select x)))) ∧
          ∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) ''
              slimCloudSet P.toLocalChartFamily 7,
            ∃ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
            ∀ q, cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) q =
              x →
            let Pq := (plane x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q)
            Function.Surjective Pq ∧
            (∀ v, ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q v - (Pq v : BlockSpace _)‖ ≤
              eg * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
            (∀ v, (∀ k, Pq k = 0 → g.inner q v k = 0) →
              1 / 2 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
            ∀ v, ‖Pq v‖ ≤ 3 * sgpGraphBound * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v) := by
  obtain ⟨θ, hθ, hθ1, Lc, η₀, hLc, hη₀, hrow⟩ := slim_rank hΔ hβ₂ hβ₂1 heg heg1
  have hθ2 : θ ^ 2 / 10 ^ 6 < 1 / 100 := by
    have : θ ^ 2 < 1 := by nlinarith only [hθ, hθ1]
    rw [div_lt_iff₀ (by norm_num)]
    linarith only [this]
  refine ⟨θ, hθ, hθ1, Lc, η₀, hLc, hη₀, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    hβ2 hβ1 hLmax hΛ hLΛ he hT hΛzT hσs hσθ hvθ hζ hζθ hζL hεr
  have hrowP := hrow X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε
    γc βc Lmax τ γ δ εr e T V vs ζ Λz P hβ2 hβ1 hLmax hΛ hLΛ he hT
    hΛzT hσs hσθ hvθ hζ hζθ hζL hεr
  have hσ1 : σs < 1 / 100 := hσθ.trans hθ2
  have hpt := sgp06_plane_exists (P := P) hΔ hΛ hLΛ he hT hσs hσ1 hΓ hΓ1 hsg hsgΓ
    hsgC heg hegΓ hrowP
  choose! plane hplane using hpt
  exact ⟨plane, fun x hx => (hplane x hx).1, fun select hselect x hx =>
    (hplane x hx).2.1 select hselect, fun x hx => (hplane x hx).2.2⟩

end Row

end DifferentialGeometry.Geometry.Collapse
