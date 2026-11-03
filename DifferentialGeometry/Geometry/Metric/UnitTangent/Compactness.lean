module

public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import DifferentialGeometry.Geometry.TensorField.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold NNReal ENNReal

namespace DifferentialGeometry.Geometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Base

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Helpers

variable {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {n : ℕ∞ω} (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))

omit [FiniteDimensional ℝ E] in
private theorem trivializationAt_symmL_self (b : M) (w : E) :
    (trivializationAt E (TangentSpace I) b).symmL ℝ b w = w := by
  rw [TangentBundle.symmL_trivializationAt (mem_chart_source H b),
    mfderivWithin_range_extChartAt_symm]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem continuousOn_trivializationAt_symm (b : M) :
    ContinuousOn (fun p : M × E =>
      (⟨p.1, (trivializationAt E (TangentSpace I) b).symmL ℝ p.1 p.2⟩ : TangentBundle I M))
      ((chartAt H b).source ×ˢ univ) := by
  have h := (trivializationAt E (TangentSpace I) b).continuousOn_symm
  rw [TangentBundle.trivializationAt_baseSet] at h
  refine h.congr fun p hp => ?_
  rw [Trivialization.symmL_apply _ (by rw [TangentBundle.trivializationAt_baseSet]; exact hp.1)]

section Algebra

omit [FiniteDimensional ℝ E] in
private theorem finite_inner_self_nonneg (x : M) (v : TangentSpace I x) : 0 ≤ g.inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (g.pos x v hv).le

omit [FiniteDimensional ℝ E] in
private theorem abs_finite_inner_le (x : M) (v w : TangentSpace I x) :
    |g.inner x v w| ≤ Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have h := abs_real_inner_le_norm v w
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner (F := TangentSpace I x)] at h
  exact h

omit [FiniteDimensional ℝ E] in
private theorem finite_inner_smul_self (x : M) (c : ℝ) (w : TangentSpace I x) :
    g.inner x (c • w) (c • w) = c ^ 2 * g.inner x w w := by
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
private theorem sqrt_finite_inner_add_le (x : M) (v w : TangentSpace I x) :
    Real.sqrt (g.inner x (v + w) (v + w)) ≤
      Real.sqrt (g.inner x v v) + Real.sqrt (g.inner x w w) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hcs := abs_finite_inner_le g x v w
  have hv := Real.sq_sqrt (finite_inner_self_nonneg g x v)
  have hw := Real.sq_sqrt (finite_inner_self_nonneg g x w)
  have hsym := g.symm x w v
  simp only [map_add, add_apply, hsym]
  nlinarith [le_abs_self (g.inner x v w)]

private def finiteMetricSeminormAt (b : M) : Seminorm ℝ E :=
  Seminorm.of (fun w : E => Real.sqrt (g.inner b w w))
    (fun v w => sqrt_finite_inner_add_le g b v w)
    (fun c w => by
      erw [finite_inner_smul_self g b c w]
      rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, Real.norm_eq_abs])

omit [FiniteDimensional ℝ E] in
private theorem finiteMetricSeminormAt_apply (b : M) (w : E) :
    finiteMetricSeminormAt g b w = Real.sqrt (g.inner b w w) := rfl

omit [FiniteDimensional ℝ E] in
private theorem finiteMetricSeminormAt_sq (b : M) (w : E) :
    finiteMetricSeminormAt g b w ^ 2 = g.inner b w w :=
  Real.sq_sqrt (finite_inner_self_nonneg g b w)

omit [FiniteDimensional ℝ E] in
private theorem abs_inner_le_finiteMetricSeminormAt (b : M) (v w : E) :
    |g.inner b v w| ≤ finiteMetricSeminormAt g b v * finiteMetricSeminormAt g b w :=
  abs_finite_inner_le g b v w

private abbrev finiteMetricFormAt (b : M) : E →L[ℝ] E →L[ℝ] ℝ := g.inner b

omit [FiniteDimensional ℝ E] in
private theorem finiteMetricSeminormAt_le_mul_norm (b : M) (w : E) :
    finiteMetricSeminormAt g b w ≤ Real.sqrt ‖finiteMetricFormAt g b‖ * ‖w‖ := by
  have h := (finiteMetricFormAt g b).le_opNorm₂ w w
  have h2 : finiteMetricFormAt g b w w ≤ ‖finiteMetricFormAt g b‖ * ‖w‖ ^ 2 := by
    rw [Real.norm_eq_abs] at h
    have := le_abs_self (finiteMetricFormAt g b w w)
    nlinarith
  calc finiteMetricSeminormAt g b w = Real.sqrt (finiteMetricFormAt g b w w) := rfl
    _ ≤ Real.sqrt (‖finiteMetricFormAt g b‖ * ‖w‖ ^ 2) := Real.sqrt_le_sqrt h2
    _ = Real.sqrt ‖finiteMetricFormAt g b‖ * ‖w‖ := by
      rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

omit [FiniteDimensional ℝ E] in
private theorem continuous_finiteMetricFormAt_self (b : M) :
    Continuous (fun w : E => finiteMetricFormAt g b w w) :=
  (finiteMetricFormAt g b).continuous₂.comp (continuous_id.prodMk continuous_id)

omit [FiniteDimensional ℝ E] in
private theorem continuous_finiteMetricSeminormAt (b : M) :
    Continuous (fun w : E => finiteMetricSeminormAt g b w) :=
  Real.continuous_sqrt.comp (continuous_finiteMetricFormAt_self g b)

private theorem exists_mul_norm_le_finiteMetricSeminormAt (b : M) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : E, c * ‖w‖ ≤ finiteMetricSeminormAt g b w := by
  rcases (Metric.sphere (0 : E) 1).eq_empty_or_nonempty with hS | hS
  · refine ⟨1, one_pos, fun w => ?_⟩
    rcases eq_or_ne w 0 with hw | hw
    · simp [hw]
    · exfalso
      have : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
      rw [hS] at this
      exact this
  obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hS
    (continuous_finiteMetricSeminormAt g b).continuousOn
  have hw₀ne : w₀ ≠ 0 := by
    rintro rfl
    simp at hw₀
  have hc : 0 < finiteMetricSeminormAt g b w₀ :=
    Real.sqrt_pos.mpr (g.pos b w₀ hw₀ne)
  refine ⟨_, hc, fun w => ?_⟩
  rcases eq_or_ne w 0 with hw | hw
  · simp [hw]
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hmem : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne']
    have h1 := hmin hmem
    simp only [mem_ofPred_eq, map_smul_eq_mul, norm_inv, norm_norm] at h1
    have h2 : ‖w‖ * (‖w‖⁻¹ * finiteMetricSeminormAt g b w) = finiteMetricSeminormAt g b w := by
      field_simp
    calc finiteMetricSeminormAt g b w₀ * ‖w‖ = ‖w‖ * finiteMetricSeminormAt g b w₀ := by ring
      _ ≤ ‖w‖ * (‖w‖⁻¹ * finiteMetricSeminormAt g b w) :=
          mul_le_mul_of_nonneg_left h1 hwn.le
      _ = _ := h2

private theorem isCompact_finite_unitSphere (b : M) :
    IsCompact {w : E | g.inner b w w = 1} := by
  obtain ⟨c, hc, hcN⟩ := exists_mul_norm_le_finiteMetricSeminormAt g b
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_eq (continuous_finiteMetricFormAt_self g b) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : E)) (r := c⁻¹)).subset fun w hw => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hcN w
    have h2 : finiteMetricSeminormAt g b w = 1 := by
      rw [finiteMetricSeminormAt_apply]
      rw [mem_ofPred_eq] at hw
      rw [hw, Real.sqrt_one]
    rw [h2] at h1
    calc ‖w‖ = c⁻¹ * (c * ‖w‖) := by field_simp
      _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
      _ = c⁻¹ := mul_one _

end Algebra

section Continuity

omit [FiniteDimensional ℝ E]

private theorem continuousOn_finiteInner_of_bundle {n : ℕ∞ω}
    {g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)}
    {P : Type*} [TopologicalSpace P] {s : Set P} {b : P → M}
    {v w : (x : P) → TangentSpace I (b x)}
    (hv : ContinuousOn (fun x => (⟨b x, v x⟩ : TangentBundle I M)) s)
    (hw : ContinuousOn (fun x => (⟨b x, w x⟩ : TangentBundle I M)) s) :
    ContinuousOn (fun x => g.inner (b x) (v x) (w x)) s := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  exact hv.inner_bundle hw

end Continuity

private theorem eventually_finite_chart_metric_comparison {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (b : M) {κ : ℝ}
    (hκ : 1 < κ) :
    ∀ᶠ z in 𝓝 b, z ∈ (chartAt H b).source ∧ ∀ w : E,
      g.inner b w w ≤ κ * g.inner z ((trivializationAt E (TangentSpace I) b).symmL ℝ z w)
          ((trivializationAt E (TangentSpace I) b).symmL ℝ z w) ∧
      g.inner z ((trivializationAt E (TangentSpace I) b).symmL ℝ z w)
          ((trivializationAt E (TangentSpace I) b).symmL ℝ z w) ≤ κ * g.inner b w w := by
  let Φ : M × E → ℝ := fun p => g.inner p.1
    ((trivializationAt E (TangentSpace I) b).symmL ℝ p.1 p.2)
    ((trivializationAt E (TangentSpace I) b).symmL ℝ p.1 p.2)
  have hΦ : ContinuousOn Φ ((chartAt H b).source ×ˢ univ) :=
    continuousOn_finiteInner_of_bundle (g := g) (b := fun p : M × E => p.1)
      (v := fun p => (trivializationAt E (TangentSpace I) b).symmL ℝ p.1 p.2)
      (w := fun p => (trivializationAt E (TangentSpace I) b).symmL ℝ p.1 p.2)
      (continuousOn_trivializationAt_symm b) (continuousOn_trivializationAt_symm b)
  let K : Set E := {w : E | g.inner b w w = 1}
  have hK : IsCompact K := isCompact_finite_unitSphere g b
  have hκpos : 0 < κ := lt_trans zero_lt_one hκ
  have htube : ∀ᶠ z in 𝓝 b, ∀ w ∈ K, κ⁻¹ < Φ (z, w) ∧ Φ (z, w) < κ := by
    refine hK.eventually_forall_of_forall_eventually fun w hw => ?_
    have hmem : (chartAt H b).source ×ˢ (univ : Set E) ∈ 𝓝 (b, w) :=
      prod_mem_nhds ((chartAt H b).open_source.mem_nhds (mem_chart_source H b)) univ_mem
    have hval : Φ (b, w) = 1 := by
      change g.inner b ((trivializationAt E (TangentSpace I) b).symmL ℝ b w)
        ((trivializationAt E (TangentSpace I) b).symmL ℝ b w) = 1
      rw [trivializationAt_symmL_self]
      exact hw
    have hlt : κ⁻¹ < Φ (b, w) := by rw [hval]; exact inv_lt_one_of_one_lt₀ hκ
    have hgt : Φ (b, w) < κ := by rw [hval]; exact hκ
    exact (hΦ.continuousAt hmem).eventually (Ioo_mem_nhds hlt hgt)
  filter_upwards [htube, (chartAt H b).open_source.mem_nhds (mem_chart_source H b)] with z hz hsrc
  refine ⟨hsrc, fun w => ?_⟩
  have hΦnn : 0 ≤ Φ (z, w) := finite_inner_self_nonneg g z _
  by_cases hq : g.inner b w w = 0
  · have hw0 : w = 0 := by
      by_contra hw
      have := g.pos b w hw
      exact (lt_irrefl _ (hq ▸ this))
    subst hw0
    simp only [map_zero]
    exact ⟨by rw [hq, mul_zero], by rw [hq, mul_zero]⟩
  · have hqpos : 0 < g.inner b w w :=
      lt_of_le_of_ne (finite_inner_self_nonneg g b w) (Ne.symm hq)
    set s := Real.sqrt (g.inner b w w) with hs
    have hspos : 0 < s := Real.sqrt_pos.mpr hqpos
    have hs2 : s ^ 2 = g.inner b w w := Real.sq_sqrt hqpos.le
    set w₁ : E := s⁻¹ • w with hw₁
    have hw₁K : w₁ ∈ K := by
      change g.inner b w₁ w₁ = 1
      rw [hw₁]
      erw [finite_inner_smul_self g b]
      rw [inv_pow, ← hs2, inv_mul_cancel₀ (by positivity)]
    have hwsplit : w = s • w₁ := by
      rw [hw₁, smul_smul, mul_inv_cancel₀ hspos.ne', one_smul]
    have hΦw : Φ (z, w) = s ^ 2 * Φ (z, w₁) := by
      change g.inner z ((trivializationAt E (TangentSpace I) b).symmL ℝ z w)
        ((trivializationAt E (TangentSpace I) b).symmL ℝ z w) =
        s ^ 2 * g.inner z ((trivializationAt E (TangentSpace I) b).symmL ℝ z w₁)
        ((trivializationAt E (TangentSpace I) b).symmL ℝ z w₁)
      rw [hwsplit, map_smul]
      erw [finite_inner_smul_self g z]
    obtain ⟨h1, h2⟩ := hz w₁ hw₁K
    change g.inner b w w ≤ κ * Φ (z, w) ∧ Φ (z, w) ≤ κ * g.inner b w w
    rw [hΦw, ← hs2]
    have hs2pos : 0 < s ^ 2 := by positivity
    have hκΦ : 1 < κ * Φ (z, w₁) := by
      have := mul_lt_mul_of_pos_left h1 hκpos
      rwa [mul_inv_cancel₀ hκpos.ne'] at this
    constructor
    · nlinarith
    · nlinarith

end Helpers

variable {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

theorem exists_subseq_tendsto_unit {m : ℕ∞ω}
    (G : ContMDiffRiemannianMetric I m E (TangentSpace I : N → Type _))
    {C : Set N} (hC : IsCompact C) (x : ℕ → N) (hx : ∀ k, x k ∈ C)
    (u : ∀ k, TangentSpace I (x k)) (hu : ∀ k, G.inner (x k) (u k) (u k) = 1) :
    ∃ v : TangentBundle I N, v.proj ∈ C ∧ G.inner v.proj v.snd v.snd = 1 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k => (⟨x (φ k), u (φ k)⟩ : TangentBundle I N)) atTop (𝓝 v) := by
  obtain ⟨b, hbC, σ₁, hσ₁, hx₁⟩ := hC.tendsto_subseq hx
  set T := trivializationAt E (TangentSpace I) b with hT
  have hev : ∀ᶠ k in atTop, x (σ₁ k) ∈ (chartAt H b).source ∧ ∀ w : E,
      G.inner b w w ≤ 2 * G.inner (x (σ₁ k)) (T.symmL ℝ (x (σ₁ k)) w) (T.symmL ℝ (x (σ₁ k)) w) := by
    filter_upwards [hx₁ (eventually_finite_chart_metric_comparison G b (κ := 2) (by norm_num))]
      with k hk
    exact ⟨hk.1, fun w => (hk.2 w).1⟩
  set w : ℕ → E := fun k => T.continuousLinearMapAt ℝ (x (σ₁ k)) (u (σ₁ k)) with hw
  have hsymm : ∀ k, x (σ₁ k) ∈ (chartAt H b).source →
      T.symmL ℝ (x (σ₁ k)) (w k) = u (σ₁ k) := by
    intro k hk
    have hk' : x (σ₁ k) ∈ T.baseSet := by
      rw [hT, TangentBundle.trivializationAt_baseSet]
      exact hk
    exact T.symmL_continuousLinearMapAt (R := ℝ) hk' (u (σ₁ k))
  obtain ⟨c, hc, hcN⟩ := exists_mul_norm_le_finiteMetricSeminormAt G b
  have hbound : ∀ᶠ k in atTop, w k ∈ closedBall (0 : E) (Real.sqrt 2 / c) := by
    filter_upwards [hev] with k hk
    have h1 := hk.2 (w k)
    rw [hsymm k hk.1, hu] at h1
    have h3 : finiteMetricSeminormAt G b (w k) ≤ Real.sqrt 2 := by
      rw [finiteMetricSeminormAt_apply]
      exact Real.sqrt_le_sqrt (by linarith)
    have h2 := hcN (w k)
    rw [mem_closedBall_zero_iff, le_div_iff₀ hc]
    linarith
  obtain ⟨w₀, -, σ₂, hσ₂, hw₂⟩ :=
    (isCompact_closedBall (0 : E) (Real.sqrt 2 / c)).tendsto_subseq' hbound.frequently
  have hσ₂t := hσ₂.tendsto_atTop
  have hpair : Tendsto (fun k => (x (σ₁ (σ₂ k)), w (σ₂ k))) atTop (𝓝 (b, w₀)) :=
    (hx₁.comp hσ₂t).prodMk_nhds hw₂
  have hcont := (continuousOn_trivializationAt_symm (I := I) b).continuousAt (x := (b, w₀))
    (prod_mem_nhds ((chartAt H b).open_source.mem_nhds (mem_chart_source H b)) univ_mem)
  have hlim := hcont.tendsto.comp hpair
  have hconv : Tendsto (fun k => (⟨x (σ₁ (σ₂ k)), u (σ₁ (σ₂ k))⟩ : TangentBundle I N)) atTop
      (𝓝 (⟨b, T.symmL ℝ b w₀⟩ : TangentBundle I N)) := by
    refine hlim.congr' ?_
    filter_upwards [hσ₂t.eventually hev] with k hk
    exact congrArg (TotalSpace.mk (x (σ₁ (σ₂ k)))) (hsymm (σ₂ k) hk.1)
  refine ⟨⟨b, T.symmL ℝ b w₀⟩, hbC, ?_, σ₁ ∘ σ₂, hσ₁.comp hσ₂, hconv⟩
  have hinner : Continuous (fun q : TangentBundle I N => G.inner q.proj q.snd q.snd) :=
    continuousOn_univ.mp (continuousOn_finiteInner_of_bundle (g := G)
      (b := fun q : TangentBundle I N => q.proj) (v := fun q => q.snd) (w := fun q => q.snd)
      continuousOn_id continuousOn_id)
  exact tendsto_nhds_unique ((hinner.tendsto _).comp hconv)
    (tendsto_const_nhds.congr fun k => (hu _).symm)

end Base

end DifferentialGeometry.Geometry
