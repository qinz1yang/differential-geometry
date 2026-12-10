module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import DifferentialGeometry.Topology.UniformConvergence
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.UniformSpace.UniformConvergence

public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

open Filter Set MeasureTheory
open scoped _root_.Topology

theorem exists_tendstoUniformlyOn_left_endpoint_of_integrable_deriv_bound
    {X F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} (hab : a < b) {U : Set X} (f d : ℝ → X → F) (B : ℝ → ℝ)
    (hderiv : ∀ t ∈ Ioo a b, ∀ x ∈ U, HasDerivAt (fun s => f s x) (d t x) t)
    (hbound : ∀ t ∈ Ioo a b, ∀ x ∈ U, ‖d t x‖ ≤ B t)
    (hint : IntervalIntegrable B volume a b) :
    ∃ g : X → F, TendstoUniformlyOn f g (𝓝[Ioo a b] a) U := by
  let m : ℝ → ℝ := fun t => ∫ r in a..t, B r
  have ha : a ∈ uIcc a b := left_mem_uIcc
  have hmem : ∀ t ∈ Ioo a b, t ∈ uIcc a b := by
    intro t ht
    rw [uIcc_of_le hab.le]
    exact ⟨ht.1.le, ht.2.le⟩
  have hm : Tendsto m (𝓝[Ioo a b] a) (𝓝 0) := by
    have hc := (intervalIntegral.continuousOn_primitive_interval' hint ha) a ha
    have hl := hc.mono (fun t ht => hmem t ht)
    simpa only [intervalIntegral.integral_same] using hl.tendsto
  apply DifferentialGeometry.Topology.exists_tendstoUniformlyOn_left_endpoint_of_time_modulus hab f m hm
  have hordered : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, s ≤ t → ∀ x ∈ U,
      dist (f t x) (f s x) ≤ |m t - m s| := by
    intro s hs t ht hst x hx
    have hsub : Icc s t ⊆ Ioo a b := by
      intro r hr
      exact ⟨hs.1.trans_le hr.1, hr.2.trans_lt ht.2⟩
    have hd : ∀ r ∈ Icc s t, HasDerivAt (fun v => f v x) (d r x) r :=
      fun r hr => hderiv r (hsub hr) x hx
    have hc : ContinuousOn (fun r => f r x) (Icc s t) :=
      fun r hr => (hd r hr).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun r => f r x) (Ioo s t) :=
      fun r hr => (hd r ⟨hr.1.le, hr.2.le⟩).differentiableAt.differentiableWithinAt
    have hb : ∀ᵐ r, r ∈ Ioo s t → ‖deriv (fun v => f v x) r‖ ≤ B r := by
      exact Eventually.of_forall fun r hr => by
        rw [(hd r ⟨hr.1.le, hr.2.le⟩).deriv]
        exact hbound r (hsub ⟨hr.1.le, hr.2.le⟩) x hx
    have hist := hint.mono_set (uIcc_subset_uIcc (hmem s hs) (hmem t ht))
    have hib : ∀ r ∈ Ioo a b, IntervalIntegrable B volume a r :=
      fun r hr => hint.mono_set (uIcc_subset_uIcc ha (hmem r hr))
    have hi := norm_sub_le_integral_of_norm_deriv_le_of_le hst hc hdiff hb hist
    calc
      dist (f t x) (f s x) = ‖f t x - f s x‖ := dist_eq_norm _ _
      _ ≤ ∫ r in s..t, B r := hi
      _ = m t - m s := (intervalIntegral.integral_interval_sub_left (hib t ht) (hib s hs)).symm
      _ ≤ |m t - m s| := le_abs_self _
  intro s hs t ht x hx
  rcases le_total s t with hst | hts
  · simpa only [dist_comm, abs_sub_comm] using hordered s hs t ht hst x hx
  · exact hordered t ht s hs hts x hx

end DifferentialGeometry.Analysis

section EndpointLimit

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

open Set Filter
open scoped _root_.Topology

theorem exists_tendsto_nhdsLT_of_bounded_deriv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f f' : ℝ → F} {a b C : ℝ} (hab : a < b)
    (hderiv : ∀ s : ℝ, s ∈ Set.Ioo a b → HasDerivAt f (f' s) s)
    (hbound : ∀ s : ℝ, s ∈ Set.Ioo a b → ‖f' s‖ ≤ C) :
    ∃ L : F, Tendsto f (𝓝[<] b) (𝓝 L) := by
  have hNB : (𝓝[<] b).NeBot := nhdsWithin_Iio_neBot (le_refl b)
  suffices hcauchy : Cauchy (Filter.map f (𝓝[<] b)) by
    exact cauchy_map_iff_exists_tendsto.mp hcauchy
  refine Metric.cauchy_iff.mpr ⟨Filter.map_neBot, ?_⟩
  have hC_nn : 0 ≤ C := by
    have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    exact le_trans (norm_nonneg _) (hbound _ hmid)
  intro ε hε
  have hCC_pos : 0 < C + 1 := by linarith
  set η : ℝ := ε / (C + 1) with hη_def
  have hη_pos : 0 < η := div_pos hε hCC_pos
  set lo : ℝ := max a (b - η) with hlo_def
  have hlo_lt_b : lo < b := max_lt hab (by linarith)
  have ha_le_lo : a ≤ lo := le_max_left _ _
  have hsub : Set.Ioo lo b ⊆ Set.Ioo a b :=
    fun τ hτ => ⟨lt_of_le_of_lt ha_le_lo hτ.1, hτ.2⟩
  have hIoo_mem : f '' Set.Ioo lo b ∈ Filter.map f (𝓝[<] b) :=
    Filter.image_mem_map (Ioo_mem_nhdsLT hlo_lt_b)
  refine ⟨f '' Set.Ioo lo b, hIoo_mem, ?_⟩
  rintro x ⟨sx, hsx, rfl⟩ y ⟨sy, hsy, rfl⟩
  set s : ℝ := min sx sy with hs_def
  set t : ℝ := max sx sy with ht_def
  have hst : s ≤ t := min_le_max
  have ht_hi : t < b := max_lt hsx.2 hsy.2
  have hs_lo : lo < s := lt_min hsx.1 hsy.1
  have ht_sub_s_lt : t - s < η := by
    have hlo_ge : b - η ≤ lo := le_max_right _ _
    rcases le_total sx sy with h | h
    · rw [hs_def, ht_def, min_eq_left h, max_eq_right h]; linarith [hsy.2, hsx.1]
    · rw [hs_def, ht_def, min_eq_right h, max_eq_left h]; linarith [hsx.2, hsy.1]
  have hmvt : ‖f t - f s‖ ≤ C * (t - s) := by
    have hIcc_sub : Set.Icc s t ⊆ Set.Ioo a b := by
      intro τ hτ
      exact hsub ⟨lt_of_lt_of_le hs_lo hτ.1, lt_of_le_of_lt hτ.2 ht_hi⟩
    have hderivW : ∀ x ∈ Set.Icc s t, HasDerivWithinAt f (f' x) (Set.Icc s t) x :=
      fun x hx => (hderiv x (hIcc_sub hx)).hasDerivWithinAt
    have hboundW : ∀ x ∈ Set.Ico s t, ‖f' x‖ ≤ C :=
      fun x hx => hbound x (hIcc_sub (Set.Ico_subset_Icc_self hx))
    exact norm_image_sub_le_of_norm_deriv_le_segment' hderivW hboundW t
      (right_mem_Icc.mpr hst)
  have h_dist_eq : dist (f sx) (f sy) = ‖f t - f s‖ := by
    rcases le_total sx sy with h | h
    · rw [hs_def, ht_def, min_eq_left h, max_eq_right h, dist_eq_norm, norm_sub_rev]
    · rw [hs_def, ht_def, min_eq_right h, max_eq_left h, dist_eq_norm]
  rw [h_dist_eq]
  calc ‖f t - f s‖ ≤ C * (t - s) := hmvt
    _ ≤ C * η := mul_le_mul_of_nonneg_left ht_sub_s_lt.le hC_nn
    _ < ε := by
        rw [hη_def]
        have hrw : C * (ε / (C + 1)) = ε * (C / (C + 1)) := by ring
        rw [hrw]
        have hfrac : C / (C + 1) < 1 := by rw [div_lt_one hCC_pos]; linarith
        have := mul_lt_mul_of_pos_left hfrac hε
        rwa [mul_one] at this

end DifferentialGeometry.Analysis
end EndpointLimit


section EndpointUniformLimit

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

open Filter Set
open scoped _root_.Topology

variable {X F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem exists_tendstoUniformlyOn_right_endpoint_of_deriv_bound
    {a b C : ℝ} (hab : a < b) {K : Set X}
    (f d : ℕ → ℝ → X → F) (g : ℝ → X → F)
    (hderiv : ∀ n x, x ∈ K → ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => f n s x) (d n t x) (Icc a b) t)
    (hbound : ∀ n x, x ∈ K → ∀ t ∈ Ico a b, ‖d n t x‖ ≤ C)
    (hconv : ∀ t ∈ Ioo a b,
      TendstoUniformlyOn (fun n => f n t) (g t) atTop K) :
    ∃ gEnd : X → F,
      TendstoUniformlyOn (fun n => f n b) gEnd atTop K ∧
      TendstoUniformlyOn g gEnd (𝓝[Ioo a b] b) K := by
  classical
  have hnear : ∀ n t, t ∈ Ioo a b → ∀ x ∈ K,
      dist (f n b x) (f n t x) ≤ C * (b - t) := by
    intro n t ht x hx
    have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc ht.1.le le_rfl
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs => (hderiv n x hx s (hsub hs)).mono hsub)
      (fun s hs => hbound n x hx s ⟨ht.1.le.trans hs.1, hs.2⟩)
      b (right_mem_Icc.mpr ht.2.le)
    simpa only [dist_eq_norm] using h
  have hmod : Tendsto (fun t : ℝ => C * (b - t)) (𝓝[Ioo a b] b) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => C * (b - t)) b := by fun_prop
    simpa only [sub_self, mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have huc : UniformCauchySeqOn (fun n => f n b) atTop K := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    let : NeBot (𝓝[Ioo a b] b) := right_nhdsWithin_Ioo_neBot hab
    obtain ⟨t, ht, hsmall⟩ :=
      (eventually_mem_nhdsWithin.and (hmod.eventually_lt_const (by positivity : 0 < ε / 4))).exists
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (hconv t ht) (ε / 4) (by positivity))
    refine ⟨N, fun n hn m hm x hx => ?_⟩
    have hnnear := (hnear n t ht x hx).trans_lt hsmall
    have hmnear : dist (f m t x) (f m b x) < ε / 4 := by
      simpa only [dist_comm] using (hnear m t ht x hx).trans_lt hsmall
    have hnconv : dist (f n t x) (g t x) < ε / 4 := by
      simpa only [dist_comm] using hN n hn x hx
    have hmconv := hN m hm x hx
    have hfirst := dist_triangle (f n b x) (f n t x) (f m b x)
    have hrest := dist_triangle4 (f n t x) (g t x) (f m t x) (f m b x)
    linarith
  have hpoint : ∀ x : X, ∃ y : F,
      x ∈ K → Tendsto (fun n => f n b x) atTop (𝓝 y) := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (huc.cauchySeq hx)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun hx' => False.elim (hx hx')⟩
  choose gEnd hgEnd using hpoint
  have hend : TendstoUniformlyOn (fun n => f n b) gEnd atTop K :=
    huc.tendstoUniformlyOn_of_tendsto hgEnd
  refine ⟨gEnd, hend, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_mem_nhdsWithin, hmod.eventually_lt_const hε] with t ht hsmall x hx
  have hlim : dist (gEnd x) (g t x) ≤ C * (b - t) :=
    le_of_tendsto ((hend.tendsto_at hx).dist ((hconv t ht).tendsto_at hx))
      (Eventually.of_forall fun n => hnear n t ht x hx)
  exact hlim.trans_lt hsmall

end DifferentialGeometry.Analysis
end EndpointUniformLimit
