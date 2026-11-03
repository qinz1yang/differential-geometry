module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Tactic
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.Semigroup.DuhamelMap

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace QuasiLinear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private theorem semigroup_norm_sub_le_of_nonneg
    (S : BoundedC0Semigroup X) (D : ℝ → X →L[ℝ] X) {C a h : ℝ}
    (hC : 0 ≤ C) (hD : ∀ t > 0, ∀ v : X,
      HasDerivAt (fun u : ℝ => S u v) (D t v) t)
    (hDb : ∀ t > 0, ‖D t‖ ≤ C / t)
    (ha : 0 < a) (hh : 0 ≤ h) (v : X) :
    ‖S (a + h) v - S a v‖ ≤ h * (C / a) * ‖v‖ := by
  rcases eq_or_lt_of_le hh with rfl | hhpos
  · simp
  have hderiv : ∀ x ∈ Icc a (a + h),
      HasDerivWithinAt (fun u : ℝ => S u v) (D x v) (Icc a (a + h)) x := by
    intro x hx
    exact (hD x (lt_of_lt_of_le ha hx.1) v).hasDerivWithinAt
  have hbound : ∀ x ∈ Ico a (a + h), ‖D x v‖ ≤ (C / a) * ‖v‖ := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    have hdiv : C / x ≤ C / a := div_le_div_of_nonneg_left hC ha hx.1
    calc
      ‖D x v‖ ≤ ‖D x‖ * ‖v‖ := (D x).le_opNorm v
      _ ≤ (C / x) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (hDb x hxpos) (norm_nonneg v)
      _ ≤ (C / a) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hdiv (norm_nonneg v)
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun u : ℝ => S u v) (f' := fun x => D x v)
    (a := a) (b := a + h) hderiv hbound (a + h) (right_mem_Icc.mpr (by linarith))
  calc
    ‖S (a + h) v - S a v‖ ≤ C / a * ‖v‖ * (a + h - a) := hseg
    _ = h * (C / a) * ‖v‖ := by ring

omit [CompleteSpace X] in
private theorem semigroup_norm_sub_le_of_nonpos
    (S : BoundedC0Semigroup X) (D : ℝ → X →L[ℝ] X) {C a h : ℝ}
    (hC : 0 ≤ C) (hD : ∀ t > 0, ∀ v : X,
      HasDerivAt (fun u : ℝ => S u v) (D t v) t)
    (hDb : ∀ t > 0, ‖D t‖ ≤ C / t)
    (ha : 0 < a + h) (hh : h ≤ 0) (v : X) :
    ‖S a v - S (a + h) v‖ ≤ (-h) * (C / (a + h)) * ‖v‖ := by
  have hderiv : ∀ x ∈ Icc (a + h) a,
      HasDerivWithinAt (fun u : ℝ => S u v) (D x v) (Icc (a + h) a) x := by
    intro x hx
    exact (hD x (lt_of_lt_of_le ha hx.1) v).hasDerivWithinAt
  have hbound : ∀ x ∈ Ico (a + h) a, ‖D x v‖ ≤ (C / (a + h)) * ‖v‖ := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    have hdiv : C / x ≤ C / (a + h) := div_le_div_of_nonneg_left hC ha hx.1
    calc
      ‖D x v‖ ≤ ‖D x‖ * ‖v‖ := (D x).le_opNorm v
      _ ≤ (C / x) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (hDb x hxpos) (norm_nonneg v)
      _ ≤ (C / (a + h)) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hdiv (norm_nonneg v)
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun u : ℝ => S u v) (f' := fun x => D x v)
    (a := a + h) (b := a) hderiv hbound a (right_mem_Icc.mpr (by linarith))
  calc
    ‖S a v - S (a + h) v‖ ≤ C / (a + h) * ‖v‖ * (a - (a + h)) := hseg
    _ = (-h) * (C / (a + h)) * ‖v‖ := by ring


omit [CompleteSpace X] in
private theorem fixed_kernel_hasDerivAt
    (S : BoundedC0Semigroup X) {F F' : ℝ → X} {a t : ℝ}
    (ha : 0 < a) (hF : ∀ s, HasDerivAt F (F' s) s) (hF' : Continuous F') :
    HasDerivAt (fun x : ℝ => ∫ r in (0 : ℝ)..a, S r (F (x - r)))
      (∫ r in (0 : ℝ)..a, S r (F' (t - r))) t := by
  have hFcont : Continuous F :=
    continuous_iff_continuousAt.mpr fun s => (hF s).continuousAt
  let G : ℝ → ℝ → X := fun x r => S r (F (x - r))
  let G' : ℝ → ℝ → X := fun x r => S r (F' (x - r))
  have hG_cont : ∀ x : ℝ, ContinuousOn (G x) (Set.Icc 0 a) := by
    intro x
    have harg : ContinuousOn (fun r : ℝ => F (x - r)) (Set.Icc 0 a) :=
      hFcont.comp_continuousOn (continuous_const.sub continuous_id).continuousOn
    exact (S.continuousOn_uncurry.comp
      (continuousOn_id.prodMk harg) (fun r hr => ⟨hr.1, Set.mem_univ _⟩)).congr
      (fun r _ => rfl)
  have hG'_cont : ∀ x : ℝ, ContinuousOn (G' x) (Set.Icc 0 a) := by
    intro x
    have harg : ContinuousOn (fun r : ℝ => F' (x - r)) (Set.Icc 0 a) :=
      hF'.comp_continuousOn (continuous_const.sub continuous_id).continuousOn
    exact (S.continuousOn_uncurry.comp
      (continuousOn_id.prodMk harg) (fun r hr => ⟨hr.1, Set.mem_univ _⟩)).congr
      (fun r _ => rfl)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (t - 2 * a) (t + a)) hF'.continuousOn
  have hB_nonneg : 0 ≤ B := by
    have hx : t ∈ Set.Icc (t - 2 * a) (t + a) := by constructor <;> linarith
    exact le_trans (norm_nonneg (F' t)) (hB t hx)
  let bound : ℝ := B + 1
  have hbound_cont : Continuous (fun _ : ℝ => bound) := continuous_const
  have hbound_int : IntervalIntegrable (fun _ : ℝ => bound) volume 0 a :=
    hbound_cont.intervalIntegrable 0 a
  have h_bound : ∀ᵐ r ∂volume, r ∈ Set.uIoc (0 : ℝ) a →
      ∀ x ∈ Set.Icc (t - a) (t + a), ‖G' x r‖ ≤ bound := by
    filter_upwards with r hr x hx
    rw [Set.uIoc_of_le ha.le] at hr
    have hrnn : 0 ≤ r := le_of_lt hr.1
    have hxr : x - r ∈ Set.Icc (t - 2 * a) (t + a) := by
      constructor <;> linarith [hx.1, hx.2, hr.1, hr.2]
    calc
      ‖G' x r‖ = ‖S r (F' (x - r))‖ := rfl
      _ ≤ ‖F' (x - r)‖ := S.norm_apply_le hrnn (F' (x - r))
      _ ≤ B := hB (x - r) hxr
      _ ≤ bound := by dsimp only [bound]; linarith
  have h_diff : ∀ᵐ r ∂volume, r ∈ Set.uIoc (0 : ℝ) a →
      ∀ x ∈ Set.Icc (t - a) (t + a), HasDerivAt (fun x : ℝ => G x r) (G' x r) x := by
    filter_upwards with r hr x hx
    have hshift : HasDerivAt (fun y : ℝ => F (y - r)) (F' (x - r)) x :=
      (hF (x - r)).comp_sub_const x r
    exact (S r).hasFDerivAt.comp_hasDerivAt x hshift
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (μ := volume) (a := (0 : ℝ)) (b := a)
    (F := G) (F' := G') (x₀ := t) (s := Set.Icc (t - a) (t + a))
    (Icc_mem_nhds (by linarith) (by linarith)) ?_ ?_ ?_ h_bound hbound_int h_diff
  · exact hderiv.2
  · exact Filter.Eventually.of_forall fun x =>
      (hG_cont x).mono (by
        intro r hr
        rw [Set.uIoc_of_le ha.le] at hr
        exact ⟨le_of_lt hr.1, hr.2⟩)
      |>.aestronglyMeasurable measurableSet_uIoc
  · exact (hG_cont t).intervalIntegrable_of_Icc ha.le
  · exact (hG'_cont t).mono (by
      intro r hr
      rw [Set.uIoc_of_le ha.le] at hr
      exact ⟨le_of_lt hr.1, hr.2⟩)
    |>.aestronglyMeasurable measurableSet_uIoc

omit [CompleteSpace X] in
private theorem shifted_kernel_hasDerivAt
    (S : BoundedC0Semigroup X) (c : ℝ) (hc : 0 ≤ c) {F F' : ℝ → X} {a t : ℝ}
    (ha : 0 < a) (hF : ∀ s, HasDerivAt F (F' s) s) (hF' : Continuous F') :
    HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..a, S (c + u) (F (x - u)))
      (∫ u in (0 : ℝ)..a, S (c + u) (F' (t - u))) t := by
  have hFcont : Continuous F :=
    continuous_iff_continuousAt.mpr fun s => (hF s).continuousAt
  let G : ℝ → ℝ → X := fun x u => S (c + u) (F (x - u))
  let G' : ℝ → ℝ → X := fun x u => S (c + u) (F' (x - u))
  have hG_cont : ∀ x : ℝ, ContinuousOn (G x) (Set.Icc 0 a) := by
    intro x
    have harg : ContinuousOn (fun u : ℝ => F (x - u)) (Set.Icc 0 a) :=
      hFcont.comp_continuousOn (continuous_const.sub continuous_id).continuousOn
    have hinner : ContinuousOn (fun u : ℝ => (c + u, F (x - u))) (Set.Icc 0 a) :=
      (continuous_const.add continuous_id).continuousOn.prodMk harg
    exact (S.continuousOn_uncurry.comp hinner
      (fun u hu => ⟨add_nonneg hc hu.1, Set.mem_univ _⟩)).congr
      (fun u _ => rfl)
  have hG'_cont : ∀ x : ℝ, ContinuousOn (G' x) (Set.Icc 0 a) := by
    intro x
    have harg : ContinuousOn (fun u : ℝ => F' (x - u)) (Set.Icc 0 a) :=
      hF'.comp_continuousOn (continuous_const.sub continuous_id).continuousOn
    have hinner : ContinuousOn (fun u : ℝ => (c + u, F' (x - u))) (Set.Icc 0 a) :=
      (continuous_const.add continuous_id).continuousOn.prodMk harg
    exact (S.continuousOn_uncurry.comp hinner
      (fun u hu => ⟨add_nonneg hc hu.1, Set.mem_univ _⟩)).congr
      (fun u _ => rfl)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (t - 2 * a) (t + a + c)) hF'.continuousOn
  have hB_nonneg : 0 ≤ B := by
    have hx : t ∈ Set.Icc (t - 2 * a) (t + a + c) := by constructor <;> linarith
    exact le_trans (norm_nonneg (F' t)) (hB t hx)
  let bound : ℝ := B + 1
  have hbound_int : IntervalIntegrable (fun _ : ℝ => bound) volume 0 a :=
    continuous_const.intervalIntegrable 0 a
  have h_bound : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) a →
      ∀ x ∈ Set.Icc (t - a) (t + a), ‖G' x u‖ ≤ bound := by
    filter_upwards with u hu x hx
    rw [Set.uIoc_of_le ha.le] at hu
    have hu0 : 0 ≤ u := le_of_lt hu.1
    have hxu : x - u ∈ Set.Icc (t - 2 * a) (t + a + c) := by
      constructor <;> linarith [hx.1, hx.2, hu.1, hu.2]
    calc
      ‖G' x u‖ = ‖S (c + u) (F' (x - u))‖ := rfl
      _ ≤ ‖F' (x - u)‖ := S.norm_apply_le (by linarith) (F' (x - u))
      _ ≤ B := hB (x - u) hxu
      _ ≤ bound := by dsimp only [bound]; linarith
  have h_diff : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) a →
      ∀ x ∈ Set.Icc (t - a) (t + a), HasDerivAt (fun x : ℝ => G x u) (G' x u) x := by
    filter_upwards with u hu x hx
    have hshift : HasDerivAt (fun y : ℝ => F (y - u)) (F' (x - u)) x :=
      (hF (x - u)).comp_sub_const x u
    exact (S (c + u)).hasFDerivAt.comp_hasDerivAt x hshift
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (μ := volume) (a := (0 : ℝ)) (b := a)
    (F := G) (F' := G') (x₀ := t) (s := Set.Icc (t - a) (t + a))
    (Icc_mem_nhds (by linarith) (by linarith)) ?_ ?_ ?_ h_bound hbound_int h_diff
  · exact hderiv.2
  · exact Filter.Eventually.of_forall fun x =>
      (hG_cont x).mono (by
        intro u hu
        rw [Set.uIoc_of_le ha.le] at hu
        exact ⟨le_of_lt hu.1, hu.2⟩)
      |>.aestronglyMeasurable measurableSet_uIoc
  · exact (hG_cont t).intervalIntegrable_of_Icc ha.le
  · exact (hG'_cont t).mono (by
      intro u hu
      rw [Set.uIoc_of_le ha.le] at hu
      exact ⟨le_of_lt hu.1, hu.2⟩)
    |>.aestronglyMeasurable measurableSet_uIoc


private theorem tail_slope_tendsto
    (S : BoundedC0Semigroup X) {F : ℝ → X} (hF : Continuous F) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun h : ℝ => h⁻¹ • (∫ r in t..t + h, S r (F (t + h - r))))
      (𝓝[≠] (0 : ℝ)) (𝓝 (S t (F 0))) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-t) t) hF.continuousOn
  have hB_nonneg : 0 ≤ B := by
    exact le_trans (norm_nonneg (F 0)) (hB 0 ⟨by linarith [ht.le], ht.le⟩)
  let bound : ℝ := B + 1
  have hbound_int : IntervalIntegrable (fun _ : ℝ => bound) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hsmall_nhds : Set.Icc (-t / 2) (t / 2) ∈ 𝓝 (0 : ℝ) :=
    Icc_mem_nhds (by linarith : -t / 2 < (0 : ℝ))
      (by linarith : (0 : ℝ) < t / 2)
  have hsmall : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ∈ Set.Icc (-t / 2) (t / 2) :=
    nhdsWithin_le_nhds hsmall_nhds
  have htime_of_mem : ∀ {h v : ℝ}, h ∈ Set.Icc (-t / 2) (t / 2) →
      v ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ t + h - h * v := by
    intro h v hh hv
    have hv0 : 0 ≤ 1 - v := by linarith [hv.1, hv.2]
    have hvle : 1 - v ≤ 1 := by linarith [hv.1]
    have hmul : (-t / 2) * (1 - v) ≤ h * (1 - v) :=
      mul_le_mul_of_nonneg_right hh.1 hv0
    have hmul2 : -t / 2 ≤ (-t / 2) * (1 - v) := by
      have := mul_le_mul_of_nonpos_left hvle (by linarith : -t / 2 ≤ 0)
      simpa using this
    have hrewrite : t + h - h * v = t + h * (1 - v) := by ring
    rw [hrewrite]
    linarith
  have harg_mem : ∀ {h v : ℝ}, h ∈ Set.Icc (-t / 2) (t / 2) →
      v ∈ Set.Icc (0 : ℝ) 1 → h * v ∈ Set.Icc (-t) t := by
    intro h v hh hv
    constructor
    · have hmul : (-t / 2) * v ≤ h * v :=
        mul_le_mul_of_nonneg_right hh.1 hv.1
      have hmul2 : -t / 2 ≤ (-t / 2) * v := by
        have := mul_le_mul_of_nonpos_left hv.2 (by linarith : -t / 2 ≤ 0)
        simpa using this
      linarith
    · have hmul : h * v ≤ (t / 2) * v :=
        mul_le_mul_of_nonneg_right hh.2 hv.1
      have hmul2 : (t / 2) * v ≤ t / 2 := by
        have := mul_le_mul_of_nonneg_left hv.2 (by linarith : 0 ≤ t / 2)
        simpa using this
      linarith
  have hEq : (fun h : ℝ => h⁻¹ • (∫ r in t..t + h, S r (F (t + h - r)))) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun h : ℝ => ∫ v in (0 : ℝ)..1, S (t + h - h * v) (F (h * v))) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have h1 : (∫ r in t..t + h, S r (F (t + h - r))) =
        ∫ u in (0 : ℝ)..h, S (t + h - u) (F u) := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (a := (0 : ℝ)) (b := h) (d := t + h)
        (f := fun r : ℝ => S r (F (t + h - r)))
      have h' : (∫ u in (0 : ℝ)..h,
            S (t + h - u) (F (t + h - (t + h - u)))) =
          ∫ r in t..t + h, S r (F (t + h - r)) := by
        simpa only [add_sub_cancel_right, sub_self, sub_zero] using hcomp
      rw [← h']
      apply intervalIntegral.integral_congr
      intro u hu
      ring_nf
    rw [h1]
    have h2 : (∫ u in (0 : ℝ)..h, S (t + h - u) (F u)) =
        h • (∫ v in (0 : ℝ)..1, S (t + h - h * v) (F (h * v))) := by
      have hscale := intervalIntegral.smul_integral_comp_mul_left
        (a := (0 : ℝ)) (b := (1 : ℝ)) (c := h)
        (f := fun u : ℝ => S (t + h - u) (F u))
      simpa only [zero_mul, one_mul, mul_zero, mul_one, mul_sub] using hscale.symm
    rw [h2, smul_smul, inv_mul_cancel₀ hh, one_smul]
  have hlim : ∀ᵐ v ∂volume, v ∈ Set.uIoc (0 : ℝ) 1 →
      Tendsto (fun h : ℝ => S (t + h - h * v) (F (h * v)))
        (𝓝[≠] (0 : ℝ)) (𝓝 (S t (F 0))) := by
    apply ae_of_all
    intro v hv
    have hIci : Set.Ici (0 : ℝ) ∈ 𝓝 t :=
      mem_of_superset (Icc_mem_nhds (by linarith : (0 : ℝ) < t)
        (by linarith : t < t + 1)) (by intro x hx; exact hx.1)
    have hmen : (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∈ 𝓝 (t, F 0) :=
      prod_mem_nhds hIci Filter.univ_mem
    have hScont : ContinuousAt (fun p : ℝ × X => S p.1 p.2) (t, F 0) :=
      (S.continuousOn_uncurry.continuousWithinAt (x := (t, F 0))
        ⟨le_of_lt ht, Set.mem_univ _⟩).continuousAt hmen
    have harg : Tendsto (fun h : ℝ => (t + h - h * v, F (h * v)))
        (𝓝[≠] (0 : ℝ)) (𝓝 (t, F 0)) := by
      have hid' : Tendsto (fun h : ℝ => h) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := tendsto_id
      have hid : Tendsto (fun h : ℝ => h) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
        hid'.mono_right nhdsWithin_le_nhds
      have hmul : Tendsto (fun h : ℝ => h * (1 - v)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        simpa using Filter.Tendsto.mul_const (1 - v) hid
      have hlin : Tendsto (fun h : ℝ => t + h * (1 - v)) (𝓝[≠] (0 : ℝ)) (𝓝 t) := by
        simpa using tendsto_const_nhds.add hmul
      have hlin' : Tendsto (fun h : ℝ => t + h - h * v) (𝓝[≠] (0 : ℝ)) (𝓝 t) := by
        have hfun : (fun h : ℝ => t + h - h * v) = fun h => t + h * (1 - v) := by
          funext h
          ring
        rw [hfun]
        exact hlin
      have hvarg : Tendsto (fun h : ℝ => h * v) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        simpa using Filter.Tendsto.mul_const v hid
      have hvec : Tendsto (fun h : ℝ => F (h * v)) (𝓝[≠] (0 : ℝ)) (𝓝 (F 0)) :=
        (hF.continuousAt (x := (0 : ℝ))).tendsto.comp hvarg
      simpa only [nhds_prod_eq] using hlin'.prodMk hvec
    exact hScont.tendsto.comp harg
  have hmeas : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      AEStronglyMeasurable (fun v : ℝ => S (t + h - h * v) (F (h * v)))
        (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    filter_upwards [hsmall] with h hh
    have hcont : ContinuousOn (fun v : ℝ => S (t + h - h * v) (F (h * v)))
        (Set.Icc (0 : ℝ) 1) := by
      have hinner : ContinuousOn (fun v : ℝ => (t + h - h * v, F (h * v)))
          (Set.Icc (0 : ℝ) 1) :=
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.prodMk
          (hF.comp (continuous_const.mul continuous_id)).continuousOn
      exact S.continuousOn_uncurry.comp hinner
        (fun v hv => ⟨htime_of_mem hh hv, Set.mem_univ _⟩)
    exact (hcont.mono (by
      intro v hv
      rw [Set.uIoc_of_le zero_le_one] at hv
      exact ⟨le_of_lt hv.1, hv.2⟩)).aestronglyMeasurable measurableSet_uIoc
  have hbound : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ᵐ v ∂volume,
      v ∈ Set.uIoc (0 : ℝ) 1 →
      ‖S (t + h - h * v) (F (h * v))‖ ≤ bound := by
    filter_upwards [hsmall] with h hh
    apply ae_of_all
    intro v hv
    rw [Set.uIoc_of_le zero_le_one] at hv
    have hvIcc : v ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hv.1, hv.2⟩
    have htime : 0 ≤ t + h - h * v := htime_of_mem hh hvIcc
    have harg : h * v ∈ Set.Icc (-t) t := harg_mem hh hvIcc
    calc
      ‖S (t + h - h * v) (F (h * v))‖ ≤ ‖F (h * v)‖ :=
        S.norm_apply_le htime (F (h * v))
      _ ≤ B := hB (h * v) harg
      _ ≤ bound := by dsimp only [bound]; linarith
  have hconv := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := 1) (l := 𝓝[≠] (0 : ℝ))
    (F := fun h v => S (t + h - h * v) (F (h * v)))
    (f := fun _ => S t (F 0)) (bound := fun _ => bound)
    hmeas hbound hbound_int hlim
  have hconst : (∫ x in (0 : ℝ)..1, S t (F 0)) = S t (F 0) := by
    rw [intervalIntegral.integral_const]
    simp
  have hconv' : Tendsto (fun h : ℝ => ∫ v in (0 : ℝ)..1,
      S (t + h - h * v) (F (h * v))) (𝓝[≠] (0 : ℝ)) (𝓝 (S t (F 0))) := by
    simpa only [hconst] using hconv
  exact hconv'.congr' hEq.symm

private theorem integral_duhamel_hasDerivAt_of_hasDerivAt
    (S : BoundedC0Semigroup X) {F F' : ℝ → X} {t : ℝ}
    (hF : ∀ s, HasDerivAt F (F' s) s) (hF' : Continuous F') (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => ∫ r in (0 : ℝ)..x, S r (F (x - r)))
      (S t (F 0) + ∫ r in (0 : ℝ)..t, S r (F' (t - r))) t := by
  have hFcont : Continuous F :=
    continuous_iff_continuousAt.mpr fun s => (hF s).continuousAt
  let a : ℝ := t / 2
  have ha : 0 < a := by dsimp only [a]; linarith
  let P : ℝ → X := fun x => ∫ r in (0 : ℝ)..a, S r (F (x - r))
  let Q : ℝ → X := fun x => ∫ r in a..t, S r (F (x - r))
  let R : ℝ → X := fun x => ∫ r in t..x, S r (F (x - r))
  have hP : HasDerivAt P (∫ r in (0 : ℝ)..a, S r (F' (t - r))) t := by
    simpa only [P] using fixed_kernel_hasDerivAt (S := S) (F := F) (F' := F')
      (a := a) (t := t) ha hF hF'
  have hQ : HasDerivAt Q (∫ r in a..t, S r (F' (t - r))) t := by
    have hshift := shifted_kernel_hasDerivAt (S := S) (c := a) (F := F) (F' := F')
      (a := t - a) (t := t - a) (by dsimp only [a]; linarith) hF hF' (hc := ha.le)
    have hcomp : HasDerivAt (fun x : ℝ =>
        ∫ r in (0 : ℝ)..(t - a), S (a + r) (F ((x - a) - r)))
        (∫ r in (0 : ℝ)..(t - a), S (a + r) (F' ((t - a) - r))) t :=
      hshift.comp_sub_const t a
    have hQeq : Q = fun x : ℝ =>
        ∫ r in (0 : ℝ)..(t - a), S (a + r) (F ((x - a) - r)) := by
      funext x
      dsimp only [Q]
      have hsub := intervalIntegral.integral_comp_add_right
        (a := (0 : ℝ)) (b := t - a) (d := a)
        (f := fun r : ℝ => S r (F (x - r)))
      have hsub' : (∫ r in (0 : ℝ)..(t - a), S (r + a) (F (x - (r + a)))) =
          ∫ r in a..t, S r (F (x - r)) := by
        simpa only [zero_add, sub_add_cancel] using hsub
      rw [← hsub']
      apply intervalIntegral.integral_congr
      intro r hr
      ring_nf
    have hint : (∫ r in (0 : ℝ)..(t - a), S (a + r) (F' ((t - a) - r))) =
        ∫ r in a..t, S r (F' (t - r)) := by
      have hsub := intervalIntegral.integral_comp_add_right
        (a := (0 : ℝ)) (b := t - a) (d := a)
        (f := fun r : ℝ => S r (F' (t - r)))
      have hsub' : (∫ r in (0 : ℝ)..(t - a), S (r + a) (F' (t - (r + a)))) =
          ∫ r in a..t, S r (F' (t - r)) := by
        simpa only [zero_add, sub_add_cancel] using hsub
      rw [← hsub']
      apply intervalIntegral.integral_congr
      intro r hr
      ring_nf
    rw [hQeq]
    simpa only [hint] using hcomp
  have hR : HasDerivAt R (S t (F 0)) t := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have htail := tail_slope_tendsto (S := S) hFcont ht
    refine htail.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [R, intervalIntegral.integral_same, sub_zero]
  have hsum := hP.add (hQ.add hR)
  have hderiv : HasDerivAt (fun x : ℝ => P x + (Q x + R x))
      ((∫ r in (0 : ℝ)..a, S r (F' (t - r))) +
        ((∫ r in a..t, S r (F' (t - r))) + S t (F 0))) t := hsum
  have hsplit : (fun x : ℝ => P x + (Q x + R x)) =ᶠ[𝓝 t]
      (fun x : ℝ => ∫ r in (0 : ℝ)..x, S r (F (x - r))) := by
    filter_upwards [Ioi_mem_nhds (show a < t by dsimp only [a]; linarith)] with x hx
    have hxpos : 0 < x := lt_trans ha hx
    have hcont : ContinuousOn (fun r : ℝ => S r (F (x - r))) (Set.Ici 0) := by
      have hinner : ContinuousOn (fun r : ℝ => (r, F (x - r))) (Set.Ici 0) :=
        continuousOn_id.prodMk (hFcont.comp_continuousOn
          (continuous_const.sub continuous_id).continuousOn)
      exact S.continuousOn_uncurry.comp hinner (fun r hr => ⟨hr, Set.mem_univ _⟩)
    have hcont_ii : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v →
        IntervalIntegrable (fun r : ℝ => S r (F (x - r))) volume u v := by
      intro u v hu hv
      apply ContinuousOn.intervalIntegrable
      exact hcont.mono (by
        intro r hr
        exact (le_min hu hv).trans hr.1)
    have h01 : IntervalIntegrable (fun r : ℝ => S r (F (x - r))) volume 0 a :=
      hcont_ii le_rfl ha.le
    have hat : IntervalIntegrable (fun r : ℝ => S r (F (x - r))) volume a t :=
      hcont_ii ha.le ht.le
    have htx : IntervalIntegrable (fun r : ℝ => S r (F (x - r))) volume t x :=
      hcont_ii ht.le hxpos.le
    have h0t : IntervalIntegrable (fun r : ℝ => S r (F (x - r))) volume 0 t :=
      hcont_ii le_rfl ht.le
    have h1 : (∫ r in (0 : ℝ)..a, S r (F (x - r))) +
        (∫ r in a..t, S r (F (x - r))) = ∫ r in (0 : ℝ)..t, S r (F (x - r)) :=
      intervalIntegral.integral_add_adjacent_intervals h01 hat
    have h2 : (∫ r in (0 : ℝ)..t, S r (F (x - r))) +
        (∫ r in t..x, S r (F (x - r))) = ∫ r in (0 : ℝ)..x, S r (F (x - r)) :=
      intervalIntegral.integral_add_adjacent_intervals h0t htx
    dsimp only [P, Q, R]
    rw [← add_assoc]
    rw [h1, h2]
  have hderiv' : HasDerivAt (fun x : ℝ => ∫ r in (0 : ℝ)..x, S r (F (x - r)))
      ((∫ r in (0 : ℝ)..a, S r (F' (t - r))) +
        ((∫ r in a..t, S r (F' (t - r))) + S t (F 0))) t :=
    hderiv.congr_of_eventuallyEq hsplit.symm
  have hcombine : (∫ r in (0 : ℝ)..a, S r (F' (t - r))) +
      ((∫ r in a..t, S r (F' (t - r))) + S t (F 0)) =
      S t (F 0) + ∫ r in (0 : ℝ)..t, S r (F' (t - r)) := by
    have hcont' : ContinuousOn (fun r : ℝ => S r (F' (t - r))) (Set.Ici 0) := by
      have hinner : ContinuousOn (fun r : ℝ => (r, F' (t - r))) (Set.Ici 0) :=
        continuousOn_id.prodMk (hF'.comp_continuousOn
          (continuous_const.sub continuous_id).continuousOn)
      exact S.continuousOn_uncurry.comp hinner (fun r hr => ⟨hr, Set.mem_univ _⟩)
    have hcont'_ii : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v →
        IntervalIntegrable (fun r : ℝ => S r (F' (t - r))) volume u v := by
      intro u v hu hv
      apply ContinuousOn.intervalIntegrable
      exact hcont'.mono (by
        intro r hr
        exact (le_min hu hv).trans hr.1)
    have h0a : IntervalIntegrable (fun r : ℝ => S r (F' (t - r))) volume 0 a :=
      hcont'_ii le_rfl ha.le
    have hat : IntervalIntegrable (fun r : ℝ => S r (F' (t - r))) volume a t :=
      hcont'_ii ha.le ht.le
    have hadd := intervalIntegral.integral_add_adjacent_intervals h0a hat
    rw [← hadd]
    abel
  rw [hcombine] at hderiv'
  exact hderiv'

theorem duhamel_hasDerivAt_of_hasDerivAt
    (S : BoundedC0Semigroup X) (D : ℝ → X →L[ℝ] X) (u₀ : X)
    {F F' : ℝ → X}
    (hD : ∀ t > 0, ∀ v : X, HasDerivAt (fun s : ℝ => S s v) (D t v) t)
    (hF : ∀ s, HasDerivAt F (F' s) s) (hF' : Continuous F')
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (duhamel S u₀ F)
      (D t u₀ + S t (F 0) + ∫ s in (0 : ℝ)..t, S (t - s) (F' s)) t := by
  have hS : HasDerivAt (fun s : ℝ => S s u₀) (D t u₀) t := hD t ht u₀
  have hR := integral_duhamel_hasDerivAt_of_hasDerivAt (S := S) (F := F) (F' := F')
    hF hF' ht
  have heq : (fun x : ℝ => ∫ r in (0 : ℝ)..x, S r (F (x - r))) =
      (fun x : ℝ => ∫ s in (0 : ℝ)..x, S (x - s) (F s)) := by
    funext x
    have h := intervalIntegral.integral_comp_sub_left
      (a := (0 : ℝ)) (b := x) (d := x)
      (f := fun s : ℝ => S (x - s) (F s))
    calc
      (∫ r in (0 : ℝ)..x, S r (F (x - r))) =
          ∫ r in (0 : ℝ)..x, S (x - (x - r)) (F (x - r)) := by
        apply intervalIntegral.integral_congr
        intro r hr
        ring_nf
      _ = ∫ s in (0 : ℝ)..x, S (x - s) (F s) := by
        simpa only [sub_self, sub_zero] using h
  rw [heq] at hR
  have hsubst : (∫ r in (0 : ℝ)..t, S r (F' (t - r))) =
      ∫ s in (0 : ℝ)..t, S (t - s) (F' s) := by
    have h := intervalIntegral.integral_comp_sub_left
      (a := (0 : ℝ)) (b := t) (d := t)
      (f := fun s : ℝ => S (t - s) (F' s))
    calc
      (∫ r in (0 : ℝ)..t, S r (F' (t - r))) =
          ∫ r in (0 : ℝ)..t, S (t - (t - r)) (F' (t - r)) := by
        apply intervalIntegral.integral_congr
        intro r hr
        ring_nf
      _ = ∫ s in (0 : ℝ)..t, S (t - s) (F' s) := by
        simpa only [sub_self, sub_zero] using h
  rw [hsubst] at hR
  have h := hS.add hR
  change HasDerivAt (fun x : ℝ => S x u₀ + ∫ s in (0 : ℝ)..x, S (x - s) (F s))
    (D t u₀ + S t (F 0) + ∫ s in (0 : ℝ)..t, S (t - s) (F' s)) t
  convert h using 1
  abel

end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry

end
