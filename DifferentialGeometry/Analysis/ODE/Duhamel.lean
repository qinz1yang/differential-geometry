module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Interval Topology

namespace DifferentialGeometry.Analysis.ODE

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private theorem semigroup_commute_generator
    {T : ℝ → X →L[ℝ] X} {L : X →L[ℝ] X}
    (hT0 : T 0 = 1)
    (hTadd : ∀ s t : ℝ, T (s + t) = (T s).comp (T t))
    (hderiv : ∀ t x, HasDerivAt (fun s : ℝ => T s x) (L (T t x)) t)
    (a : ℝ) (y : X) : T a (L y) = L (T a y) := by
  have h0 : HasDerivAt (fun s : ℝ => T s y) (L y) 0 := by
    have h := hderiv 0 y
    rw [hT0] at h
    simpa using h
  have h1 : HasDerivAt (fun s : ℝ => T a (T s y)) (T a (L y)) 0 := by
    have h := (T a).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h0
    exact h
  have h2 : HasDerivAt (fun s : ℝ => T s (T a y)) (L (T a y)) 0 := by
    have h := hderiv 0 (T a y)
    rw [hT0] at h
    simpa using h
  have heq : (fun s : ℝ => T a (T s y)) = fun s : ℝ => T s (T a y) := by
    funext s
    calc
      T a (T s y) = T (a + s) y := by rw [hTadd a s]; rfl
      _ = T (s + a) y := by rw [add_comm]
      _ = T s (T a y) := by rw [hTadd s a]; rfl
  rw [heq] at h1
  exact h1.unique h2

omit [CompleteSpace X] in
private theorem hasDerivAt_semigroup_orbit_comp
    {T : ℝ → X →L[ℝ] X} {L : X →L[ℝ] X}
    (hT0 : T 0 = 1)
    (hTadd : ∀ s t : ℝ, T (s + t) = (T s).comp (T t))
    (hderiv : ∀ t x, HasDerivAt (fun s : ℝ => T s x) (L (T t x)) t)
    {C t : ℝ} (hC : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖T s‖ ≤ C)
    {u : ℝ → X} {u' : X} {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) t)
    (hu : HasDerivAt u u' s) :
    HasDerivAt (fun r : ℝ => T (t - r) (u r))
      (T (t - s) u' - L (T (t - s) (u s))) s := by
  have hCnonneg : 0 ≤ C :=
    (norm_nonneg _).trans (hC 0 ⟨le_rfl, le_of_lt (lt_trans hs.1 hs.2)⟩)
  have hA : HasDerivAt (fun r : ℝ => T (t - r) (u r - u s)) (T (t - s) u') s := by
    have hmain : HasDerivAt (fun r : ℝ => T (t - s) (u r - u s)) (T (t - s) u') s :=
      (T (t - s)).hasFDerivAt.comp_hasDerivAt s (hu.sub_const (u s))
    have hrem : (fun r : ℝ =>
        T (t - r) (u r - u s) - T (t - s) (u r - u s)) =o[𝓝 s]
        (fun r : ℝ => r - s) := by
      rw [isLittleO_iff]
      intro ε hε
      set M : ℝ := C + ‖T (t - s)‖ + 1
      have hMpos : 0 < M := by
        have : 0 ≤ ‖T (t - s)‖ := norm_nonneg _
        simp only [M]
        linarith
      have hεM : 0 < ε / (2 * M) := by positivity
      have hε2 : 0 < ε / 2 := by positivity
      have hnear : ∀ᶠ r in 𝓝 s, r ∈ Set.Ioo (0 : ℝ) t :=
        Ioo_mem_nhds hs.1 hs.2
      have hTcont : Tendsto (fun r : ℝ => T (t - r) u') (𝓝 s) (𝓝 (T (t - s) u')) := by
        have h1 : Tendsto (fun r : ℝ => t - r) (𝓝 s) (𝓝 (t - s)) :=
          (continuous_const.sub continuous_id).tendsto s
        exact (hderiv (t - s) u').continuousAt.tendsto.comp h1
      have hev1 : ∀ᶠ r in 𝓝 s, ‖(T (t - r) - T (t - s)) u'‖ ≤ ε / 2 := by
        have h3 : Tendsto (fun r : ℝ => (T (t - r) - T (t - s)) u')
            (𝓝 s) (𝓝 0) := by
          have h := hTcont.sub_const (T (t - s) u')
          simpa only [sub_apply, sub_self] using h
        rw [Metric.tendsto_nhds] at h3
        filter_upwards [h3 (ε / 2) hε2] with r hr
        rw [dist_zero_right] at hr
        exact le_of_lt hr
      have hev2 : ∀ᶠ r in 𝓝 s,
          ‖u r - u s - (r - s) • u'‖ ≤ (ε / (2 * M)) * ‖r - s‖ := by
        have h4 : (fun r : ℝ => u r - u s - (r - s) • u') =o[𝓝 s]
            (fun r : ℝ => r - s) := hu.isLittleO
        rw [isLittleO_iff] at h4
        exact h4 hεM
      filter_upwards [hnear, hev1, hev2] with r hr hr1 hr2
      have hC' : ‖T (t - r)‖ ≤ C := hC (t - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have hnorm : ‖T (t - r) - T (t - s)‖ ≤ M := by
        calc
          ‖T (t - r) - T (t - s)‖ ≤ ‖T (t - r)‖ + ‖T (t - s)‖ := norm_sub_le _ _
          _ ≤ C + ‖T (t - s)‖ := by gcongr
          _ ≤ M := by simp only [M]; linarith
      have hdecomp : (T (t - r)) (u r - u s) - (T (t - s)) (u r - u s) =
          (r - s) • ((T (t - r)) u' - (T (t - s)) u') +
            ((T (t - r)) (u r - u s - (r - s) • u') -
              (T (t - s)) (u r - u s - (r - s) • u')) := by
        have hv : u r - u s = (r - s) • u' + (u r - u s - (r - s) • u') := by
          abel
        conv_lhs => rw [hv]
        rw [map_add, map_smul, map_add, map_smul, smul_sub]
        abel
      have hr1' : ‖(T (t - r)) u' - (T (t - s)) u'‖ ≤ ε / 2 := by
        simpa only [sub_apply] using hr1
      rw [hdecomp]
      calc
        ‖(r - s) • ((T (t - r)) u' - (T (t - s)) u') +
            ((T (t - r)) (u r - u s - (r - s) • u') -
              (T (t - s)) (u r - u s - (r - s) • u'))‖
            ≤ ‖(r - s) • ((T (t - r)) u' - (T (t - s)) u')‖ +
              ‖(T (t - r)) (u r - u s - (r - s) • u') -
                (T (t - s)) (u r - u s - (r - s) • u')‖ :=
          norm_add_le _ _
        _ ≤ |r - s| * (ε / 2) + M * ((ε / (2 * M)) * ‖r - s‖) := by
          apply add_le_add
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left hr1' (abs_nonneg _)
          · calc
              ‖(T (t - r)) (u r - u s - (r - s) • u') -
                  (T (t - s)) (u r - u s - (r - s) • u')‖
                  = ‖(T (t - r) - T (t - s))
                      (u r - u s - (r - s) • u')‖ := by rw [sub_apply]
              _ ≤ ‖T (t - r) - T (t - s)‖ *
                    ‖u r - u s - (r - s) • u'‖ :=
                (T (t - r) - T (t - s)).le_opNorm _
              _ ≤ M * ((ε / (2 * M)) * ‖r - s‖) := by gcongr
        _ = ε * ‖r - s‖ := by
          rw [Real.norm_eq_abs]
          field_simp [hMpos.ne']
          ring
    have hg : HasDerivAt (fun r : ℝ =>
        T (t - r) (u r - u s) - T (t - s) (u r - u s)) 0 s := by
      rw [hasDerivAt_iff_isLittleO]
      simpa using hrem
    have hsum := hmain.add hg
    convert hsum using 1
    · funext r
      rw [Pi.add_apply]
      abel
    · simp
  have hB : HasDerivAt (fun r : ℝ => T (t - r) (u s)) (-(L (T (t - s) (u s)))) s := by
    have harg : HasDerivAt (fun r : ℝ => t - r) (-1) s := by
      have h := (hasDerivAt_const s t).sub (hasDerivAt_id s)
      convert h using 1
      · funext r
        rfl
      · norm_num
    have h := (hderiv (t - s) (u s)).scomp s harg
    have h' : HasDerivAt (fun r : ℝ => T (t - r) (u s))
        ((-1 : ℝ) • L (T (t - s) (u s))) s := h
    simpa using h'
  have hw : (fun r : ℝ => T (t - r) (u r)) =
      fun r : ℝ => T (t - r) (u r - u s) + T (t - r) (u s) := by
    funext r
    rw [← map_add, sub_add_cancel]
  rw [hw]
  have hsum := hA.add hB
  convert hsum using 1
  rw [(semigroup_commute_generator hT0 hTadd hderiv (t - s) (u s)).symm]
  abel


theorem duhamel_representation
    (T : ℝ → X →L[ℝ] X) (L : X →L[ℝ] X)
    (hT0 : T 0 = 1)
    (hTadd : ∀ s t : ℝ, T (s + t) = (T s).comp (T t))
    (hderiv : ∀ t x, HasDerivAt (fun s : ℝ => T s x) (L (T t x)) t)
    {u u' : ℝ → X} {t : ℝ} (ht : 0 ≤ t)
    (hu : ContDiffOn ℝ 1 u (Set.Icc 0 t))
    (hu' : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt u (u' s) s)
    (hu0 : u 0 = 0)
    (hint : IntervalIntegrable (fun s : ℝ => T (t - s) (u' s - L (u s)))
      volume 0 t) :
    u t = ∫ s in (0 : ℝ)..t, T (t - s) (u' s - L (u s)) := by
  rcases eq_or_lt_of_le ht with h | htpos
  · subst h
    rw [hu0]
    simp
  have hpoint : ∀ x : X, ∃ C : ℝ, ∀ s : Set.Icc (0 : ℝ) t, ‖T (s : ℝ) x‖ ≤ C := by
    intro x
    have hcont : ContinuousOn (fun s : ℝ => T s x) (Set.Icc 0 t) :=
      fun s hs => (hderiv s x).continuousAt.continuousWithinAt
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
      hcont
    exact ⟨C, fun s => hC s s.2⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (ι := Set.Icc (0 : ℝ) t)
    (g := fun s : Set.Icc (0 : ℝ) t => T (s : ℝ)) hpoint
  have hC' : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖T s‖ ≤ C := fun s hs => hC ⟨s, hs⟩
  let w : ℝ → X := fun s => T (t - s) (u s)
  have hw_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      HasDerivAt w (T (t - s) (u' s - L (u s))) s := by
    intro s hs
    have h := hasDerivAt_semigroup_orbit_comp (T := T) (L := L) hT0 hTadd hderiv
      hC' hs (hu' s hs)
    have h' : HasDerivAt w (T (t - s) (u' s) - L (T (t - s) (u s))) s := h
    convert h' using 1
    rw [map_sub, semigroup_commute_generator hT0 hTadd hderiv]
  have hu_zero_lim : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (u 0)) := by
    have hc := hu.continuousOn.continuousWithinAt
      (show (0 : ℝ) ∈ Set.Icc 0 t from ⟨le_rfl, htpos.le⟩)
    refine hc.mono_left ?_
    rw [nhdsWithin_Icc_eq_nhdsGE htpos]
    exact nhdsWithin_mono _ Set.Ioi_subset_Ici_self
  have hu_t_lim : Tendsto u (𝓝[<] t) (𝓝 (u t)) := by
    have hc := hu.continuousOn.continuousWithinAt
      (show t ∈ Set.Icc (0 : ℝ) t from ⟨htpos.le, le_rfl⟩)
    refine hc.mono_left ?_
    rw [nhdsWithin_Icc_eq_nhdsLE htpos]
    exact nhdsWithin_mono _ Set.Iio_subset_Iic_self
  have hw_zero : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖w r‖ ≤ C * ‖u r‖ := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds htpos)] with r hr hrt
      have hr' : 0 < r := hr
      have hrt' : r < t := hrt
      dsimp only [w]
      calc
        ‖T (t - r) (u r)‖ ≤ ‖T (t - r)‖ * ‖u r‖ := (T (t - r)).le_opNorm _
        _ ≤ C * ‖u r‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact hC' (t - r) ⟨by linarith, by linarith⟩
    have hupper : Tendsto (fun r : ℝ => C * ‖u r‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := hu_zero_lim.norm.const_mul C
      simpa only [hu0, norm_zero, mul_zero] using h
    exact squeeze_zero' (Eventually.of_forall fun r => norm_nonneg _) hnorm hupper
  have hw_t : Tendsto w (𝓝[<] t) (𝓝 (u t)) := by
    have hsplit : w =ᶠ[𝓝[<] t]
        fun r => T (t - r) (u r - u t) + T (t - r) (u t) :=
      Eventually.of_forall fun r => by
        dsimp only [w]
        rw [← map_add, sub_add_cancel]
    rw [tendsto_congr' hsplit]
    have h1 : Tendsto (fun r : ℝ => T (t - r) (u r - u t)) (𝓝[<] t) (𝓝 0) := by
      have hbase : Tendsto (fun r : ℝ => u r - u t) (𝓝[<] t) (𝓝 0) := by
        simpa only [sub_self] using hu_t_lim.sub_const (u t)
      have hnorm : ∀ᶠ r in 𝓝[<] t, ‖T (t - r) (u r - u t)‖ ≤ C * ‖u r - u t‖ := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds htpos)] with r hr hrt
        have hr' : r < t := hr
        have hrt' : 0 < r := hrt
        calc
          ‖T (t - r) (u r - u t)‖ ≤ ‖T (t - r)‖ * ‖u r - u t‖ :=
            (T (t - r)).le_opNorm _
          _ ≤ C * ‖u r - u t‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            exact hC' (t - r) ⟨by linarith, by linarith⟩
      have hupper : Tendsto (fun r : ℝ => C * ‖u r - u t‖) (𝓝[<] t) (𝓝 0) := by
        have h := hbase.norm.const_mul C
        simpa only [norm_zero, mul_zero] using h
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall fun r => norm_nonneg _) hnorm hupper
    have h2 : Tendsto (fun r : ℝ => T (t - r) (u t)) (𝓝[<] t) (𝓝 (u t)) := by
      have harg : Tendsto (fun r : ℝ => t - r) (𝓝[<] t) (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        constructor
        · have h : Tendsto (fun r : ℝ => t - r) (𝓝[<] t) (𝓝 0) := by
            have hc : ContinuousAt (fun r : ℝ => t - r) t := by fun_prop
            simpa only [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
          simpa only [Set.mem_ofPred_eq] using h
        · filter_upwards [self_mem_nhdsWithin] with r hr
          exact sub_pos.mpr (show r < t from hr)
      have horbit : Tendsto (fun s : ℝ => T s (u t)) (𝓝[>] (0 : ℝ)) (𝓝 (u t)) := by
        have h := (hderiv 0 (u t)).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rw [hT0] at h
        simpa using h
      have h' : Tendsto (fun r : ℝ => T (t - r) (u t)) (𝓝[<] t) (𝓝 (u t)) :=
        horbit.comp harg
      exact h'
    have hsum := h1.add h2
    simpa only [Pi.add_apply, zero_add] using hsum
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    htpos hw_deriv (by simpa only [w] using hint) hw_zero hw_t
  rw [sub_zero] at hftc
  exact hftc.symm

end DifferentialGeometry.Analysis.ODE
