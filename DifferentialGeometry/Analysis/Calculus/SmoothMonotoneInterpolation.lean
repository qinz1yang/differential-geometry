module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.Calculus.Cutoff.IntervalCutoffEstimate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem exists_uniform_smooth_monotone_interpolation :
    ∃ D : ℝ, 0 < D ∧ ∀ (a b : ℕ → ℝ),
      StrictMono a → Tendsto a atTop atTop → Monotone b →
      ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Monotone f ∧
        (∀ n, f =ᶠ[𝓝 (a n)] fun _ => b n) ∧
        (∀ x, x ≤ a 0 → f x = b 0) ∧
        ∀ n x, x ∈ Icc (a n) (a (n + 1)) →
          |deriv f x| ≤ D * ((b (n + 1) - b n) / (a (n + 1) - a n)) := by
  classical
  obtain ⟨C, hC, hstep⟩ := exists_uniform_smooth_interval_step
  refine ⟨3 * C, by linarith, ?_⟩
  intro a b ha hato hb
  let l : ℕ → ℝ := fun n => a n + (a (n + 1) - a n) / 3
  let r : ℕ → ℝ := fun n => a n + 2 * (a (n + 1) - a n) / 3
  have hal (n : ℕ) : a n < l n := by
    dsimp only [l]
    linarith [ha (Nat.lt_succ_self n)]
  have hra (n : ℕ) : r n < a (n + 1) := by
    dsimp only [r]
    linarith [ha (Nat.lt_succ_self n)]
  have hlr (n : ℕ) : l n < r n := by
    dsimp only [l, r]
    linarith [ha (Nat.lt_succ_self n)]
  have hlmono : Monotone l := by
    intro m n hmn
    dsimp only [l]
    linarith [ha.monotone hmn, ha.monotone (Nat.succ_le_succ hmn)]
  have hrmono : Monotone r := by
    intro m n hmn
    dsimp only [r]
    linarith [ha.monotone hmn, ha.monotone (Nat.succ_le_succ hmn)]
  choose β hβsmooth hβmono _hβrange hβzero hβone hβderiv using
    fun n : ℕ => hstep (l n) (r n) (hlr n)
  let f : ℝ → ℝ := fun x => b 0 + ∑' n, (b (n + 1) - b n) * β n x
  have hsum (N : ℕ) (x : ℝ) (hx : x ≤ l N) :
      f x = b 0 + ∑ n ∈ Finset.range N, (b (n + 1) - b n) * β n x := by
    dsimp only [f]
    rw [tsum_eq_sum (s := Finset.range N)]
    intro n hn
    have hNn : N ≤ n := Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hn)
    rw [hβzero n x (hx.trans (hlmono hNn)), mul_zero]
  have hlocal (x : ℝ) : ∃ N : ℕ,
      f =ᶠ[𝓝 x] fun y => b 0 + ∑ n ∈ Finset.range N, (b (n + 1) - b n) * β n y := by
    obtain ⟨N, hN⟩ := (hato.eventually (eventually_gt_atTop x)).exists
    refine ⟨N, ?_⟩
    filter_upwards [Iio_mem_nhds (hN.trans (hal N))] with y hy
    exact hsum N y hy.le
  have hsmooth : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨N, hN⟩ := hlocal x
    have hs : ContDiff ℝ ∞
        (fun y => b 0 + ∑ n ∈ Finset.range N, (b (n + 1) - b n) * β n y) :=
      contDiff_const.add (ContDiff.sum fun n _ => contDiff_const.mul (hβsmooth n))
    exact hs.contDiffAt.congr_of_eventuallyEq hN
  have hmono : Monotone f := by
    intro x y hxy
    obtain ⟨N, hN⟩ := (hato.eventually (eventually_gt_atTop y)).exists
    have hy : y ≤ l N := (hN.trans (hal N)).le
    rw [hsum N x (hxy.trans hy), hsum N y hy]
    exact add_le_add le_rfl (Finset.sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_left (hβmono n hxy)
        (sub_nonneg.mpr (hb (Nat.le_succ n))))
  have hflat (n : ℕ) : f =ᶠ[𝓝 (a n)] fun _ => b n := by
    cases n with
    | zero =>
      filter_upwards [Iio_mem_nhds (hal 0)] with x hx
      rw [hsum 0 x hx.le]
      simp
    | succ n =>
      filter_upwards [Ioo_mem_nhds (hra n) (hal (n + 1))] with x hx
      rw [hsum (n + 1) x hx.2.le]
      have hterms :
          (∑ j ∈ Finset.range (n + 1), (b (j + 1) - b j) * β j x) =
            ∑ j ∈ Finset.range (n + 1), (b (j + 1) - b j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        rw [hβone j x ((hrmono hjn).trans hx.1.le), mul_one]
      rw [hterms, Finset.sum_range_sub]
      ring
  refine ⟨f, hsmooth, hmono, hflat, ?_, ?_⟩
  · intro x hx
    rw [hsum 0 x (hx.trans (hal 0).le)]
    simp
  · intro n x hx
    have hprior : ∀ᶠ y in 𝓝 x, ∀ j ∈ Finset.range n, β j y = 1 := by
      rw [eventually_all_finset]
      intro j hj
      have hjn : j + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      have hrjx : r j < x := (hra j).trans_le ((ha.monotone hjn).trans hx.1)
      filter_upwards [Ioi_mem_nhds hrjx] with y hy
      exact hβone j y hy.le
    have hformula : f =ᶠ[𝓝 x] fun y => b n + (b (n + 1) - b n) * β n y := by
      filter_upwards [Iio_mem_nhds (hx.2.trans_lt (hal (n + 1))), hprior] with y hy hp
      rw [hsum (n + 1) y hy.le, Finset.sum_range_succ]
      have hterms : (∑ j ∈ Finset.range n, (b (j + 1) - b j) * β j y) = b n - b 0 := by
        calc
          _ = ∑ j ∈ Finset.range n, (b (j + 1) - b j) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [hp j hj, mul_one]
          _ = b n - b 0 := Finset.sum_range_sub b n
      rw [hterms]
      ring
    rw [hformula.deriv_eq, deriv_const_add, deriv_const_mul_field, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (hb (Nat.le_succ n)))]
    calc
      _ ≤ (b (n + 1) - b n) * (C / (r n - l n)) :=
        mul_le_mul_of_nonneg_left (hβderiv n x) (sub_nonneg.mpr (hb (Nat.le_succ n)))
      _ = 3 * C * ((b (n + 1) - b n) / (a (n + 1) - a n)) := by
        have hwidth : r n - l n = (a (n + 1) - a n) / 3 := by
          dsimp only [r, l]
          ring
        rw [hwidth, div_div_eq_mul_div]
        ring

theorem exists_mem_Ico_of_tendsto_atTop {a : ℕ → ℝ} (ha : Monotone a)
    (hato : Tendsto a atTop atTop) (N : ℕ) {x : ℝ} (hx : a N ≤ x) :
    ∃ n : ℕ, N ≤ n ∧ x ∈ Ico (a n) (a (n + 1)) := by
  have hex : ∃ k : ℕ, x < a k := (hato.eventually (eventually_gt_atTop x)).exists
  have hk0 : Nat.find hex ≠ 0 := by
    intro hk0
    have hk := Nat.find_spec hex
    rw [hk0] at hk
    exact (not_lt_of_ge ((ha (Nat.zero_le N)).trans hx)) hk
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hnx : a n ≤ x := by
    apply le_of_not_gt
    apply Nat.find_min hex
    rw [hn]
    exact Nat.lt_succ_self n
  have hxn : x < a (n + 1) := by
    simpa only [hn] using Nat.find_spec hex
  have hNn : N ≤ n := by
    by_contra hNn
    have hnN : n + 1 ≤ N := Nat.succ_le_of_lt (Nat.lt_of_not_ge hNn)
    exact (not_lt_of_ge ((ha hnN).trans hx)) hxn
  exact ⟨n, hNn, hnx, hxn⟩

theorem tendsto_zero_of_eventual_interval_bounds {a : ℕ → ℝ} (ha : Monotone a)
    (hato : Tendsto a atTop atTop) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    {f : ℝ → ℝ}
    (hbound : ∀ᶠ n in atTop, ∀ x, x ∈ Icc (a n) (a (n + 1)) → |f x| ≤ u n) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hu.eventually (Iio_mem_nhds hε)).and hbound)
  filter_upwards [eventually_ge_atTop (a N)] with x hx
  obtain ⟨n, hNn, hn⟩ := exists_mem_Ico_of_tendsto_atTop ha hato N hx
  have hfx : |f x| < ε := ((hN n hNn).2 x ⟨hn.1, hn.2.le⟩).trans_lt (hN n hNn).1
  simpa only [dist_zero_right, Real.norm_eq_abs] using hfx

theorem exists_slow_log_interpolation
    (T b : ℕ → ℝ) (hpos : ∀ n, 0 < T n)
    (hT : StrictMono T) (hTinf : Tendsto T atTop atTop)
    (hb : Monotone b) (hbinf : Tendsto b atTop atTop)
    (hslow : Tendsto
      (fun n => (b (n + 1) - b n) / Real.log (T (n + 1) / T n))
      atTop (𝓝 0)) :
    ∃ S : ℝ → ℝ, ContDiffOn ℝ ∞ S (Ioi 0) ∧
      MonotoneOn S (Ioi 0) ∧ Tendsto S atTop atTop ∧
      Tendsto (fun t => t * |deriv S t|) atTop (𝓝 0) ∧
      (∀ n, S =ᶠ[𝓝 (T n)] fun _ => b n) ∧
      ∀ n, MapsTo S (Icc (T n) (T (n + 1))) (Icc (b n) (b (n + 1))) := by
  let a : ℕ → ℝ := fun n => Real.log (T n)
  have ha : StrictMono a := fun m n hmn => Real.log_lt_log (hpos m) (hT hmn)
  have hato : Tendsto a atTop atTop := Real.tendsto_log_atTop.comp hTinf
  have hratio : Tendsto (fun n => (b (n + 1) - b n) / (a (n + 1) - a n))
      atTop (𝓝 0) := by
    apply hslow.congr
    intro n
    rw [Real.log_div (hpos (n + 1)).ne' (hpos n).ne']
  obtain ⟨D, _hD, hinterp⟩ := exists_uniform_smooth_monotone_interpolation
  obtain ⟨U, hUsmooth, hUmono, hUflat, _, hUbound⟩ := hinterp a b ha hato hb
  have hUvalues (n : ℕ) : U (a n) = b n := (hUflat n).eq_of_nhds
  have hUinf : Tendsto U atTop atTop := by
    have hcomp : Tendsto (U ∘ a) (atTop : Filter ℕ) atTop := by
      simpa only [Function.comp_def, hUvalues] using hbinf
    exact tendsto_atTop_of_monotone_of_subseq hUmono hcomp
  have hUderiv : Tendsto (deriv U) atTop (𝓝 0) := by
    apply tendsto_zero_of_eventual_interval_bounds ha.monotone hato (u := fun n =>
      D * ((b (n + 1) - b n) / (a (n + 1) - a n))) ?_
      (Eventually.of_forall hUbound)
    simpa only [mul_zero] using (tendsto_const_nhds.mul hratio)
  let S : ℝ → ℝ := U ∘ Real.log
  have hlog : ContDiffOn ℝ ∞ Real.log (Ioi 0) :=
    Real.contDiffOn_log.mono fun x hx => by
      simpa only [mem_compl_iff, mem_singleton_iff] using (ne_of_gt hx)
  have hSmono : MonotoneOn S (Ioi 0) := by
    intro x hx y _hy hxy
    exact hUmono (Real.log_le_log hx hxy)
  have hSflat (n : ℕ) : S =ᶠ[𝓝 (T n)] fun _ => b n :=
    (hUflat n).comp_tendsto (Real.continuousAt_log (hpos n).ne')
  refine ⟨S, hUsmooth.comp_contDiffOn hlog, hSmono,
    hUinf.comp Real.tendsto_log_atTop, ?_, hSflat, ?_⟩
  · have heq : (fun t => t * |deriv S t|) =ᶠ[atTop]
        fun t => |deriv U (Real.log t)| := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hd : deriv S t = deriv U (Real.log t) * t⁻¹ :=
        (((hUsmooth.differentiable (by simp)) (Real.log t)).hasDerivAt.comp t
          (Real.hasDerivAt_log ht.ne')).deriv
      rw [hd, abs_mul, abs_inv, abs_of_pos ht]
      calc
        _ = |deriv U (Real.log t)| * (t * t⁻¹) := by ring
        _ = |deriv U (Real.log t)| := by rw [mul_inv_cancel₀ ht.ne', mul_one]
    have habs : Tendsto (fun t => |deriv U (Real.log t)|) atTop (𝓝 0) := by
      simpa only [Function.comp_def, abs_zero] using (hUderiv.comp Real.tendsto_log_atTop).abs
    exact habs.congr' heq.symm
  · intro n t ht
    have htpos : t ∈ Ioi (0 : ℝ) := (hpos n).trans_le ht.1
    constructor
    · rw [← (hSflat n).eq_of_nhds]
      exact hSmono (hpos n) htpos ht.1
    · rw [← (hSflat (n + 1)).eq_of_nhds]
      exact hSmono htpos (hpos (n + 1)) ht.2

private def plateau (c₁ c₂ δ t : ℝ) : ℝ :=
  smoothTransition ((t - (c₁ - δ)) / δ) * smoothTransition ((c₂ + δ - t) / δ)

private theorem contDiff_plateau (c₁ c₂ δ : ℝ) : ContDiff ℝ ∞ (plateau c₁ c₂ δ) := by
  unfold plateau
  exact (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)).mul
    (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ))

private theorem plateau_nonneg (c₁ c₂ δ t : ℝ) : 0 ≤ plateau c₁ c₂ δ t :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

private theorem plateau_le_one (c₁ c₂ δ t : ℝ) : plateau c₁ c₂ δ t ≤ 1 := by
  unfold plateau
  have h1 := smoothTransition.le_one ((t - (c₁ - δ)) / δ)
  have h2 := smoothTransition.le_one ((c₂ + δ - t) / δ)
  have h3 := smoothTransition.nonneg ((t - (c₁ - δ)) / δ)
  have h4 := smoothTransition.nonneg ((c₂ + δ - t) / δ)
  nlinarith

private theorem plateau_eq_one {c₁ c₂ δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Icc c₁ c₂) :
    plateau c₁ c₂ δ t = 1 := by
  unfold plateau
  rw [smoothTransition.one_of_one_le, smoothTransition.one_of_one_le, mul_one]
  · rw [le_div_iff₀ hδ]
    linarith [ht.2]
  · rw [le_div_iff₀ hδ]
    linarith [ht.1]

private theorem plateau_eq_zero_of_le {c₁ c₂ δ t : ℝ} (hδ : 0 < δ) (ht : c₂ + δ ≤ t) :
    plateau c₁ c₂ δ t = 0 := by
  unfold plateau
  rw [smoothTransition.zero_of_nonpos (x := (c₂ + δ - t) / δ), mul_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

private theorem plateau_eq_zero_of_ge {c₁ c₂ δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ c₁ - δ) :
    plateau c₁ c₂ δ t = 0 := by
  unfold plateau
  rw [smoothTransition.zero_of_nonpos (x := (t - (c₁ - δ)) / δ), zero_mul]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

private def rimWeight (t : ℝ) : ℝ := 1 / (1 + t ^ 2)

private theorem rimWeight_pos (t : ℝ) : 0 < rimWeight t := by
  unfold rimWeight
  positivity

private theorem rimWeight_le_one (t : ℝ) : rimWeight t ≤ 1 := by
  unfold rimWeight
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg t]

private def compressionDensity (c₁ c₂ δ θ t : ℝ) : ℝ :=
  plateau c₁ c₂ δ t + (1 - plateau c₁ c₂ δ t) * (θ * rimWeight t)

private theorem contDiff_compressionDensity (c₁ c₂ δ θ : ℝ) :
    ContDiff ℝ ∞ (compressionDensity c₁ c₂ δ θ) := by
  unfold compressionDensity
  exact (contDiff_plateau c₁ c₂ δ).add
    ((contDiff_const.sub (contDiff_plateau c₁ c₂ δ)).mul (contDiff_const.mul (show ContDiff ℝ ∞ rimWeight from by unfold rimWeight; exact contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) (fun t => by positivity))))

private theorem compressionDensity_pos {c₁ c₂ δ θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (t : ℝ) :
    0 < compressionDensity c₁ c₂ δ θ t := by
  unfold compressionDensity
  have hB0 := plateau_nonneg c₁ c₂ δ t
  have hB1 := plateau_le_one c₁ c₂ δ t
  have hw := rimWeight_pos t
  have hw1 := rimWeight_le_one t
  have hθw : θ * rimWeight t ≤ 1 := by nlinarith
  have hθw0 : 0 < θ * rimWeight t := mul_pos hθ hw
  nlinarith

private theorem compressionDensity_le {c₁ c₂ δ θ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    compressionDensity c₁ c₂ δ θ t ≤ plateau c₁ c₂ δ t + θ * rimWeight t := by
  unfold compressionDensity
  have hB0 := plateau_nonneg c₁ c₂ δ t
  have : 0 ≤ θ * rimWeight t := (mul_pos hθ (rimWeight_pos t)).le
  nlinarith

private theorem compressionDensity_eq_one {c₁ c₂ δ θ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Icc c₁ c₂) :
    compressionDensity c₁ c₂ δ θ t = 1 := by
  unfold compressionDensity
  rw [plateau_eq_one hδ ht]
  ring

private theorem integral_plateau_right_le {c₁ c₂ δ : ℝ} (hδ : 0 < δ) {y : ℝ} (hy : c₂ ≤ y) :
    ∫ t in c₂..y, plateau c₁ c₂ δ t ≤ δ := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (plateau c₁ c₂ δ) MeasureTheory.volume a b :=
    fun a b => (contDiff_plateau c₁ c₂ δ).continuous.intervalIntegrable a b
  by_cases hym : y ≤ c₂ + δ
  · calc ∫ t in c₂..y, plateau c₁ c₂ δ t ≤ ∫ _ in c₂..y, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hy (hint _ _) intervalIntegrable_const
            (fun t _ => plateau_le_one c₁ c₂ δ t)
      _ = y - c₂ := by simp
      _ ≤ δ := by linarith
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint c₂ (c₂ + δ))
      (hint (c₂ + δ) y)
    have hzero : ∫ t in (c₂ + δ)..y, plateau c₁ c₂ δ t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro t ht
        rw [uIcc_of_le (le_of_not_ge hym)] at ht
        exact plateau_eq_zero_of_le hδ ht.1
    have hfirst : ∫ t in c₂..(c₂ + δ), plateau c₁ c₂ δ t ≤ δ := by
      calc ∫ t in c₂..(c₂ + δ), plateau c₁ c₂ δ t ≤ ∫ _ in c₂..(c₂ + δ), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) (hint _ _) intervalIntegrable_const
              (fun t _ => plateau_le_one c₁ c₂ δ t)
        _ = δ := by simp
    linarith

private theorem integral_plateau_left_le {c₁ c₂ δ : ℝ} (hδ : 0 < δ) {y : ℝ} (hy : y ≤ c₁) :
    ∫ t in y..c₁, plateau c₁ c₂ δ t ≤ δ := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (plateau c₁ c₂ δ) MeasureTheory.volume a b :=
    fun a b => (contDiff_plateau c₁ c₂ δ).continuous.intervalIntegrable a b
  by_cases hym : c₁ - δ ≤ y
  · calc ∫ t in y..c₁, plateau c₁ c₂ δ t ≤ ∫ _ in y..c₁, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hy (hint _ _) intervalIntegrable_const
            (fun t _ => plateau_le_one c₁ c₂ δ t)
      _ = c₁ - y := by simp
      _ ≤ δ := by linarith
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint y (c₁ - δ))
      (hint (c₁ - δ) c₁)
    have hzero : ∫ t in y..(c₁ - δ), plateau c₁ c₂ δ t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro t ht
        rw [uIcc_of_le (le_of_not_ge hym)] at ht
        exact plateau_eq_zero_of_ge hδ ht.2
    have hsecond : ∫ t in (c₁ - δ)..c₁, plateau c₁ c₂ δ t ≤ δ := by
      calc ∫ t in (c₁ - δ)..c₁, plateau c₁ c₂ δ t ≤ ∫ _ in (c₁ - δ)..c₁, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) (hint _ _) intervalIntegrable_const
              (fun t _ => plateau_le_one c₁ c₂ δ t)
        _ = δ := by simp
    linarith

private theorem integral_weight_le {θ : ℝ} (hθ : 0 < θ) (a b : ℝ) :
    ∫ t in a..b, θ * rimWeight t < θ * π := by
  rw [intervalIntegral.integral_const_mul]
  unfold rimWeight
  rw [integral_one_div_one_add_sq]
  have h1 := arctan_lt_pi_div_two b
  have h2 := neg_pi_div_two_lt_arctan a
  have : arctan b - arctan a < π := by linarith
  exact mul_lt_mul_of_pos_left this hθ

theorem exists_compression_profile {c₁ c₂ κ : ℝ} (hc : c₁ < c₂) (hκ : 0 < κ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, 0 < deriv g y) ∧ (∀ y ∈ Icc c₁ c₂, g y = y) ∧
      ∀ y, c₁ - κ < g y ∧ g y < c₂ + κ := by
  set δ : ℝ := κ / 2 with hδdef
  set θ : ℝ := min 1 (κ / (4 * π)) with hθdef
  have hδ : 0 < δ := by positivity
  have hθ : 0 < θ := lt_min one_pos (by positivity)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθπ : θ * π ≤ κ / 4 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right 1 (κ / (4 * π))) pi_pos.le
    rw [← hθdef] at h
    calc θ * π ≤ κ / (4 * π) * π := h
      _ = κ / 4 := by field_simp
  let h : ℝ → ℝ := compressionDensity c₁ c₂ δ θ
  have hh : ContDiff ℝ ∞ h := contDiff_compressionDensity c₁ c₂ δ θ
  have hcont : Continuous h := hh.continuous
  let g : ℝ → ℝ := fun y => c₁ + ∫ t in c₁..y, h t
  have hgd : ∀ y, HasDerivAt g (h y) y := fun y =>
    ((hcont.integral_hasStrictDerivAt c₁ y).hasDerivAt).const_add c₁
  have hderiv : deriv g = h := funext fun y => (hgd y).deriv
  have hint : ∀ a b : ℝ, IntervalIntegrable h MeasureTheory.volume a b :=
    fun a b => hcont.intervalIntegrable a b
  have hid : ∀ y ∈ Icc c₁ c₂, g y = y := by
    intro y hy
    change c₁ + ∫ t in c₁..y, h t = y
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
    · simp
    · intro t ht
      rw [uIcc_of_le hy.1] at ht
      exact compressionDensity_eq_one hδ ⟨ht.1, ht.2.trans hy.2⟩
  have hmono : StrictMono g := strictMono_of_deriv_pos (fun y => by
    rw [hderiv]
    exact compressionDensity_pos hθ hθ1 y)
  refine ⟨g, ?_, ?_, hid, ?_⟩
  · rw [contDiff_infty_iff_deriv]
    exact ⟨fun y => (hgd y).differentiableAt, hderiv ▸ hh⟩
  · intro y
    rw [hderiv]
    exact compressionDensity_pos hθ hθ1 y
  · intro y
    have hgc₁ : g c₁ = c₁ := hid c₁ ⟨le_rfl, hc.le⟩
    have hgc₂ : g c₂ = c₂ := hid c₂ ⟨hc.le, le_rfl⟩
    constructor
    · by_cases hy : c₁ ≤ y
      · have := hmono.monotone hy
        linarith
      · push Not at hy
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint c₁ y) (hint y c₁)
        rw [intervalIntegral.integral_same] at hsplit
        have hP : IntervalIntegrable (plateau c₁ c₂ δ) MeasureTheory.volume y c₁ :=
          (contDiff_plateau c₁ c₂ δ).continuous.intervalIntegrable _ _
        have hW : IntervalIntegrable (fun t => θ * rimWeight t) MeasureTheory.volume y c₁ :=
          (continuous_const.mul (show ContDiff ℝ ∞ rimWeight from by unfold rimWeight; exact contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) (fun t => by positivity)).continuous).intervalIntegrable _ _
        have hbound : ∫ t in y..c₁, h t ≤
            ∫ t in y..c₁, (plateau c₁ c₂ δ t + θ * rimWeight t) :=
          intervalIntegral.integral_mono_on hy.le (hint _ _) (hP.add hW)
            (fun t _ => compressionDensity_le hθ t)
        rw [intervalIntegral.integral_add hP hW] at hbound
        have h1 := integral_plateau_left_le (c₂ := c₂) hδ hy.le
        have h2 := integral_weight_le hθ y c₁
        change c₁ - κ < c₁ + ∫ t in c₁..y, h t
        linarith
    · by_cases hy : y ≤ c₂
      · have := hmono.monotone hy
        linarith
      · push Not at hy
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint c₁ c₂) (hint c₂ y)
        have hc₂' : ∫ t in c₁..c₂, h t = c₂ - c₁ := by
          have := hgc₂
          change c₁ + ∫ t in c₁..c₂, h t = c₂ at this
          linarith
        have hP : IntervalIntegrable (plateau c₁ c₂ δ) MeasureTheory.volume c₂ y :=
          (contDiff_plateau c₁ c₂ δ).continuous.intervalIntegrable _ _
        have hW : IntervalIntegrable (fun t => θ * rimWeight t) MeasureTheory.volume c₂ y :=
          (continuous_const.mul (show ContDiff ℝ ∞ rimWeight from by unfold rimWeight; exact contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) (fun t => by positivity)).continuous).intervalIntegrable _ _
        have hbound : ∫ t in c₂..y, h t ≤
            ∫ t in c₂..y, (plateau c₁ c₂ δ t + θ * rimWeight t) :=
          intervalIntegral.integral_mono_on hy.le (hint _ _) (hP.add hW)
            (fun t _ => compressionDensity_le hθ t)
        rw [intervalIntegral.integral_add hP hW] at hbound
        have h1 := integral_plateau_right_le (c₁ := c₁) hδ hy.le
        have h2 := integral_weight_le hθ c₂ y
        change c₁ + ∫ t in c₁..y, h t < c₂ + κ
        linarith

theorem exists_rimCompression :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ StrictMono f ∧ (∀ x, 0 < deriv f x) ∧
      (∀ x ∈ Icc (-3 / 4 : ℝ) (3 / 4), f x = x) ∧ ∀ x, -1 < f x ∧ f x < 1 := by
  obtain ⟨f, hf, hfd, hfid, hfb⟩ :=
    exists_compression_profile (c₁ := -3 / 4) (c₂ := 3 / 4) (κ := 1 / 4) (by norm_num)
      (by norm_num)
  refine ⟨f, hf, strictMono_of_deriv_pos hfd, hfd, hfid, fun x => ?_⟩
  obtain ⟨h1, h2⟩ := hfb x
  constructor <;> linarith

theorem exists_heightCompression {η Y : ℝ} (hη : 0 < η) (hY : 3 / 4 < Y) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ StrictMono g ∧ (∀ y, 0 < deriv g y) ∧
      (∀ y ∈ Icc (0 : ℝ) (3 / 4), g y = y) ∧ ∀ y, -η < g y ∧ g y < Y := by
  obtain ⟨g, hg, hgd, hgid, hgb⟩ :=
    exists_compression_profile (c₁ := 0) (c₂ := 3 / 4) (κ := min η (Y - 3 / 4)) (by norm_num)
      (lt_min hη (by linarith))
  refine ⟨g, hg, strictMono_of_deriv_pos hgd, hgd, hgid, fun y => ?_⟩
  obtain ⟨h1, h2⟩ := hgb y
  have := min_le_left η (Y - 3 / 4)
  have := min_le_right η (Y - 3 / 4)
  constructor <;> linarith

theorem exists_contDiff_strictMono_eqOn_Icc_bounded {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hmono : StrictMono φ) {a b : ℝ} (hab : a < b)
    (hderiv : ∀ x ∈ Set.Icc a b, 0 < deriv φ x) :
    ∃ H : ℝ → ℝ, ContDiff ℝ ∞ H ∧ StrictMono H ∧
      (∀ x, 0 < deriv H x) ∧ (∀ x ∈ Set.Icc a b, H x = φ x) ∧
      ∃ c d : ℝ, c < d ∧ Set.MapsTo H Set.univ (Set.Ioo c d) := by
  classical
  obtain ⟨g, hg, hgpos, hgid, hgb⟩ :=
    exists_compression_profile (c₁ := φ a) (c₂ := φ b) (κ := 1) (hmono hab) (by norm_num)
  have hgstrict : StrictMono g := strictMono_of_deriv_pos hgpos
  let h : ℝ → ℝ := fun t => -expNegInvGlue (a - t) + expNegInvGlue (t - b)
  have hh : ContDiff ℝ ∞ h := by
    dsimp only [h]
    fun_prop
  have hexp_deriv (x : ℝ) :
      HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
    have hp : (Polynomial.X ^ 2 * ((1 : Polynomial ℝ) - Polynomial.derivative (1 : Polynomial ℝ))).eval x⁻¹ = x⁻¹ ^ 2 := by
      simp
    simpa only [hp, Polynomial.eval_one, one_mul] using
      (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) x)
  have hh_deriv (t : ℝ) :
      deriv h t = (a - t)⁻¹ ^ 2 * expNegInvGlue (a - t) +
        (t - b)⁻¹ ^ 2 * expNegInvGlue (t - b) := by
    have h1 : HasDerivAt (fun s : ℝ => expNegInvGlue (a - s))
        (-((a - t)⁻¹ ^ 2 * expNegInvGlue (a - t))) t := by
      have hsub : HasDerivAt (fun s : ℝ => a - s) (-1) t := by
        have h := (hasDerivAt_const (x := t) a).sub (hasDerivAt_id t)
        convert h using 1
        · funext s
          simp only [Pi.sub_apply, id_eq, sub_eq_add_neg]
        · norm_num
      have hc := (hexp_deriv (a - t)).comp t hsub
      simpa only [Function.comp_def, id_eq, mul_neg, mul_one, neg_neg] using hc
    have h2 : HasDerivAt (fun s : ℝ => expNegInvGlue (s - b))
        ((t - b)⁻¹ ^ 2 * expNegInvGlue (t - b)) t := by
      have hc := (hexp_deriv (t - b)).comp t ((hasDerivAt_id t).sub_const b)
      simpa only [Function.comp_def, id_eq, mul_one] using hc
    have h3 := h1.neg.add h2
    change deriv ((-fun s : ℝ => expNegInvGlue (a - s)) +
      fun s : ℝ => expNegInvGlue (s - b)) t = _
    rw [h3.deriv]
    ring
  have hh_deriv_nonneg (t : ℝ) : 0 ≤ deriv h t := by
    rw [hh_deriv]
    have h1 : 0 ≤ (a - t)⁻¹ ^ 2 * expNegInvGlue (a - t) :=
      mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)
    have h2 : 0 ≤ (t - b)⁻¹ ^ 2 * expNegInvGlue (t - b) :=
      mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)
    linarith
  have hh_deriv_pos_of_not_mem (t : ℝ) (ht : t ∉ Icc a b) : 0 < deriv h t := by
    rw [hh_deriv]
    have ht' : t < a ∨ b < t := by
      simpa only [Set.mem_Icc, not_and_or, not_le] using ht
    rcases ht' with hlt | hgt
    · have hx : 0 < a - t := by linarith
      have h1 : 0 < (a - t)⁻¹ ^ 2 * expNegInvGlue (a - t) :=
        mul_pos (sq_pos_of_ne_zero (inv_ne_zero hx.ne')) (expNegInvGlue.pos_of_pos hx)
      have h2 : 0 ≤ (t - b)⁻¹ ^ 2 * expNegInvGlue (t - b) :=
        mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)
      linarith
    · have hx : 0 < t - b := by linarith
      have h1 : 0 ≤ (a - t)⁻¹ ^ 2 * expNegInvGlue (a - t) :=
        mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)
      have h2 : 0 < (t - b)⁻¹ ^ 2 * expNegInvGlue (t - b) :=
        mul_pos (sq_pos_of_ne_zero (inv_ne_zero hx.ne')) (expNegInvGlue.pos_of_pos hx)
      linarith
  have hh_deriv_zero_of_mem (t : ℝ) (ht : t ∈ Icc a b) : deriv h t = 0 := by
    rw [hh_deriv]
    have h1 : expNegInvGlue (a - t) = 0 := expNegInvGlue.zero_of_nonpos (by linarith [ht.1])
    have h2 : expNegInvGlue (t - b) = 0 := expNegInvGlue.zero_of_nonpos (by linarith [ht.2])
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  have hh_zero_of_mem (t : ℝ) (ht : t ∈ Icc a b) : h t = 0 := by
    dsimp only [h]
    rw [expNegInvGlue.zero_of_nonpos (by linarith [ht.1]),
      expNegInvGlue.zero_of_nonpos (by linarith [ht.2])]
    ring
  let ψ : ℝ → ℝ := fun t => φ t + h t
  have hψ : ContDiff ℝ ∞ ψ := hφ.add hh
  have hψ_deriv (t : ℝ) : deriv ψ t = deriv φ t + deriv h t := by
    change deriv (φ + h) t = deriv φ t + deriv h t
    rw [deriv_add (hφ.differentiable (by simp) t) (hh.differentiable (by simp) t)]
  have hψ_deriv_pos (t : ℝ) : 0 < deriv ψ t := by
    rw [hψ_deriv]
    by_cases ht : t ∈ Icc a b
    · rw [hh_deriv_zero_of_mem t ht, add_zero]
      exact hderiv t ht
    · have hφnonneg : 0 ≤ deriv φ t := hmono.monotone.deriv_nonneg
      have hhpos := hh_deriv_pos_of_not_mem t ht
      linarith
  have hψ_strict : StrictMono ψ := strictMono_of_deriv_pos hψ_deriv_pos
  have hψ_eq (t : ℝ) (ht : t ∈ Icc a b) : ψ t = φ t := by
    dsimp only [ψ]
    rw [hh_zero_of_mem t ht, add_zero]
  let H : ℝ → ℝ := fun t => g (ψ t)
  refine ⟨H, ?_, ?_, ?_, ?_, ?_⟩
  · exact hg.comp hψ
  · exact hgstrict.comp hψ_strict
  · intro t
    have hH_deriv : deriv H t = deriv g (ψ t) * deriv ψ t := by
      dsimp only [H]
      exact deriv_comp (x := t) (hg.differentiable (by simp) (ψ t))
        (hψ.differentiable (by simp) t)
    rw [hH_deriv]
    exact mul_pos (hgpos (ψ t)) (hψ_deriv_pos t)
  · intro t ht
    dsimp only [H]
    rw [hψ_eq t ht]
    exact hgid (φ t) ⟨hmono.monotone ht.1, hmono.monotone ht.2⟩
  · refine ⟨φ a - 1, φ b + 1, by linarith [hmono hab], ?_⟩
    intro t _
    dsimp only [H]
    obtain ⟨h1, h2⟩ := hgb (ψ t)
    exact ⟨by linarith, by linarith⟩

end DifferentialGeometry.Analysis
