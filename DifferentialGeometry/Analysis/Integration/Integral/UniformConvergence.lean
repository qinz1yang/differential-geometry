module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

theorem TendstoUniformlyOn.intervalIntegral
    {P E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter A} {J : Set P} {a b : ℝ}
    {f : A → ℝ × P → E} {g : ℝ × P → E}
    (hfg : TendstoUniformlyOn f g l (uIcc a b ×ˢ J))
    (hf : ∀ᶠ i in l, ∀ t ∈ J, IntervalIntegrable (fun x => f i (x, t)) volume a b)
    (hg : ∀ t ∈ J, IntervalIntegrable (fun x => g (x, t)) volume a b) :
    TendstoUniformlyOn (fun i t => ∫ x in a..b, f i (x, t))
      (fun t => ∫ x in a..b, g (x, t)) l J := by
  rw [Metric.tendstoUniformlyOn_iff] at hfg ⊢
  intro ε hε
  have hden : 0 < 2 * (|b - a| + 1) := by positivity
  have hδ : 0 < ε / (2 * (|b - a| + 1)) := div_pos hε hden
  filter_upwards [hf, hfg (ε / (2 * (|b - a| + 1))) hδ] with i hi hclose t ht
  rw [dist_eq_norm, norm_sub_rev, ← _root_.intervalIntegral.integral_sub (hi t ht) (hg t ht)]
  refine (_root_.intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ε / (2 * (|b - a| + 1))) (fun x hx => ?_)).trans_lt ?_
  · exact (by simpa only [dist_eq_norm, norm_sub_rev] using
      (hclose (x, t) ⟨uIoc_subset_uIcc hx, ht⟩).le)
  · have hmul : ε / (2 * (|b - a| + 1)) * (2 * (|b - a| + 1)) = ε :=
      div_mul_cancel₀ ε hden.ne'
    nlinarith [abs_nonneg (b - a)]

end

section

open MeasureTheory Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem tendsto_integral_mul_of_tendstoUniformlyOn_Icc
    {f : ℕ → ℝ → ℝ} {v g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ n, ContinuousOn (f n) (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hlim : TendstoUniformlyOn f v atTop (Icc a b)) :
    Tendsto (fun n => ∫ x in Ioo a b, f n x * g x) atTop
      (𝓝 (∫ x in Ioo a b, v x * g x)) := by
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let C := max D 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hprod : TendstoUniformlyOn (fun n x => f n x * g x) (fun x => v x * g x)
      atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim (ε / C)
      (div_pos hε hC)] with n hn x hx
    rw [Real.dist_eq, ← sub_mul, abs_mul]
    have hfg : |v x - f n x| < ε / C := by
      simpa only [Real.dist_eq] using hn x hx
    have hgc : |g x| ≤ C := by
      have h := hD x hx
      rw [Real.norm_eq_abs] at h
      exact h.trans (by dsimp [C]; linarith [le_max_left D 0])
    calc
      |v x - f n x| * |g x| ≤ |v x - f n x| * C :=
        mul_le_mul_of_nonneg_left hgc (abs_nonneg _)
      _ < ε := (lt_div_iff₀ hC).mp hfg
  have hprod' : TendstoUniformlyOn (fun (n : ℕ) (p : ℝ × Unit) => f n p.1 * g p.1)
      (fun p : ℝ × Unit => v p.1 * g p.1) atTop
      (uIcc a b ×ˢ (Set.univ : Set Unit)) := by
    intro u hu
    filter_upwards [show ∀ᶠ n in atTop, ∀ x ∈ Icc a b, ((fun x => v x * g x) x,
      (fun x => f n x * g x) x) ∈ u from hprod u hu] with n hn p hp
    exact hn p.1 (by simpa only [uIcc_of_le hab] using hp.1)
  have hfg : ∀ n, ContinuousOn (fun x => f n x * g x) (uIcc a b) := by
    intro n
    rw [uIcc_of_le hab]
    exact (hf n).mul hg
  have hv : ContinuousOn (fun x => v x * g x) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (hlim.continuousOn (Eventually.of_forall hf).frequently).mul hg
  have hfi : ∀ᶠ n in atTop, ∀ t ∈ (Set.univ : Set Unit),
      IntervalIntegrable (fun x => f n x * g x) volume a b :=
    Eventually.of_forall fun n _ _ => (hfg n).intervalIntegrable
  have hgi : ∀ t ∈ (Set.univ : Set Unit),
      IntervalIntegrable (fun x => v x * g x) volume a b :=
    fun _ _ => hv.intervalIntegrable
  have h := TendstoUniformlyOn.intervalIntegral (P := Unit) (a := a) (b := b)
    (J := Set.univ) (f := fun (n : ℕ) (p : ℝ × Unit) => f n p.1 * g p.1)
    (g := fun p : ℝ × Unit => v p.1 * g p.1) hprod' hfi hgi
  have hpoint := h.tendsto_at (Set.mem_univ ())
  simpa only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] using hpoint

end DifferentialGeometry.Analysis

end
