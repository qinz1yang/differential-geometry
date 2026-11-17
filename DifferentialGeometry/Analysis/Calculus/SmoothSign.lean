module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import DifferentialGeometry.Analysis.Calculus.Cutoff.SymmetricCutoff
public import DifferentialGeometry.Topology.Manifold.ChartDisk.Construction

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter

open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis.Calculus

noncomputable def smoothSign (r u : ℝ) : ℝ :=
  Real.smoothTransition (u / r + 1 / 2) - 1 / 2

theorem smoothSign_eq_smoothTransition (r u : ℝ) :
    Real.smoothTransition (u / r + 1 / 2) - 1 / 2 = smoothSign r u := rfl

private theorem smoothTransition_half_apply :
    Real.smoothTransition (1 / 2 : ℝ) = 1 / 2 := by
  have h := DifferentialGeometry.Analysis.smoothTransition_one_sub (1 / 2 : ℝ)
  norm_num at h
  linarith

private theorem smoothTransition_lt_half_iff {x : ℝ} :
    Real.smoothTransition x < 1 / 2 ↔ x < 1 / 2 := by
  constructor
  · intro h
    by_contra hx
    have hxle : (1 / 2 : ℝ) ≤ x := le_of_not_gt hx
    have hge : (1 / 2 : ℝ) ≤ Real.smoothTransition x := by
      rcases lt_or_eq_of_le hxle with hxlt | hxeq
      · rcases le_or_gt 1 x with h1 | h1
        · rw [Real.smoothTransition.one_of_one_le h1]
          norm_num
        · have h2 := DifferentialGeometry.Analysis.smoothTransition_strictMonoOn
            (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
            (show x ∈ Icc 0 1 from ⟨by linarith, h1.le⟩) hxlt
          rw [smoothTransition_half_apply] at h2
          linarith
      · rw [← hxeq, smoothTransition_half_apply]
    linarith
  · intro hx
    rcases le_or_gt x 0 with h0 | h0
    · rw [Real.smoothTransition.zero_of_nonpos h0]
      norm_num
    · have h2 := DifferentialGeometry.Analysis.smoothTransition_strictMonoOn
        (show x ∈ Icc 0 1 from ⟨h0.le, by linarith⟩)
        (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num) hx
      rw [smoothTransition_half_apply] at h2
      exact h2

theorem smoothSign_contDiff (r : ℝ) : ContDiff ℝ ∞ (smoothSign r) := by
  change ContDiff ℝ ∞ (fun u : ℝ => Real.smoothTransition (u / r + 1 / 2) - 1 / 2)
  exact (Real.smoothTransition.contDiff.comp ((contDiff_id.div_const r).add contDiff_const)).sub
    contDiff_const

theorem smoothSign_monotone {r : ℝ} (hr : 0 < r) : Monotone (smoothSign r) := by
  intro u v huv
  have h : u / r + 1 / 2 ≤ v / r + 1 / 2 := by
    have := div_le_div_of_nonneg_right huv hr.le
    linarith
  unfold smoothSign
  have := Real.smoothTransition.monotone h
  linarith

theorem smoothSign_zero (r : ℝ) : smoothSign r 0 = 0 := by
  have harg : (0 : ℝ) / r + 1 / 2 = 1 / 2 := by norm_num
  unfold smoothSign
  rw [harg, smoothTransition_half_apply]
  norm_num

theorem smoothSign_nonneg_iff {r : ℝ} (hr : 0 < r) {u : ℝ} :
    0 ≤ smoothSign r u ↔ 0 ≤ u := by
  have harg : (1 / 2 : ℝ) ≤ u / r + 1 / 2 ↔ 0 ≤ u := by
    constructor
    · intro h
      have hu : 0 ≤ u / r := by linarith
      rcases (div_nonneg_iff.mp hu) with h' | h'
      · exact h'.1
      · linarith
    · intro hu
      have : 0 ≤ u / r := div_nonneg hu hr.le
      linarith
  unfold smoothSign
  rw [sub_nonneg]
  constructor
  · intro h
    by_contra hu
    have harg' : u / r + 1 / 2 < 1 / 2 := by
      have : u < 0 := lt_of_not_ge hu
      have : u / r < 0 := div_neg_of_neg_of_pos this hr
      linarith
    have hlt := smoothTransition_lt_half_iff.mpr harg'
    linarith
  · intro hu
    by_contra h
    have hlt : Real.smoothTransition (u / r + 1 / 2) < 1 / 2 := lt_of_not_ge h
    have harg' := smoothTransition_lt_half_iff.mp hlt
    exact (not_lt_of_ge (harg.mpr hu)) harg'

theorem smoothSign_le_half (r u : ℝ) : smoothSign r u ≤ 1 / 2 := by
  unfold smoothSign
  linarith [Real.smoothTransition.le_one (u / r + 1 / 2)]

theorem smoothSign_eq_neg_half {r : ℝ} (hr : 0 < r) {u : ℝ} (hu : u ≤ -(r / 2)) :
    smoothSign r u = -(1 / 2) := by
  have harg : u / r + 1 / 2 ≤ 0 := by
    have : u / r ≤ -(1 / 2) := by
      rw [div_le_iff₀ hr]
      linarith
    linarith
  unfold smoothSign
  rw [Real.smoothTransition.zero_of_nonpos harg]
  norm_num

theorem smoothSign_eq_half {r : ℝ} (hr : 0 < r) {u : ℝ} (hu : r / 2 ≤ u) :
    smoothSign r u = 1 / 2 := by
  have harg : 1 ≤ u / r + 1 / 2 := by
    have : 1 / 2 ≤ u / r := by
      rw [le_div_iff₀ hr]
      linarith
    linarith
  unfold smoothSign
  rw [Real.smoothTransition.one_of_one_le harg]
  norm_num

theorem smoothSign_strictMonoOn {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (smoothSign r) (Icc (-(r / 2)) (r / 2)) := by
  intro u hu v hv huv
  have hmem : ∀ w ∈ Icc (-(r / 2)) (r / 2), w / r + 1 / 2 ∈ Icc (0 : ℝ) 1 := by
    intro w hw
    have h1 : -(r / 2) / r ≤ w / r := div_le_div_of_nonneg_right hw.1 hr.le
    have h2 : w / r ≤ (r / 2) / r := div_le_div_of_nonneg_right hw.2 hr.le
    rw [neg_div, div_div_cancel_left' hr.ne'] at h1
    rw [div_div_cancel_left' hr.ne'] at h2
    constructor <;> linarith
  have h := DifferentialGeometry.Analysis.smoothTransition_strictMonoOn (hmem u hu) (hmem v hv)
    (show u / r + 1 / 2 < v / r + 1 / 2 by
      have := div_lt_div_of_pos_right huv hr
      linarith)
  unfold smoothSign
  linarith

theorem smoothSign_deriv_eq_zero {r : ℝ} (hr : 0 < r) {u : ℝ} (hu : r / 2 < |u|) :
    deriv (smoothSign r) u = 0 := by
  rcases lt_abs.mp hu with h | h
  · have hev : smoothSign r =ᶠ[𝓝 u] fun _ => 1 / 2 := by
      filter_upwards [lt_mem_nhds h] with v hv
      exact smoothSign_eq_half hr (le_of_lt hv)
    rw [hev.deriv_eq, deriv_const]
  · have hev : smoothSign r =ᶠ[𝓝 u] fun _ => -(1 / 2) := by
      filter_upwards [gt_mem_nhds (show u < -(r / 2) by linarith)] with v hv
      exact smoothSign_eq_neg_half hr (le_of_lt hv)
    rw [hev.deriv_eq, deriv_const]

theorem smoothSign_deriv_nonneg (x : ℝ) : 0 ≤ 2 * deriv Real.smoothTransition (x + 1 / 2) := by
  have h : 0 ≤ deriv Real.smoothTransition (x + 1 / 2) :=
    Real.smoothTransition.monotone.deriv_nonneg
  positivity

theorem smoothSign_deriv_pos {x : ℝ} (hx : |x| < 1 / 2) :
    0 < 2 * deriv Real.smoothTransition (x + 1 / 2) := by
  rw [abs_lt] at hx
  have := DifferentialGeometry.Topology.smoothTransition_deriv_pos
    (show 0 < x + 1 / 2 by linarith) (show x + 1 / 2 < 1 by linarith)
  positivity

end DifferentialGeometry.Analysis.Calculus
