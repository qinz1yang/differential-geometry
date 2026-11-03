module

public import DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.Defs
public import DifferentialGeometry.Analysis.Sobolev.Tools.DifferenceQuotient.Support

@[expose] public section

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise BigOperators

namespace DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem nirenbergTestFunction_apply
    (k : Fin d) (h : ℝ) (η u : E → ℝ) (x : E) (hh : h ≠ 0) :
    nirenbergTestFunction k h η u x =
      ((η (x + (-h) • EuclideanSpace.single k 1))^2 *
          diffQuot k h u (x + (-h) • EuclideanSpace.single k 1) -
        (η x)^2 * diffQuot k h u x) / (-h) := by
  change diffQuot k (-h) (fun y : E => η y ^ 2 * diffQuot k h u y) x = _
  rw [diffQuot_apply_of_ne (d := d) k (neg_ne_zero.mpr hh)]

omit [NeZero d] in
@[simp] lemma nirenbergTestFunction_zero_h
    (k : Fin d) (η u : E → ℝ) :
    nirenbergTestFunction k 0 η u = 0 := by
  funext x
  change diffQuot k (-(0 : ℝ)) (fun y : E => η y ^ 2 * diffQuot k 0 u y) x = 0
  simp

omit [NeZero d] in
theorem nirenbergTestFunction_support_subset
    (k : Fin d) (h : ℝ) {η : E → ℝ}
    (u : E → ℝ) :
    Function.support (nirenbergTestFunction k h η u) ⊆
      tsupport η ∪
        {x | x + (-h) • EuclideanSpace.single k 1 ∈ tsupport η} := by
  intro x hx
  rw [Function.mem_support] at hx
  by_cases hh : h = 0
  · exfalso
    apply hx
    subst hh
    change diffQuot k (-(0 : ℝ)) (fun y : E => η y ^ 2 * diffQuot k 0 u y) x = 0
    simp
  · have h_apply := nirenbergTestFunction_apply (d := d) k h η u x hh
    rw [h_apply] at hx
    have h_num_ne : (η (x + (-h) • EuclideanSpace.single k 1))^2 *
        diffQuot k h u (x + (-h) • EuclideanSpace.single k 1) -
        (η x)^2 * diffQuot k h u x ≠ 0 := by
      intro h_zero
      apply hx
      rw [h_zero, zero_div]
    by_cases hηx : η x = 0
    · right
      have hFx_zero : (η x)^2 * diffQuot k h u x = 0 := by
        rw [show (η x)^2 = 0 from by rw [hηx]; ring, zero_mul]
      rw [hFx_zero, sub_zero] at h_num_ne
      have hηy_ne : η (x + (-h) • EuclideanSpace.single k 1) ≠ 0 := by
        intro h_zero
        apply h_num_ne
        rw [show (η (x + (-h) • EuclideanSpace.single k 1))^2 = 0 from by
          rw [h_zero]; ring, zero_mul]
      exact subset_tsupport η hηy_ne
    · left
      exact subset_tsupport η hηx

omit [NeZero d] in
private lemma support_eta_sq_subset
    (η : E → ℝ) :
    Function.support (fun y : E => η y ^ 2) ⊆ Function.support η := by
  intro y hy
  by_contra hyη
  rw [Function.notMem_support] at hyη
  apply hy
  change η y ^ 2 = 0
  rw [hyη]
  simp

omit [NeZero d] in
private lemma support_eta_sq_diffQuot_subset
    (η u : E → ℝ) (k : Fin d) (h : ℝ) :
    Function.support
        (fun y : E => η y ^ 2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h u y) ⊆
      Function.support η := by
  intro y hy
  have hsq_ne : η y ^ 2 ≠ 0 := by
    intro hsq
    apply hy
    change η y ^ 2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h u y = 0
    rw [hsq, zero_mul]
  intro hyη
  apply hsq_ne
  rw [hyη]
  simp

omit [NeZero d] in
private lemma tsupport_eta_sq_diffQuot_subset
    (η u : E → ℝ) (k : Fin d) (h : ℝ) :
    tsupport
        (fun y : E => η y ^ 2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h u y) ⊆
      tsupport η := by
  exact closure_mono (support_eta_sq_diffQuot_subset (d := d) η u k h)

omit [NeZero d] in
private theorem tsupport_nirenbergTestFunction_eq_diff
    (η u : E → ℝ) (k : Fin d) {h : ℝ} (hh : h ≠ 0) :
    tsupport (nirenbergTestFunction k h η u) =
      tsupport (fun x : E =>
        (fun y : E => η y ^ 2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h u y)
          (x + (-h) • EuclideanSpace.single k 1) -
        (fun y : E => η y ^ 2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h u y) x) := by
  let F : E → ℝ := fun y => η y ^ 2 *
    DifferentialGeometry.Analysis.Sobolev.diffQuot k h u y
  have hpoint : nirenbergTestFunction k h η u =
      fun x : E => (-h)⁻¹ * (F (x + (-h) • EuclideanSpace.single k 1) - F x) := by
    funext x
    rw [nirenbergTestFunction_apply (d := d) k h η u x hh, div_eq_inv_mul, mul_comm]
  have hsupp : Function.support
        (fun x : E => (-h)⁻¹ * (F (x + (-h) • EuclideanSpace.single k 1) - F x)) =
      Function.support
        (fun x : E => F (x + (-h) • EuclideanSpace.single k 1) - F x) := by
    ext x
    simp only [Function.mem_support]
    exact mul_ne_zero_iff_left (inv_ne_zero (neg_ne_zero.mpr hh))
  rw [hpoint]
  unfold tsupport
  rw [hsupp]

omit [NeZero d] in
theorem nirenbergTestFunction_tsupport_subset
    (k : Fin d) (h : ℝ) {η : E → ℝ}
    (u : E → ℝ) :
    tsupport (nirenbergTestFunction k h η u) ⊆
      tsupport η ∪
        {x | x + (-h) • EuclideanSpace.single k 1 ∈ tsupport η} := by
  by_cases hh : h = 0
  · subst hh
    simp [nirenbergTestFunction_zero_h]
  · let v : E := (-h) • EuclideanSpace.single k 1
    let F : E → ℝ := fun y => η y ^ 2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h u y
    rw [tsupport_nirenbergTestFunction_eq_diff η u k hh]
    refine (tsupport_sub_shift_subset_union v F).trans ?_
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (tsupport_eta_sq_diffQuot_subset η u k h hx)
    · exact Or.inr (tsupport_eta_sq_diffQuot_subset η u k h hx)

omit [NeZero d] in
theorem hasCompactSupport_nirenbergTestFunction
    {η u : E → ℝ} (hη_support : HasCompactSupport η)
    (k : Fin d) (h : ℝ) :
    HasCompactSupport (nirenbergTestFunction k h η u) := by
  unfold nirenbergTestFunction
  have h_eta_sq_support : HasCompactSupport (fun y : E => η y ^ 2) := by
    have heq : (fun y : E => η y ^ 2) = (fun y : E => η y * η y) := by
      funext y
      ring
    rw [heq]
    exact hη_support.mul_right
  have h_prod_support :
      HasCompactSupport
        (fun y : E => η y ^ 2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h u y) :=
    h_eta_sq_support.mul_right
  exact hasCompactSupport_diffQuot_of_hasCompactSupport
    (d := d) h_prod_support k (-h)

omit [NeZero d] in
theorem tsupport_nirenbergTestFunction_subset
    (η u : E → ℝ) (k : Fin d) (h : ℝ) :
    tsupport (nirenbergTestFunction k h η u) ⊆
      Metric.cthickening |h| (tsupport η) := by
  by_cases hh : h = 0
  · subst hh
    simp [nirenbergTestFunction_zero_h]
  · let v : E := (-h) • EuclideanSpace.single k 1
    let F : E → ℝ := fun y => η y ^ 2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h u y
    rw [tsupport_nirenbergTestFunction_eq_diff η u k hh]
    have hnorm : ‖v‖ = |h| := by
      rw [show v = (-h) • EuclideanSpace.single k 1 from rfl, norm_smul]
      rw [show ‖(EuclideanSpace.single k (1 : ℝ) : E)‖ = 1 from by simp, mul_one,
        Real.norm_eq_abs, abs_neg]
    refine (tsupport_sub_shift_subset_cthickening v F).trans ?_
    rw [hnorm]
    exact Metric.cthickening_subset_of_subset |h|
      (tsupport_eta_sq_diffQuot_subset η u k h)

end DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
