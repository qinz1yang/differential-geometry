module

public import DifferentialGeometry.Geometry.Comparison.CurvatureWeakening

public section

section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Geometry.Comparison

private theorem monotoneOn_mul_cosh_div_sinh :
    MonotoneOn (fun u : ℝ => u * Real.cosh u / Real.sinh u) (Ioi 0) := by
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun u : ℝ => u * Real.cosh u / Real.sinh u)
      (((1 * Real.cosh u + u * Real.sinh u) * Real.sinh u -
        u * Real.cosh u * Real.cosh u) / Real.sinh u ^ 2) u := fun u hu =>
    ((hasDerivAt_id' u).mul (Real.hasDerivAt_cosh u)).div (Real.hasDerivAt_sinh u)
      (Real.sinh_pos_iff.2 hu).ne'
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
    (f' := fun u => ((1 * Real.cosh u + u * Real.sinh u) * Real.sinh u -
      u * Real.cosh u * Real.cosh u) / Real.sinh u ^ 2)
  · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    exact (hderiv u hu).hasDerivWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    apply div_nonneg _ (sq_nonneg _)
    have h2 := Real.self_le_sinh_iff.2 (by linarith [hu.out] : (0 : ℝ) ≤ 2 * u)
    rw [Real.sinh_two_mul] at h2
    have hnum : (1 * Real.cosh u + u * Real.sinh u) * Real.sinh u -
        u * Real.cosh u * Real.cosh u = Real.sinh u * Real.cosh u - u := by
      linear_combination (-u) * Real.cosh_sq_sub_sinh_sq u
    rw [hnum]
    linarith

private theorem mul_cosh_mul_sinh_le {p a s : ℝ} (hp : 0 ≤ p) (hpa : p ≤ a) (hs : 0 < s) :
    p * Real.cosh (s * p) * Real.sinh (s * a) ≤
      a * Real.cosh (s * a) * Real.sinh (s * p) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  have hsp : 0 < s * p := mul_pos hs hp
  have hsa : 0 < s * a := mul_pos hs (hp.trans_le hpa)
  have hk := monotoneOn_mul_cosh_div_sinh hsp hsa (mul_le_mul_of_nonneg_left hpa hs.le)
  simp only at hk
  rw [div_le_div_iff₀ (Real.sinh_pos_iff.2 hsp) (Real.sinh_pos_iff.2 hsa)] at hk
  have h : s * (p * Real.cosh (s * p) * Real.sinh (s * a)) ≤
      s * (a * Real.cosh (s * a) * Real.sinh (s * p)) := by linarith
  exact le_of_mul_le_mul_left h hs

private theorem antitoneOn_sinh_mul_div_sinh_mul {p a : ℝ} (hp : 0 ≤ p) (hpa : p ≤ a)
    (ha : 0 < a) :
    AntitoneOn (fun s : ℝ => Real.sinh (s * p) / Real.sinh (s * a)) (Ioi 0) := by
  have hderiv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ => Real.sinh (s * p) / Real.sinh (s * a))
        ((Real.cosh (s * p) * (1 * p) * Real.sinh (s * a) -
          Real.sinh (s * p) * (Real.cosh (s * a) * (1 * a))) / Real.sinh (s * a) ^ 2) s :=
    fun s hs => (((hasDerivAt_id' s).mul_const p).sinh).div
      (((hasDerivAt_id' s).mul_const a).sinh) (Real.sinh_pos_iff.2 (mul_pos hs ha)).ne'
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (f' := fun s => (Real.cosh (s * p) * (1 * p) * Real.sinh (s * a) -
      Real.sinh (s * p) * (Real.cosh (s * a) * (1 * a))) / Real.sinh (s * a) ^ 2)
  · exact fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    exact (hderiv s hs).hasDerivWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have h := mul_cosh_mul_sinh_le hp hpa hs
    linarith

private theorem hyperbolicCosine_eq_one_sub {s a b c : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hb : 0 < b) :
    (Real.cosh (s * a) * Real.cosh (s * b) - Real.cosh (s * c)) /
        (Real.sinh (s * a) * Real.sinh (s * b)) =
      1 - 2 * (Real.sinh (s * ((c + a - b) / 2)) / Real.sinh (s * a)) *
        (Real.sinh (s * ((c - a + b) / 2)) / Real.sinh (s * b)) := by
  have hA : Real.sinh (s * a) ≠ 0 := (Real.sinh_pos_iff.2 (mul_pos hs ha)).ne'
  have hB : Real.sinh (s * b) ≠ 0 := (Real.sinh_pos_iff.2 (mul_pos hs hb)).ne'
  have e1 : Real.cosh (s * c) =
      Real.cosh (s * ((c + a - b) / 2)) * Real.cosh (s * ((c - a + b) / 2)) +
        Real.sinh (s * ((c + a - b) / 2)) * Real.sinh (s * ((c - a + b) / 2)) := by
    rw [← Real.cosh_add]
    congr 1
    ring
  have e2 : Real.cosh (s * a) * Real.cosh (s * b) - Real.sinh (s * a) * Real.sinh (s * b) =
      Real.cosh (s * ((c + a - b) / 2)) * Real.cosh (s * ((c - a + b) / 2)) -
        Real.sinh (s * ((c + a - b) / 2)) * Real.sinh (s * ((c - a + b) / 2)) := by
    rw [← Real.cosh_sub, ← Real.cosh_sub]
    congr 1
    ring
  have halg (X Y : ℝ) : (1 - 2 * (X / Real.sinh (s * a)) * (Y / Real.sinh (s * b))) *
      (Real.sinh (s * a) * Real.sinh (s * b)) =
        Real.sinh (s * a) * Real.sinh (s * b) - 2 * X * Y := by
    field_simp
  rw [div_eq_iff (mul_ne_zero hA hB), halg]
  linear_combination e2 - e1

private theorem hyperbolicCosine_le_of_le {s t a b c : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (ha : 0 < a) (hb : 0 < b) (hlower : |a - b| ≤ c) (hupper : c ≤ a + b) :
    (Real.cosh (s * a) * Real.cosh (s * b) - Real.cosh (s * c)) /
        (Real.sinh (s * a) * Real.sinh (s * b)) ≤
      (Real.cosh (t * a) * Real.cosh (t * b) - Real.cosh (t * c)) /
        (Real.sinh (t * a) * Real.sinh (t * b)) := by
  have ht : 0 < t := hs.trans_le hst
  have hab := abs_le.1 hlower
  have hP : 0 ≤ (c + a - b) / 2 := by linarith
  have hPa : (c + a - b) / 2 ≤ a := by linarith
  have hQ : 0 ≤ (c - a + b) / 2 := by linarith
  have hQb : (c - a + b) / 2 ≤ b := by linarith
  rw [hyperbolicCosine_eq_one_sub hs ha hb, hyperbolicCosine_eq_one_sub ht ha hb]
  have hrP := antitoneOn_sinh_mul_div_sinh_mul hP hPa ha hs ht hst
  have hrQ := antitoneOn_sinh_mul_div_sinh_mul hQ hQb hb hs ht hst
  simp only at hrP hrQ
  have hnonneg {u p q : ℝ} (hu : 0 < u) (hp : 0 ≤ p) (hq : 0 < q) :
      0 ≤ Real.sinh (u * p) / Real.sinh (u * q) :=
    div_nonneg (Real.sinh_nonneg_iff.2 (mul_nonneg hu.le hp))
      (Real.sinh_pos_iff.2 (mul_pos hu hq)).le
  have h := mul_le_mul hrP hrQ (hnonneg ht hQ hb) (hnonneg hs hP ha)
  linarith

theorem comparisonAngleNegCurvature_abs (κ a b c : ℝ) :
    comparisonAngleNegCurvature κ a b |c| = comparisonAngleNegCurvature κ a b c := by
  unfold comparisonAngleNegCurvature
  split
  · simp only [Toponogov.comparisonAngle, Toponogov.comparisonCosine, sq_abs]
  · have h : Real.cosh (Real.sqrt κ * |c|) = Real.cosh (Real.sqrt κ * c) := by
      rw [← Real.cosh_abs (Real.sqrt κ * c), abs_mul, abs_of_nonneg (Real.sqrt_nonneg κ)]
    rw [h]

theorem comparisonAngleNegCurvature_eq_pi_of_add_le {κ a b c : ℝ} (hκ : 0 ≤ κ)
    (ha : 0 < a) (hb : 0 < b) (hc : a + b ≤ c) :
    comparisonAngleNegCurvature κ a b c = Real.pi := by
  rcases hκ.eq_or_lt with rfl | hκ
  · rw [comparisonAngleNegCurvature_zero, Toponogov.comparisonAngle, Real.arccos_eq_pi,
      Toponogov.comparisonCosine, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul hc hc (by positivity) (by linarith)]
  · have hs : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
    have hden : 0 < Real.sinh (Real.sqrt κ * a) * Real.sinh (Real.sqrt κ * b) :=
      mul_pos (Real.sinh_pos_iff.2 (mul_pos hs ha)) (Real.sinh_pos_iff.2 (mul_pos hs hb))
    rw [comparisonAngleNegCurvature, ite_eq_right hκ.ne', Real.arccos_eq_pi, div_le_iff₀ hden]
    have hcosh : Real.cosh (Real.sqrt κ * a + Real.sqrt κ * b) ≤
        Real.cosh (Real.sqrt κ * c) := by
      rw [Real.cosh_le_cosh, abs_of_pos (by positivity),
        abs_of_pos (mul_pos hs (by linarith))]
      nlinarith
    rw [Real.cosh_add] at hcosh
    linarith

theorem comparisonAngleNegCurvature_eq_zero_of_le_abs_sub {κ a b c : ℝ} (hκ : 0 ≤ κ)
    (ha : 0 < a) (hb : 0 < b) (hc0 : 0 ≤ c) (hc : c ≤ |a - b|) :
    comparisonAngleNegCurvature κ a b c = 0 := by
  rcases hκ.eq_or_lt with rfl | hκ
  · rw [comparisonAngleNegCurvature_zero, Toponogov.comparisonAngle, Real.arccos_eq_zero,
      Toponogov.comparisonCosine, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul hc hc hc0 (abs_nonneg _), sq_abs (a - b)]
  · have hs : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
    have hden : 0 < Real.sinh (Real.sqrt κ * a) * Real.sinh (Real.sqrt κ * b) :=
      mul_pos (Real.sinh_pos_iff.2 (mul_pos hs ha)) (Real.sinh_pos_iff.2 (mul_pos hs hb))
    rw [comparisonAngleNegCurvature, ite_eq_right hκ.ne', Real.arccos_eq_zero, le_div_iff₀ hden]
    have hcosh : Real.cosh (Real.sqrt κ * c) ≤
        Real.cosh (Real.sqrt κ * a - Real.sqrt κ * b) := by
      rw [Real.cosh_le_cosh, ← mul_sub, abs_mul, abs_mul, abs_of_pos hs, abs_of_nonneg hc0]
      exact mul_le_mul_of_nonneg_left hc hs.le
    rw [Real.cosh_sub] at hcosh
    linarith

theorem comparisonAngleNegCurvature_le_of_le {κ κ' a b c : ℝ} (hκ : 0 ≤ κ) (hκκ' : κ ≤ κ')
    (ha : 0 < a) (hb : 0 < b) :
    comparisonAngleNegCurvature κ' a b c ≤ comparisonAngleNegCurvature κ a b c := by
  have hκ' : 0 ≤ κ' := hκ.trans hκκ'
  rw [← comparisonAngleNegCurvature_abs κ' a b c, ← comparisonAngleNegCurvature_abs κ a b c]
  have hc : 0 ≤ |c| := abs_nonneg c
  generalize |c| = d at hc ⊢
  by_cases hup : a + b ≤ d
  · rw [comparisonAngleNegCurvature_eq_pi_of_add_le hκ ha hb hup]
    exact (comparisonAngleNegCurvature_mem_Icc _ _ _ _).2
  by_cases hlo : d ≤ |a - b|
  · rw [comparisonAngleNegCurvature_eq_zero_of_le_abs_sub hκ' ha hb hc hlo]
    exact (comparisonAngleNegCurvature_mem_Icc _ _ _ _).1
  rw [not_le] at hup hlo
  rcases hκ.eq_or_lt with rfl | hκpos
  · rw [comparisonAngleNegCurvature_zero]
    exact comparisonAngleNegCurvature_le_comparisonAngle hκ' ha hb hlo.le hup.le
  · have hκ'pos : 0 < κ' := hκpos.trans_le hκκ'
    simp only [comparisonAngleNegCurvature, ite_eq_right hκpos.ne', ite_eq_right hκ'pos.ne']
    exact Real.arccos_le_arccos (hyperbolicCosine_le_of_le (Real.sqrt_pos.2 hκpos)
      (Real.sqrt_le_sqrt hκκ') ha hb hlo.le hup.le)

theorem antitoneOn_comparisonAngleNegCurvature {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    AntitoneOn (fun κ => comparisonAngleNegCurvature κ a b c) (Ici 0) :=
  fun _ hκ _ _ hκκ' => comparisonAngleNegCurvature_le_of_le hκ hκκ' ha hb

end DifferentialGeometry.Geometry.Comparison
end

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Geometry.Comparison

theorem fourPointComparison.of_le {X : Type*} [MetricSpace X] {κ κ' : ℝ} {s : Set X}
    (h : fourPointComparison κ s) (hκ : 0 ≤ κ) (hκκ' : κ ≤ κ') :
    fourPointComparison κ' s := by
  intro x hx a ha b hb c hc hax hbx hcx
  have hangle (u v : X) (hu : u ≠ x) (hv : v ≠ x) :
      comparisonAngleNegCurvature κ' (dist x u) (dist x v) (dist u v) ≤
        comparisonAngleNegCurvature κ (dist x u) (dist x v) (dist u v) :=
    comparisonAngleNegCurvature_le_of_le hκ hκκ' (dist_pos.mpr hu.symm) (dist_pos.mpr hv.symm)
  have hh := h x hx a ha b hb c hc hax hbx hcx
  linarith [hangle a b hax hbx, hangle b c hbx hcx, hangle c a hcx hax]

theorem fourPointComparison.local_of_le {X : Type*} [MetricSpace X] {κ κ' : ℝ} {U : Set X}
    (h : ∀ z ∈ U, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ Ω ∧ z ∈ Ω)
    (hκ : 0 ≤ κ) (hκκ' : κ ≤ κ') :
    ∀ z ∈ U, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ' Ω ∧ z ∈ Ω := by
  intro z hz
  obtain ⟨Ω, hΩ, hcomp, hzΩ⟩ := h z hz
  exact ⟨Ω, hΩ, hcomp.of_le hκ hκκ', hzΩ⟩

theorem fourPointComparison.forall_ge {X : Type*} [MetricSpace X] {κ : ℝ} {s : Set X}
    (h : fourPointComparison κ s) (hκ : 0 ≤ κ) :
    ∀ K : ℝ, κ ≤ K → fourPointComparison K s :=
  fun _ hK => h.of_le hκ hK

end DifferentialGeometry.Geometry.Comparison
