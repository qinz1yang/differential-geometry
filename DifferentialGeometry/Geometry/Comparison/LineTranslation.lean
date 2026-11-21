module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Analysis.SpecificLimits.Basic
public import DifferentialGeometry.Geometry.Comparison.LineCoordinate

@[expose] public section

section

set_option autoImplicit false

open Set Filter Metric
open scoped Topology NNReal

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X]

theorem exists_calibrated_ray [ProperSpace X]
    (hs : fourPointComparison 0 (univ : Set X)) {γ : ℝ → X} (hγ : Isometry γ)
    (hsegments : ∀ a b : X, ∃ f : Icc (0 : ℝ) 1 → X,
      Continuous f ∧ f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t)
    (x : X) : ∃ r : ℝ≥0 → X, Isometry r ∧ r 0 = x ∧
      ∀ t, lineCoordinate γ (r t) = lineCoordinate γ x + t := by
  classical
  let b := lineCoordinate γ
  let e (n : ℕ) := γ (b x + ((n : ℝ) + 1))
  let L (n : ℕ) := dist x (e n)
  let h := dist x (γ (b x))
  have hh : 0 ≤ h := dist_nonneg
  have hN (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  have hbelow (n : ℕ) : (n : ℝ) + 1 ≤ L n := by
    have hl := (lipschitzWith_lineCoordinate hs hγ).dist_le_mul (e n) x
    dsimp [e, b] at hl
    rw [lineCoordinate_apply_isometry hγ] at hl
    simp only [one_mul, Real.dist_eq] at hl
    rw [show lineCoordinate γ x + ((n : ℝ) + 1) - lineCoordinate γ x = (n : ℝ) + 1 by ring,
      abs_of_pos (hN n), dist_comm] at hl
    exact hl
  have habove (n : ℕ) : L n ≤ (n : ℝ) + 1 + h := by
    have ht := dist_triangle x (γ (b x)) (e n)
    dsimp [e] at ht
    rw [hγ.dist_eq, Real.dist_eq] at ht
    rw [show b x - (b x + ((n : ℝ) + 1)) = -((n : ℝ) + 1) by ring,
      abs_neg, abs_of_pos (hN n)] at ht
    dsimp [L, e, h]
    linarith
  let q (n : ℕ) := L n / ((n : ℝ) + 1)
  have hqnonneg (n : ℕ) : 0 ≤ q n := div_nonneg dist_nonneg (hN n).le
  have hqbound (n : ℕ) : q n ≤ 1 + h := by
    apply (div_le_iff₀ (hN n)).2
    have hn : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hm := mul_le_mul_of_nonneg_left hn hh
    nlinarith [habove n]
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hq : Tendsto q atTop (𝓝 1) := by
    have hlim : Tendsto (fun n : ℕ => h / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hnat
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds (x := (1 : ℝ)))
      (show Tendsto (fun n : ℕ => 1 + h / ((n : ℝ) + 1)) atTop (𝓝 1) by
        simpa using tendsto_const_nhds.add hlim)
    · intro n
      exact (le_div_iff₀ (hN n)).2 (by simpa using hbelow n)
    · intro n
      apply (div_le_iff₀ (hN n)).2
      have he : (1 + h / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = (n : ℝ) + 1 + h := by
        field_simp
      rw [he]
      exact habove n
  choose σ hcont hzero hone hdist using fun n => hsegments x (e n)
  let τ (n : ℕ) (t : ℝ≥0) : Icc (0 : ℝ) 1 :=
    ⟨min ((t : ℝ) / ((n : ℝ) + 1)) 1,
      le_min (div_nonneg t.property (hN n).le) (by norm_num), min_le_right _ _⟩
  let f (n : ℕ) (t : ℝ≥0) := σ n (τ n t)
  have hrad (n : ℕ) (t : ℝ≥0) : dist (f n t) x = L n * (τ n t : ℝ) := by
    rw [← hzero n, hdist n]
    change L n * |(τ n t : ℝ) - 0| = _
    rw [sub_zero, abs_of_nonneg (τ n t).property.1]
  have hball (n : ℕ) (t : ℝ≥0) : f n t ∈ closedBall x ((1 + h) * t) := by
    change dist (f n t) x ≤ _
    rw [hrad]
    calc
      L n * (τ n t : ℝ) ≤ L n * ((t : ℝ) / ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) dist_nonneg
      _ = q n * t := by dsimp [q]; ring
      _ ≤ (1 + h) * t := mul_le_mul_of_nonneg_right (hqbound n) t.property
  have hτ (t : ℝ≥0) : ∀ᶠ n : ℕ in atTop, (τ n t : ℝ) = (t : ℝ) / ((n : ℝ) + 1) := by
    filter_upwards [hnat.eventually (eventually_ge_atTop (t : ℝ))] with n hn
    exact min_eq_left ((div_le_one (hN n)).2 hn)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hcompact (t : ℝ≥0) : ∃ y ∈ closedBall x ((1 + h) * t),
      Tendsto (fun n => f n t) U (𝓝 y) := by
    apply (isCompact_closedBall x ((1 + h) * t)).ultrafilter_le_nhds
      (Ultrafilter.map (fun n => f n t) U)
    apply le_principal_iff.mpr
    change ∀ᶠ n in (U : Filter ℕ), f n t ∈ closedBall x ((1 + h) * t)
    exact Eventually.of_forall (fun n => hball n t)
  choose r hrball hr using hcompact
  have hpair (s t : ℝ≥0) :
      ∀ᶠ n in atTop, dist (f n s) (f n t) = q n * dist s t := by
    filter_upwards [hτ s, hτ t] with n hns hnt
    rw [hdist n]
    change L n * |(τ n s : ℝ) - (τ n t : ℝ)| = _
    rw [hns, hnt, ← sub_div, abs_div, abs_of_pos (hN n)]
    dsimp [q]
    change L n * (|(s : ℝ) - t| / ((n : ℝ) + 1)) =
      L n / ((n : ℝ) + 1) * |(s : ℝ) - t|
    ring
  have hiso : Isometry r := by
    apply Isometry.of_dist_eq
    intro s t
    have hlim : Tendsto (fun n => dist (f n s) (f n t)) atTop (𝓝 (dist s t)) := by
      apply Tendsto.congr' (Filter.EventuallyEq.symm (hpair s t))
      simpa using hq.mul_const (dist s t)
    exact tendsto_nhds_unique ((hr s).dist (hr t)) (hlim.mono_left hU)
  refine ⟨r, hiso, ?_, ?_⟩
  · have hz := hrball 0
    simpa using hz
  · intro t
    have hbcont := (lipschitzWith_lineCoordinate hs hγ).continuous
    have hlim := (hbcont.tendsto (r t)).comp (hr t)
    have hevent : ∀ᶠ n in atTop, b (f n t) = b x + t := by
      filter_upwards [hτ t] with n hn
      have hleft : dist x (f n t) = (τ n t : ℝ) * dist x (e n) := by
        rw [dist_comm, hrad]
        exact mul_comm _ _
      have hright : dist (f n t) (e n) = (1 - (τ n t : ℝ)) * dist x (e n) := by
        rw [← hone n, hdist n]
        rw [hone n]
        change L n * |(τ n t : ℝ) - 1| = _
        rw [abs_of_nonpos (sub_nonpos.mpr (τ n t).property.2)]
        ring
      have hc := lineCoordinate_affine_of_dist hs hγ (τ n t).property hleft hright
      change b (f n t) = (1 - (τ n t : ℝ)) * b x + (τ n t : ℝ) * b (e n) at hc
      have he : b (e n) = b x + ((n : ℝ) + 1) := lineCoordinate_apply_isometry hγ _
      rw [he, hn] at hc
      rw [hc]
      field_simp
      ring
    exact tendsto_nhds_unique hlim ((tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hevent)).mono_left hU)

end DifferentialGeometry.Geometry.Comparison.Toponogov

end

section

set_option autoImplicit false

open Set
open scoped NNReal

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X]

theorem lineCoordinate_reverse
    (hs : fourPointComparison 0 (univ : Set X)) {γ : ℝ → X}
    (hγ : Isometry γ) (x : X) :
    lineCoordinate (fun t => γ (-t)) x = -lineCoordinate γ x := by
  have h := sq_dist_isometry_line hs hγ x (-1)
  unfold lineCoordinate at *
  simp only [neg_zero]
  nlinarith

theorem exists_calibrated_line [ProperSpace X]
    (hs : fourPointComparison 0 (univ : Set X)) {γ : ℝ → X} (hγ : Isometry γ)
    (hsegments : ∀ a b : X, ∃ f : Icc (0 : ℝ) 1 → X,
      Continuous f ∧ f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t)
    (x : X) : ∃ ℓ : ℝ → X, Isometry ℓ ∧ ℓ 0 = x ∧
      ∀ t, lineCoordinate γ (ℓ t) = lineCoordinate γ x + t := by
  obtain ⟨r, hr, hr0, hbr⟩ := exists_calibrated_ray hs hγ hsegments x
  have hrev : Isometry (fun t : ℝ => γ (-t)) := by
    apply Isometry.of_dist_eq
    intro s t
    rw [hγ.dist_eq, dist_neg_neg]
  obtain ⟨q, hq, hq0, hbq⟩ := exists_calibrated_ray hs hrev hsegments x
  have hbq' (t : ℝ≥0) : lineCoordinate γ (q t) = lineCoordinate γ x - t := by
    have h := hbq t
    rw [lineCoordinate_reverse hs hγ, lineCoordinate_reverse hs hγ] at h
    linarith
  let ℓ (t : ℝ) := if 0 ≤ t then r t.toNNReal else q (-t).toNNReal
  have hb (t : ℝ) : lineCoordinate γ (ℓ t) = lineCoordinate γ x + t := by
    dsimp only [ℓ]
    split_ifs with ht
    · rw [hbr, Real.coe_toNNReal _ ht]
    · rw [hbq', Real.coe_toNNReal _ (by linarith : 0 ≤ -t)]
      ring
  have hrad (t : ℝ) : dist (ℓ t) x = |t| := by
    dsimp only [ℓ]
    split_ifs with ht
    · rw [← hr0, hr.dist_eq]
      change |(t.toNNReal : ℝ) - 0| = |t|
      rw [Real.coe_toNNReal _ ht, sub_zero]
    · rw [← hq0, hq.dist_eq]
      change |((-t).toNNReal : ℝ) - 0| = |t|
      rw [Real.coe_toNNReal _ (by linarith : 0 ≤ -t), sub_zero, abs_neg]
  have hlower (s t : ℝ) : dist s t ≤ dist (ℓ s) (ℓ t) := by
    have h := (lipschitzWith_lineCoordinate hs hγ).dist_le_mul (ℓ s) (ℓ t)
    rw [hb s, hb t] at h
    simpa only [NNReal.coe_one, one_mul, dist_add_left] using h
  have hupper (s t : ℝ) (hs0 : 0 ≤ s) (ht0 : t < 0) :
      dist (ℓ s) (ℓ t) ≤ dist s t := by
    have h := dist_triangle (ℓ s) x (ℓ t)
    rw [dist_comm x (ℓ t), hrad s, hrad t, abs_of_nonneg hs0, abs_of_neg ht0] at h
    rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ s - t)]
    linarith
  refine ⟨ℓ, ?_, ?_, hb⟩
  · apply Isometry.of_dist_eq
    intro s t
    by_cases hs0 : 0 ≤ s
    · by_cases ht0 : 0 ≤ t
      · simp only [ℓ, ite_eq_left hs0, ite_eq_left ht0]
        rw [hr.dist_eq]
        change |(s.toNNReal : ℝ) - (t.toNNReal : ℝ)| = |s - t|
        rw [Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ ht0]
      · exact le_antisymm (hupper s t hs0 (lt_of_not_ge ht0)) (hlower s t)
    · by_cases ht0 : 0 ≤ t
      · rw [dist_comm (ℓ s) (ℓ t), dist_comm s t]
        exact le_antisymm (hupper t s ht0 (lt_of_not_ge hs0)) (hlower t s)
      · simp only [ℓ, ite_eq_right hs0, ite_eq_right ht0]
        rw [hq.dist_eq]
        change |((-s).toNNReal : ℝ) - ((-t).toNNReal : ℝ)| = |s - t|
        rw [Real.coe_toNNReal _ (by linarith : 0 ≤ -s),
          Real.coe_toNNReal _ (by linarith : 0 ≤ -t)]
        change dist (-s) (-t) = dist s t
        exact dist_neg_neg s t
  · simpa [ℓ] using hr0

end DifferentialGeometry.Geometry.Comparison.Toponogov

end

section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X]

theorem lineCoordinate_eq_sub_of_calibrated_line
    (hs : fourPointComparison 0 (univ : Set X)) {γ ℓ : ℝ → X}
    (hγ : Isometry γ) (hℓ : Isometry ℓ)
    (hb : ∀ t, lineCoordinate γ (ℓ t) = lineCoordinate γ (ℓ 0) + t) (x : X) :
    lineCoordinate ℓ x = lineCoordinate γ x - lineCoordinate γ (ℓ 0) := by
  let d := lineCoordinate γ x - lineCoordinate γ (ℓ 0)
  let δ := lineCoordinate ℓ x - d
  let C := dist x (ℓ 0) ^ 2 - d ^ 2
  have hnonneg (t : ℝ) : 0 ≤ C - 2 * t * δ := by
    have hlip := (lipschitzWith_lineCoordinate hs hγ).dist_le_mul x (ℓ t)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
    rw [hb t] at hlip
    have hsq := mul_self_le_mul_self (abs_nonneg _) hlip
    have h := sq_dist_isometry_line hs hℓ x t
    dsimp [C, δ, d]
    nlinarith [sq_abs (lineCoordinate γ x - (lineCoordinate γ (ℓ 0) + t))]
  have hδ : δ = 0 := by
    by_contra h
    have heq : 2 * ((C + 1) / (2 * δ)) * δ = C + 1 := by field_simp
    have hh := hnonneg ((C + 1) / (2 * δ))
    rw [heq] at hh
    linarith
  dsimp [δ, d] at hδ
  linarith

theorem sq_dist_calibrated_line
    (hs : fourPointComparison 0 (univ : Set X)) {γ ℓ : ℝ → X}
    (hγ : Isometry γ) (hℓ : Isometry ℓ)
    (hb : ∀ t, lineCoordinate γ (ℓ t) = lineCoordinate γ (ℓ 0) + t)
    (x : X) (t : ℝ) :
    dist x (ℓ t) ^ 2 = t ^ 2 -
      2 * t * (lineCoordinate γ x - lineCoordinate γ (ℓ 0)) + dist x (ℓ 0) ^ 2 := by
  rw [sq_dist_isometry_line hs hℓ, lineCoordinate_eq_sub_of_calibrated_line hs hγ hℓ hb]

theorem sq_dist_calibrated_lines
    (hs : fourPointComparison 0 (univ : Set X)) {γ ℓ k : ℝ → X}
    (hγ : Isometry γ) (hℓ : Isometry ℓ) (hk : Isometry k)
    (hℓb : ∀ t, lineCoordinate γ (ℓ t) = lineCoordinate γ (ℓ 0) + t)
    (hkb : ∀ t, lineCoordinate γ (k t) = lineCoordinate γ (k 0) + t)
    (s t : ℝ) :
    dist (ℓ s) (k t) ^ 2 =
      (lineCoordinate γ (ℓ 0) + s - lineCoordinate γ (k 0) - t) ^ 2 +
      dist (ℓ 0) (k 0) ^ 2 - (lineCoordinate γ (ℓ 0) - lineCoordinate γ (k 0)) ^ 2 := by
  have h₁ := sq_dist_calibrated_line hs hγ hk hkb (ℓ s) t
  have h₂ := sq_dist_calibrated_line hs hγ hℓ hℓb (k 0) s
  rw [hℓb s] at h₁
  rw [dist_comm (k 0) (ℓ s), dist_comm (k 0) (ℓ 0)] at h₂
  nlinarith

theorem calibrated_line_unique
    (hs : fourPointComparison 0 (univ : Set X)) {γ ℓ k : ℝ → X}
    (hγ : Isometry γ) (hℓ : Isometry ℓ) (hk : Isometry k)
    (hℓb : ∀ t, lineCoordinate γ (ℓ t) = lineCoordinate γ (ℓ 0) + t)
    (hkb : ∀ t, lineCoordinate γ (k t) = lineCoordinate γ (k 0) + t)
    (hzero : ℓ 0 = k 0) : ℓ = k := by
  funext t
  apply dist_eq_zero.mp
  have h := sq_dist_calibrated_lines hs hγ hℓ hk hℓb hkb t t
  rw [hzero, dist_self] at h
  nlinarith [dist_nonneg (x := ℓ t) (y := k t)]

end DifferentialGeometry.Geometry.Comparison.Toponogov

end

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X] [ProperSpace X]
variable (hs : fourPointComparison 0 (univ : Set X)) {γ : ℝ → X} (hγ : Isometry γ)
variable (hsegments : ∀ a b : X, ∃ f : Icc (0 : ℝ) 1 → X,
  Continuous f ∧ f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
  ∀ s t, dist (f s) (f t) = dist a b * dist s t)

noncomputable def lineTranslation (t : ℝ) (x : X) : X :=
  (Classical.choose (exists_calibrated_line hs hγ hsegments x)) t

theorem isometry_lineTranslation_time (x : X) :
    Isometry (fun t => lineTranslation hs hγ hsegments t x) :=
  (Classical.choose_spec (exists_calibrated_line hs hγ hsegments x)).1

theorem lineTranslation_zero (x : X) : lineTranslation hs hγ hsegments 0 x = x :=
  (Classical.choose_spec (exists_calibrated_line hs hγ hsegments x)).2.1

theorem lineCoordinate_lineTranslation (t : ℝ) (x : X) :
    lineCoordinate γ (lineTranslation hs hγ hsegments t x) = lineCoordinate γ x + t :=
  (Classical.choose_spec (exists_calibrated_line hs hγ hsegments x)).2.2 t

theorem sq_dist_lineTranslation (s t : ℝ) (x y : X) :
    dist (lineTranslation hs hγ hsegments s x) (lineTranslation hs hγ hsegments t y) ^ 2 =
      (lineCoordinate γ x + s - lineCoordinate γ y - t) ^ 2 +
      dist x y ^ 2 - (lineCoordinate γ x - lineCoordinate γ y) ^ 2 := by
  have h := sq_dist_calibrated_lines hs hγ
    (isometry_lineTranslation_time hs hγ hsegments x)
    (isometry_lineTranslation_time hs hγ hsegments y)
    (fun r => by rw [lineTranslation_zero]; exact lineCoordinate_lineTranslation hs hγ hsegments r x)
    (fun r => by rw [lineTranslation_zero]; exact lineCoordinate_lineTranslation hs hγ hsegments r y) s t
  simpa only [lineTranslation_zero] using h

theorem lineTranslation_add (s t : ℝ) (x : X) :
    lineTranslation hs hγ hsegments s (lineTranslation hs hγ hsegments t x) =
      lineTranslation hs hγ hsegments (s + t) x := by
  apply dist_eq_zero.mp
  have h := sq_dist_lineTranslation hs hγ hsegments s (s + t)
    (lineTranslation hs hγ hsegments t x) x
  have hrad : dist (lineTranslation hs hγ hsegments t x) x = |t| := by
    have hd := (isometry_lineTranslation_time hs hγ hsegments x).dist_eq t 0
    simpa only [lineTranslation_zero, Real.dist_eq, sub_zero] using hd
  rw [lineCoordinate_lineTranslation, hrad, sq_abs] at h
  nlinarith [dist_nonneg (x := lineTranslation hs hγ hsegments s
    (lineTranslation hs hγ hsegments t x)) (y := lineTranslation hs hγ hsegments (s + t) x)]

theorem isometry_lineTranslation (t : ℝ) : Isometry (lineTranslation hs hγ hsegments t) := by
  apply Isometry.of_dist_eq
  intro x y
  have h := sq_dist_lineTranslation hs hγ hsegments t t x y
  nlinarith [dist_nonneg (x := x) (y := y),
    dist_nonneg (x := lineTranslation hs hγ hsegments t x) (y := lineTranslation hs hγ hsegments t y)]

theorem lineTranslation_apply_line (t s : ℝ) :
    lineTranslation hs hγ hsegments t (γ s) = γ (s + t) := by
  have hline : Isometry (fun t : ℝ => γ (s + t)) := by
    apply Isometry.of_dist_eq
    intro a b
    rw [hγ.dist_eq, dist_add_left]
  have heq := calibrated_line_unique hs hγ
    (isometry_lineTranslation_time hs hγ hsegments (γ s)) hline
    (fun t => by rw [lineTranslation_zero]; exact lineCoordinate_lineTranslation hs hγ hsegments t _)
    (fun t => by simp only [lineCoordinate_apply_isometry hγ, add_zero])
    (by simp only [lineTranslation_zero, add_zero])
  exact congrFun heq t

end DifferentialGeometry.Geometry.Comparison.Toponogov
