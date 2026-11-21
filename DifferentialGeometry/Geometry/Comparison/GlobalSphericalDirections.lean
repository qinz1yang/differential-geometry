module

public import DifferentialGeometry.Geometry.Comparison.FiniteDimensionalPiDirections
public import DifferentialGeometry.Geometry.Comparison.TangentComparison
public import DifferentialGeometry.Geometry.Comparison.ConeSphericalComparison
public import DifferentialGeometry.Geometry.Comparison.FourPoint
public import DifferentialGeometry.Geometry.Comparison.SphericalModelAngle
public import DifferentialGeometry.Geometry.Metric.EuclideanCone
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped NNReal

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

private theorem sine_interpolation_square {a b : ℝ}
    (hD : Real.sin a + Real.sin b ≠ 0) :
    (Real.sin (a + b) / (Real.sin a + Real.sin b)) ^ 2 + 1 -
      2 * (Real.sin (a + b) / (Real.sin a + Real.sin b)) * Real.cos a =
    (Real.sin a / (Real.sin a + Real.sin b)) ^ 2 * (2 - 2 * Real.cos (a + b)) := by
  rw [Real.sin_add, Real.cos_add]
  field_simp
  linear_combination (Real.sin a)^2 * Real.sin_sq_add_cos_sq b -
    ((Real.sin b)^2 + 2 * Real.sin a * Real.sin b) * Real.sin_sq_add_cos_sq a

private theorem sine_interpolation_cos {a b : ℝ}
    (hD : Real.sin a + Real.sin b ≠ 0) :
    (Real.sin (a + b) / (Real.sin a + Real.sin b)) * Real.cos a =
      1 - Real.sin a / (Real.sin a + Real.sin b) +
        (Real.sin a / (Real.sin a + Real.sin b)) * Real.cos (a + b) := by
  rw [Real.sin_add, Real.cos_add]
  field_simp
  linear_combination Real.sin b * Real.sin_sq_add_cos_sq a

theorem exists_sine_interpolating_cone_point
    {Y : Type*} [MetricSpace Y] {q u x : Y}
    (ha : 0 < dist q u) (hb : 0 < dist u x)
    (hadd : dist q x = dist q u + dist u x) (hshort : dist q x < Real.pi) :
    let t := Real.sin (dist q u) / (Real.sin (dist q u) + Real.sin (dist u x))
    ∃ r : ℝ≥0,
      (r : ℝ) = Real.sin (dist q x) / (Real.sin (dist q u) + Real.sin (dist u x)) ∧
      0 < (r : ℝ) ∧ t ∈ Ioo (0 : ℝ) 1 ∧
      dist (EuclideanCone.mk 1 q) (EuclideanCone.mk r u) =
        t * dist (EuclideanCone.mk 1 q) (EuclideanCone.mk 1 x) ∧
      dist (EuclideanCone.mk r u) (EuclideanCone.mk 1 x) =
        (1-t) * dist (EuclideanCone.mk 1 q) (EuclideanCone.mk 1 x) := by
  let a := dist q u
  let b := dist u x
  let D := Real.sin a + Real.sin b
  let t := Real.sin a / D
  have hab : a + b < Real.pi := by simpa [a, b, hadd] using hshort
  have haπ : a < Real.pi := by dsimp [a, b] at *; linarith
  have hbπ : b < Real.pi := by dsimp [a, b] at *; linarith
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha haπ
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb hbπ
  have hsA : 0 < Real.sin (a+b) :=
    Real.sin_pos_of_pos_of_lt_pi (add_pos ha hb) hab
  have hD : 0 < D := add_pos hsa hsb
  have ht : t ∈ Ioo (0 : ℝ) 1 := by
    exact ⟨div_pos hsa hD, (div_lt_one hD).mpr (by dsimp [D]; linarith)⟩
  let r : ℝ≥0 := ⟨Real.sin (a+b) / D, (div_pos hsA hD).le⟩
  have hQX : dist (EuclideanCone.mk 1 q) (EuclideanCone.mk 1 x) ^ 2 =
      2 - 2 * Real.cos (a+b) := by
    rw [EuclideanCone.dist_mk, coneDistance_sq (by norm_num) (by norm_num)]
    change 1^2 + 1^2 - 2*1*1*Real.cos (min Real.pi (dist q x)) = _
    rw [min_eq_right hshort.le, hadd]
    ring
  refine ⟨r, ?_, div_pos hsA hD, ht, ?_, ?_⟩
  · change Real.sin (a+b) / D = _
    rw [hadd]
  · have hQU : dist (EuclideanCone.mk 1 q) (EuclideanCone.mk r u) ^ 2 =
        (r : ℝ)^2 + 1 - 2 * r * Real.cos a := by
      rw [EuclideanCone.dist_mk, coneDistance_sq (by norm_num) r.property]
      change 1^2 + (r : ℝ)^2 - 2*1*r*Real.cos (min Real.pi a) = _
      rw [min_eq_right haπ.le]
      ring
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg ht.1.le dist_nonneg)).mp
    rw [hQU, mul_pow, hQX]
    exact sine_interpolation_square hD.ne'
  · have hUX : dist (EuclideanCone.mk r u) (EuclideanCone.mk 1 x) ^ 2 =
        (r : ℝ)^2 + 1 - 2 * r * Real.cos b := by
      rw [EuclideanCone.dist_mk, coneDistance_sq r.property (by norm_num)]
      change (r : ℝ)^2 + 1^2 - 2*r*1*Real.cos (min Real.pi b) = _
      rw [min_eq_right hbπ.le]
      ring
    have hbweight : Real.sin b / D = 1-t := by
      dsimp [D, t]
      field_simp
      ring
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) dist_nonneg)).mp
    rw [hUX, mul_pow, hQX]
    have hh := sine_interpolation_square (a := b) (b := a)
      (show Real.sin b + Real.sin a ≠ 0 by simpa [add_comm] using hD.ne')
    simp only [add_comm b a, add_comm (Real.sin b) (Real.sin a)] at hh
    change (r : ℝ)^2 + 1 - 2*r*Real.cos b =
      (Real.sin b / D)^2 * (2-2*Real.cos (a+b)) at hh
    rw [hbweight] at hh
    exact hh

theorem sine_weighted_cosine_comparison_of_cone_comparison
    {Y : Type*} [MetricSpace Y]
    (hdiam : ∀ v w : Y, dist v w ≤ Real.pi)
    (hcone : fourPointComparison 0 (univ : Set (EuclideanCone Y)))
    {q u x z : Y} (ha : 0 < dist q u) (hb : 0 < dist u x)
    (hadd : dist q x = dist q u + dist u x) (hshort : dist q x < Real.pi) :
    Real.sin (dist q x) * Real.cos (dist u z) ≤
      Real.sin (dist u x) * Real.cos (dist q z) +
        Real.sin (dist q u) * Real.cos (dist x z) := by
  obtain ⟨r, hr, hrpos, ht, hQU, hUX⟩ :=
    exists_sine_interpolating_cone_point ha hb hadd hshort
  let a := dist q u
  let b := dist u x
  let A := dist q x
  let D := Real.sin a + Real.sin b
  let t := Real.sin a / D
  have hsa : 0 < Real.sin a :=
    Real.sin_pos_of_pos_of_lt_pi ha (by dsimp [a]; linarith)
  have hsb : 0 < Real.sin b :=
    Real.sin_pos_of_pos_of_lt_pi hb (by dsimp [b]; linarith)
  have hD : 0 < D := add_pos hsa hsb
  have hsquare (r s : ℝ≥0) (v w : Y) :
      dist (EuclideanCone.mk r v) (EuclideanCone.mk s w)^2 =
      (r : ℝ)^2 + (s : ℝ)^2 - 2*r*s*Real.cos (dist v w) := by
    rw [EuclideanCone.dist_mk, coneDistance_sq r.property s.property,
      min_eq_right (hdiam v w)]
  have hquad := quadratic_side_comparison_of_fourPointComparison hcone
    (mem_univ (EuclideanCone.mk 1 q)) (mem_univ (EuclideanCone.mk 1 x))
    (mem_univ (EuclideanCone.mk r u)) (mem_univ (EuclideanCone.mk 1 z))
    ⟨ht.1.le, ht.2.le⟩ hQU hUX
  rw [hsquare, hsquare, hsquare, hsquare] at hquad
  simp only [NNReal.coe_one, one_pow, mul_one, dist_comm z q,
    dist_comm z x, dist_comm z u] at hquad
  have hr2 : (r : ℝ)^2 = 1 - 2*t*(1-t)*(1-Real.cos A) := by
    have h1 := sine_interpolation_square (a := a) (b := b) hD.ne'
    have h2 := sine_interpolation_cos (a := a) (b := b) hD.ne'
    have hA : a+b = A := hadd.symm
    rw [hA] at h1 h2
    change (Real.sin A / D)^2 + 1 - 2*(Real.sin A / D)*Real.cos a =
      t^2 * (2-2*Real.cos A) at h1
    change (Real.sin A / D)*Real.cos a = 1-t+t*Real.cos A at h2
    rw [hr]
    change (Real.sin A / D)^2 = _
    nlinarith only [h1,h2]
  have hcos : (r : ℝ)*Real.cos (dist u z) ≤
      (1-t)*Real.cos (dist q z) + t*Real.cos (dist x z) := by
    change (1-t)*(1+1-2*Real.cos (dist q z)) +
      t*(1+1-2*Real.cos (dist x z)) -
      t*(1-t)*(1+1-2*Real.cos A) ≤
      1+(r : ℝ)^2-2*r*Real.cos (dist u z) at hquad
    rw [hr2] at hquad
    nlinarith only [hquad]
  have hmul := mul_le_mul_of_nonneg_left hcos hD.le
  have hweight : D*(1-t) = Real.sin b := by
    dsimp [D,t]
    field_simp
    ring
  have htweight : D*t = Real.sin a := by
    dsimp [t]
    exact mul_div_cancel₀ _ hD.ne'
  have hrweight : D*(r : ℝ) = Real.sin A := by
    rw [hr]
    exact mul_div_cancel₀ _ hD.ne'
  calc
    Real.sin (dist q x) * Real.cos (dist u z) =
        D*((r : ℝ)*Real.cos (dist u z)) := by rw [← mul_assoc,hrweight]
    _ ≤ D*((1-t)*Real.cos (dist q z)+t*Real.cos (dist x z)) := hmul
    _ = _ := by rw [mul_add,← mul_assoc,← mul_assoc,hweight,htweight]

end DifferentialGeometry.Geometry.Comparison.Toponogov
end

section

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem sphericalComparisonAngle_le_of_weighted_cosine
    {a b B C c : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : a + b < Real.pi)
    (hB : 0 < B) (hBπ : B < Real.pi)
    (hweighted : Real.sin (a + b) * Real.cos c ≤
      Real.sin b * Real.cos B + Real.sin a * Real.cos C) :
    sphericalComparisonAngle (a + b) B C ≤ sphericalComparisonAngle a B c := by
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsA : 0 < Real.sin (a + b) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) hA
  have hsB : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi hB hBπ
  have hid : Real.sin b = Real.sin (a + b) * Real.cos a -
      Real.cos (a + b) * Real.sin a := by
    calc
      Real.sin b = (Real.sin a ^ 2 + Real.cos a ^ 2) * Real.sin b := by
        rw [Real.sin_sq_add_cos_sq]; ring
      _ = _ := by rw [Real.sin_add, Real.cos_add]; ring
  have hquot : (Real.cos c - Real.cos a * Real.cos B) / Real.sin a ≤
      (Real.cos C - Real.cos (a + b) * Real.cos B) / Real.sin (a + b) := by
    apply (div_le_div_iff₀ hsa hsA).mpr
    rw [hid] at hweighted
    nlinarith
  unfold sphericalComparisonAngle
  apply Real.arccos_le_arccos
  simpa only [div_div] using div_le_div_of_nonneg_right hquot hsB.le

theorem sphericalComparisonAngle_le_of_shortening_left
    {Y : Type*} [MetricSpace Y]
    (hdiam : ∀ v w : Y, dist v w ≤ Real.pi)
    (hcone : fourPointComparison 0 (Set.univ : Set (Metric.EuclideanCone Y)))
    {q u x z : Y} (ha : 0 < dist q u) (hzq : z ≠ q)
    (hparts : dist q x = dist q u + dist u x)
    (hperimeter : dist q x + dist q z + dist x z < 2 * Real.pi) :
    sphericalComparisonAngle (dist q x) (dist q z) (dist x z) ≤
      sphericalComparisonAngle (dist q u) (dist q z) (dist u z) := by
  by_cases hux : u = x
  · subst u; exact le_rfl
  have hb : 0 < dist u x := dist_pos.mpr hux
  have hxπ : dist q x < Real.pi := by
    have htri := dist_triangle q z x
    rw [dist_comm z x] at htri
    linarith
  have hzπ : dist q z < Real.pi := by linarith [dist_triangle q x z]
  have hweighted := sine_weighted_cosine_comparison_of_cone_comparison
    hdiam hcone (z := z) ha hb hparts hxπ
  rw [hparts] at hweighted
  simpa only [← hparts] using sphericalComparisonAngle_le_of_weighted_cosine
    ha hb (by rwa [← hparts]) (dist_pos.mpr hzq.symm) hzπ hweighted

theorem sphericalComparisonAngle_le_of_shortening_right
    {Y : Type*} [MetricSpace Y]
    (hdiam : ∀ v w : Y, dist v w ≤ Real.pi)
    (hcone : fourPointComparison 0 (Set.univ : Set (Metric.EuclideanCone Y)))
    {q u x z : Y} (ha : 0 < dist q u) (hzq : z ≠ q)
    (hparts : dist q x = dist q u + dist u x)
    (hperimeter : dist q x + dist q z + dist x z < 2 * Real.pi) :
    sphericalComparisonAngle (dist q z) (dist q x) (dist z x) ≤
      sphericalComparisonAngle (dist q z) (dist q u) (dist z u) := by
  have h := sphericalComparisonAngle_le_of_shortening_left
    hdiam hcone ha hzq hparts hperimeter
  simpa only [sphericalComparisonAngle_comm (dist q x),
    sphericalComparisonAngle_comm (dist q u), dist_comm x z, dist_comm u z] using h

end DifferentialGeometry.Geometry.Comparison.Toponogov
end

section

open Set Metric

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem fourPointSphericalComparison_univ_of_cone_comparison
    {Y : Type*} [MetricSpace Y]
    (hdiam : ∀ v w : Y, dist v w ≤ Real.pi)
    (hcone : fourPointComparison 0 (univ : Set (EuclideanCone Y)))
    (hsegments : ∀ v w : Y, dist v w < Real.pi →
      ∃ f : Icc (0 : ℝ) 1 → Y,
        Continuous f ∧ f ⟨0, by norm_num⟩ = v ∧ f ⟨1, by norm_num⟩ = w ∧
        ∀ s t, dist (f s) (f t) = dist v w * dist s t) :
    fourPointSphericalComparison (univ : Set Y) := by
  have hshort := @sphericalComparisonAngle_le_of_shortening_left Y _ hdiam hcone
  intro p _ a _ b _ c _ hap hbp hcp hab hbc hca
  have hpa : 0 < dist p a := dist_pos.mpr hap.symm
  have hpb : 0 < dist p b := dist_pos.mpr hbp.symm
  have hpc : 0 < dist p c := dist_pos.mpr hcp.symm
  have haπ : dist p a < Real.pi := by linarith [dist_triangle p b a, dist_comm b a]
  have hbπ : dist p b < Real.pi := by linarith [dist_triangle p a b]
  have hcπ : dist p c < Real.pi := by linarith [dist_triangle p b c]
  have hex (x : Y) (hx : 0 < dist p x) (hxπ : dist p x < Real.pi) :
      ∃ u : Y, 0 < dist p u ∧ dist p u < Real.pi / 4 ∧
        dist p x = dist p u + dist u x := by
    obtain ⟨f, _, hf0, hf1, hd⟩ := hsegments p x hxπ
    let t : Icc (0 : ℝ) 1 := ⟨1 / 8, by norm_num⟩
    have hleft := hd ⟨0, by norm_num⟩ t
    have hright := hd t ⟨1, by norm_num⟩
    rw [hf0] at hleft
    rw [hf1] at hright
    norm_num [t, Subtype.dist_eq, Real.dist_eq] at hleft hright
    refine ⟨f t, ?_, ?_, ?_⟩
    · rw [hleft]; positivity
    · rw [hleft]; linarith [Real.pi_pos]
    · rw [hleft, hright]; ring
  obtain ⟨u, hu, huπ, hua⟩ := hex a hpa haπ
  obtain ⟨v, hv, hvπ, hvb⟩ := hex b hpb hbπ
  obtain ⟨w, hw, hwπ, hwc⟩ := hex c hpc hcπ
  have hpair (x y x' y' : Y) (hx' : 0 < dist p x') (hy' : 0 < dist p y')
      (hy : y ≠ p) (hxx' : dist p x = dist p x' + dist x' x)
      (hyy' : dist p y = dist p y' + dist y' y)
      (hper : dist p x + dist p y + dist x y < 2 * Real.pi) :
      sphericalComparisonAngle (dist p x) (dist p y) (dist x y) ≤
        sphericalComparisonAngle (dist p x') (dist p y') (dist x' y') := by
    have h1 := hshort hx' hy hxx' hper
    have hper' : dist p y + dist p x' + dist y x' < 2 * Real.pi := by
      have htri := dist_triangle y x x'
      rw [dist_comm y x, dist_comm x x'] at htri
      linarith
    have h2 := hshort hy' (dist_pos.mp hx').symm hyy' hper'
    rw [sphericalComparisonAngle_comm (dist p y),
      sphericalComparisonAngle_comm (dist p y'), dist_comm y x', dist_comm y' x'] at h2
    exact h1.trans h2
  have huv := hpair a b u v hu hv hbp hua hvb hab
  have hvw := hpair b c v w hv hw hcp hvb hwc hbc
  have hwu := hpair c a w u hw hu hap hwc hua hca
  have hsmall := sphericalComparisonAngle_sum_le_of_cone_comparison hcone hu hv hw
    (by linarith : dist p u < Real.pi / 2)
    (by linarith : dist p v < Real.pi / 2)
    (by linarith : dist p w < Real.pi / 2)
  linarith

end DifferentialGeometry.Geometry.Comparison.Toponogov
end


open Set Metric Filter Topology

universe u

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem global_spherical_direction_comparison_of_local_comparison_and_dimH
    {X : Type u} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    {U : Set X} (hU : IsOpen U) {n : ℕ} (hdim : dimH U ≤ n)
    (hlocal : ∀ z ∈ U, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison 1 Ω ∧ z ∈ Ω)
    {q : X} (hq : q ∈ U) :
    letI : HasAnglesAt q := by
      obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q hq
      exact hasAnglesAt_of_local_fourPointComparison (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
    fourPointSphericalComparison (univ : Set (SpaceOfDirections q)) := by
  let : HasAnglesAt q := by
    obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q hq
    exact hasAnglesAt_of_local_fourPointComparison (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
  have hdim' : dimH U ≤ (n + 1 : ℕ) := hdim.trans (by exact_mod_cast Nat.le_succ n)
  obtain ⟨_, hsegments⟩ := compact_pi_geodesic_directions_of_local_comparison_and_dimH
    hcurves hU (by omega : 1 ≤ n + 1) hdim' hlocal hq
  obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q hq
  have hcone : fourPointComparison 0 (univ : Set (TangentCone q)) :=
    tangentCone_fourPointComparison_zero_of_local_fourPointComparison
      (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
  exact fourPointSphericalComparison_univ_of_cone_comparison SpaceOfDirections.dist_le_pi hcone hsegments

theorem global_spherical_direction_comparison_of_intrinsic_eight_comparison_and_dimH
    {X : Type u} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (p : X) {R : ℝ} (hR : 0 < R) {n : ℕ}
    (hdim : dimH (ball p (8 * R)) ≤ n)
    (hlocal : ∀ z : ball p (8 * R), ∃ Ω : Set (ball p (8 * R)),
      @IsOpen (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)).toUniformSpace.toTopologicalSpace Ω ∧
      @fourPointComparison (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)) 1 Ω ∧ z ∈ Ω)
    {q : X} (hq : q ∈ ball p (8 * R)) :
    letI : HasAnglesAt q := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
      (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal hq
    fourPointSphericalComparison (univ : Set (SpaceOfDirections q)) := by
  let : HasAnglesAt q := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
    (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal hq
  apply global_spherical_direction_comparison_of_local_comparison_and_dimH
    hcurves isOpen_ball hdim _ hq
  intro z hz
  exact (exists_local_fourPointComparison_intrinsicBall_iff hcurves p
    (by positivity : 0 < 8 * R) ⟨z, hz⟩).mp (hlocal ⟨z, hz⟩)

end DifferentialGeometry.Geometry.Comparison.Toponogov
