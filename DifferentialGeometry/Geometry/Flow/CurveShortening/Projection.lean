module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import DifferentialGeometry.Geometry.Flow.CurveShortening.LocalRegularity
public import DifferentialGeometry.Geometry.Flow.CurveShortening.Product
public import DifferentialGeometry.Geometry.Flow.CurveShortening.SweptAreaEstimates
public import DifferentialGeometry.Geometry.Flow.CurveShortening.Evolution
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def horizontalSpeedFraction (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda x t : ℝ) : ℝ :=
  Real.sqrt (1 - c.angle g lambda x t ^ 2)

section

variable (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem inner_X_self (x t : ℝ) :
    c.inner g lambda x t (c.X (I := I) x t) (c.X (I := I) x t) =
      (g t).inner (c.projection.lift x t) (c.projection.X (I := I) x t)
          (c.projection.X (I := I) x t) +
        lambda ^ 2 * (deriv (fun z => c.y z t) x) ^ 2 := by
  rw [inner]
  simp only [X]
  ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem inner_X_self_nonneg (x t : ℝ) :
    0 ≤ c.inner g lambda x t (c.X (I := I) x t) (c.X (I := I) x t) := by
  rw [inner_X_self]
  have h1 : 0 ≤ (g t).inner (c.projection.lift x t) (c.projection.X (I := I) x t)
      (c.projection.X (I := I) x t) := by
    rcases eq_or_ne (c.projection.X (I := I) x t) 0 with h | h
    · simp only [h, map_zero]; rfl
    · exact ((g t).pos (c.projection.lift x t) _ h).le
  nlinarith [sq_nonneg (deriv (fun z => c.y z t) x), sq_nonneg lambda]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem speed_sq (x t : ℝ) :
    c.speed g lambda x t ^ 2 =
      c.inner g lambda x t (c.X (I := I) x t) (c.X (I := I) x t) :=
  Real.sq_sqrt (inner_X_self_nonneg c g lambda x t)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem projection_speed_sq (x t : ℝ) :
    c.projection.speed g x t ^ 2 =
      (g t).inner (c.projection.lift x t) (c.projection.X (I := I) x t)
        (c.projection.X (I := I) x t) := by
  rw [CurveMap.speed]
  exact Real.sq_sqrt (by
    rcases eq_or_ne (c.projection.X (I := I) x t) 0 with h | h
    · simp only [h, map_zero]; rfl
    · exact ((g t).pos (c.projection.lift x t) _ h).le)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem angle_eq (x t : ℝ) :
    c.angle g lambda x t =
      lambda * (c.speed g lambda x t)⁻¹ * deriv (fun z => c.y z t) x := by
  rw [angle, inner, unitTangent, verticalUnit]
  simp only [X, Prod.smul_fst, Prod.smul_snd, map_zero, smul_eq_mul]
  rcases eq_or_ne lambda 0 with h | h
  · rw [h]; simp
  · field_simp
    ring

omit [TopologicalSpace M] [CompleteSpace E] in
theorem deriv_y_add_period (t x : ℝ) :
    deriv (fun z => c.y z t) (x + 1) = deriv (fun z => c.y z t) x := by
  rw [← deriv_comp_add_const (f := fun z => c.y z t) (a := 1) (x := x)]
  have h : (fun z => c.y (z + 1) t) = fun z => c.y z t + c.degree := by
    funext z
    rw [c.increment]
  rw [h, deriv_add_const]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem speed_add_period {J : Set ℝ} (hc : c.SmoothOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) (x : ℝ) :
    c.speed g lambda (x + 1) t = c.speed g lambda x t := by
  have hl : c.projection.lift (x + 1) t = c.projection.lift x t :=
    CurveMap.lift_add_period c.projection t x
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun z : ℝ => c.projection.lift z t) (x + 1) :=
    (contMDiffOn_univ.mp (CurveMap.space_slice_contMDiffOn c.projection J hc.1 t ht)).mdifferentiableAt
      (by simp)
  have hX : c.projection.X (I := I) (x + 1) t = c.projection.X (I := I) x t :=
    CurveMap.X_add_period c.projection t x hγ
  have hy : deriv (fun z => c.y z t) (x + 1) = deriv (fun z => c.y z t) x :=
    deriv_y_add_period c t x
  simp only [ProductCurve.speed, ProductCurve.inner, ProductCurve.X]
  rw [hl, hX, hy]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem angle_add_period {J : Set ℝ} (hc : c.SmoothOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) (x : ℝ) :
    c.angle g lambda (x + 1) t = c.angle g lambda x t := by
  rw [ProductCurve.angle_eq, ProductCurve.angle_eq, speed_add_period c g lambda hc t ht x,
    deriv_y_add_period c t x]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem angle_mul_speed_periodic {J : Set ℝ} (hc : c.SmoothOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) :
    Function.Periodic (fun x => c.angle g lambda x t * c.speed g lambda x t) 1 := by
  intro x
  simp only [angle_add_period c g lambda hc t ht x, speed_add_period c g lambda hc t ht x]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem speed_periodic {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (t : ℝ) (ht : t ∈ J) :
    Function.Periodic (fun x => c.speed g lambda x t) 1 :=
  fun x => speed_add_period c g lambda hc t ht x

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem arcLength_period_eq_length {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (t : ℝ)
    (ht : t ∈ J) (x : ℝ) :
    c.arcLength g lambda x (x + 1) t = c.length g lambda t := by
  have h := (speed_periodic c g lambda hc t ht).intervalIntegral_add_eq x 0
  simpa [ProductCurve.arcLength, ProductCurve.length, ProductCurve.integral, one_mul] using h

omit [CompleteSpace E] in
theorem abs_ds_angle_le_curvature (x t : ℝ) :
    |c.ds g lambda (c.angle g lambda) x t| ≤ c.curvature g lambda x t := by
  have hcv2 : (c.curvatureVector g lambda x t).2 =
      (c.speed g lambda x t)⁻¹ *
        deriv (fun z => (c.speed g lambda z t)⁻¹ * deriv (fun w => c.y w t) z) x := by
    simp only [ProductCurve.curvatureVector, ProductCurve.Ds, ProductCurve.Dx,
      ProductCurve.unitTangent, ProductCurve.X, Prod.smul_snd, smul_eq_mul]
  have hle : lambda ^ 2 * ((c.curvatureVector g lambda x t).2 *
      (c.curvatureVector g lambda x t).2) ≤ c.curvatureSq g lambda x t := by
    have hnn := DifferentialGeometry.metric_inner_self_nonneg (g t) (c.projection.lift x t)
      ((c.curvatureVector g lambda x t).1)
    simp only [ProductCurve.curvatureSq, ProductCurve.normSq, ProductCurve.inner]
    nlinarith [hnn]
  have hsqrt : |lambda * (c.curvatureVector g lambda x t).2| ≤ c.curvature g lambda x t := by
    rw [ProductCurve.curvature, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    calc (lambda * (c.curvatureVector g lambda x t).2) ^ 2
        = lambda ^ 2 * ((c.curvatureVector g lambda x t).2 *
            (c.curvatureVector g lambda x t).2) := by ring
      _ ≤ c.curvatureSq g lambda x t := hle
  have hangle : (fun z => c.angle g lambda z t) =
      fun z => lambda * ((c.speed g lambda z t)⁻¹ * deriv (fun w => c.y w t) z) := by
    funext z
    rw [ProductCurve.angle_eq, mul_assoc]
  rw [ProductCurve.ds, hangle, deriv_const_mul_field]
  have hprod : (c.speed g lambda x t)⁻¹ *
      (lambda * deriv (fun z => (c.speed g lambda z t)⁻¹ *
        deriv (fun w => c.y w t) z) x) =
      lambda * ((c.speed g lambda x t)⁻¹ *
        deriv (fun z => (c.speed g lambda z t)⁻¹ * deriv (fun w => c.y w t) z) x) := by
    ring
  rw [hprod, ← hcv2]
  exact hsqrt

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem projection_speed_eq {J : Set ℝ} (hlambda : 0 < lambda)
    (hi : c.projection.ImmersedOn (I := I) J) (x t : ℝ) (ht : t ∈ J) :
    c.projection.speed g x t =
      c.horizontalSpeedFraction g lambda x t * c.speed g lambda x t := by
  set sp : ℝ := c.speed g lambda x t with hsp
  set psp : ℝ := c.projection.speed g x t with hpsp
  set dy : ℝ := deriv (fun z => c.y z t) x with hdy
  set a : ℝ := c.angle g lambda x t with haeq
  set h : ℝ := c.horizontalSpeedFraction g lambda x t with hh
  have hsp_nonneg : 0 ≤ sp := c.speed_nonneg g lambda x t
  have hpsp_nonneg : 0 ≤ psp := c.projection.speed_nonneg g x t
  have hX : (c.projection.X (I := I) x t) ≠ 0 := hi x t ht
  have hpos : 0 < (g t).inner (c.projection.lift x t) (c.projection.X (I := I) x t)
      (c.projection.X (I := I) x t) := (g t).pos (c.projection.lift x t) _ hX
  have hsp_pos : 0 < sp := by
    rw [hsp, speed, Real.sqrt_pos, inner]
    simp only [X]
    nlinarith [hpos, sq_nonneg (deriv (fun z => c.y z t) x), sq_nonneg lambda]
  have hsp2_pos : 0 < sp ^ 2 := pow_pos hsp_pos 2
  have hsq : sp ^ 2 = psp ^ 2 + lambda ^ 2 * dy ^ 2 := by
    rw [hsp, hpsp, hdy, speed_sq, inner_X_self, projection_speed_sq]
  have ha : a = lambda * sp⁻¹ * dy := angle_eq c g lambda x t
  have ha2 : a ^ 2 = lambda ^ 2 * dy ^ 2 / sp ^ 2 := by
    rw [ha]
    field_simp [ne_of_gt hsp_pos]
  have hone : a ^ 2 ≤ 1 := by
    rw [ha2, div_le_one hsp2_pos]
    nlinarith [sq_nonneg psp]
  have hh2 : h ^ 2 = 1 - a ^ 2 := by
    rw [hh, haeq, horizontalSpeedFraction]
    exact Real.sq_sqrt (by linarith)
  have hkey : psp ^ 2 = (h * sp) ^ 2 := by
    rw [mul_pow, hh2]
    have hmul : a ^ 2 * sp ^ 2 = lambda ^ 2 * dy ^ 2 := by
      rw [ha2]
      field_simp
    nlinarith [hsq, hmul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hkey with hcase | hcase
  · exact hcase
  · have hnonneg : 0 ≤ h * sp := mul_nonneg (Real.sqrt_nonneg _) hsp_nonneg
    have hzero : h * sp = 0 := by nlinarith
    rw [hcase, hzero, neg_zero]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem speed_pos {J : Set ℝ}
    (hi : c.projection.ImmersedOn (I := I) J) (x t : ℝ) (ht : t ∈ J) :
    0 < c.speed g lambda x t := by
  have hX : (c.projection.X (I := I) x t) ≠ 0 := hi x t ht
  have hpos : 0 < (g t).inner (c.projection.lift x t) (c.projection.X (I := I) x t)
      (c.projection.X (I := I) x t) := (g t).pos (c.projection.lift x t) _ hX
  rw [speed, Real.sqrt_pos, inner]
  simp only [X]
  nlinarith [hpos, sq_nonneg (deriv (fun z => c.y z t) x), sq_nonneg lambda]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem speed_pos_of_immersedOn {J : Set ℝ} (hlambda : 0 < lambda)
    (hi : c.ImmersedOn (I := I) J) (x t : ℝ) (ht : t ∈ J) :
    0 < c.speed g lambda x t := by
  have hX : c.X (I := I) x t ≠ 0 := hi x t ht
  rw [speed, Real.sqrt_pos, inner_X_self]
  rcases eq_or_ne (c.projection.X (I := I) x t) 0 with h | h
  · have hdy : deriv (fun z => c.y z t) x ≠ 0 := by
      intro hd
      exact hX (by simp [X, h, hd])
    have hzero : (g t).inner (c.projection.lift x t) (c.projection.X (I := I) x t)
        (c.projection.X (I := I) x t) = 0 := by simp [h]
    rw [hzero, zero_add]
    exact mul_pos (pow_pos hlambda 2) (sq_pos_of_ne_zero hdy)
  · have hpos : 0 < (g t).inner (c.projection.lift x t) (c.projection.X (I := I) x t)
        (c.projection.X (I := I) x t) := (g t).pos _ _ h
    nlinarith [sq_nonneg (deriv (fun z => c.y z t) x), sq_nonneg lambda]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem horizontalSpeedFraction_pos {J : Set ℝ} (hlambda : 0 < lambda)
    (hi : c.projection.ImmersedOn (I := I) J) (x t : ℝ) (ht : t ∈ J) :
    0 < c.horizontalSpeedFraction g lambda x t := by
  have hsp := speed_pos c g lambda hi x t ht
  have hpsp := c.projection.speed_pos g hi x t ht
  have heq := projection_speed_eq c g lambda hlambda hi x t ht
  have hquot : c.horizontalSpeedFraction g lambda x t =
      c.projection.speed g x t / c.speed g lambda x t := by
    rw [heq]
    field_simp
  rw [hquot]
  exact div_pos hpsp hsp

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem unitTangent_fst_eq {J : Set ℝ} (hlambda : 0 < lambda)
    (hi : c.projection.ImmersedOn (I := I) J) (x t : ℝ) (ht : t ∈ J) :
    (c.unitTangent g lambda x t).1 =
      c.horizontalSpeedFraction g lambda x t • c.projection.unitTangent g x t := by
  have hsp_ne : c.speed g lambda x t ≠ 0 := ne_of_gt (speed_pos c g lambda hi x t ht)
  have hpsp_ne : c.projection.speed g x t ≠ 0 :=
    ne_of_gt (c.projection.speed_pos g hi x t ht)
  have hh_ne : c.horizontalSpeedFraction g lambda x t ≠ 0 :=
    ne_of_gt (horizontalSpeedFraction_pos c g lambda hlambda hi x t ht)
  have heq := projection_speed_eq c g lambda hlambda hi x t ht
  rw [unitTangent, X, Prod.smul_fst, CurveMap.unitTangent, smul_smul]
  congr 1
  field_simp
  rw [heq]
  ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem angle_sq_le_one (x t : ℝ) : c.angle g lambda x t ^ 2 ≤ 1 := by
  rcases eq_or_ne (c.speed g lambda x t) 0 with h0 | h0
  · have hang : c.angle g lambda x t = 0 := by
      rw [angle_eq c g lambda x t, h0]
      simp
    rw [hang]
    norm_num
  · have hang : c.angle g lambda x t * c.speed g lambda x t =
        lambda * deriv (fun z => c.y z t) x := by
      rw [angle_eq c g lambda x t]
      field_simp
    have hsp2 : c.speed g lambda x t ^ 2 =
        c.inner g lambda x t (c.X (I := I) x t) (c.X (I := I) x t) :=
      speed_sq c g lambda x t
    have hinner : c.inner g lambda x t (c.X (I := I) x t) (c.X (I := I) x t) =
        (g t).inner (c.projection.lift x t) (c.projection.X (I := I) x t)
            (c.projection.X (I := I) x t) +
          lambda ^ 2 * deriv (fun z => c.y z t) x ^ 2 :=
      inner_X_self c g lambda x t
    have hsq : (c.angle g lambda x t * c.speed g lambda x t) ^ 2 ≤
        c.speed g lambda x t ^ 2 := by
      rw [hang, mul_pow, hsp2, hinner]
      nlinarith [DifferentialGeometry.metric_inner_self_nonneg (g t) (c.projection.lift x t)
        (c.projection.X (I := I) x t)]
    have hpos : 0 < c.speed g lambda x t ^ 2 := by positivity
    have heq : c.angle g lambda x t ^ 2 =
        (c.angle g lambda x t * c.speed g lambda x t) ^ 2 / c.speed g lambda x t ^ 2 := by
      field_simp
    rw [heq]
    exact (div_le_one hpos).mpr hsq

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem speed_sq_add (x t : ℝ) :
    c.speed g lambda x t ^ 2 =
      (c.projection.speed g x t) ^ 2 +
        lambda ^ 2 * deriv (fun z => c.y z t) x ^ 2 := by
  rw [speed_sq c g lambda x t, inner_X_self c g lambda x t,
    ← projection_speed_sq c g x t]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem projection_speed_le (x t : ℝ) :
    c.projection.speed g x t ≤ c.speed g lambda x t := by
  have hsq : c.projection.speed g x t ^ 2 ≤ c.speed g lambda x t ^ 2 := by
    rw [speed_sq_add]
    nlinarith [mul_nonneg (sq_nonneg lambda) (sq_nonneg (deriv (fun z => c.y z t) x))]
  calc c.projection.speed g x t = Real.sqrt (c.projection.speed g x t ^ 2) :=
        (Real.sqrt_sq (c.projection.speed_nonneg g x t)).symm
    _ ≤ Real.sqrt (c.speed g lambda x t ^ 2) := Real.sqrt_le_sqrt hsq
    _ = c.speed g lambda x t := Real.sqrt_sq (c.speed_nonneg g lambda x t)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
theorem y_deriv_contDiff {J : Set ℝ} (hc : c.SmoothOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) :
    ContDiff ℝ ∞ (fun z => deriv (fun w => c.y w t) z) := by
  have hslice : ContDiffOn ℝ ∞ (fun z : ℝ => c.y z t) univ :=
    hc.2.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun z _ => ⟨mem_univ z, ht⟩)
  have hderiv : ContDiffOn ℝ ∞
      (derivWithin (fun z : ℝ => c.y z t) univ) univ :=
    hslice.derivWithin uniqueDiffOn_univ (by rw [ENat.coe_top_add_one])
  simpa only [derivWithin_univ] using contDiffOn_univ.mp hderiv

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem speed_contDiff {J : Set ℝ} (hc : c.SmoothOn (I := I) J)
    (hi : c.projection.ImmersedOn (I := I) J) (t : ℝ) (ht : t ∈ J) :
    ContDiff ℝ ∞ (fun z => c.speed g lambda z t) := by
  have hp : ContDiff ℝ ∞ (fun z => c.projection.speed g z t) :=
    CurveMap.speed_contDiff g c.projection J hc.1 hi t ht
  have hd := y_deriv_contDiff c hc t ht
  have hu : ContDiff ℝ ∞ (fun z => (c.projection.speed g z t) ^ 2 +
      lambda ^ 2 * deriv (fun w => c.y w t) z ^ 2) :=
    (hp.pow 2).add ((contDiff_const (c := lambda ^ 2)).mul (hd.pow 2))
  have hne : ∀ z, (c.projection.speed g z t) ^ 2 +
      lambda ^ 2 * deriv (fun w => c.y w t) z ^ 2 ≠ 0 := by
    intro z
    have hpos : 0 < c.projection.speed g z t ^ 2 +
        lambda ^ 2 * deriv (fun w => c.y w t) z ^ 2 := by
      rw [← speed_sq_add c g lambda z t]
      exact pow_pos (speed_pos c g lambda hi z t ht) 2
    exact ne_of_gt hpos
  have hsqrt := hu.sqrt hne
  have hfun : (fun z => c.speed g lambda z t) = fun z => Real.sqrt
      ((c.projection.speed g z t) ^ 2 + lambda ^ 2 * deriv (fun w => c.y w t) z ^ 2) := by
    funext z
    rw [← speed_sq_add c g lambda z t, Real.sqrt_sq (c.speed_nonneg g lambda z t)]
  rw [hfun]
  exact hsqrt

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem speed_contDiff_of_immersedOn {J : Set ℝ} (hlambda : 0 < lambda)
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J) (t : ℝ) (ht : t ∈ J) :
    ContDiff ℝ ∞ (fun z => c.speed g lambda z t) := by
  have hsq : ContDiff ℝ ∞ (fun z => (c.projection.speed g z t) ^ 2 +
      lambda ^ 2 * deriv (fun w => c.y w t) z ^ 2) :=
    (CurveMap.speed_sq_contDiff g c.projection J hc.1 t ht).add
      ((contDiff_const (c := lambda ^ 2)).mul ((y_deriv_contDiff c hc t ht).pow 2))
  have hfun : (fun z => c.speed g lambda z t) = fun z => Real.sqrt
      ((c.projection.speed g z t) ^ 2 + lambda ^ 2 * deriv (fun w => c.y w t) z ^ 2) := by
    funext z
    rw [← speed_sq_add c g lambda z t, Real.sqrt_sq (c.speed_nonneg g lambda z t)]
  rw [hfun]
  exact hsq.sqrt (fun z => ne_of_gt (by
    rw [← speed_sq_add c g lambda z t]
    exact pow_pos (speed_pos_of_immersedOn c g lambda hlambda hi z t ht) 2))

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem angle_contDiff_of_immersedOn {J : Set ℝ} (hlambda : 0 < lambda)
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J) (t : ℝ) (ht : t ∈ J) :
    ContDiff ℝ ∞ (fun z => c.angle g lambda z t) := by
  have hs := speed_contDiff_of_immersedOn c g lambda hlambda hc hi t ht
  have hd := y_deriv_contDiff c hc t ht
  have hfun : (fun z => c.angle g lambda z t) =
      fun z => lambda * (c.speed g lambda z t)⁻¹ * deriv (fun w => c.y w t) z := by
    funext z
    rw [angle_eq]
  rw [hfun]
  exact (contDiff_const.mul (hs.inv fun z =>
    ne_of_gt (speed_pos_of_immersedOn c g lambda hlambda hi z t ht))).mul hd

omit [CompleteSpace E] in
theorem abs_angle_sub_le_mul_arcLength {J : Set ℝ} (hlambda : 0 < lambda)
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J) {t : ℝ} (ht : t ∈ J)
    {K x y : ℝ} (hcurv : ∀ z, c.curvature g lambda z t ≤ K) (hxy : x ≤ y) :
    |c.angle g lambda y t - c.angle g lambda x t| ≤ K * c.arcLength g lambda x y t := by
  have hcd := angle_contDiff_of_immersedOn c g lambda hlambda hc hi t ht
  have hdiff : ∀ z ∈ uIcc x y, DifferentiableAt ℝ (fun z => c.angle g lambda z t) z :=
    fun z _ => (hcd.differentiable (by norm_num)).differentiableAt
  have hcont : Continuous (fun z => deriv (fun z => c.angle g lambda z t) z) :=
    hcd.continuous_deriv (by norm_num)
  have hFTC : (∫ z in x..y, deriv (fun z => c.angle g lambda z t) z) =
      c.angle g lambda y t - c.angle g lambda x t :=
    intervalIntegral.integral_deriv_eq_sub hdiff (hcont.intervalIntegrable x y)
  have hbound : ∀ z ∈ Icc x y, |deriv (fun z => c.angle g lambda z t) z| ≤
      K * c.speed g lambda z t := by
    intro z _
    have hds := abs_ds_angle_le_curvature c g lambda z t
    rw [ProductCurve.ds] at hds
    have hsp := speed_pos_of_immersedOn c g lambda hlambda hi z t ht
    rw [abs_mul, abs_inv, abs_of_pos hsp, inv_mul_eq_div, div_le_iff₀ hsp] at hds
    exact hds.trans (mul_le_mul_of_nonneg_right (hcurv z) (c.speed_nonneg g lambda z t))
  have hspeed := (speed_contDiff_of_immersedOn c g lambda hlambda hc hi t ht).continuous
  calc |c.angle g lambda y t - c.angle g lambda x t|
      = |∫ z in x..y, deriv (fun z => c.angle g lambda z t) z| := by rw [hFTC]
    _ ≤ ∫ z in x..y, |deriv (fun z => c.angle g lambda z t) z| :=
        intervalIntegral.abs_integral_le_integral_abs hxy
    _ ≤ ∫ z in x..y, K * c.speed g lambda z t :=
        intervalIntegral.integral_mono_on hxy (hcont.abs.intervalIntegrable x y)
          ((continuous_const.mul hspeed).intervalIntegrable x y) hbound
    _ = K * c.arcLength g lambda x y t := by
        rw [intervalIntegral.integral_const_mul, ProductCurve.arcLength]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem horizontalSpeedFraction_contDiff {J : Set ℝ} (hlambda : 0 < lambda)
    (hc : c.SmoothOn (I := I) J) (hi : c.projection.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) :
    ContDiff ℝ ∞ (fun z => c.horizontalSpeedFraction g lambda z t) := by
  have hp : ContDiff ℝ ∞ (fun z => c.projection.speed g z t) :=
    CurveMap.speed_contDiff g c.projection J hc.1 hi t ht
  have hs := speed_contDiff c g lambda hc hi t ht
  have hdiv := hp.div hs (fun z => ne_of_gt (speed_pos c g lambda hi z t ht))
  have hfun : (fun z => c.horizontalSpeedFraction g lambda z t) =
      fun z => c.projection.speed g z t / c.speed g lambda z t := by
    funext z
    have hspeed_c : c.speed g lambda z t ≠ 0 := ne_of_gt (speed_pos c g lambda hi z t ht)
    rw [projection_speed_eq c g lambda hlambda hi z t ht]
    field_simp
  rw [hfun]
  exact hdiv

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem horizontalSpeedFraction_deriv_contDiff {J : Set ℝ} (hlambda : 0 < lambda)
    (hc : c.SmoothOn (I := I) J) (hi : c.projection.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) :
    ContDiff ℝ ∞ (fun x => deriv (fun z => c.horizontalSpeedFraction g lambda z t) x) := by
  have hh := horizontalSpeedFraction_contDiff c g lambda hlambda hc hi t ht
  have hderiv : ContDiffOn ℝ ∞
      (derivWithin (fun z : ℝ => c.horizontalSpeedFraction g lambda z t) univ) univ :=
    hh.contDiffOn.derivWithin uniqueDiffOn_univ (by rw [ENat.coe_top_add_one])
  simpa only [derivWithin_univ] using contDiffOn_univ.mp hderiv

section

open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

omit [CompleteSpace E] in
theorem projection_velocity_sub_curvature
    (hlambda : 0 < lambda) {J : Set ℝ}
    (hc : c.IsSolutionOn g lambda J) (hi : c.projection.ImmersedOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) :
    c.projection.velocity J x t - c.projection.curvatureVector g x t =
      ((c.speed g lambda x t)⁻¹ *
          deriv (fun z => c.horizontalSpeedFraction g lambda z t) x) •
          c.projection.unitTangent g x t +
        (c.horizontalSpeedFraction g lambda x t ^ 2 - 1) •
          c.projection.curvatureVector g x t := by
  have hspeed_ne_n : c.speed g lambda x t ≠ 0 := ne_of_gt (speed_pos c g lambda hi x t ht)
  have hpspn : c.projection.speed g x t ≠ 0 :=
    ne_of_gt (c.projection.speed_pos g hi x t ht)
  have hpsp : c.projection.speed g x t =
      c.horizontalSpeedFraction g lambda x t * c.speed g lambda x t :=
    projection_speed_eq c g lambda hlambda hi x t ht
  have hsec : (fun z => (c.unitTangent g lambda z t).1) =
      fun z => c.horizontalSpeedFraction g lambda z t • c.projection.unitTangent g z t :=
    funext (fun z => unitTangent_fst_eq c g lambda hlambda hi z t ht)
  have hhd : DifferentiableAt ℝ (fun z => c.horizontalSpeedFraction g lambda z t) x :=
    ((horizontalSpeedFraction_contDiff c g lambda hlambda hc.smooth hi t ht).contDiffAt).differentiableAt
      (by simp)
  have htau_rep_diff : DifferentiableAt ℝ (chartRepAt (I := I) (fun z => c.projection.lift z t)
      (fun z => c.projection.unitTangent g z t) x) x :=
    Connection.ParallelTransport.Derivative.chartRep_diff (fun z => c.projection.lift z t)
      (fun z => c.projection.unitTangent g z t)
      (CurveMap.unitTangent_contMDiff g c.projection J hc.smooth.1 hi t ht) x
  have hgrad :=
    Connection.ParallelTransport.Derivative.covDerivAlong_smulFun
        (g t) (fun z => c.projection.lift z t)
      (fun z => c.horizontalSpeedFraction g lambda z t)
      (fun z => c.projection.unitTangent g z t) x hhd htau_rep_diff
  have hvel : c.projection.velocity J x t = (c.curvatureVector g lambda x t).1 := by
    have h := congrArg Prod.fst (hc.equation x t ht)
    simpa only [velocity] using h
  have hcv : (c.curvatureVector g lambda x t).1 =
      (c.speed g lambda x t)⁻¹ • covDerivAlong (g t) (fun z => c.projection.lift z t)
        (fun z => (c.unitTangent g lambda z t).1) x := by
    simp only [ProductCurve.curvatureVector, ProductCurve.Ds, ProductCurve.Dx, Prod.smul_fst]
  have hgrad' : covDerivAlong (g t) (fun z => c.projection.lift z t)
      (fun z => (c.unitTangent g lambda z t).1) x =
      deriv (fun z => c.horizontalSpeedFraction g lambda z t) x •
          c.projection.unitTangent g x t +
        c.horizontalSpeedFraction g lambda x t •
          covDerivAlong (g t) (fun z => c.projection.lift z t)
            (fun z => c.projection.unitTangent g z t) x := by
    rw [hsec]
    exact hgrad
  have hk : c.projection.curvatureVector g x t =
      (c.projection.speed g x t)⁻¹ •
        covDerivAlong (g t) (fun z => c.projection.lift z t)
          (fun z => c.projection.unitTangent g z t) x := by
    simp only [CurveMap.curvatureVector, CurveMap.Ds, CurveMap.Dx]
  have hdtau : covDerivAlong (g t) (fun z => c.projection.lift z t)
      (fun z => c.projection.unitTangent g z t) x =
      c.projection.speed g x t • c.projection.curvatureVector g x t := by
    rw [hk, smul_smul, mul_inv_cancel₀ hpspn, one_smul]
  have hscl : (c.speed g lambda x t)⁻¹ *
      (c.horizontalSpeedFraction g lambda x t * c.projection.speed g x t) =
      c.horizontalSpeedFraction g lambda x t ^ 2 := by
    rw [hpsp]
    calc (c.speed g lambda x t)⁻¹ *
          (c.horizontalSpeedFraction g lambda x t *
            (c.horizontalSpeedFraction g lambda x t * c.speed g lambda x t))
        = c.horizontalSpeedFraction g lambda x t ^ 2 *
          ((c.speed g lambda x t)⁻¹ * c.speed g lambda x t) := by ring
      _ = c.horizontalSpeedFraction g lambda x t ^ 2 := by
          rw [inv_mul_cancel₀ hspeed_ne_n, mul_one]
  rw [hvel, hcv, hgrad', hdtau]
  simp only [smul_add, smul_smul]
  rw [hscl]
  module

theorem projection_normalVelocityError [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
    (hlambda : 0 < lambda) {J : Set ℝ}
    (hc : c.IsSolutionOn g lambda J) (hi : c.projection.ImmersedOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) :
    c.projection.normalVelocityError g J x t =
      -(c.angle g lambda x t ^ 2) • c.projection.curvatureVector g x t := by
  have htan := tangent_curvature_geometry g c.projection J hc.smooth.1 hi x t ht
  have htau_tau := htan.1
  have hkappa_tau := htan.2.1
  have hW := projection_velocity_sub_curvature c g lambda hlambda hc hi x t ht
  have hinner : (g t).inner (c.projection.lift x t)
    (c.projection.velocity J x t - c.projection.curvatureVector g x t)
      (c.projection.unitTangent g x t) =
      (c.speed g lambda x t)⁻¹ *
        deriv (fun z => c.horizontalSpeedFraction g lambda z t) x := by
    rw [hW]
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, htau_tau, hkappa_tau, mul_one, mul_zero, add_zero]
  have hfrac : c.horizontalSpeedFraction g lambda x t ^ 2 =
      1 - c.angle g lambda x t ^ 2 := by
    simpa only [ProductCurve.horizontalSpeedFraction] using
      (Real.sq_sqrt (by linarith [angle_sq_le_one c g lambda x t]))
  have hHS : c.horizontalSpeedFraction g lambda x t ^ 2 - 1 =
      -(c.angle g lambda x t ^ 2) := by
    rw [hfrac]
    ring
  simp only [CurveMap.normalVelocityError]
  rw [hinner, hW, hHS]
  module

theorem horizontalSpeedFraction_sq_mul_projection_curvature_le
    [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.IsSolutionOn g lambda J) (hi : c.projection.ImmersedOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) :
    c.horizontalSpeedFraction g lambda x t ^ 2 * c.projection.curvature g x t ≤
      c.curvature g lambda x t := by
  have htan := tangent_curvature_geometry g c.projection J hc.smooth.1 hi x t ht
  have htau_tau := htan.1
  have hkappa_tau := htan.2.1
  have htau_kappa : (g t).inner (c.projection.lift x t) (c.projection.unitTangent g x t)
      (c.projection.curvatureVector g x t) = 0 := by
    rw [← (g t).symm (c.projection.lift x t) (c.projection.curvatureVector g x t)
      (c.projection.unitTangent g x t)]
    exact hkappa_tau
  have hkk : (g t).inner (c.projection.lift x t) (c.projection.curvatureVector g x t)
      (c.projection.curvatureVector g x t) = c.projection.curvatureSq g x t := rfl
  have hW := projection_velocity_sub_curvature c g lambda hlambda hc hi x t ht
  have hvel : c.projection.velocity J x t = (c.curvatureVector g lambda x t).1 := by
    have h := congrArg Prod.fst (hc.equation x t ht)
    simpa only [velocity] using h
  have hK1 : c.projection.velocity J x t =
      ((c.speed g lambda x t)⁻¹ *
          deriv (fun z => c.horizontalSpeedFraction g lambda z t) x) •
          c.projection.unitTangent g x t +
        c.horizontalSpeedFraction g lambda x t ^ 2 •
          c.projection.curvatureVector g x t := by
    rw [← sub_add_cancel (c.projection.velocity J x t)
      (c.projection.curvatureVector g x t), hW]
    module
  have h11 : (g t).inner (c.projection.lift x t) (c.projection.velocity J x t)
      (c.projection.velocity J x t) =
      ((c.speed g lambda x t)⁻¹ *
          deriv (fun z => c.horizontalSpeedFraction g lambda z t) x) ^ 2 +
        (c.horizontalSpeedFraction g lambda x t ^ 2) ^ 2 *
          c.projection.curvatureSq g x t := by
    rw [hK1]
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, htau_tau, hkappa_tau, htau_kappa, hkk]
    ring
  have hcsq : c.curvatureSq g lambda x t =
      (g t).inner (c.projection.lift x t) (c.projection.velocity J x t)
          (c.projection.velocity J x t) +
        lambda ^ 2 * (c.curvatureVector g lambda x t).2 ^ 2 := by
    rw [hvel]
    simp only [ProductCurve.curvatureSq, ProductCurve.normSq, ProductCurve.inner]
    ring
  have hle : (c.horizontalSpeedFraction g lambda x t ^ 2) ^ 2 *
      c.projection.curvatureSq g x t ≤ c.curvatureSq g lambda x t := by
    rw [hcsq, h11]
    nlinarith [sq_nonneg ((c.speed g lambda x t)⁻¹ *
        deriv (fun z => c.horizontalSpeedFraction g lambda z t) x),
      sq_nonneg (lambda * (c.curvatureVector g lambda x t).2)]
  have hsqrt : c.horizontalSpeedFraction g lambda x t ^ 2 * c.projection.curvature g x t =
      Real.sqrt ((c.horizontalSpeedFraction g lambda x t ^ 2) ^ 2 *
        c.projection.curvatureSq g x t) := by
    have hcs : c.projection.curvatureSq g x t = c.projection.curvature g x t ^ 2 :=
      (CurveMap.curvature_sq c.projection g x t).symm
    rw [hcs]
    have hsq : (c.horizontalSpeedFraction g lambda x t ^ 2) ^ 2 *
        c.projection.curvature g x t ^ 2 =
        (c.horizontalSpeedFraction g lambda x t ^ 2 *
          c.projection.curvature g x t) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (mul_nonneg (sq_nonneg _) (c.projection.curvature_nonneg g x t))]
  calc c.horizontalSpeedFraction g lambda x t ^ 2 * c.projection.curvature g x t
      = Real.sqrt ((c.horizontalSpeedFraction g lambda x t ^ 2) ^ 2 *
          c.projection.curvatureSq g x t) := hsqrt
    _ ≤ Real.sqrt (c.curvatureSq g lambda x t) := Real.sqrt_le_sqrt hle
    _ = c.curvature g lambda x t := rfl

theorem curvatureSq_eq [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
    (hlambda : 0 < lambda) {J : Set ℝ}
    (hc : c.IsSolutionOn g lambda J) (hi : c.projection.ImmersedOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) :
    c.curvatureSq g lambda x t =
      ((c.speed g lambda x t)⁻¹ *
          deriv (fun z => c.horizontalSpeedFraction g lambda z t) x) ^ 2 +
        c.horizontalSpeedFraction g lambda x t ^ 4 * c.projection.curvatureSq g x t +
        lambda ^ 2 * ((c.speed g lambda x t)⁻¹ *
          deriv (fun z => (c.speed g lambda z t)⁻¹ *
            deriv (fun w => c.y w t) z) x) ^ 2 := by
  have htan := tangent_curvature_geometry g c.projection J hc.smooth.1 hi x t ht
  have htau_tau := htan.1
  have hkappa_tau := htan.2.1
  have htau_kappa : (g t).inner (c.projection.lift x t) (c.projection.unitTangent g x t)
      (c.projection.curvatureVector g x t) = 0 := by
    rw [← (g t).symm (c.projection.lift x t) (c.projection.curvatureVector g x t)
      (c.projection.unitTangent g x t)]
    exact hkappa_tau
  have hkk : (g t).inner (c.projection.lift x t) (c.projection.curvatureVector g x t)
      (c.projection.curvatureVector g x t) = c.projection.curvatureSq g x t := rfl
  have hvel : c.projection.velocity J x t = (c.curvatureVector g lambda x t).1 := by
    have h := congrArg Prod.fst (hc.equation x t ht)
    simpa only [velocity] using h
  have hW := projection_velocity_sub_curvature c g lambda hlambda hc hi x t ht
  have hK1 : c.projection.velocity J x t =
      ((c.speed g lambda x t)⁻¹ *
          deriv (fun z => c.horizontalSpeedFraction g lambda z t) x) •
          c.projection.unitTangent g x t +
        c.horizontalSpeedFraction g lambda x t ^ 2 •
          c.projection.curvatureVector g x t := by
    rw [← sub_add_cancel (c.projection.velocity J x t)
      (c.projection.curvatureVector g x t), hW]
    module
  have hK2 : (c.curvatureVector g lambda x t).2 =
      (c.speed g lambda x t)⁻¹ *
        deriv (fun z => (c.speed g lambda z t)⁻¹ *
          deriv (fun w => c.y w t) z) x := by
    simp only [ProductCurve.curvatureVector, ProductCurve.Ds, ProductCurve.Dx,
      ProductCurve.unitTangent, ProductCurve.X, Prod.smul_snd, smul_eq_mul]
  have hu : (g t).inner (c.projection.lift x t) (c.projection.velocity J x t)
      (c.projection.velocity J x t) =
      ((c.speed g lambda x t)⁻¹ *
          deriv (fun z => c.horizontalSpeedFraction g lambda z t) x) ^ 2 +
        (c.horizontalSpeedFraction g lambda x t ^ 2) ^ 2 *
          c.projection.curvatureSq g x t := by
    rw [hK1]
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, htau_tau, hkappa_tau, htau_kappa, hkk]
    ring
  rw [ProductCurve.curvatureSq, ProductCurve.normSq, ProductCurve.inner, ← hvel, hK2, hu]
  ring

theorem curvatureSq_continuous [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
    (hlambda : 0 < lambda) {J : Set ℝ}
    (hc : c.IsSolutionOn g lambda J) (hi : c.projection.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) :
    Continuous (fun x => c.curvatureSq g lambda x t) := by
  have hspeed_c := speed_contDiff c g lambda hc.smooth hi t ht
  have hspeed_ne_n : ∀ z, c.speed g lambda z t ≠ 0 := fun z =>
    ne_of_gt (speed_pos c g lambda hi z t ht)
  have hdh := horizontalSpeedFraction_deriv_contDiff c g lambda hlambda hc.smooth hi t ht
  have hh := horizontalSpeedFraction_contDiff c g lambda hlambda hc.smooth hi t ht
  have hk := CurveMap.curvatureSq_contDiff g c.projection J hc.smooth.1 hi t ht
  have hdy := y_deriv_contDiff c hc.smooth t ht
  have hK2 : ContDiff ℝ ∞ (fun x => deriv (fun z => (c.speed g lambda z t)⁻¹ *
      deriv (fun w => c.y w t) z) x) := by
    have hinner : ContDiff ℝ ∞ (fun z => (c.speed g lambda z t)⁻¹ *
        deriv (fun w => c.y w t) z) := (hspeed_c.inv hspeed_ne_n).mul hdy
    have hd := hinner.contDiffOn.derivWithin uniqueDiffOn_univ
      (by rw [ENat.coe_top_add_one])
    simpa only [derivWithin_univ] using contDiffOn_univ.mp hd
  have hformula : (fun x => c.curvatureSq g lambda x t) = fun x =>
      ((c.speed g lambda x t)⁻¹ *
          deriv (fun z => c.horizontalSpeedFraction g lambda z t) x) ^ 2 +
        c.horizontalSpeedFraction g lambda x t ^ 4 * c.projection.curvatureSq g x t +
        lambda ^ 2 * ((c.speed g lambda x t)⁻¹ *
          deriv (fun z => (c.speed g lambda z t)⁻¹ *
            deriv (fun w => c.y w t) z) x) ^ 2 :=
    by
    funext x
    exact curvatureSq_eq c g lambda hlambda hc hi x t ht
  rw [hformula]
  exact (((((hspeed_c.inv hspeed_ne_n).mul hdh).pow 2).add ((hh.pow 4).mul hk)).add
    ((contDiff_const (c := lambda ^ 2)).mul (((hspeed_c.inv hspeed_ne_n).mul hK2).pow 2))).continuous

theorem curvature_continuous [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
    (hlambda : 0 < lambda) {J : Set ℝ}
    (hc : c.IsSolutionOn g lambda J) (hi : c.projection.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) :
    Continuous (fun x => c.curvature g lambda x t) :=
  Real.continuous_sqrt.comp (curvatureSq_continuous c g lambda hlambda hc hi t ht)

theorem curvature_mul_speed_integrable [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
    (hlambda : 0 < lambda) {J : Set ℝ}
    (hc : c.IsSolutionOn g lambda J) (hi : c.projection.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) :
    IntervalIntegrable (fun x => c.curvature g lambda x t * c.speed g lambda x t)
      volume 0 1 :=
  ((curvature_continuous c g lambda hlambda hc hi t ht).mul
    (speed_contDiff c g lambda hc.smooth hi t ht).continuous).intervalIntegrable 0 1

end

end

variable [SigmaCompactSpace M] [hT2 : T2Space M] [hCompact : CompactSpace M]
    [hNonempty : Nonempty M] [hBoundary : I.Boundaryless]
variable {D : Analysis.TimeInterval.RealTimeInterval} {a b s v : ℝ}

include hT2 hCompact hNonempty hBoundary

end DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve
