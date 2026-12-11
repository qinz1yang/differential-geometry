module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import DifferentialGeometry.Geometry.Comparison.Toponogov.LimitingRadialAngle
public import DifferentialGeometry.Geometry.Comparison.Toponogov.Convexity
public import DifferentialGeometry.Geometry.Comparison.Toponogov.MetricComparisonAngle

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology

namespace DifferentialGeometry.Toponogov

variable {X : Type*} [MetricSpace X] {ι : Type*} {z : X}
  {L : ι → ℝ} {gamma : ι → ℝ → X}

theorem dist_le_sqrt_limitingRadialAngle
    (hrad : IsRadialFamily z L gamma) {i j : ι} {s t : ℝ}
    (hs : s ∈ Ioc 0 (L i)) (ht : t ∈ Ioc 0 (L j)) :
    dist (gamma i s) (gamma j t) ≤
      Real.sqrt (s ^ 2 + t ^ 2 - 2 * s * t * Real.cos (limitingRadialAngle L gamma i j)) := by
  have hsides := radialComparisonAngle_sideInequalities hrad hs ht
  have hangle : radialComparisonAngle gamma i j s t ≤ limitingRadialAngle L gamma i j :=
    le_csSup (positiveRectangleValues_radial_bddAbove L gamma i j) ⟨s, hs, t, ht, rfl⟩
  have hsq := sq_le_cos_of_comparisonAngle_le hs.1 ht.1 hsides.1 hsides.2
    (limitingRadialAngle_mem_Icc gamma (hs.1.trans_le hs.2) (ht.1.trans_le ht.2)).2 hangle
  simpa only [Real.sqrt_sq dist_nonneg] using Real.sqrt_le_sqrt hsq

private theorem tendsto_mul_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℝ => s * a) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Tendsto (fun s : ℝ => s * a) (𝓝 (0 : ℝ)) (𝓝 (0 * a)) :=
      (continuous_id.mul_const a).continuousAt
    simpa only [zero_mul] using h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_pos hs ha

theorem tendsto_rescaled_radial_distance
    (hrad : IsRadialFamily z L gamma) {i j : ι}
    (hLi : 0 < L i) (hLj : 0 < L j)
    (hmono : CoordinatewiseNonincreasingOn (L i) (L j) (radialComparisonAngle gamma i j))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun rho : ℝ => dist (gamma i (rho * a)) (gamma j (rho * b)) / rho)
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt (a ^ 2 + b ^ 2 - 2 * a * b * Real.cos (limitingRadialAngle L gamma i j)))) := by
  have harg : Tendsto (fun rho : ℝ => (rho * a, rho * b))
      (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) :=
    (tendsto_mul_nhdsGT_zero ha).prodMk (tendsto_mul_nhdsGT_zero hb)
  have hangle := (tendsto_limitingRadialAngle gamma hLi hLj hmono).comp harg
  have hmodel : Tendsto (fun rho : ℝ => Real.sqrt
      (a ^ 2 + b ^ 2 - 2 * a * b * Real.cos (radialComparisonAngle gamma i j (rho * a) (rho * b))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt (a ^ 2 + b ^ 2 - 2 * a * b * Real.cos (limitingRadialAngle L gamma i j)))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub ((Real.continuous_cos.continuousAt.tendsto.comp hangle).const_mul (2 * a * b)))
  apply hmodel.congr'
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_mul_nhdsGT_zero ha).eventually (Ioc_mem_nhdsGT hLi),
    (tendsto_mul_nhdsGT_zero hb).eventually (Ioc_mem_nhdsGT hLj)] with rho hrho hsa htb
  have hr : 0 < rho := hrho
  have hsides := radialComparisonAngle_sideInequalities hrad hsa htb
  have hc := cos_comparisonAngle hsa.1 htb.1 hsides.1 hsides.2
  change Real.cos (radialComparisonAngle gamma i j (rho * a) (rho * b)) =
    ((rho * a) ^ 2 + (rho * b) ^ 2 - dist (gamma i (rho * a)) (gamma j (rho * b)) ^ 2) /
      (2 * (rho * a) * (rho * b)) at hc
  have heq : a ^ 2 + b ^ 2 - 2 * a * b *
      Real.cos (radialComparisonAngle gamma i j (rho * a) (rho * b)) =
      (dist (gamma i (rho * a)) (gamma j (rho * b)) / rho) ^ 2 := by
    rw [hc]
    field_simp [ha.ne', hb.ne', hr.ne']
    ring
  rw [heq, Real.sqrt_sq (div_nonneg dist_nonneg hr.le)]

private theorem min_mul_div_le_of_comparisonAngle_le
    {L a b d D : ℝ} (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 ≤ d) (hdL : d ≤ L + L) (hD : |a - b| ≤ D) (hDab : D ≤ a + b)
    (hangle : comparisonAngle L L d ≤ comparisonAngle a b D) :
    min a b * (d / L) ≤ D := by
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (Geometry.Comparison.Toponogov.comparisonAngle_mem_Icc L L d).1 (Geometry.Comparison.Toponogov.comparisonAngle_mem_Icc a b D).2 hangle
  rw [cos_comparisonAngle hL hL (by simpa using hd) hdL,
    cos_comparisonAngle ha hb hD hDab, comparisonCosine, comparisonCosine,
    div_le_div_iff₀ (by positivity : 0 < 2 * a * b) (by positivity : 0 < 2 * L * L)] at hcos
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hD
  have hm : 0 ≤ min a b := (lt_min ha hb).le
  have hmin : (min a b) ^ 2 ≤ a * b := by
    rw [pow_two]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hm ha.le
  have hmul := mul_le_mul_of_nonneg_left hmin (sq_nonneg d)
  have hsq : (min a b * d) ^ 2 ≤ (D * L) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (a - b)) (sq_nonneg L)]
  have hle := (sq_le_sq₀ (mul_nonneg hm hd) (mul_nonneg hD0 hL.le)).mp hsq
  rw [← mul_div_assoc]
  exact (div_le_iff₀ hL).mpr hle

theorem min_mul_dist_div_le_dist_of_radialComparisonAngle_nonincreasing
    {r : ℝ} (hr : 0 < r) (hrad : IsRadialFamily z (fun _ : ι => r) gamma)
    {i j : ι}
    (hmono : CoordinatewiseNonincreasingOn r r (radialComparisonAngle gamma i j))
    {s t : ℝ} (hs : s ∈ Ioc 0 r) (ht : t ∈ Ioc 0 r) :
    min s t * (dist (gamma i r) (gamma j r) / r) ≤ dist (gamma i s) (gamma j t) := by
  have hbig := radialComparisonAngle_sideInequalities hrad
    (i := i) (j := j) (show r ∈ Ioc 0 r from ⟨hr, le_rfl⟩) ⟨hr, le_rfl⟩
  have hsmall := radialComparisonAngle_sideInequalities hrad (i := i) (j := j) hs ht
  have hangle : radialComparisonAngle gamma i j r r ≤ radialComparisonAngle gamma i j s t :=
    ((hmono.2 ⟨hr, le_rfl⟩ ht ⟨hr, le_rfl⟩ ht.2).trans
      (hmono.1 hs ⟨hr, le_rfl⟩ ht hs.2))
  exact min_mul_div_le_of_comparisonAngle_le hr hs.1 ht.1 dist_nonneg hbig.2
    hsmall.1 hsmall.2 hangle

theorem dist_le_mul_limitingRadialAngle
    (hrad : IsRadialFamily z L gamma) {i j : ι} {s : ℝ}
    (hsi : s ∈ Ioc 0 (L i)) (hsj : s ∈ Ioc 0 (L j)) :
    dist (gamma i s) (gamma j s) ≤ s * limitingRadialAngle L gamma i j := by
  let theta := limitingRadialAngle L gamma i j
  have htheta := limitingRadialAngle_mem_Icc gamma
    (hsi.1.trans_le hsi.2) (hsj.1.trans_le hsj.2)
  have hsin : 0 ≤ Real.sin (theta / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [htheta.1])
      (by linarith [htheta.2, Real.pi_pos])
  have hcos : Real.cos theta = 1 - 2 * Real.sin (theta / 2) ^ 2 := by
    rw [show theta = 2 * (theta / 2) by ring, Real.cos_two_mul_eq_one_sub]
    ring_nf
  have hsq : s ^ 2 + s ^ 2 - 2 * s * s * Real.cos theta =
      (2 * s * Real.sin (theta / 2)) ^ 2 := by rw [hcos]; ring
  have hh := dist_le_sqrt_limitingRadialAngle hrad hsi hsj
  change dist (gamma i s) (gamma j s) ≤ Real.sqrt (s ^ 2 + s ^ 2 - 2 * s * s * Real.cos theta) at hh
  rw [hsq, Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) hsi.1.le) hsin)] at hh
  have hsinle := Real.sin_le (show 0 ≤ theta / 2 by linarith [htheta.1])
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hsinle hsi.1.le])

end DifferentialGeometry.Toponogov

section MetricShortening

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Toponogov

def RadialOn {X : Type*} [PseudoMetricSpace X]
    (o : X) (curve : ℝ → X) (T : ℝ) : Prop :=
  ∀ r ∈ Icc (0 : ℝ) T, dist o (curve r) = r

def squaredDistanceDefect {X : Type*} [PseudoMetricSpace X]
    (α β : ℝ → X) (s t : ℝ) : ℝ :=
  s ^ 2 + t ^ 2 - dist (α s) (β t) ^ 2

theorem radial_sideInequalities {X : Type*} [PseudoMetricSpace X]
    {o : X} {α β : ℝ → X} {s t : ℝ}
    (hαs : dist o (α s) = s) (hβt : dist o (β t) = t) :
    |s - t| ≤ dist (α s) (β t) ∧
      dist (α s) (β t) ≤ s + t := by
  simpa only [hαs, hβt] using
    Geometry.Comparison.Toponogov.metricComparisonAngle_sideInequalities (α s) o (β t)

theorem cos_metricComparisonAngle_of_radial
    {X : Type*} [PseudoMetricSpace X]
    {o : X} {α β : ℝ → X} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (hαs : dist o (α s) = s) (hβt : dist o (β t) = t) :
    Real.cos (metricComparisonAngle (α s) o (β t)) =
      squaredDistanceDefect α β s t / (2 * s * t) := by
  have hside := radial_sideInequalities hαs hβt
  rw [metricComparisonAngle, hαs, hβt,
    cos_comparisonAngle hs ht hside.1 hside.2,
    comparisonCosine]
  rfl

theorem metricComparisonAngle_antitone_fst_of_convex_defect
    {X : Type*} [MetricSpace X] {o : X} {α β : ℝ → X}
    {A B s₁ s₂ t : ℝ}
    (hA : 0 < A)
    (hα : RadialOn o α A) (hβ : RadialOn o β B)
    (hconvex : ∀ t ∈ Icc (0 : ℝ) B,
      ConvexOn ℝ (Icc (0 : ℝ) A)
        (fun s ↦ squaredDistanceDefect α β s t))
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂A : s₂ ≤ A)
    (ht : 0 < t) (htB : t ≤ B) :
    metricComparisonAngle (α s₂) o (β t) ≤
      metricComparisonAngle (α s₁) o (β t) := by
  have hs₂ : 0 < s₂ := hs₁.trans_le hs₁₂
  have hs₁A : s₁ ≤ A := hs₁₂.trans hs₂A
  have hα0 : dist o (α 0) = 0 := hα 0 ⟨le_rfl, hA.le⟩
  have hαzero : α 0 = o := (dist_eq_zero.mp hα0).symm
  have hβt : dist o (β t) = t := hβ t ⟨ht.le, htB⟩
  have hzero : squaredDistanceDefect α β 0 t = 0 := by
    simp [squaredDistanceDefect, hαzero, hβt]
  have hquotient :
      squaredDistanceDefect α β s₁ t / s₁ ≤
        squaredDistanceDefect α β s₂ t / s₂ :=
    convex_div_mono_of_zero hA (hconvex t ⟨ht.le, htB⟩) hzero
      hs₁ hs₁₂ hs₂A
  have hscaled :
      squaredDistanceDefect α β s₁ t / (2 * s₁ * t) ≤
        squaredDistanceDefect α β s₂ t / (2 * s₂ * t) := by
    calc
      squaredDistanceDefect α β s₁ t / (2 * s₁ * t) =
          (squaredDistanceDefect α β s₁ t / s₁) / (2 * t) := by ring
      _ ≤ (squaredDistanceDefect α β s₂ t / s₂) / (2 * t) :=
        div_le_div_of_nonneg_right hquotient (by positivity)
      _ = squaredDistanceDefect α β s₂ t / (2 * s₂ * t) := by ring
  have hαs₁ : dist o (α s₁) = s₁ := hα s₁ ⟨hs₁.le, hs₁A⟩
  have hαs₂ : dist o (α s₂) = s₂ := hα s₂ ⟨hs₂.le, hs₂A⟩
  have hcos :
      Real.cos (metricComparisonAngle (α s₁) o (β t)) ≤
        Real.cos (metricComparisonAngle (α s₂) o (β t)) := by
    rw [cos_metricComparisonAngle_of_radial hs₁ ht hαs₁ hβt,
      cos_metricComparisonAngle_of_radial hs₂ ht hαs₂ hβt]
    exact hscaled
  have hθ1 : metricComparisonAngle (α s₁) o (β t) ∈
      Icc (0 : ℝ) Real.pi := by
    exact Geometry.Comparison.Toponogov.comparisonAngle_mem_Icc _ _ _
  have hθ2 : metricComparisonAngle (α s₂) o (β t) ∈
      Icc (0 : ℝ) Real.pi := by
    exact Geometry.Comparison.Toponogov.comparisonAngle_mem_Icc _ _ _
  rw [← Real.arccos_cos hθ2.1 hθ2.2,
    ← Real.arccos_cos hθ1.1 hθ1.2]
  exact Real.arccos_le_arccos hcos

theorem metricComparisonAngle_antitoneOn_fst_of_convex_defect
    {X : Type*} [MetricSpace X] {o : X} {α β : ℝ → X}
    {A B t : ℝ}
    (hA : 0 < A)
    (hα : RadialOn o α A) (hβ : RadialOn o β B)
    (hconvex : ∀ t ∈ Icc (0 : ℝ) B,
      ConvexOn ℝ (Icc (0 : ℝ) A)
        (fun s ↦ squaredDistanceDefect α β s t))
    (ht : t ∈ Ioc (0 : ℝ) B) :
    AntitoneOn (fun s ↦ metricComparisonAngle (α s) o (β t))
      (Ioc (0 : ℝ) A) := by
  intro s₁ hs₁ s₂ hs₂ hs₁s₂
  exact metricComparisonAngle_antitone_fst_of_convex_defect
    hA hα hβ hconvex hs₁.1 hs₁s₂ hs₂.2 ht.1 ht.2

theorem metricComparisonAngle_antitone_snd_of_convex_defect
    {X : Type*} [MetricSpace X] {o : X} {α β : ℝ → X}
    {A B s t₁ t₂ : ℝ}
    (hB : 0 < B)
    (hα : RadialOn o α A) (hβ : RadialOn o β B)
    (hconvex : ∀ s ∈ Icc (0 : ℝ) A,
      ConvexOn ℝ (Icc (0 : ℝ) B)
        (fun t ↦ squaredDistanceDefect α β s t))
    (hs : 0 < s) (hsA : s ≤ A)
    (ht₁ : 0 < t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂B : t₂ ≤ B) :
    metricComparisonAngle (α s) o (β t₂) ≤
      metricComparisonAngle (α s) o (β t₁) := by
  have ht₂ : 0 < t₂ := ht₁.trans_le ht₁t₂
  have ht₁B : t₁ ≤ B := ht₁t₂.trans ht₂B
  have hβ0 : dist o (β 0) = 0 := hβ 0 ⟨le_rfl, hB.le⟩
  have hβzero : β 0 = o := (dist_eq_zero.mp hβ0).symm
  have hαs : dist o (α s) = s := hα s ⟨hs.le, hsA⟩
  have hzero : squaredDistanceDefect α β s 0 = 0 := by
    simp [squaredDistanceDefect, hβzero, dist_comm, hαs]
  have hquotient :
      squaredDistanceDefect α β s t₁ / t₁ ≤
        squaredDistanceDefect α β s t₂ / t₂ :=
    convex_div_mono_of_zero hB (hconvex s ⟨hs.le, hsA⟩) hzero
      ht₁ ht₁t₂ ht₂B
  have hscaled :
      squaredDistanceDefect α β s t₁ / (2 * s * t₁) ≤
        squaredDistanceDefect α β s t₂ / (2 * s * t₂) := by
    calc
      squaredDistanceDefect α β s t₁ / (2 * s * t₁) =
          (squaredDistanceDefect α β s t₁ / t₁) / (2 * s) := by ring
      _ ≤ (squaredDistanceDefect α β s t₂ / t₂) / (2 * s) :=
        div_le_div_of_nonneg_right hquotient (by positivity)
      _ = squaredDistanceDefect α β s t₂ / (2 * s * t₂) := by ring
  have hβt₁ : dist o (β t₁) = t₁ := hβ t₁ ⟨ht₁.le, ht₁B⟩
  have hβt₂ : dist o (β t₂) = t₂ := hβ t₂ ⟨ht₂.le, ht₂B⟩
  have hcos :
      Real.cos (metricComparisonAngle (α s) o (β t₁)) ≤
        Real.cos (metricComparisonAngle (α s) o (β t₂)) := by
    rw [cos_metricComparisonAngle_of_radial hs ht₁ hαs hβt₁,
      cos_metricComparisonAngle_of_radial hs ht₂ hαs hβt₂]
    exact hscaled
  have hθ1 : metricComparisonAngle (α s) o (β t₁) ∈
      Icc (0 : ℝ) Real.pi := by
    exact Geometry.Comparison.Toponogov.comparisonAngle_mem_Icc _ _ _
  have hθ2 : metricComparisonAngle (α s) o (β t₂) ∈
      Icc (0 : ℝ) Real.pi := by
    exact Geometry.Comparison.Toponogov.comparisonAngle_mem_Icc _ _ _
  rw [← Real.arccos_cos hθ2.1 hθ2.2,
    ← Real.arccos_cos hθ1.1 hθ1.2]
  exact Real.arccos_le_arccos hcos

theorem metricComparisonAngle_antitoneOn_snd_of_convex_defect
    {X : Type*} [MetricSpace X] {o : X} {α β : ℝ → X}
    {A B s : ℝ}
    (hB : 0 < B)
    (hα : RadialOn o α A) (hβ : RadialOn o β B)
    (hconvex : ∀ s ∈ Icc (0 : ℝ) A,
      ConvexOn ℝ (Icc (0 : ℝ) B)
        (fun t ↦ squaredDistanceDefect α β s t))
    (hs : s ∈ Ioc (0 : ℝ) A) :
    AntitoneOn (fun t ↦ metricComparisonAngle (α s) o (β t))
      (Ioc (0 : ℝ) B) := by
  intro t₁ ht₁ t₂ ht₂ ht₁t₂
  exact metricComparisonAngle_antitone_snd_of_convex_defect
    hB hα hβ hconvex hs.1 hs.2 ht₁.1 ht₁t₂ ht₂.2

theorem metricComparisonAngle_shortening_of_convex_defect
    {X : Type*} [MetricSpace X] {o : X} {α β : ℝ → X}
    {A B s₁ s₂ t₁ t₂ : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (hα : RadialOn o α A) (hβ : RadialOn o β B)
    (hconvexFst : ∀ t ∈ Icc (0 : ℝ) B,
      ConvexOn ℝ (Icc (0 : ℝ) A)
        (fun s ↦ squaredDistanceDefect α β s t))
    (hconvexSnd : ∀ s ∈ Icc (0 : ℝ) A,
      ConvexOn ℝ (Icc (0 : ℝ) B)
        (fun t ↦ squaredDistanceDefect α β s t))
    (hs₁ : 0 < s₁) (hs₁s₂ : s₁ ≤ s₂) (hs₂A : s₂ ≤ A)
    (ht₁ : 0 < t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂B : t₂ ≤ B) :
    metricComparisonAngle (α s₂) o (β t₂) ≤
      metricComparisonAngle (α s₁) o (β t₁) := by
  have hs₂ : 0 < s₂ := hs₁.trans_le hs₁s₂
  have hs₁A : s₁ ≤ A := hs₁s₂.trans hs₂A
  exact
    (metricComparisonAngle_antitone_snd_of_convex_defect hB hα hβ
      hconvexSnd hs₂ hs₂A ht₁ ht₁t₂ ht₂B).trans
      (metricComparisonAngle_antitone_fst_of_convex_defect hA hα hβ
        hconvexFst hs₁ hs₁s₂ hs₂A ht₁
          (ht₁t₂.trans ht₂B))

end DifferentialGeometry.Toponogov

end

end MetricShortening
