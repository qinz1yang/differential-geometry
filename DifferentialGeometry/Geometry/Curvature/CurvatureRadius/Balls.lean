module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Basic
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
public import DifferentialGeometry.Geometry.Metric.Scaling

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open Filter Set
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem ofReal_le_curvatureRadius (g : SmoothRiemannianMetric I M) {p : M} {r : ℝ}
    (hr : 0 < r)
    (hP : ∀ q ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g q (-(r ^ 2)⁻¹)) :
    ENNReal.ofReal r ≤ curvatureRadius g p := by
  unfold curvatureRadius
  exact le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le hP le_rfl))

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem curvatureRadius_le_iff {g : SmoothRiemannianMetric I M} {p : M} {a : ℝ≥0∞} :
    curvatureRadius g p ≤ a ↔
      ∀ r : ℝ, 0 < r →
        (∀ q ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g q (-(r ^ 2)⁻¹)) →
          ENNReal.ofReal r ≤ a := by
  unfold curvatureRadius
  simp only [iSup_le_iff]

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem curvatureRadius_le_add_riemannianEDistOf (g : SmoothRiemannianMetric I M) (p q : M) :
    curvatureRadius g p ≤ curvatureRadius g q + riemannianEDistOf (I := I) g p q := by
  refine curvatureRadius_le_iff.mpr fun r hr hP => ?_
  by_cases hle : ENNReal.ofReal r ≤ riemannianEDistOf (I := I) g p q
  · exact hle.trans le_add_self
  · rw [not_le] at hle
    have hd : riemannianEDistOf (I := I) g p q ≠ ⊤ := ne_top_of_lt hle
    have hdeq : riemannianEDistOf (I := I) g p q =
        ENNReal.ofReal (riemannianEDistOf (I := I) g p q).toReal :=
      (ENNReal.ofReal_toReal hd).symm
    have hd0 : 0 ≤ (riemannianEDistOf (I := I) g p q).toReal := ENNReal.toReal_nonneg
    have hdr : (riemannianEDistOf (I := I) g p q).toReal < r := by
      rw [hdeq] at hle
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mp hle
    have hs : 0 < r - (riemannianEDistOf (I := I) g p q).toReal := sub_pos.mpr hdr
    have hP' : ∀ x ∈ riemannianBallOf g q (r - (riemannianEDistOf (I := I) g p q).toReal),
        SectionalBoundedBelowAt g x
          (-((r - (riemannianEDistOf (I := I) g p q).toReal) ^ 2)⁻¹) := by
      intro x hx
      have hxq : riemannianEDistOf (I := I) g q x <
          ENNReal.ofReal (r - (riemannianEDistOf (I := I) g p q).toReal) := hx
      have hxp : x ∈ riemannianBallOf g p r := by
        change riemannianEDistOf (I := I) g p x < ENNReal.ofReal r
        calc riemannianEDistOf (I := I) g p x
            ≤ riemannianEDistOf (I := I) g p q + riemannianEDistOf (I := I) g q x :=
              riemannianEDistOf_triangle g p q x
          _ < riemannianEDistOf (I := I) g p q +
              ENNReal.ofReal (r - (riemannianEDistOf (I := I) g p q).toReal) :=
              ENNReal.add_lt_add_left hd hxq
          _ = ENNReal.ofReal (riemannianEDistOf (I := I) g p q).toReal +
              ENNReal.ofReal (r - (riemannianEDistOf (I := I) g p q).toReal) := by
              rw [ENNReal.ofReal_toReal hd]
          _ = ENNReal.ofReal r := by
              rw [← ENNReal.ofReal_add hd0 hs.le]
              congr 1
              ring
      refine (hP x hxp).mono ?_
      have hpow : (r - (riemannianEDistOf (I := I) g p q).toReal) ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ hs.le (by linarith) 2
      have hinv : (r ^ 2)⁻¹ ≤ ((r - (riemannianEDistOf (I := I) g p q).toReal) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) hpow
      linarith
    have hq := ofReal_le_curvatureRadius g hs hP'
    calc ENNReal.ofReal r
        = ENNReal.ofReal (r - (riemannianEDistOf (I := I) g p q).toReal) +
            ENNReal.ofReal (riemannianEDistOf (I := I) g p q).toReal := by
          rw [← ENNReal.ofReal_add hs.le hd0]
          congr 1
          ring
      _ ≤ curvatureRadius g q + riemannianEDistOf (I := I) g p q := by
          rw [← hdeq]
          exact add_le_add hq le_rfl

end DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

private theorem sectionalBoundedBelowAt_scaled
    {g : SmoothRiemannianMetric I M} {K : ℝ} {x : M}
    (hsec : SectionalBoundedBelowAt g x K) (c : ℝ) (hc : 0 < c) :
    SectionalBoundedBelowAt (scaleMetric c hc g) x (K / c) := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  intro v w
  simp only [scaleMetric_inner, DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale c hc g x v w w v]
  have hcoefficient :
      K / c * (c * g.inner x v v * (c * g.inner x w w) - (c * g.inner x v w) ^ 2) =
        c * (K * (g.inner x v v * g.inner x w w - g.inner x v w ^ 2)) := by
    field_simp [hc.ne']
  rw [hcoefficient]
  exact mul_le_mul_of_nonneg_left (hsec v w) hc.le

private theorem mul_curvatureRadius_le_scaleMetric
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (p : M) :
    ENNReal.ofReal (Real.sqrt c) * curvatureRadius g p ≤
      curvatureRadius (scaleMetric c hc g) p := by
  conv_lhs => rw [curvatureRadius]
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun r => iSup_le fun hr => iSup_le fun hsec => ?_
  have hscaled : ∀ q ∈ riemannianBallOf (scaleMetric c hc g) p (Real.sqrt c * r),
      SectionalBoundedBelowAt (scaleMetric c hc g) q (-((Real.sqrt c * r) ^ 2)⁻¹) := by
    intro q hq
    rw [riemannianBallOf_scaleMetric c hc g p r] at hq
    have h := sectionalBoundedBelowAt_scaled (hsec q hq) c hc
    have hcoefficient : -(r ^ 2)⁻¹ / c = -((Real.sqrt c * r) ^ 2)⁻¹ := by
      rw [mul_pow, Real.sq_sqrt hc.le]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rwa [hcoefficient] at h
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
  exact le_iSup_of_le (Real.sqrt c * r)
    (le_iSup_of_le (mul_pos (Real.sqrt_pos.mpr hc) hr)
      (le_iSup_of_le hscaled le_rfl))

theorem curvatureRadius_scaleMetric
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (p : M) :
    curvatureRadius (scaleMetric c hc g) p =
      ENNReal.ofReal (Real.sqrt c) * curvatureRadius g p := by
  apply le_antisymm ?_ (mul_curvatureRadius_le_scaleMetric g c hc p)
  have hback := mul_curvatureRadius_le_scaleMetric (scaleMetric c hc g)
    c⁻¹ (inv_pos.mpr hc) p
  have hinverse : scaleMetric c⁻¹ (inv_pos.mpr hc) (scaleMetric c hc g) = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [scaleMetric_inner, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  rw [hinverse] at hback
  have hfactors : ENNReal.ofReal (Real.sqrt c) * ENNReal.ofReal (Real.sqrt c⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg c), Real.sqrt_inv,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne', ENNReal.ofReal_one]
  calc
    curvatureRadius (scaleMetric c hc g) p =
        (ENNReal.ofReal (Real.sqrt c) * ENNReal.ofReal (Real.sqrt c⁻¹)) *
          curvatureRadius (scaleMetric c hc g) p := by rw [hfactors, one_mul]
    _ = ENNReal.ofReal (Real.sqrt c) *
        (ENNReal.ofReal (Real.sqrt c⁻¹) * curvatureRadius (scaleMetric c hc g) p) :=
      mul_assoc _ _ _
    _ ≤ ENNReal.ofReal (Real.sqrt c) * curvatureRadius g p :=
      mul_le_mul' le_rfl hback

end DifferentialGeometry.Geometry.Riemannian
