module

public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.CompleteMetricExists

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
private theorem mfderiv_real_comp {φ : ℝ → ℝ} {c : ℝ} {f : M → ℝ} {x : M}
    (hφ : HasDerivAt φ c (f x)) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (v : TangentSpace I x) :
    (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun y : M => φ (f y)) x v)
      = c * (show ℝ from mfderiv I 𝓘(ℝ, ℝ) f x v) := by
  have hmf : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y : M => φ (f y)) x
      (c • (mfderiv I 𝓘(ℝ, ℝ) f x : TangentSpace I x →L[ℝ] ℝ)) := by
    refine ((hφ.hasFDerivAt.hasMFDerivAt).comp x hf.hasMFDerivAt).congr_mfderiv ?_
    ext w
    change (show ℝ from mfderiv I 𝓘(ℝ, ℝ) f x w) * c =
      c * (show ℝ from mfderiv I 𝓘(ℝ, ℝ) f x w)
    exact mul_comm _ _
  exact DFunLike.congr_fun hmf.mfderiv v

variable (g : SmoothRiemannianMetric I M)

private def invRootScalar (η : ℝ) : M → ℝ :=
  fun y => 2 / η * (Real.sqrt (metricScalarAt (I := I) g y))⁻¹

omit [SigmaCompactSpace M] in
private theorem contMDiff_invRootScalar {η : ℝ}
    (hpos : ∀ y : M, 0 < metricScalarAt (I := I) g y) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (invRootScalar (I := I) g η) := by
  intro z
  have hz : metricScalarAt (I := I) g z ≠ 0 := (hpos z).ne'
  have hsz : Real.sqrt (metricScalarAt (I := I) g z) ≠ 0 :=
    (Real.sqrt_pos.mpr (hpos z)).ne'
  have h1 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => 2 / η * (Real.sqrt r)⁻¹)
      (metricScalarAt (I := I) g z) :=
    contDiffAt_const.mul ((Real.contDiffAt_sqrt hz).inv hsz)
  exact h1.comp_contMDiffAt (x := z) ((metricScalar_smooth (I := I) g) z)

omit [SigmaCompactSpace M] in
private theorem mfderiv_invRootScalar_sq_le {η : ℝ} (hη : 0 < η)
    (hpos : ∀ y : M, 0 < metricScalarAt (I := I) g y)
    (hgrad : ∀ (y : M) (w : TangentSpace I y),
      |(show ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun z : M => metricScalarAt (I := I) g z) y w)| ≤
        η * metricScalarAt (I := I) g y * Real.sqrt (metricScalarAt (I := I) g y) *
          Real.sqrt (g.inner y w w))
    (x : M) (v : TangentSpace I x) :
    (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (invRootScalar (I := I) g η) x v) *
        (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (invRootScalar (I := I) g η) x v) ≤
      g.inner x v v := by
  have hRx : 0 < metricScalarAt (I := I) g x := hpos x
  have hsx : 0 < Real.sqrt (metricScalarAt (I := I) g x) := Real.sqrt_pos.mpr hRx
  have hRne : metricScalarAt (I := I) g x ≠ 0 := hRx.ne'
  have hsne : Real.sqrt (metricScalarAt (I := I) g x) ≠ 0 := hsx.ne'
  have hηne : η ≠ 0 := hη.ne'
  have hsq : Real.sqrt (metricScalarAt (I := I) g x) ^ 2 = metricScalarAt (I := I) g x :=
    Real.sq_sqrt hRx.le
  have hconst : 2 / η * (-(1 / (2 * Real.sqrt (metricScalarAt (I := I) g x))) /
      Real.sqrt (metricScalarAt (I := I) g x) ^ 2) =
      -(1 / (η * (metricScalarAt (I := I) g x *
        Real.sqrt (metricScalarAt (I := I) g x)))) := by
    rw [hsq]
    field_simp
  have hderiv : HasDerivAt (fun r : ℝ => 2 / η * (Real.sqrt r)⁻¹)
      (-(1 / (η * (metricScalarAt (I := I) g x *
        Real.sqrt (metricScalarAt (I := I) g x)))))
      (metricScalarAt (I := I) g x) :=
    (((Real.hasDerivAt_sqrt hRne).inv hsne).const_mul (2 / η)).congr_deriv hconst
  have hRdiff : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun z : M => metricScalarAt (I := I) g z) x :=
    ((metricScalar_smooth (I := I) g) x).mdifferentiableAt (by decide)
  have hval : (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (invRootScalar (I := I) g η) x v) =
      -(1 / (η * (metricScalarAt (I := I) g x *
          Real.sqrt (metricScalarAt (I := I) g x)))) *
        (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun z : M => metricScalarAt (I := I) g z) x v) :=
    mfderiv_real_comp (I := I) hderiv hRdiff v
  have hpositive : 0 < η * (metricScalarAt (I := I) g x *
      Real.sqrt (metricScalarAt (I := I) g x)) := by positivity
  have habs : |(show ℝ from mfderiv I 𝓘(ℝ, ℝ) (invRootScalar (I := I) g η) x v)| ≤
      Real.sqrt (g.inner x v v) := by
    rw [hval, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 1 /
      (η * (metricScalarAt (I := I) g x * Real.sqrt (metricScalarAt (I := I) g x)))),
      div_mul_eq_mul_div, one_mul, div_le_iff₀ hpositive]
    calc |(show ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun z : M => metricScalarAt (I := I) g z) x v)|
        ≤ η * metricScalarAt (I := I) g x *
            Real.sqrt (metricScalarAt (I := I) g x) * Real.sqrt (g.inner x v v) :=
          hgrad x v
      _ = Real.sqrt (g.inner x v v) * (η * (metricScalarAt (I := I) g x *
            Real.sqrt (metricScalarAt (I := I) g x))) := by ring
  have hgnn : 0 ≤ g.inner x v v := DifferentialGeometry.metric_inner_self_nonneg (I := I) g x v
  have hstep := mul_self_le_mul_self (abs_nonneg
    (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (invRootScalar (I := I) g η) x v)) habs
  rwa [abs_mul_abs_self, Real.mul_self_sqrt hgnn] at hstep

omit [SigmaCompactSpace M] in
theorem scalar_spatial_scale_comparison {η : ℝ} (hη : 0 < η)
    (hpos : ∀ x : M, 0 < metricScalarAt (I := I) g x)
    (hgrad : ∀ (x : M) (v : TangentSpace I x),
      |(show ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun y : M => metricScalarAt (I := I) g y) x v)| ≤
        η * metricScalarAt (I := I) g x * Real.sqrt (metricScalarAt (I := I) g x) *
          Real.sqrt (g.inner x v v)) :
    ∀ x y : M, riemannianEDistOf (I := I) g x y ≤
        ENNReal.ofReal (η⁻¹ / Real.sqrt (metricScalarAt (I := I) g x)) →
      4 / 9 * metricScalarAt (I := I) g x ≤ metricScalarAt (I := I) g y ∧
        metricScalarAt (I := I) g y ≤ 4 * metricScalarAt (I := I) g x := by
  intro x y hxy
  have hax : 0 < Real.sqrt (metricScalarAt (I := I) g x) :=
    Real.sqrt_pos.mpr (hpos x)
  have hby : 0 < Real.sqrt (metricScalarAt (I := I) g y) :=
    Real.sqrt_pos.mpr (hpos y)
  have hηne : η ≠ 0 := hη.ne'
  have hane : Real.sqrt (metricScalarAt (I := I) g x) ≠ 0 := hax.ne'
  have hbne : Real.sqrt (metricScalarAt (I := I) g y) ≠ 0 := hby.ne'
  have hlip := DifferentialGeometry.ofReal_abs_sub_le_riemannianEDistOf (I := I) g
    (invRootScalar (I := I) g η) (contMDiff_invRootScalar (I := I) g hpos)
    (fun z w => mfderiv_invRootScalar_sq_le (I := I) g hη hpos hgrad z w) x y
  have hnn : 0 ≤ η⁻¹ / Real.sqrt (metricScalarAt (I := I) g x) :=
    div_nonneg (inv_nonneg.mpr hη.le) (Real.sqrt_nonneg _)
  have hbound : |invRootScalar (I := I) g η x - invRootScalar (I := I) g η y| ≤
      η⁻¹ / Real.sqrt (metricScalarAt (I := I) g x) :=
    (ENNReal.ofReal_le_ofReal_iff hnn).mp (hlip.trans hxy)
  have hlow := (abs_le.mp hbound).1
  have hhigh := (abs_le.mp hbound).2
  simp only [invRootScalar] at hlow hhigh
  have hcancel1 : η * (2 / η * (Real.sqrt (metricScalarAt (I := I) g x))⁻¹ -
      2 / η * (Real.sqrt (metricScalarAt (I := I) g y))⁻¹) =
      2 * (Real.sqrt (metricScalarAt (I := I) g x))⁻¹ -
        2 * (Real.sqrt (metricScalarAt (I := I) g y))⁻¹ := by
    field_simp
  have hcancel2 : η * (η⁻¹ / Real.sqrt (metricScalarAt (I := I) g x)) =
      (Real.sqrt (metricScalarAt (I := I) g x))⁻¹ := by
    field_simp
  have h1 : (Real.sqrt (metricScalarAt (I := I) g x))⁻¹ ≤
      2 * (Real.sqrt (metricScalarAt (I := I) g y))⁻¹ := by
    have hm := mul_le_mul_of_nonneg_left hhigh hη.le
    rw [hcancel1, hcancel2] at hm
    linarith only [hm]
  have h2 : 2 * (Real.sqrt (metricScalarAt (I := I) g y))⁻¹ ≤
      3 * (Real.sqrt (metricScalarAt (I := I) g x))⁻¹ := by
    have hm := mul_le_mul_of_nonneg_left hlow hη.le
    rw [hcancel1, mul_neg, hcancel2] at hm
    linarith only [hm]
  have hprod : 0 < Real.sqrt (metricScalarAt (I := I) g x) *
      Real.sqrt (metricScalarAt (I := I) g y) := mul_pos hax hby
  have hyle : Real.sqrt (metricScalarAt (I := I) g y) ≤
      2 * Real.sqrt (metricScalarAt (I := I) g x) := by
    have hm := mul_le_mul_of_nonneg_right h1 hprod.le
    calc Real.sqrt (metricScalarAt (I := I) g y)
        = (Real.sqrt (metricScalarAt (I := I) g x))⁻¹ *
            (Real.sqrt (metricScalarAt (I := I) g x) *
              Real.sqrt (metricScalarAt (I := I) g y)) := by field_simp
      _ ≤ 2 * (Real.sqrt (metricScalarAt (I := I) g y))⁻¹ *
            (Real.sqrt (metricScalarAt (I := I) g x) *
              Real.sqrt (metricScalarAt (I := I) g y)) := hm
      _ = 2 * Real.sqrt (metricScalarAt (I := I) g x) := by field_simp
  have hyge : 2 * Real.sqrt (metricScalarAt (I := I) g x) ≤
      3 * Real.sqrt (metricScalarAt (I := I) g y) := by
    have hm := mul_le_mul_of_nonneg_right h2 hprod.le
    calc 2 * Real.sqrt (metricScalarAt (I := I) g x)
        = 2 * (Real.sqrt (metricScalarAt (I := I) g y))⁻¹ *
            (Real.sqrt (metricScalarAt (I := I) g x) *
              Real.sqrt (metricScalarAt (I := I) g y)) := by field_simp
      _ ≤ 3 * (Real.sqrt (metricScalarAt (I := I) g x))⁻¹ *
            (Real.sqrt (metricScalarAt (I := I) g x) *
              Real.sqrt (metricScalarAt (I := I) g y)) := hm
      _ = 3 * Real.sqrt (metricScalarAt (I := I) g y) := by field_simp
  have hxsq : Real.sqrt (metricScalarAt (I := I) g x) *
      Real.sqrt (metricScalarAt (I := I) g x) = metricScalarAt (I := I) g x :=
    Real.mul_self_sqrt (hpos x).le
  have hysq : Real.sqrt (metricScalarAt (I := I) g y) *
      Real.sqrt (metricScalarAt (I := I) g y) = metricScalarAt (I := I) g y :=
    Real.mul_self_sqrt (hpos y).le
  constructor
  · nlinarith only [hyge, hax, hby, hxsq, hysq]
  · nlinarith only [hyle, hax, hby, hxsq, hysq]

end DifferentialGeometry.Geometry
