module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.Projection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.LocalRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProjectionFrontier
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace ProductCurve

variable (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ)

section


end

end ProductCurve

variable [SigmaCompactSpace M] [hT2 : T2Space M] [hCompact : CompactSpace M]
    [hNonempty : Nonempty M] [hBoundary : I.Boundaryless]
variable {D : Analysis.TimeInterval.RealTimeInterval} {a b s v : ℝ}

include hT2 hCompact hNonempty hBoundary

omit hCompact hNonempty in
theorem rfs_csf_projected_ramp (B : RicciBackground (I := I) (M := M) D a b)
    (lambda : ℝ) (hlambda : 0 < lambda)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) (hc : c.IsSolutionOn B.family.metric lambda (Icc s v))
    (hi : c.projection.ImmersedOn (I := I) (Icc s v))
    (eta : ℝ) (heta : 0 < eta) (heta_one : eta < 1)
    (hu : ∀ x t, t ∈ Icc s v →
      0 < c.angle B.family.metric lambda x t ∧ c.angle B.family.metric lambda x t ≤ eta) :
    (∀ x t, t ∈ Icc s v →
      0 < c.horizontalSpeedFraction B.family.metric lambda x t ∧
      (c.unitTangent B.family.metric lambda x t).1 =
        c.horizontalSpeedFraction B.family.metric lambda x t •
          c.projection.unitTangent B.family.metric x t ∧
      c.projection.speed B.family.metric x t =
        c.horizontalSpeedFraction B.family.metric lambda x t * c.speed B.family.metric lambda x t ∧
      c.projection.normalVelocityError B.family.metric (Icc s v) x t =
        -(c.angle B.family.metric lambda x t ^ 2) • c.projection.curvatureVector B.family.metric x t ∧
      c.horizontalSpeedFraction B.family.metric lambda x t ^ 2 *
          c.projection.curvature B.family.metric x t ≤ c.curvature B.family.metric lambda x t) ∧
    (∀ t ∈ Icc s v,
      c.projection.areaError B.family.metric (Icc s v) t ≤
        eta ^ 2 / Real.sqrt (1 - eta ^ 2) * c.totalCurvature B.family.metric lambda t) := by
  constructor
  · intro x t ht
    exact ⟨DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.horizontalSpeedFraction_pos c B.family.metric lambda hlambda hi x t ht,
      DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.unitTangent_fst_eq c B.family.metric lambda hlambda hi x t ht,
      DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.projection_speed_eq c B.family.metric lambda hlambda hi x t ht,
      DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.projection_normalVelocityError c B.family.metric lambda hlambda hc hi x t ht,
      DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.horizontalSpeedFraction_sq_mul_projection_curvature_le c B.family.metric
        lambda hlambda hc hi x t ht⟩
  · intro t ht
    have heta_sqrt_pos : 0 < Real.sqrt (1 - eta ^ 2) :=
      Real.sqrt_pos.2 (by nlinarith [heta_one, sq_nonneg eta])
    have hpoint : ∀ x, Real.sqrt (c.projection.normSq B.family.metric
          (c.projection.normalVelocityError B.family.metric (Icc s v)) x t) *
          c.projection.speed B.family.metric x t ≤
        eta ^ 2 / Real.sqrt (1 - eta ^ 2) *
          (c.curvature B.family.metric lambda x t * c.speed B.family.metric lambda x t) := by
      intro x
      have hNVE := DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.projection_normalVelocityError c B.family.metric lambda
        hlambda hc hi x t ht
      have ha2 : 0 ≤ c.angle B.family.metric lambda x t ^ 2 := sq_nonneg _
      have hnorm : c.projection.normSq B.family.metric
          (c.projection.normalVelocityError B.family.metric (Icc s v)) x t =
          (c.angle B.family.metric lambda x t ^ 2) ^ 2 *
            c.projection.curvatureSq B.family.metric x t := by
        dsimp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.normSq, DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.curvatureSq]
        rw [hNVE]
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring
      have hsqrt : Real.sqrt (c.projection.normSq B.family.metric
            (c.projection.normalVelocityError B.family.metric (Icc s v)) x t) =
          c.angle B.family.metric lambda x t ^ 2 *
            c.projection.curvature B.family.metric x t := by
        rw [hnorm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
        rfl
      have hhpos : 0 < c.horizontalSpeedFraction B.family.metric lambda x t :=
        DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.horizontalSpeedFraction_pos c B.family.metric lambda hlambda hi x t ht
      have hpsp : c.projection.speed B.family.metric x t =
          c.horizontalSpeedFraction B.family.metric lambda x t *
            c.speed B.family.metric lambda x t :=
        DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.projection_speed_eq c B.family.metric lambda hlambda hi x t ht
      have h1 : c.projection.curvature B.family.metric x t *
          (c.horizontalSpeedFraction B.family.metric lambda x t *
            c.horizontalSpeedFraction B.family.metric lambda x t) ≤
          c.curvature B.family.metric lambda x t := by
        nlinarith [DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.horizontalSpeedFraction_sq_mul_projection_curvature_le
          c B.family.metric lambda hlambda hc hi x t ht]
      have hAk : c.angle B.family.metric lambda x t ^ 2 *
          c.projection.curvature B.family.metric x t *
          (c.horizontalSpeedFraction B.family.metric lambda x t *
            c.horizontalSpeedFraction B.family.metric lambda x t) ≤
          c.angle B.family.metric lambda x t ^ 2 *
            c.curvature B.family.metric lambda x t := by
        nlinarith [mul_le_mul_of_nonneg_left h1 ha2]
      have heta_sq_nonneg : 0 ≤ eta ^ 2 := sq_nonneg eta
      have hh_ge : Real.sqrt (1 - eta ^ 2) ≤
          c.horizontalSpeedFraction B.family.metric lambda x t := by
        rw [DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.horizontalSpeedFraction]
        refine Real.sqrt_le_sqrt ?_
        have h2 : c.angle B.family.metric lambda x t ^ 2 ≤ eta ^ 2 :=
          by
            nlinarith [mul_self_le_mul_self (hu x t ht).1.le (hu x t ht).2]
        linarith
      have hAh : c.angle B.family.metric lambda x t ^ 2 ≤
          eta ^ 2 / Real.sqrt (1 - eta ^ 2) *
            c.horizontalSpeedFraction B.family.metric lambda x t := by
        have h2 : c.angle B.family.metric lambda x t ^ 2 ≤ eta ^ 2 :=
          by
            nlinarith [mul_self_le_mul_self (hu x t ht).1.le (hu x t ht).2]
        have h3 : 1 ≤ c.horizontalSpeedFraction B.family.metric lambda x t /
            Real.sqrt (1 - eta ^ 2) := (one_le_div heta_sqrt_pos).mpr hh_ge
        have h4 : eta ^ 2 ≤ eta ^ 2 / Real.sqrt (1 - eta ^ 2) *
            c.horizontalSpeedFraction B.family.metric lambda x t := by
          calc eta ^ 2 = eta ^ 2 * 1 := by ring
            _ ≤ eta ^ 2 * (c.horizontalSpeedFraction B.family.metric lambda x t /
                Real.sqrt (1 - eta ^ 2)) := mul_le_mul_of_nonneg_left h3 heta_sq_nonneg
            _ = eta ^ 2 / Real.sqrt (1 - eta ^ 2) *
                c.horizontalSpeedFraction B.family.metric lambda x t := by ring
        linarith
      have hAC : c.angle B.family.metric lambda x t ^ 2 *
          c.curvature B.family.metric lambda x t ≤
          eta ^ 2 / Real.sqrt (1 - eta ^ 2) *
            (c.curvature B.family.metric lambda x t *
              c.horizontalSpeedFraction B.family.metric lambda x t) := by
        have h := mul_le_mul_of_nonneg_right hAh (c.curvature_nonneg B.family.metric lambda x t)
        nlinarith [h]
      have hfin : c.angle B.family.metric lambda x t ^ 2 *
          c.projection.curvature B.family.metric x t *
          c.horizontalSpeedFraction B.family.metric lambda x t ≤
          eta ^ 2 / Real.sqrt (1 - eta ^ 2) * c.curvature B.family.metric lambda x t := by
        refine le_of_mul_le_mul_right ?_ hhpos
        nlinarith [hAk.trans hAC]
      rw [hsqrt, hpsp]
      calc c.angle B.family.metric lambda x t ^ 2 * c.projection.curvature B.family.metric x t *
            (c.horizontalSpeedFraction B.family.metric lambda x t *
              c.speed B.family.metric lambda x t)
          = (c.angle B.family.metric lambda x t ^ 2 *
              c.projection.curvature B.family.metric x t *
              c.horizontalSpeedFraction B.family.metric lambda x t) *
              c.speed B.family.metric lambda x t := by ring
        _ ≤ (eta ^ 2 / Real.sqrt (1 - eta ^ 2) * c.curvature B.family.metric lambda x t) *
              c.speed B.family.metric lambda x t :=
            mul_le_mul_of_nonneg_right hfin (c.speed_nonneg B.family.metric lambda x t)
        _ = eta ^ 2 / Real.sqrt (1 - eta ^ 2) *
              (c.curvature B.family.metric lambda x t *
                c.speed B.family.metric lambda x t) := by ring
    have hint : IntegrableOn (fun x => c.curvature B.family.metric lambda x t *
        c.speed B.family.metric lambda x t) (Ioc (0 : ℝ) 1) volume :=
      (DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.curvature_mul_speed_integrable c B.family.metric lambda hlambda
        hc hi t ht).1
    have hintC : Integrable (fun x => eta ^ 2 / Real.sqrt (1 - eta ^ 2) *
        (c.curvature B.family.metric lambda x t * c.speed B.family.metric lambda x t))
        (volume.restrict (Ioc (0 : ℝ) 1)) := hint.const_mul _
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
        (fun x => Real.sqrt (c.projection.normSq B.family.metric
          (c.projection.normalVelocityError B.family.metric (Icc s v)) x t) *
          c.projection.speed B.family.metric x t) :=
      ae_of_all _ (fun x => mul_nonneg (Real.sqrt_nonneg _)
        (c.projection.speed_nonneg B.family.metric x t))
    have hle := MeasureTheory.integral_mono_of_nonneg hnn hintC (ae_of_all _ hpoint)
    rw [MeasureTheory.integral_const_mul] at hle
    simpa only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.areaError, DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.integral, DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.totalCurvature,
      DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.integral,
      intervalIntegral.integral_of_le zero_le_one] using hle

omit [SigmaCompactSpace M] hCompact hNonempty hBoundary in
theorem rfs_csf_swept_annulus (B : RicciBackground (I := I) (M := M) D a b)
    (hslope : curveShorteningLeastAreaSlope (I := I) (M := M) B)
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hcont : ContinuousOn (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ) (Icc a b))
    (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) :
    DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t ≤ Real.exp (2 * B.B₀ * (t - s)) *
      (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ s +
        ∫ v in s..t, (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v) := by
  have hst : s ≤ t := ht.1
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hS := continuousOn_sweptDensity B γ hγ
  have hS' : ContinuousOn (fun v => (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v)
      (Icc s t) := hS.mono hsub
  have hDini : ∀ v ∈ Ico s t, v ∉ (∅ : Finset ℝ) → ∀ ε > 0, ∃ δ > 0,
      ∀ h ∈ Ioo (0 : ℝ) δ, v + h ≤ t →
        (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ (v + h) -
            DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ v) / h ≤
          -(-(2 * B.B₀)) * DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ v +
            (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v + ε := by
    intro v hv _ ε hε
    obtain ⟨δ, hδpos, hδ⟩ := hslope γ hγ hcont v
      ⟨le_trans hs.1 hv.1, lt_of_lt_of_le hv.2 ht.2⟩ ε hε
    exact ⟨δ, hδpos, fun h hh hb => by
      simpa only [neg_mul, neg_neg] using hδ h hh (le_trans hb ht.2)⟩
  have hmain := Analysis.ODE.area_comparison_ode
    (fun x => DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ x)
    (fun _ : ℝ => -(2 * B.B₀))
    (fun v => (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v)
    s t hst (hcont.mono hsub) continuousOn_const hS' ∅ hDini
  have hInt : (∫ w in s..t, (-(2 * B.B₀) : ℝ)) = -(2 * B.B₀) * (t - s) := by
    rw [intervalIntegral.integral_const]
    ring
  have hIntv : ∀ v : ℝ, (∫ w in s..v, (-(2 * B.B₀) : ℝ)) = -(2 * B.B₀) * (v - s) := by
    intro v
    rw [intervalIntegral.integral_const]
    ring
  have hcongr : (∫ v in s..t, Real.exp (∫ w in s..v, (-(2 * B.B₀) : ℝ)) *
        (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v) =
      ∫ v in s..t, Real.exp (-(2 * B.B₀) * (v - s)) *
        (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v := by
    refine intervalIntegral.integral_congr (fun v _ => ?_)
    rw [hIntv v]
  rw [hInt, hcongr] at hmain
  have hExpMul : ∀ x : ℝ,
      Real.exp (2 * B.B₀ * (t - s)) * (Real.exp (-(2 * B.B₀) * (t - s)) * x) = x := by
    intro x
    rw [← mul_assoc, ← Real.exp_add]
    have hzero : 2 * B.B₀ * (t - s) + -(2 * B.B₀) * (t - s) = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  have hstep1 : DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t ≤
      Real.exp (2 * B.B₀ * (t - s)) *
        (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ s +
          ∫ v in s..t, Real.exp (-(2 * B.B₀) * (v - s)) *
            (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v) := by
    have hpos : 0 < Real.exp (2 * B.B₀ * (t - s)) := Real.exp_pos _
    have h := mul_le_mul_of_nonneg_left hmain hpos.le
    rwa [hExpMul] at h
  have hle1 : ∀ v ∈ Icc s t,
      Real.exp (-(2 * B.B₀) * (v - s)) *
        (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v ≤
        (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v := by
    intro v hv
    have hexp_le : Real.exp (-(2 * B.B₀) * (v - s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hv0 : 0 ≤ v - s := sub_nonneg.mpr hv.1
      nlinarith [B.B₀_nonneg]
    have hnnv := DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.sweptDensity_nonneg (c := DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ) B.family.metric (Icc a b) v
    calc Real.exp (-(2 * B.B₀) * (v - s)) *
          (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v
        ≤ 1 * (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v :=
          mul_le_mul_of_nonneg_right hexp_le hnnv
      _ = (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v := one_mul _
  have hint1 : IntervalIntegrable (fun v => Real.exp (-(2 * B.B₀) * (v - s)) *
      (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v) volume s t :=
    (((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul
        hS')).intervalIntegrable_of_Icc hst
  have hint2 : IntervalIntegrable
      (fun v => (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v) volume s t :=
    hS'.intervalIntegrable_of_Icc hst
  have hfinal : (∫ v in s..t, Real.exp (-(2 * B.B₀) * (v - s)) *
        (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v) ≤
      ∫ v in s..t, (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v :=
    intervalIntegral.integral_mono_on hst hint1 hint2 hle1
  have hstep2 : Real.exp (2 * B.B₀ * (t - s)) *
        (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ s +
          ∫ v in s..t, Real.exp (-(2 * B.B₀) * (v - s)) *
            (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v) ≤
      Real.exp (2 * B.B₀ * (t - s)) *
        (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ s +
          ∫ v in s..t, (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v) := by
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact add_le_add le_rfl hfinal
  exact hstep1.trans hstep2

omit hCompact hNonempty in
theorem rfs_csf_projected_ramp_pointwise (B : RicciBackground (I := I) (M := M) D a b)
    (lambda : ℝ) (hlambda : 0 < lambda)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) (hc : c.IsSolutionOn B.family.metric lambda (Icc s v))
    (hi : c.projection.ImmersedOn (I := I) (Icc s v)) :
    ∀ x t, t ∈ Icc s v →
      0 < c.horizontalSpeedFraction B.family.metric lambda x t ∧
      (c.unitTangent B.family.metric lambda x t).1 =
        c.horizontalSpeedFraction B.family.metric lambda x t •
          c.projection.unitTangent B.family.metric x t ∧
      c.projection.speed B.family.metric x t =
        c.horizontalSpeedFraction B.family.metric lambda x t * c.speed B.family.metric lambda x t ∧
      c.projection.normalVelocityError B.family.metric (Icc s v) x t =
        -(c.angle B.family.metric lambda x t ^ 2) • c.projection.curvatureVector B.family.metric x t ∧
      c.horizontalSpeedFraction B.family.metric lambda x t ^ 2 *
          c.projection.curvature B.family.metric x t ≤ c.curvature B.family.metric lambda x t := by
  intro x t ht
  refine ⟨DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.horizontalSpeedFraction_pos c B.family.metric lambda hlambda hi x t ht,
    DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.unitTangent_fst_eq c B.family.metric lambda hlambda hi x t ht,
    DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.projection_speed_eq c B.family.metric lambda hlambda hi x t ht, ?_, ?_⟩
  · exact DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.projection_normalVelocityError c B.family.metric lambda hlambda hc hi x t ht
  · exact DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.horizontalSpeedFraction_sq_mul_projection_curvature_le c B.family.metric
      lambda hlambda hc hi x t ht

omit hCompact hNonempty in
theorem projected_normalVelocityError_norm (B : RicciBackground (I := I) (M := M) D a b)
    (lambda : ℝ) (hlambda : 0 < lambda)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) (hc : c.IsSolutionOn B.family.metric lambda (Icc s v))
    (hi : c.projection.ImmersedOn (I := I) (Icc s v)) (x t : ℝ) (ht : t ∈ Icc s v) :
    Real.sqrt (c.projection.normSq B.family.metric
      (c.projection.normalVelocityError B.family.metric (Icc s v)) x t) =
        c.angle B.family.metric lambda x t ^ 2 * c.projection.curvature B.family.metric x t := by
  have hz := (rfs_csf_projected_ramp_pointwise B lambda hlambda c hc hi x t ht).2.2.2.1
  have hn : c.projection.normSq B.family.metric
      (c.projection.normalVelocityError B.family.metric (Icc s v)) x t =
        (c.angle B.family.metric lambda x t ^ 2)^2 * c.projection.curvatureSq B.family.metric x t := by
    dsimp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.normSq, DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.curvatureSq]
    rw [hz]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hn, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
  rfl

omit hCompact hNonempty in
theorem projected_areaError_eq (B : RicciBackground (I := I) (M := M) D a b)
    (lambda : ℝ) (hlambda : 0 < lambda)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) (hc : c.IsSolutionOn B.family.metric lambda (Icc s v))
    (hi : c.projection.ImmersedOn (I := I) (Icc s v)) (t : ℝ) (ht : t ∈ Icc s v) :
    c.projection.areaError B.family.metric (Icc s v) t =
      ∫ x in (0 : ℝ)..1, c.angle B.family.metric lambda x t ^ 2 *
        c.projection.curvature B.family.metric x t * c.projection.speed B.family.metric x t := by
  unfold DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.areaError DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.integral
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [projected_normalVelocityError_norm B lambda hlambda c hc hi x t ht]

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
