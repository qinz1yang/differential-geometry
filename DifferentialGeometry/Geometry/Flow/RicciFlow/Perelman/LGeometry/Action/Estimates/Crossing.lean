module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Defs

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter MeasureTheory Set
open scoped _root_.Manifold ContDiff _root_.Topology


universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

theorem two_mul_sqrt_mul_arcLength_le_lLength
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : Real) (gamma : Real → M)
    (gRef : SmoothRiemannianMetric I M)
    (a b c Q : Real)
    (hab : a ≤ b) (hc : 0 ≤ c) (hQ : 0 ≤ Q)
    (hgamma : ContMDiffOn 𝓘(Real, Real) I 1 gamma (Icc a b))
    (hden : IntervalIntegrable (lDensity S T gamma) volume a b)
    (hscalar : ∀ᵐ tau ∂volume.restrict (Icc a b),
      Q ≤ S.scalar (T - tau) (gamma tau))
    (hmetric : ∀ᵐ tau ∂volume.restrict (Icc a b),
      c * gRef.inner (gamma tau)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma tau) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma tau) ≤
        lSpeedSq S T gamma tau) :
    2 * Real.sqrt (a * c * Q) * DifferentialGeometry.Geometry.Comparison.Variation.Curve.arcLength (I := I) gRef gamma a b ≤
      lLength S T gamma a b := by
  let speedRef : Real → Real := fun tau ↦
    Real.sqrt (gRef.inner (gamma tau)
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma tau) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma tau))
  let K : Real := 2 * Real.sqrt (a * c * Q)
  have hrefOn : IntegrableOn speedRef (Icc a b) := by
    simpa only [speedRef, DifferentialGeometry.Geometry.Metric.Defs.lVelocity] using
      DifferentialGeometry.Geometry.Comparison.Variation.Curve.integrableOn_sqrt_gInner_velocity_on_Icc_of_contMDiffOn
        (I := I) gRef hab hgamma
  have href : IntervalIntegrable speedRef volume a b := by
    apply IntegrableOn.intervalIntegrable
    simpa only [uIcc_of_le hab] using hrefOn
  have hmono :
      (∫ tau in a..b, K * speedRef tau) ≤ lLength S T gamma a b := by
    unfold lLength
    refine intervalIntegral.integral_mono_ae_restrict hab (href.const_mul K) hden ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hscalar, hmetric]
      with tau htau hscalarTau hmetricTau
    let v := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma tau
    let q := gRef.inner (gamma tau) v v
    have hq : 0 ≤ q := by
      rcases eq_or_ne v 0 with hv | hv
      · simp only [q, hv, map_zero]
        exact le_rfl
      · exact (gRef.pos (gamma tau) v hv).le
    have hbase : 0 ≤ Q + c * q :=
      add_nonneg hQ (mul_nonneg hc hq)
    have hsum :
        Q + c * q ≤
          S.scalar (T - tau) (gamma tau) + lSpeedSq S T gamma tau := by
      exact add_le_add hscalarTau (by
        simpa only [q, v] using hmetricTau)
    have htime : Real.sqrt a ≤ Real.sqrt tau :=
      Real.sqrt_le_sqrt htau.1
    have hcq : (Real.sqrt c * Real.sqrt q) ^ 2 = c * q := by
      rw [mul_pow, Real.sq_sqrt hc, Real.sq_sqrt hq]
    have hamgm :
        2 * Real.sqrt Q * (Real.sqrt c * Real.sqrt q) ≤ Q + c * q := by
      nlinarith only [sq_nonneg (Real.sqrt Q - Real.sqrt c * Real.sqrt q),
        Real.sq_sqrt hQ, hcq]
    have hroot :
        Real.sqrt (a * c * Q) =
          Real.sqrt a * (Real.sqrt c * Real.sqrt Q) := by
      rw [show a * c * Q = a * (c * Q) by ring,
        Real.sqrt_mul' a (mul_nonneg hc hQ), Real.sqrt_mul hc]
    change K * Real.sqrt q ≤
      Real.sqrt tau *
        (S.scalar (T - tau) (gamma tau) + lSpeedSq S T gamma tau)
    calc
      K * Real.sqrt q =
          Real.sqrt a *
            (2 * Real.sqrt Q * (Real.sqrt c * Real.sqrt q)) := by
        simp only [K, hroot]
        ring
      _ ≤ Real.sqrt a * (Q + c * q) :=
        mul_le_mul_of_nonneg_left hamgm (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt tau * (Q + c * q) :=
        mul_le_mul_of_nonneg_right htime hbase
      _ ≤ Real.sqrt tau *
          (S.scalar (T - tau) (gamma tau) + lSpeedSq S T gamma tau) :=
        mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
  calc
    2 * Real.sqrt (a * c * Q) * DifferentialGeometry.Geometry.Comparison.Variation.Curve.arcLength (I := I) gRef gamma a b =
        ∫ tau in a..b, K * speedRef tau := by
      simp only [K, DifferentialGeometry.Geometry.Comparison.Variation.Curve.arcLength, speedRef, DifferentialGeometry.Geometry.Metric.Defs.lVelocity,
        intervalIntegral.integral_const_mul]
    _ ≤ lLength S T gamma a b := hmono

end DifferentialGeometry.RicciFlow.Perelman
