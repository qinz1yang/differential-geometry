module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Analysis.Integration.CurveEnergy

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter MeasureTheory Set
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

noncomputable def lSpeedSq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (gamma : Real -> M)
    (tau : Real) : Real :=
  (S.metric (T - tau)).inner (gamma tau)
    (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma tau) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma tau)

theorem lSpeedSq_nonneg
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (gamma : Real -> M)
    (tau : Real) :
    0 <= lSpeedSq S T gamma tau := by
  unfold lSpeedSq
  by_cases hv : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma tau = 0
  · simp [hv]
  · exact ((S.metric (T - tau)).pos (gamma tau)
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma tau) hv).le

variable [FiniteDimensional Real E]
variable [IsManifold I 1 M]
variable [T2Space M] [SigmaCompactSpace M]

noncomputable def lDensity
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (gamma : Real -> M)
    (tau : Real) : Real :=
  Real.sqrt tau * (S.scalar (T - tau) (gamma tau) + lSpeedSq S T gamma tau)

noncomputable def lLength
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (gamma : Real -> M)
    (a b : Real) : Real :=
  ∫ tau in a..b, lDensity S T gamma tau

omit [T2Space M] [SigmaCompactSpace M] in
@[simp] theorem lLength_self
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (gamma : Real -> M)
    (a : Real) :
    lLength S T gamma a a = 0 := by
  simp [lLength]

omit [T2Space M] [SigmaCompactSpace M] in
theorem lLength_add_adj
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (gamma : Real -> M)
    (a b c : Real)
    (hab : IntervalIntegrable (lDensity S T gamma) volume a b)
    (hbc : IntervalIntegrable (lDensity S T gamma) volume b c) :
    lLength S T gamma a b + lLength S T gamma b c =
      lLength S T gamma a c := by
  simpa [lLength] using intervalIntegral.integral_add_adjacent_intervals hab hbc

omit [T2Space M] [SigmaCompactSpace M] in
theorem lDensity_congr
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T tau : Real)
    {gamma delta : Real -> M} (h : gamma =ᶠ[nhds tau] delta) :
    lDensity S T gamma tau = lDensity S T delta tau := by
  have hval : gamma tau = delta tau := h.self_of_nhds
  have hder := Filter.EventuallyEq.mfderiv_eq
    (I := 𝓘(Real, Real)) (I' := I) h
  simp only [lDensity, lSpeedSq, DifferentialGeometry.Geometry.Metric.Defs.lVelocity]
  rw [hval, hder]
  rfl

omit [T2Space M] [SigmaCompactSpace M] in
theorem lLength_congr
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T a b : Real)
    {gamma delta : Real -> M}
    (h : ∀ tau ∈ uIcc a b, gamma =ᶠ[nhds tau] delta) :
    lLength S T gamma a b = lLength S T delta a b := by
  unfold lLength
  apply intervalIntegral.integral_congr
  intro tau htau
  exact lDensity_congr S T tau (h tau htau)

omit [T2Space M] [SigmaCompactSpace M] in
theorem lSpeedSq_contOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T a b : Real) (gamma : Real -> M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn
      (I := I) (M := M) D (S.family D).metric)
    (hgamma : ContMDiff 𝓘(Real, Real) I 1 gamma)
    (hback : MapsTo (fun tau : Real => T - tau) (uIcc a b) D.carrier) :
    ContinuousOn (lSpeedSq S T gamma) (uIcc a b) := by
  change ContinuousOn (fun s : Real =>
    (S.metric (T - s)).inner (gamma s)
      ((mfderiv 𝓘(Real, Real) I gamma s : Real →L[Real] TangentSpace I (gamma s)) 1)
      ((mfderiv 𝓘(Real, Real) I gamma s : Real →L[Real] TangentSpace I (gamma s)) 1))
    (uIcc a b)
  exact DifferentialGeometry.Analysis.Integration.continuousOn_curveSpeedSq
    (D := D) (g := S.metric) hG hgamma hback

omit [T2Space M] [SigmaCompactSpace M] in
theorem lDensity_contOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T a b : Real) (gamma : Real -> M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn
      (I := I) (M := M) D (S.family D).metric)
    (hR : ContinuousOn (fun q : Real × M => S.scalar q.1 q.2)
      (D.carrier ×ˢ (univ : Set M)))
    (hgamma : ContMDiff 𝓘(Real, Real) I 1 gamma)
    (hback : MapsTo (fun tau : Real => T - tau) (uIcc a b) D.carrier) :
    ContinuousOn (lDensity S T gamma) (uIcc a b) := by
  change ContinuousOn (fun s : Real => Real.sqrt s *
    (S.scalar (T - s) (gamma s) +
      (S.metric (T - s)).inner (gamma s)
        ((mfderiv 𝓘(Real, Real) I gamma s : Real →L[Real] TangentSpace I (gamma s)) 1)
        ((mfderiv 𝓘(Real, Real) I gamma s : Real →L[Real] TangentSpace I (gamma s)) 1)))
    (uIcc a b)
  exact DifferentialGeometry.Analysis.Integration.continuousOn_sqrt_mul_scalar_add_curveSpeedSq
    (D := D) (g := S.metric) (R := fun t y => S.scalar t y)
    hG hR hgamma hback

omit [T2Space M] [SigmaCompactSpace M] in
theorem lDensity_integrable
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T a b : Real) (gamma : Real -> M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn
      (I := I) (M := M) D (S.family D).metric)
    (hR : ContinuousOn (fun q : Real × M => S.scalar q.1 q.2)
      (D.carrier ×ˢ (univ : Set M)))
    (hgamma : ContMDiff 𝓘(Real, Real) I 1 gamma)
    (hback : MapsTo (fun tau : Real => T - tau) (uIcc a b) D.carrier) :
    IntervalIntegrable (lDensity S T gamma) volume a b :=
  (lDensity_contOn S T a b gamma hG hR hgamma hback).intervalIntegrable

end DifferentialGeometry.RicciFlow.Perelman
