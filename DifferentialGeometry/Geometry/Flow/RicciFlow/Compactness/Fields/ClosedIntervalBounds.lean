module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceEstimates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.ClosedIntervalDerivative
public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciPairing

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields

open Set _root_.Bundle
open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Foundations.PointedFlowSeq (I := I)} {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
  {subseq : ℕ → ℕ}

theorem source_metric_inner_hasDerivWithinAt_bound_on_closed_interval
    (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)
    (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    {a b B C Rv Rw : ℝ} (hab : a < b)
    (hcarrier : Icc a b ⊆ X.D.carrier) (hregular : Ioo a b ⊆ X.D.regular)
    (R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (hmetric : ∀ k t, t ∈ Icc a b →
      letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
      letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
      letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
      letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn univ (sourceMetricRestriction Φ R k)
        (sourceMetric Φ k t) B)
    (hShiT : ∀ k,
      letI : TopologicalSpace (X.term (subseq k)).M := (X.term (subseq k)).topology
      letI : ChartedSpace H (X.term (subseq k)).M := (X.term (subseq k)).charted
      letI : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
      letI : IsManifold I ∞ (X.term (subseq k)).M := (X.term (subseq k)).smooth
      letI : SigmaCompactSpace (X.term (subseq k)).M := (X.term (subseq k)).sigmaCompact
      Bounds.Ricci.MovingShiBoundOn (Φ.target k) a b
        (fun _ t => (X.term (subseq k)).S.metric t) 0 C)
    (k : ℕ) :
    letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
    letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
    letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
    letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
    letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSigmaOf Φ k (hsrc k)
    ∀ t, t ∈ Icc a b → ∀ x : Foundations.SourceDomain Φ k, ∀ v w : TangentSpace I x,
      Real.sqrt ((sourceMetricRestriction Φ R k).inner x v v) ≤ Rv →
      Real.sqrt ((sourceMetricRestriction Φ R k).inner x w w) ≤ Rw →
      HasDerivWithinAt (fun s => (sourceMetric Φ k s).inner x v w)
        (-2 * (Solutions.sourceFlow Φ k).ricciAt t x (vec2 v w)) (Icc a b) t ∧
      ‖-2 * (Solutions.sourceFlow Φ k).ricciAt t x (vec2 v w)‖ ≤
        2 * C * B * (Rv * Rw) := by
  let : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
  let : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
  let : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
  let : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
  let : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSigmaOf Φ k (hsrc k)
  intro t ht x v w hv hw
  have hS := Solutions.isSolutionOn_sourceFlow Φ k (hsrc k) (htgt k)
  have hEq := hmetric k t ht
  have hShi := sourceShi Φ hsrc htgt a b 0 C hShiT k 0 (le_refl 0) 0 t ht x (mem_univ x)
  constructor
  · exact metric_inner_hasDerivWithinAt_on_closed_interval
      (Solutions.sourceFlow Φ k) hS hab hcarrier hregular ht x v w
  · have h := abs_ricci_pairing_le_of_metric_le (I := I)
      ((Solutions.sourceFlow Φ k).metric t) (sourceMetricRestriction Φ R k)
      x v w (zero_le_one.trans hEq.1) (fun u => (hEq.2 x (mem_univ x) u).2) hShi hv hw
    have h' : |(Solutions.sourceFlow Φ k).ricciAt t x (vec2 v w)| ≤
        C * B * (Rv * Rw) := by
      simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt] using h
    rw [Real.norm_eq_abs, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    calc
      2 * |(Solutions.sourceFlow Φ k).ricciAt t x (vec2 v w)| ≤
          2 * (C * B * (Rv * Rw)) := mul_le_mul_of_nonneg_left h' (by norm_num)
      _ = 2 * C * B * (Rv * Rw) := by ring

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields
