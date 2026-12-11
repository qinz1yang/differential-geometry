module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.KineticConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.ScalarConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Chart.KineticEnergy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Compactness.Scalar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Defs
public import DifferentialGeometry.Geometry.Metric.CurveEnergy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Defs

public section

section

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman

open Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

theorem continuousOn_lDensity
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : ℝ) (gamma : ℝ → M) {s : Set ℝ}
    (hs : IsOpen s) (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D (S.family D).metric)
    (hR : ContinuousOn (fun q : ℝ × M => S.scalar q.1 q.2) (D.carrier ×ˢ univ))
    (hgamma : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma s)
    (hback : MapsTo (fun tau : ℝ => T - tau) s D.carrier) :
    ContinuousOn (lDensity S T gamma) s := by
  let g : ℝ → SmoothRiemannianMetric I M := fun tau => S.metric (T - tau)
  let R : ℝ → M → ℝ := fun tau x => S.scalar (T - tau) x
  have hquad0 : Continuous (metricTimeBundleQuad S.metric D.carrier) :=
    DifferentialGeometry.Geometry.Metric.Family.metricTimeBundleQuad_cont_of_metricFamilySmoothOn S.metric hG
      (K := D.carrier) Subset.rfl
  have hquad : Continuous (metricTimeBundleQuad g s) := by
    let timeLift : s → {t : ℝ // t ∈ D.carrier} :=
      fun tau => ⟨T - tau.1, hback tau.2⟩
    let input : s × TangentBundle I M →
        {t : ℝ // t ∈ D.carrier} × TangentBundle I M :=
      fun q => (timeLift q.1, q.2)
    have htime : Continuous timeLift :=
      (continuous_const.sub continuous_subtype_val).subtype_mk _
    have hinput : Continuous input := (htime.comp continuous_fst).prodMk continuous_snd
    convert hquad0.comp hinput using 1
    funext q
    rfl
  have hR' : ContinuousOn (fun q : ℝ × M => R q.1 q.2) (s ×ˢ univ) := by
    have hpair : ContinuousOn (fun q : ℝ × M => (T - q.1, q.2)) (s ×ˢ univ) :=
      ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
    have hmaps : MapsTo (fun q : ℝ × M => (T - q.1, q.2)) (s ×ˢ univ)
        (D.carrier ×ˢ univ) := fun q hq => ⟨hback hq.1, mem_univ _⟩
    simpa only [R, Function.comp_def] using hR.comp hpair hmaps
  have h := DifferentialGeometry.Geometry.Metric.continuousOn_mul_scalar_add_speedSq_of_isOpen
    (g := g) (R := R) (γ := gamma) (s := s) hs hquad hR' hgamma
    (w := Real.sqrt) (hw := Real.continuous_sqrt.continuousOn)
  change ContinuousOn (fun t => Real.sqrt t *
    (S.scalar (T - t) (gamma t) +
      (S.metric (T - t)).inner (gamma t)
        (mfderiv 𝓘(ℝ, ℝ) I gamma t 1) (mfderiv 𝓘(ℝ, ℝ) I gamma t 1))) s
  exact h

theorem aestronglyMeasurable_lDensity
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T a b : ℝ) (gamma : ℝ → M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D (S.family D).metric)
    (hR : ContinuousOn (fun q : ℝ × M => S.scalar q.1 q.2) (D.carrier ×ˢ univ))
    (hgamma : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma (Ioo a b))
    (hback : MapsTo (fun tau : ℝ => T - tau) (Ioo a b) D.carrier) :
    AEStronglyMeasurable (lDensity S T gamma) (volume.restrict (Ioc a b)) := by
  rw [← restrict_Ioo_eq_restrict_Ioc]
  exact (continuousOn_lDensity S T gamma isOpen_Ioo hG hR hgamma hback).aestronglyMeasurable
    measurableSet_Ioo

end DifferentialGeometry.RicciFlow.Perelman

end

end

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action

open Filter MeasureTheory Set
open scoped _root_.Manifold ContDiff _root_.Topology

open DifferentialGeometry.RicciFlow.Perelman (lDensity lLength lSpeedSq)
open DifferentialGeometry.Geometry.Metric.Defs (lVelocity)

universe u uE uH

section AlmostEverywhere

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps.tendsto_lLength_map_of_tendsto_ae
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) X.D}
    {subseq : Nat → Nat}
    (Phi : Compactness.Foundations.PointedCGHMaps (I := I) X (L.atTime 0) subseq)
    (T a b : Real) (alpha : Real → L.M) :
    let scalarSeq : Nat → Real → Real := fun k s =>
      let : TopologicalSpace (X.term (subseq k)).M :=
        (X.term (subseq k)).topology
      let : ChartedSpace H (X.term (subseq k)).M :=
        (X.term (subseq k)).charted
      let : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
      let : IsManifold I ∞ (X.term (subseq k)).M :=
        (X.term (subseq k)).smooth
      let : SigmaCompactSpace (X.term (subseq k)).M :=
        (X.term (subseq k)).sigmaCompact
      (X.term (subseq k)).S.scalar (T - s) (Phi.map k (alpha s))
    let kineticSeq : Nat → Real → Real := fun k s =>
      let : TopologicalSpace (X.term (subseq k)).M :=
        (X.term (subseq k)).topology
      let : ChartedSpace H (X.term (subseq k)).M :=
        (X.term (subseq k)).charted
      let : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
      let : IsManifold I ∞ (X.term (subseq k)).M :=
        (X.term (subseq k)).smooth
      let : SigmaCompactSpace (X.term (subseq k)).M :=
        (X.term (subseq k)).sigmaCompact
      ((X.term (subseq k)).S.metric (T - s)).inner
        (Phi.map k (alpha s))
        (lVelocity (I := I) (fun r => Phi.map k (alpha r)) s)
        (lVelocity (I := I) (fun r => Phi.map k (alpha r)) s)
    let scalarLim : Real → Real := fun s =>
      let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      let : T2Space L.M := L.t2
      let : IsManifold I ∞ L.M := L.smooth
      let : SigmaCompactSpace L.M := L.sigmaCompact
      L.S.scalar (T - s) (alpha s)
    let kineticLim : Real → Real := fun s =>
      let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      let : T2Space L.M := L.t2
      let : IsManifold I ∞ L.M := L.smooth
      let : SigmaCompactSpace L.M := L.sigmaCompact
      (L.S.metric (T - s)).inner (alpha s)
        (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s)
    let densitySeq : Nat → Real → Real := fun k s =>
      Real.sqrt s * (scalarSeq k s + kineticSeq k s)
    (∀ᵐ s ∂volume.restrict (uIoc a b),
      Tendsto (fun k => scalarSeq k s) atTop (𝓝 (scalarLim s))) →
      (∀ᵐ s ∂volume.restrict (uIoc a b),
      Tendsto (fun k => kineticSeq k s) atTop (𝓝 (kineticLim s))) →
        (∀ᶠ k in atTop, AEStronglyMeasurable (densitySeq k)
          (volume.restrict (uIoc a b))) →
          (∃ bound : Real → Real, Integrable bound (volume.restrict (uIoc a b)) ∧
            ∀ᶠ k in atTop, ∀ᵐ s ∂volume.restrict (uIoc a b),
              ‖densitySeq k s‖ ≤ bound s) →
            Tendsto
              (fun k =>
                let : TopologicalSpace (X.term (subseq k)).M :=
                  (X.term (subseq k)).topology
                let : ChartedSpace H (X.term (subseq k)).M :=
                  (X.term (subseq k)).charted
                let : T2Space (X.term (subseq k)).M :=
                  (X.term (subseq k)).t2
                let : IsManifold I ∞ (X.term (subseq k)).M :=
                  (X.term (subseq k)).smooth
                let : SigmaCompactSpace (X.term (subseq k)).M :=
                  (X.term (subseq k)).sigmaCompact
                lLength (I := I) (X.term (subseq k)).S T
                  (fun r => Phi.map k (alpha r)) a b)
              atTop
              (𝓝 <|
                let : TopologicalSpace L.M := L.topology
                let : ChartedSpace H L.M := L.charted
                let : T2Space L.M := L.t2
                let : IsManifold I ∞ L.M := L.smooth
                let : SigmaCompactSpace L.M := L.sigmaCompact
                lLength (I := I) L.S T alpha a b) := by
  let scalarSeq : Nat → Real → Real := fun k s =>
    let : TopologicalSpace (X.term (subseq k)).M :=
      (X.term (subseq k)).topology
    let : ChartedSpace H (X.term (subseq k)).M :=
      (X.term (subseq k)).charted
    let : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
    let : IsManifold I ∞ (X.term (subseq k)).M :=
      (X.term (subseq k)).smooth
    let : SigmaCompactSpace (X.term (subseq k)).M :=
      (X.term (subseq k)).sigmaCompact
    (X.term (subseq k)).S.scalar (T - s) (Phi.map k (alpha s))
  let kineticSeq : Nat → Real → Real := fun k s =>
    let : TopologicalSpace (X.term (subseq k)).M :=
      (X.term (subseq k)).topology
    let : ChartedSpace H (X.term (subseq k)).M :=
      (X.term (subseq k)).charted
    let : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
    let : IsManifold I ∞ (X.term (subseq k)).M :=
      (X.term (subseq k)).smooth
    let : SigmaCompactSpace (X.term (subseq k)).M :=
      (X.term (subseq k)).sigmaCompact
    ((X.term (subseq k)).S.metric (T - s)).inner
      (Phi.map k (alpha s))
      (lVelocity (I := I) (fun r => Phi.map k (alpha r)) s)
      (lVelocity (I := I) (fun r => Phi.map k (alpha r)) s)
  let scalarLim : Real → Real := fun s =>
    let : TopologicalSpace L.M := L.topology
    let : ChartedSpace H L.M := L.charted
    let : T2Space L.M := L.t2
    let : IsManifold I ∞ L.M := L.smooth
    let : SigmaCompactSpace L.M := L.sigmaCompact
    L.S.scalar (T - s) (alpha s)
  let kineticLim : Real → Real := fun s =>
    let : TopologicalSpace L.M := L.topology
    let : ChartedSpace H L.M := L.charted
    let : T2Space L.M := L.t2
    let : IsManifold I ∞ L.M := L.smooth
    let : SigmaCompactSpace L.M := L.sigmaCompact
    (L.S.metric (T - s)).inner (alpha s)
      (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s)
  let densitySeq : Nat → Real → Real := fun k s =>
    Real.sqrt s * (scalarSeq k s + kineticSeq k s)
  let densityLim : Real → Real := fun s =>
    Real.sqrt s * (scalarLim s + kineticLim s)
  let actionSeq : Nat → Real := fun k =>
    let : TopologicalSpace (X.term (subseq k)).M :=
      (X.term (subseq k)).topology
    let : ChartedSpace H (X.term (subseq k)).M :=
      (X.term (subseq k)).charted
    let : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
    let : IsManifold I ∞ (X.term (subseq k)).M :=
      (X.term (subseq k)).smooth
    let : SigmaCompactSpace (X.term (subseq k)).M :=
      (X.term (subseq k)).sigmaCompact
    lLength (I := I) (X.term (subseq k)).S T
      (fun r => Phi.map k (alpha r)) a b
  let actionLim : Real :=
    let : TopologicalSpace L.M := L.topology
    let : ChartedSpace H L.M := L.charted
    let : T2Space L.M := L.t2
    let : IsManifold I ∞ L.M := L.smooth
    let : SigmaCompactSpace L.M := L.sigmaCompact
    lLength (I := I) L.S T alpha a b
  change (∀ᵐ s ∂volume.restrict (uIoc a b),
      Tendsto (fun k => scalarSeq k s) atTop (𝓝 (scalarLim s))) →
    (∀ᵐ s ∂volume.restrict (uIoc a b),
      Tendsto (fun k => kineticSeq k s) atTop (𝓝 (kineticLim s))) →
      (∀ᶠ k in atTop, AEStronglyMeasurable (densitySeq k)
        (volume.restrict (uIoc a b))) →
        (∃ bound : Real → Real, Integrable bound (volume.restrict (uIoc a b)) ∧
          ∀ᶠ k in atTop, ∀ᵐ s ∂volume.restrict (uIoc a b),
            ‖densitySeq k s‖ ≤ bound s) →
          Tendsto actionSeq atTop (𝓝 actionLim)
  intro hScalar hKinetic hmeas hbound
  let mu : Measure Real := volume.restrict (uIoc a b)
  have hlim : ∀ᵐ s ∂mu,
      Tendsto (fun k => densitySeq k s) atTop (𝓝 (densityLim s)) := by
    filter_upwards [hScalar, hKinetic] with s hR hQ
    exact tendsto_const_nhds.mul (hR.add hQ)
  obtain ⟨bound, hboundInt, hbound⟩ := hbound
  have hint := tendsto_integral_filter_of_dominated_convergence
    (μ := mu) bound hmeas hbound hboundInt hlim
  simpa only [actionSeq, actionLim, lLength,
    intervalIntegral.intervalIntegral_eq_integral_uIoc, densitySeq, densityLim,
    scalarSeq, scalarLim, kineticSeq, kineticLim, lDensity, lSpeedSq, mu]
    using hint.const_smul (if a ≤ b then (1 : ℝ) else -1)

end AlmostEverywhere

section Geometric

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}

open DifferentialGeometry.Geometry.Metric.SolutionBasic (SolutionFamily)
open DifferentialGeometry.RicciFlow.Perelman (lSpeedSq_contOn aestronglyMeasurable_lDensity)
open DifferentialGeometry.Geometry.Curvature (metricScalarAt)

variable [I.Boundaryless]

private theorem density_ae_bound
    {rSeq qSeq : Nat → Real → Real} {rLim qLim : Real → Real}
    {a b : Real}
    (hr : TendstoUniformlyOn rSeq rLim atTop (Icc a b))
    (hq : TendstoUniformlyOn qSeq qLim atTop (Icc a b))
    (hrc : ContinuousOn rLim (Icc a b))
    (hqc : ContinuousOn qLim (Icc a b)) :
    ∃ C : Real, ∀ᶠ k in atTop,
      ∀ᵐ s ∂volume.restrict (Ioc a b),
        ‖Real.sqrt s * (rSeq k s + qSeq k s)‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (hrc.add hqc).norm
  obtain ⟨Cs, hCs⟩ := isCompact_Icc.bddAbove_image
    Real.continuous_sqrt.norm.continuousOn
  have hseq := Analysis.Calculus.MapConvergence.TendstoUniformlyOn.eventually_norm_le (hr.add hq)
    (fun s hs => hC ⟨s, hs, rfl⟩)
  refine ⟨max Cs 0 * (C + 1), ?_⟩
  filter_upwards [hseq] with k hk
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hsIcc : s ∈ Icc a b := ⟨hs.1.le, hs.2⟩
  rw [norm_mul]
  exact mul_le_mul ((hCs ⟨s, hsIcc, rfl⟩).trans (le_max_left _ _))
    (hk s hsIcc) (norm_nonneg _) (le_max_right _ _)

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData.tendsto_lLength_map
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) X.D}
    {subseq : Nat → Nat}
    (Phi : Compactness.Foundations.PointedCGHMaps (I := I) X (L.atTime 0) subseq)
    (R : let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
      let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
      let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
      SmoothRiemannianMetric I (L.atTime 0).M)
    (bf : Compactness.Fields.BumpFamily (I := I) Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (beta psi : Real) (cLow : Real) (hcLow : 0 < cLow)
    (hbound : let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
        let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
        let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
      ∀ (k : Nat) (t : Real), t ∈ Icc beta psi →
        ∀ (y : Compactness.Foundations.SourceDomain (I := I) Phi k)
          (v : let : TopologicalSpace (Compactness.Foundations.SourceDomain (I := I) Phi k) :=
              Compactness.Foundations.sourceDomTop (I := I) Phi k
            let : ChartedSpace H (Compactness.Foundations.SourceDomain (I := I) Phi k) :=
              Compactness.Foundations.sourceDomCharted (I := I) Phi k
            TangentSpace I y),
          cLow * R.inner (y : (L.atTime 0).M) v v ≤
            let : TopologicalSpace (Compactness.Foundations.SourceDomain (I := I) Phi k) :=
              Compactness.Foundations.sourceDomTop (I := I) Phi k
            let : ChartedSpace H (Compactness.Foundations.SourceDomain (I := I) Phi k) :=
              Compactness.Foundations.sourceDomCharted (I := I) Phi k
            let : IsManifold I ∞ (Compactness.Foundations.SourceDomain (I := I) Phi k) :=
              Compactness.Foundations.sourceDomSmooth (I := I) Phi k
            (Compactness.Fields.sourceMetric (I := I) Phi k t).inner y v v)
    (hcovTail : let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
        let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
        let : T2Space (L.atTime 0).M := (L.atTime 0).t2
        let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
        let : SigmaCompactSpace (L.atTime 0).M := (L.atTime 0).sigmaCompact
      ∀ q : Nat, q ≤ 2 → ∃ C : Real, ∀ (k : Nat) (t : Real), t ∈ Icc beta psi →
        ∀ z : (L.atTime 0).M, z ∈ bf.grow k →
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
            (Compactness.Fields.gSeqExt (I := I) Phi R bf hsrc k t) R z ≤ C)
    (co : Compactness.Fields.FlowMetricConvergenceData (I := I) Phi R bf hsrc beta psi)
    (htime : Icc beta psi ⊆ X.D.carrier)
    (hLmetric : let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
        let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
        let : T2Space (L.atTime 0).M := (L.atTime 0).t2
        let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
        let : SigmaCompactSpace (L.atTime 0).M := (L.atTime 0).sigmaCompact
        let : TopologicalSpace L.M := L.topology
        let : ChartedSpace H L.M := L.charted
        let : T2Space L.M := L.t2
        let : IsManifold I ∞ L.M := L.smooth
        let : SigmaCompactSpace L.M := L.sigmaCompact
      ∀ t ∈ Icc beta psi, L.S.metric t = co.gInf t)
    (T a b : Real) (alpha : Real → (L.atTime 0).M)
    (halpha : let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
      let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
      let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
      ContMDiff 𝓘(Real, Real) I 1 alpha)
    (hback : MapsTo (fun s ↦ T - s) (uIcc a b) (Icc beta psi)) :
    Tendsto
      (fun k ↦
        let : TopologicalSpace (X.term (subseq (co.φ k))).M :=
          (X.term (subseq (co.φ k))).topology
        let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
          (X.term (subseq (co.φ k))).charted
        let : T2Space (X.term (subseq (co.φ k))).M :=
          (X.term (subseq (co.φ k))).t2
        let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
          (X.term (subseq (co.φ k))).smooth
        let : SigmaCompactSpace (X.term (subseq (co.φ k))).M :=
          (X.term (subseq (co.φ k))).sigmaCompact
        lLength (I := I) (X.term (subseq (co.φ k))).S T
          (fun r ↦ Phi.map (co.φ k) (alpha r)) a b)
      atTop
      (𝓝 <|
        let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
        let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
        let : T2Space (L.atTime 0).M := (L.atTime 0).t2
        let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
        let : SigmaCompactSpace (L.atTime 0).M := (L.atTime 0).sigmaCompact
        let : TopologicalSpace L.M := L.topology
        let : ChartedSpace H L.M := L.charted
        let : T2Space L.M := L.t2
        let : IsManifold I ∞ L.M := L.smooth
        let : SigmaCompactSpace L.M := L.sigmaCompact
        lLength (I := I) L.S T alpha a b) := by
  let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
  let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
  let : T2Space (L.atTime 0).M := (L.atTime 0).t2
  let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (L.atTime 0).M := by
    change IsManifold I ∞ (L.atTime 0).M
    infer_instance
  let : IsManifold I 1 (L.atTime 0).M :=
    IsManifold.of_le (I := I) (M := (L.atTime 0).M) (n := ∞)
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I 2 (L.atTime 0).M :=
    IsManifold.of_le (I := I) (M := (L.atTime 0).M) (n := ∞)
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let : SigmaCompactSpace (L.atTime 0).M := (L.atTime 0).sigmaCompact
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : T2Space L.M := L.t2
  let : IsManifold I ∞ L.M := L.smooth
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) L.M := by
    change IsManifold I ∞ L.M
    infer_instance
  let : IsManifold I 1 L.M :=
    IsManifold.of_le (I := I) (M := L.M) (n := ∞)
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I 2 L.M :=
    IsManifold.of_le (I := I) (M := L.M) (n := ∞)
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let : SigmaCompactSpace L.M := L.sigmaCompact
  let Phi' := Phi.compSubseq co.φ co.strictMono
  let scalarSeq : Nat → Real → Real := fun k s ↦
    let : TopologicalSpace (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).topology
    let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).charted
    let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).smooth
    let : SigmaCompactSpace (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).sigmaCompact
    let : T2Space (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).t2
    (X.term (subseq (co.φ k))).S.scalar (T - s)
      (Phi.map (co.φ k) (alpha s))
  let kineticSeq : Nat → Real → Real := fun k s ↦
    let : TopologicalSpace (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).topology
    let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).charted
    let : T2Space (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).t2
    let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).smooth
    let : SigmaCompactSpace (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).sigmaCompact
    ((X.term (subseq (co.φ k))).S.metric (T - s)).inner
      (Phi.map (co.φ k) (alpha s))
      (lVelocity (I := I) (fun r ↦ Phi.map (co.φ k) (alpha r)) s)
      (lVelocity (I := I) (fun r ↦ Phi.map (co.φ k) (alpha r)) s)
  let scalarLim : Real → Real := fun s ↦ L.S.scalar (T - s) (alpha s)
  let kineticLim : Real → Real := fun s ↦
    (L.S.metric (T - s)).inner (alpha s)
      (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s)
  let densitySeq : Nat → Real → Real := fun k s ↦
    Real.sqrt s * (scalarSeq k s + kineticSeq k s)
  let K : Set L.M := alpha '' uIcc a b
  have hK : IsCompact K :=
    isCompact_Icc.image_of_continuousOn halpha.continuous.continuousOn
  have hScalarRaw : TendstoUniformlyOn scalarSeq
      (fun s ↦ metricScalarAt (I := I) (co.gInf (T - s)) (alpha s))
      atTop (uIcc a b) := by
    have h := co.tendstoUniformlyOn_scalar Phi R bf hsrc htgt beta psi
      cLow hcLow hbound hcovTail K hK
    exact (h.comp (fun s => (T - s, alpha s))).mono
      (fun s hs => ⟨hback hs, ⟨s, hs, rfl⟩⟩)
  have hScalar : TendstoUniformlyOn scalarSeq scalarLim atTop (uIcc a b) :=
    hScalarRaw.congr_right fun s hs ↦ by
      change metricScalarAt (I := I) (co.gInf (T - s)) (alpha s) =
        metricScalarAt (I := I) (L.S.metric (T - s)) (alpha s)
      rw [hLmetric (T - s) (hback hs)]
      rfl
  have hKineticRaw := Compactness.Fields.FlowMetricConvergenceData.tendstoUniformlyOn_inner_lVelocity_map (I := I) Phi R bf hsrc
    beta psi co T (min a b) (max a b) alpha halpha hback
  have hKinetic : TendstoUniformlyOn kineticSeq kineticLim atTop (uIcc a b) := by
    simpa only [kineticSeq, kineticLim, Function.comp_apply, Set.uIcc] using
      hKineticRaw.congr_right (fun s hs ↦ by
        change (co.gInf (T - s)).inner (alpha s)
            (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s) =
          (L.S.metric (T - s)).inner (alpha s)
            (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s)
        rw [hLmetric (T - s) (hback hs)]
        rfl)
  have hbackCarrier : MapsTo (fun s ↦ T - s) (uIcc a b) X.D.carrier :=
    fun _ hs ↦ htime (hback hs)
  have hScalarCont : ContinuousOn scalarLim (uIcc a b) := by
    have hpair : ContinuousOn (fun s : Real ↦ (T - s, alpha s)) (uIcc a b) :=
      ((continuous_const.sub continuous_id).prodMk halpha.continuous).continuousOn
    have hmaps : MapsTo (fun s : Real ↦ (T - s, alpha s)) (uIcc a b)
        (X.D.carrier ×ˢ (univ : Set L.M)) :=
      fun _ hs ↦ ⟨hbackCarrier hs, mem_univ _⟩
    have h := L.isSolution.scalarCont.comp hpair hmaps
    apply h.congr
    intro s hs
    rfl
  have hKineticCont : ContinuousOn kineticLim (uIcc a b) := by
    have hcont := lSpeedSq_contOn L.S T a b alpha L.isSolution.smoothMetric
      halpha hbackCarrier
    change ContinuousOn (lSpeedSq L.S T alpha) (uIcc a b)
    exact hcont
  have hDensityBound : ∃ C : Real, ∀ᶠ k in atTop,
      ∀ᵐ s ∂volume.restrict (uIoc a b), ‖densitySeq k s‖ ≤ C := by
    simpa only [densitySeq, Set.uIoc] using
      density_ae_bound hScalar hKinetic hScalarCont hKineticCont
  obtain ⟨kgrow, hkgrow⟩ := bf.grow_cover K hK
  have hDensityMeas : ∀ᶠ k in atTop,
      AEStronglyMeasurable (densitySeq k) (volume.restrict (uIoc a b)) := by
    filter_upwards [Filter.eventually_ge_atTop kgrow] with k hk
    let : TopologicalSpace (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).topology
    let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).charted
    let : T2Space (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).t2
    let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).smooth
    let : IsManifold I 1 (X.term (subseq (co.φ k))).M :=
      IsManifold.of_le (I := I) (n := ∞) (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    let : IsManifold I 2 (X.term (subseq (co.φ k))).M :=
      IsManifold.of_le (I := I) (n := ∞) (by decide : (2 : WithTop ℕ∞) ≤ ∞)
    let : SigmaCompactSpace (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).sigmaCompact
    have hphi : kgrow ≤ co.φ k := hk.trans (co.strictMono.id_le k)
    have hsrcCurve : MapsTo alpha (Ioo (min a b) (max a b)) (Phi.source (co.φ k)) := by
      intro s hs
      exact bf.grow_subset (co.φ k)
        (hkgrow (co.φ k) hphi ⟨s, (show s ∈ uIcc a b from ⟨hs.1.le, hs.2.le⟩), rfl⟩)
    have hcurve : ContMDiffOn 𝓘(Real, Real) I 1
        (fun r ↦ Phi.map (co.φ k) (alpha r)) (Ioo (min a b) (max a b)) :=
      ((Phi.partialDiffeomorph (co.φ k)).contMDiffOn_toFun.of_le
        (by exact_mod_cast le_top)).comp
        halpha.contMDiffOn hsrcCurve
    have hmeas := aestronglyMeasurable_lDensity (I := I)
      (X.term (subseq (co.φ k))).S T (min a b) (max a b)
      (fun r ↦ Phi.map (co.φ k) (alpha r))
      (X.term (subseq (co.φ k))).isSolution.smoothMetric
      (X.term (subseq (co.φ k))).isSolution.scalarCont
      hcurve (fun s hs ↦ htime (hback ((show s ∈ uIcc a b from ⟨hs.1.le, hs.2.le⟩))))
    change AEStronglyMeasurable
      (lDensity (X.term (subseq (co.φ k))).S T
        (fun r => Phi.map (co.φ k) (alpha r))) (volume.restrict (uIoc a b))
    exact hmeas
  have hfinal := Phi'.tendsto_lLength_map_of_tendsto_ae T a b alpha
  apply (by simpa only [Phi', Compactness.Foundations.PointedCGHMaps.compSubseq_map, Function.comp_apply] using hfinal)
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    exact hScalar.tendsto_at ⟨hs.1.le, hs.2⟩
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    exact hKinetic.tendsto_at ⟨hs.1.le, hs.2⟩
  · exact hDensityMeas
  · obtain ⟨C, hC⟩ := hDensityBound
    let : IsFiniteMeasure (volume.restrict (uIoc a b)) := by
      change IsFiniteMeasure (volume.restrict (Ioc (min a b) (max a b)))
      infer_instance
    exact ⟨fun _ => C, integrable_const C, hC⟩

end Geometric

section Sobolev

open _root_.Bundle Function
open scoped Interval

open Analysis.Parabolic.TimeSobolev Geometry.Curvature DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

omit [FiniteDimensional Real E] [I.Boundaryless] in
private theorem regularized_metric_inner_nonneg
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    0 ≤ (1 / 2 : Real) * g.inner x v v := by
  apply mul_nonneg (by norm_num)
  by_cases hv : v = 0
  · simp only [hv, map_zero]
    exact le_rfl
  · exact (g.pos x v hv).le

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData.lRegularizedAction_le_liminf_of_timeH1
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) X.D}
    {subseq : Nat → Nat}
    (Phi : Compactness.Foundations.PointedCGHMaps (I := I) X (L.atTime 0) subseq)
    (R : let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
      let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
      let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
      SmoothRiemannianMetric I (L.atTime 0).M)
    (bf : Compactness.Fields.BumpFamily (I := I) Phi) (hSrc : Compactness.Fields.SourceIsSigmaCompact Phi) (hTgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (beta psi cLow : Real) (hcLow : 0 < cLow)
    (hBound : let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
        let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
        let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
      ∀ (k : Nat) (t : Real), t ∈ Icc beta psi →
        ∀ (y : Compactness.Foundations.SourceDomain (I := I) Phi k)
          (v : let : TopologicalSpace (Compactness.Foundations.SourceDomain (I := I) Phi k) :=
              Compactness.Foundations.sourceDomTop (I := I) Phi k
            let : ChartedSpace H (Compactness.Foundations.SourceDomain (I := I) Phi k) :=
              Compactness.Foundations.sourceDomCharted (I := I) Phi k
            TangentSpace I y),
          cLow * R.inner (y : (L.atTime 0).M) v v ≤
            let : TopologicalSpace (Compactness.Foundations.SourceDomain (I := I) Phi k) :=
              Compactness.Foundations.sourceDomTop (I := I) Phi k
            let : ChartedSpace H (Compactness.Foundations.SourceDomain (I := I) Phi k) :=
              Compactness.Foundations.sourceDomCharted (I := I) Phi k
            let : IsManifold I ∞ (Compactness.Foundations.SourceDomain (I := I) Phi k) :=
              Compactness.Foundations.sourceDomSmooth (I := I) Phi k
            (Compactness.Fields.sourceMetric (I := I) Phi k t).inner y v v)
    (hCovTail : let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
        let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
        let : T2Space (L.atTime 0).M := (L.atTime 0).t2
        let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
        let : SigmaCompactSpace (L.atTime 0).M := (L.atTime 0).sigmaCompact
      ∀ q : Nat, q ≤ 2 → ∃ C : Real, ∀ (k : Nat) (t : Real), t ∈ Icc beta psi →
        ∀ z : (L.atTime 0).M, z ∈ bf.grow k →
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
            (Compactness.Fields.gSeqExt (I := I) Phi R bf hSrc k t) R z ≤ C)
    (co : Compactness.Fields.FlowMetricConvergenceData (I := I) Phi R bf hSrc beta psi)
    (hReg : Icc beta psi ⊆ X.D.regular)
    (hLMetric : let : TopologicalSpace L.M := L.topology
        let : ChartedSpace H L.M := L.charted
        let : T2Space L.M := L.t2
        let : IsManifold I ∞ L.M := L.smooth
        let : SigmaCompactSpace L.M := L.sigmaCompact
      ∀ t ∈ Icc beta psi, L.S.metric t = co.gInf t)
    (T a b : Real) (hab : a ≤ b) (p : L.M)
    (alpha : Nat → Real → L.M) (alphaLim : Real → L.M)
    (u : Nat → timeH1 E (b - a)) (uLim : timeH1 E (b - a))
    (hChart : let : TopologicalSpace L.M := L.topology
        let : ChartedSpace H L.M := L.charted
      ∀ n, MapsTo (alpha n) (Icc a b) (chartAt H p).source)
    (hRep : let : TopologicalSpace L.M := L.topology
        let : ChartedSpace H L.M := L.charted
        let : IsManifold I ∞ L.M := L.smooth
      ∀ n, EqOn (u n).toFun
        (fun r ↦ extChartAt I p (alpha n (a + r))) (Icc (0 : Real) (b - a)))
    (hLimChart : let : TopologicalSpace L.M := L.topology
        let : ChartedSpace H L.M := L.charted
      MapsTo alphaLim (Icc a b) (chartAt H p).source)
    (hLimRep : let : TopologicalSpace L.M := L.topology
        let : ChartedSpace H L.M := L.charted
        let : IsManifold I ∞ L.M := L.smooth
      EqOn uLim.toFun
        (fun r ↦ extChartAt I p (alphaLim (a + r))) (Icc (0 : Real) (b - a)))
    (K : Set E) (hKc : IsCompact K)
    (hKChart : let : TopologicalSpace L.M := L.topology
        let : ChartedSpace H L.M := L.charted
        let : IsManifold I ∞ L.M := L.smooth
      K ⊆ (extChartAt I p).target)
    (huK : ∀ n (r : Icc (0 : Real) (b - a)), (u n).toFun r.1 ∈ K)
    (hu : TendstoUniformly
      (fun n (r : Icc (0 : Real) (b - a)) ↦ (u n).toFun r.1)
      (fun r ↦ uLim.toFun r.1) atTop)
    (hdu : ∀ z : timeL2 E (b - a), Tendsto
      (fun n ↦ inner Real (u n).deriv z) atTop
      (nhds (inner Real uLim.deriv z)))
    (hBack : MapsTo (fun s ↦ T - s ^ 2) (Icc a b) (Icc beta psi)) :
    let : TopologicalSpace L.M := L.topology
    let : ChartedSpace H L.M := L.charted
    let : T2Space L.M := L.t2
    let : IsManifold I ∞ L.M := L.smooth
    let : SigmaCompactSpace L.M := L.sigmaCompact
    lRegularizedAction L.S T alphaLim a b ≤ liminf (fun k ↦
      let : TopologicalSpace (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).topology
      let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).charted
      let : T2Space (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).t2
      let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).smooth
      let : SigmaCompactSpace (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).sigmaCompact
      lRegularizedAction (X.term (subseq (co.φ k))).S T
        (fun s ↦ Phi.map (co.φ k) (alpha k s)) a b) atTop := by
  classical
  let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
  let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
  let : T2Space (L.atTime 0).M := (L.atTime 0).t2
  let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
  let : SigmaCompactSpace (L.atTime 0).M := (L.atTime 0).sigmaCompact
  let : IsManifold I 1 (L.atTime 0).M := by infer_instance
  let : IsManifold I 3 (L.atTime 0).M := by infer_instance
  let : TopologicalSpace (TotalSpace E (TangentSpace I : (L.atTime 0).M → Type uE)) :=
    inferInstance
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : T2Space L.M := L.t2
  let : IsManifold I ∞ L.M := L.smooth
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) L.M := by
    change IsManifold I ∞ L.M
    infer_instance
  let : SigmaCompactSpace L.M := L.sigmaCompact
  let : IsManifold I 1 L.M := by infer_instance
  let : IsManifold I 3 L.M := by infer_instance
  let : TopologicalSpace (TotalSpace E (TangentSpace I : L.M → Type uE)) :=
    inferInstance
  let Q : Set L.M := (extChartAt I p).symm '' K
  have hQc : IsCompact Q :=
    hKc.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hKChart)
  have huLimK : ∀ r : Icc (0 : Real) (b - a), uLim.toFun r.1 ∈ K := by
    intro r
    apply hKc.isClosed.mem_of_tendsto (hu.tendsto_at r)
    exact Eventually.of_forall fun n ↦ huK n r
  let shift : Icc a b → Icc (0 : ℝ) (b - a) := fun s =>
    ⟨s.1 - a, sub_nonneg.mpr s.2.1, sub_le_sub_right s.2.2 a⟩
  have hrepInv (n : ℕ) (s : Icc a b) :
      (extChartAt I p).symm ((u n).toFun (shift s)) = alpha n s.1 := by
    rw [hRep n (shift s).2]
    change (extChartAt I p).symm (extChartAt I p (alpha n (a + (shift s : ℝ)))) = _
    rw [show a + (shift s : ℝ) = s.1 by
      change a + (s.1 - a) = s.1
      exact (add_comm _ _).trans (sub_add_cancel _ _)]
    exact (extChartAt I p).left_inv (by
      rw [extChartAt_source]
      exact hChart n s.2)
  have hrepInvLim (s : Icc a b) :
      (extChartAt I p).symm (uLim.toFun (shift s)) = alphaLim s.1 := by
    rw [hLimRep (shift s).2]
    change (extChartAt I p).symm (extChartAt I p (alphaLim (a + (shift s : ℝ)))) = _
    rw [show a + (shift s : ℝ) = s.1 by
      change a + (s.1 - a) = s.1
      exact (add_comm _ _).trans (sub_add_cancel _ _)]
    exact (extChartAt I p).left_inv (by
      rw [extChartAt_source]
      exact hLimChart s.2)
  have hQ (n : ℕ) (s : Icc a b) : alpha n s.1 ∈ Q :=
    ⟨(u n).toFun (shift s), huK n (shift s), hrepInv n s⟩
  have hLimQ (s : Icc a b) : alphaLim s.1 ∈ Q :=
    ⟨uLim.toFun (shift s), huLimK (shift s), hrepInvLim s⟩
  let : TopologicalSpace.MetrizableSpace L.M := Manifold.metrizableSpace I L.M
  let uP : UniformSpace L.M := TopologicalSpace.pseudoMetrizableSpaceUniformity L.M
  have hTop : uP.toTopologicalSpace = L.topology := rfl
  have halphaLim : let : UniformSpace L.M := uP
      TendstoUniformly (fun n (s : Icc a b) => alpha n s.1)
        (fun s => alphaLim s.1) atTop := by
    let : UniformSpace L.M := uP
    have huc : UniformContinuousOn (extChartAt I p).symm K :=
      hKc.uniformContinuousOn_of_continuous ((continuousOn_extChartAt_symm p).mono hKChart)
    have hc := UniformContinuousOn.comp_tendstoUniformly
      (fun n s => huK n (shift s)) (fun s => huLimK (shift s)) huc (hu.comp shift)
    simpa only [Function.comp_apply, hrepInv, hrepInvLim] using hc
  let len : Real := b - a
  let tau : Real → Real := fun r ↦ T - (a + r) ^ 2
  let GSeq : Nat → DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := (L.atTime 0).M) X.D := fun n ↦
    (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.lcMetricFamily (I := I) (M := (L.atTime 0).M)
      (fun t ↦ Compactness.Fields.gSeqExt (I := I) Phi R bf hSrc (co.φ n) t)).restrict X.D
  let GInf : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := (L.atTime 0).M) X.D :=
    (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.lcMetricFamily (I := I) (M := (L.atTime 0).M) co.gInf).restrict X.D
  let mapped (n : Nat) : Real → (X.term (subseq (co.φ n))).M :=
    fun s ↦ Phi.map (co.φ n) (alpha n s)
  let chartIntegrand : Nat → Real → Real := fun n r ↦
    (1 / 2 : Real) * inner Real
      (Operator.Family.Gram.chartGramOp (I := I) (GSeq n) p
        (tau r, (u n).toFun r) ((u n).deriv r)) ((u n).deriv r)
  let kinChart : Nat → Real := fun n ↦
    ∫ r in (0 : Real)..len, chartIntegrand n r
  let kinLimChart : Real :=
    ∫ r in (0 : Real)..len, (1 / 2 : Real) * inner Real
      (Operator.Family.Gram.chartGramOp (I := I) GInf p
        (tau r, uLim.toFun r) (uLim.deriv r)) (uLim.deriv r)
  let kinFun : Nat → Real → Real := fun n ↦
    letI : TopologicalSpace (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).topology
    let : ChartedSpace H (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).charted
    let : T2Space (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).t2
    let : IsManifold I ∞ (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).smooth
    let : SigmaCompactSpace (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).sigmaCompact
    fun s ↦ (1 / 2 : Real) *
      ((X.term (subseq (co.φ n))).S.metric (T - s ^ 2)).inner
        (mapped n s) (lVelocity (I := I) (mapped n) s)
        (lVelocity (I := I) (mapped n) s)
  let kin : Nat → Real := fun n ↦ ∫ s in a..b, kinFun n s
  let pot : Nat → Real := fun n ↦
    letI : TopologicalSpace (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).topology
    let : ChartedSpace H (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).charted
    let : T2Space (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).t2
    let : IsManifold I ∞ (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).smooth
    let : SigmaCompactSpace (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).sigmaCompact
    ∫ s in a..b, 2 * s ^ 2 *
      (X.term (subseq (co.φ n))).S.scalar (T - s ^ 2) (mapped n s)
  let act : Nat → Real := fun n ↦
    letI : TopologicalSpace (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).topology
    let : ChartedSpace H (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).charted
    let : T2Space (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).t2
    let : IsManifold I ∞ (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).smooth
    let : SigmaCompactSpace (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).sigmaCompact
    lRegularizedAction (X.term (subseq (co.φ n))).S T (mapped n) a b
  let kinLim : Real := ∫ s in a..b, (1 / 2 : Real) *
    (L.S.metric (T - s ^ 2)).inner (alphaLim s)
      (lVelocity (I := I) alphaLim s) (lVelocity (I := I) alphaLim s)
  let potLim : Real := ∫ s in a..b,
    2 * s ^ 2 * L.S.scalar (T - s ^ 2) (alphaLim s)
  have hLen : 0 ≤ len := by simpa only [len] using sub_nonneg.mpr hab
  have hTauCont : ContinuousOn tau (Icc (0 : Real) len) := by
    exact continuousOn_const.sub ((continuousOn_const.add continuousOn_id).pow 2)
  have hTau : MapsTo tau (Icc (0 : Real) len) (Icc beta psi) := by
    intro r hr
    apply hBack
    refine ⟨le_add_of_nonneg_right hr.1, ?_⟩
    calc
      a + r = r + a := add_comm _ _
      _ ≤ (b - a) + a := by
        simpa only [len, add_comm a r, add_comm a (b - a)] using
          (add_le_add_right hr.2 a)
      _ = b := sub_add_cancel b a
  have hTime : Icc beta psi ⊆ X.D.carrier :=
    fun _ ht ↦ X.D.regular_subset (hReg ht)
  have hDiff (n : Nat) : ∀ᵐ r ∂timeMeasure len,
      MDifferentiableAt 𝓘(Real, Real) I (alpha n) (a + r) := by
    simpa only [len] using
      curve_mdiff_local I p (alpha n) (u n) hab (hChart n) (hRep n)
  have hAlphaCont (n : ℕ) : ContinuousOn (alpha n) (Icc a b) :=
    curve_cont_local I p (alpha n) (u n) hab (hChart n) (hRep n)
  have hLimCont : ContinuousOn alphaLim (Icc a b) :=
    curve_cont_local I p alphaLim uLim hab hLimChart hLimRep
  have hKinRaw := Compactness.Fields.FlowMetricConvergenceData.integral_inner_chartGramOp_le_liminf (I := I) (X := X)
    Phi R bf hSrc hTgt beta psi co hTime p hLen tau hTauCont hTau
    hKc hKChart u uLim huK huLimK hu hdu
  have hKinRaw' : kinLimChart ≤ liminf kinChart atTop := by
    exact hKinRaw
  have hLimMetric : kinLim = kinLimChart := by
    have hMetricEq : (∫ s in a..b, (1 / 2 : Real) *
        (L.S.metric (T - s ^ 2)).inner (alphaLim s)
          (lVelocity (I := I) alphaLim s) (lVelocity (I := I) alphaLim s)) =
        ∫ s in a..b, (1 / 2 : Real) *
          (co.gInf (T - s ^ 2)).inner (alphaLim s)
            (lVelocity (I := I) alphaLim s)
            (lVelocity (I := I) alphaLim s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      apply congrArg ((1 / 2 : Real) * ·)
      rw [hLMetric (T - s ^ 2) (hBack (by
        simpa only [uIcc_of_le hab] using hs))]
      rfl
    dsimp only [kinLim]
    rw [hMetricEq]
    have hChange := Operator.Family.Gram.integral_mul_inner_mfderiv_eq_integral_chartGramOp_of_timeH1
      GInf (fun s ↦ T - s ^ 2) (fun _ => (1 / 2 : ℝ))
      alphaLim p a b hab uLim hLimChart hLimRep
    exact hChange
  obtain ⟨kGrow, hkGrow⟩ := bf.grow_cover Q hQc
  have hGrow : ∀ᶠ n in atTop,
      ∀ s : Icc a b, alpha n s.1 ∈ bf.grow (co.φ n) := by
    filter_upwards [eventually_ge_atTop kGrow] with n hn
    intro s
    exact hkGrow (co.φ n) (hn.trans (co.strictMono.id_le n)) (hQ n s)
  have hKinEqInt : ∀ᶠ n in atTop, kinChart n = kin n ∧
      IntervalIntegrable (kinFun n) volume a b := by
    filter_upwards [hGrow] with n hn
    let : TopologicalSpace (Compactness.Foundations.SourceDomain (I := I) Phi (co.φ n)) :=
      Compactness.Foundations.sourceDomTop (I := I) Phi (co.φ n)
    let : ChartedSpace H (Compactness.Foundations.SourceDomain (I := I) Phi (co.φ n)) :=
      Compactness.Foundations.sourceDomCharted (I := I) Phi (co.φ n)
    let : T2Space (Compactness.Foundations.SourceDomain (I := I) Phi (co.φ n)) :=
      Compactness.Foundations.sourceDomT2 (I := I) Phi (co.φ n)
    let : IsManifold I ∞ (Compactness.Foundations.SourceDomain (I := I) Phi (co.φ n)) :=
      Compactness.Foundations.sourceDomSmooth (I := I) Phi (co.φ n)
    let : SigmaCompactSpace (Compactness.Foundations.SourceDomain (I := I) Phi (co.φ n)) :=
      Compactness.Foundations.sourceDomSigmaOf (I := I) Phi (co.φ n) (hSrc (co.φ n))
    let : TopologicalSpace (TotalSpace E
        (TangentSpace I : Compactness.Foundations.SourceDomain (I := I) Phi (co.φ n) → Type uE)) :=
      inferInstance
    let : TopologicalSpace (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).topology
    let : ChartedSpace H (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).charted
    let : T2Space (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).t2
    let : IsManifold I ∞ (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).smooth
    let : SigmaCompactSpace (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).sigmaCompact
    obtain ⟨W, _hWOpen, hGrowW, hOne⟩ := bf.chi_one (co.φ n)
    have hChartAE := Operator.Family.Gram.chartGramOp_inner_deriv_ae_of_timeH1 (GSeq n) (fun s ↦ T - s ^ 2)
      (alpha n) p a b (u n) (hChart n) (hRep n)
    have hMem : ∀ᵐ r ∂timeMeasure len, r ∈ Ioo (0 : Real) len := by
      unfold timeMeasure
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    have hPoint :
        (fun r ↦ chartIntegrand n r) =ᵐ[timeMeasure len]
        fun r ↦ kinFun n (r + a) := by
      filter_upwards [hChartAE, hDiff n, hMem] with r hChartR hDiffR hr
      have hrcc : r ∈ Icc (0 : Real) len := ⟨hr.1.le, hr.2.le⟩
      have hsab : r + a ∈ Icc a b := by
        constructor
        · exact le_add_of_nonneg_left hrcc.1
        · calc
            r + a ≤ (b - a) + a := by
              simpa only [len, add_comm a r, add_comm a (b - a)] using
                (add_le_add_right hrcc.2 a)
            _ = b := sub_add_cancel b a
      have hGrowAt := hn ⟨r + a, hsab⟩
      have hSource := bf.grow_subset (co.φ n) hGrowAt
      have hChi : bf.chi (co.φ n) (alpha n (r + a)) = 1 :=
        hOne _ (hGrowW hGrowAt)
      have hDiffR' : MDiffAt (alpha n) (r + a) := by
        simpa only [add_comm r a] using hDiffR
      have hExt := Compactness.Fields.gSeqExt_inner_of_mem (I := I) Phi R bf hSrc
        (co.φ n) (T - (r + a) ^ 2) (alpha n (r + a)) hSource
        (lVelocity (I := I) (alpha n) (r + a))
        (lVelocity (I := I) (alpha n) (r + a))
      have hMap := Compactness.Foundations.PointedCGHMaps.sourceMetric_inner_lVelocity (I := I) Phi hSrc
        (co.φ n) (T - (r + a) ^ 2)
        (alpha n) (r + a) hSource hDiffR'
      have hExt' := by
        simpa only [hChi, one_smul, sub_self, zero_smul, add_zero] using hExt
      have hPhys := hExt'.trans hMap
      dsimp only [chartIntegrand, tau]
      rw [add_comm a r] at hChartR ⊢
      simpa only [kinFun, mapped, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using
        congrArg ((1 / 2 : Real) * ·) (hChartR.trans hPhys)
    have hInt : kinChart n = ∫ r in (0 : Real)..len, kinFun n (r + a) := by
      apply intervalIntegral.integral_congr_ae_restrict
      simpa only [timeMeasure, uIoc_of_le hLen,
        restrict_Ioc_eq_restrict_Icc] using hPoint
    let A : ℝ → E →L[ℝ] E := fun r =>
      (1 / 2 : ℝ) • Operator.Family.Gram.chartGramOp (I := I) (GSeq n) p (tau r, (u n).toFun r)
    have hACont : ContinuousOn A (Icc (0 : ℝ) len) := by
      have h := (Compactness.Fields.continuousOn_chartGramOp_gSeqExt (I := I) (X := X)
        Phi R bf hSrc hTgt (co.φ n) p hKChart).comp
        (hTauCont.prodMk (u n).continuousOn_toFun)
        (fun r hr => ⟨hTime (hTau hr), huK n ⟨r, hr⟩⟩)
      exact h.fun_const_smul (1 / 2 : ℝ)
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hACont.norm
    let C' : NNReal := ⟨max C 0, le_max_right _ _⟩
    have hBoundA : ∀ᵐ r ∂timeMeasure len, ‖A r‖ ≤ (C' : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact (hC ⟨r, hr, rfl⟩).trans (le_max_left _ _)
    have hQuad := timeQuad_int A
      (hACont.aestronglyMeasurable measurableSet_Icc) C' hBoundA hLen (u n).deriv
    have hPoint' :
        (fun r => inner ℝ (A r ((u n).deriv r)) ((u n).deriv r))
          =ᵐ[volume.restrict (Ι (0 : ℝ) len)] fun r => kinFun n (r + a) := by
      rw [uIoc_of_le hLen, restrict_Ioc_eq_restrict_Icc]
      simpa only [A, chartIntegrand, smul_apply, real_inner_smul_left,
        timeMeasure] using hPoint
    have hShiftInt := hQuad.congr_ae hPoint'
    refine ⟨?_, ?_⟩
    · rw [hInt]
      change (∫ r in (0 : Real)..len, kinFun n (r + a)) = ∫ s in a..b, kinFun n s
      simpa only [zero_add, len, sub_add_cancel] using
        (intervalIntegral.integral_comp_add_right (kinFun n)
          (a := 0) (b := b - a) a)
    · have hOriginal := (IntervalIntegrable.comp_add_right_iff
        (f := kinFun n) (a := 0) (b := len) (c := a)).mp hShiftInt
      simpa only [zero_add, len, sub_add_cancel] using hOriginal
  have hKinEq : kinChart =ᶠ[atTop] kin := hKinEqInt.mono fun _ h => h.1
  have hKin : kinLim ≤ liminf kin atTop := by
    rw [hLimMetric]
    rw [Filter.liminf_congr hKinEq] at hKinRaw'
    exact hKinRaw'
  let scalarSeq : Nat → Icc a b → Real := fun n s ↦
    letI : TopologicalSpace (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).topology
    let : ChartedSpace H (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).charted
    let : T2Space (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).t2
    let : IsManifold I ∞ (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).smooth
    let : SigmaCompactSpace (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).sigmaCompact
    (X.term (subseq (co.φ n))).S.scalar (T - s.1 ^ 2) (mapped n s.1)
  let scalarLim : Icc a b → Real := fun s ↦
    L.S.scalar (T - s.1 ^ 2) (alphaLim s.1)
  have hScalarRaw := Compactness.Fields.FlowMetricConvergenceData.tendstoUniformly_scalar (I := I) Phi R bf hSrc hTgt
    beta psi cLow hcLow hBound hCovTail co
    (fun s : Icc a b ↦ T - s.1 ^ 2) (fun n s ↦ alpha n s.1) (fun s ↦ alphaLim s.1)
    uP hTop halphaLim Q hQc (Eventually.of_forall hQ) hLimQ
    (fun s ↦ hBack s.2) hTime
  have hScalarEq :
      (fun s : Icc a b ↦
        metricScalarAt (I := I) (co.gInf (T - s.1 ^ 2)) (alphaLim s.1)) =
        scalarLim := by
    funext s
    change metricScalarAt (I := I) (co.gInf (T - s.1 ^ 2)) (alphaLim s.1) =
      metricScalarAt (I := I) (L.S.metric (T - s.1 ^ 2)) (alphaLim s.1)
    rw [hLMetric (T - s.1 ^ 2) (hBack s.2)]
    rfl
  have hScalar : TendstoUniformly scalarSeq scalarLim atTop := by
    rw [← hScalarEq]
    exact hScalarRaw
  let weight : Real → Real := fun s ↦ 2 * s ^ 2
  have hWeightCont : ContinuousOn weight (Icc a b) :=
    (continuous_const.mul (continuous_id.pow 2)).continuousOn
  have hScalarLimCont : ContinuousOn
      (fun s : Real ↦ L.S.scalar (T - s ^ 2) (alphaLim s)) (Icc a b) := by
    have hPair : ContinuousOn (fun s : Real ↦ (T - s ^ 2, alphaLim s))
        (Icc a b) :=
      (continuous_const.sub (continuous_id.pow 2)).continuousOn.prodMk hLimCont
    have hMaps : MapsTo (fun s : Real ↦ (T - s ^ 2, alphaLim s))
        (Icc a b) (X.D.carrier ×ˢ (univ : Set L.M)) :=
      fun _ hs ↦ ⟨hTime (hBack hs), mem_univ _⟩
    simpa only [Function.comp_def] using
      L.isSolution.scalarCont.comp hPair hMaps
  have hPotLimInt : IntervalIntegrable
      (fun s : Real ↦ weight s * L.S.scalar (T - s ^ 2) (alphaLim s)) volume a b := by
    have hCont : ContinuousOn
        (fun s : Real ↦ weight s * L.S.scalar (T - s ^ 2) (alphaLim s))
        (Icc a b) :=
      hWeightCont.mul hScalarLimCont
    have hCont' : ContinuousOn
        (fun s : Real ↦ weight s * L.S.scalar (T - s ^ 2) (alphaLim s))
        [[a, b]] := by
      simpa only [uIcc_of_le hab] using hCont
    exact hCont'.intervalIntegrable
  let G : Nat → Real → Real := fun n s ↦
    letI : TopologicalSpace (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).topology
    let : ChartedSpace H (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).charted
    let : T2Space (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).t2
    let : IsManifold I ∞ (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).smooth
    let : SigmaCompactSpace (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).sigmaCompact
    (X.term (subseq (co.φ n))).S.scalar (T - s ^ 2) (mapped n s)
  let g : Real → Real := fun s ↦ L.S.scalar (T - s ^ 2) (alphaLim s)
  have hScalarSeqCont : ∀ᶠ n in atTop, ContinuousOn (G n) (Icc a b) := by
    filter_upwards [hGrow] with n hn
    let : TopologicalSpace (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).topology
    let : ChartedSpace H (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).charted
    let : T2Space (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).t2
    let : IsManifold I ∞ (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).smooth
    let : SigmaCompactSpace (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).sigmaCompact
    have hSource : MapsTo (alpha n) (Icc a b) (Phi.source (co.φ n)) :=
      fun s hs ↦ bf.grow_subset (co.φ n) (hn ⟨s, hs⟩)
    have hMapCont : ContinuousOn (mapped n) (Icc a b) := by
      exact (Phi.partialDiffeomorph (co.φ n)).contMDiffOn_toFun.continuousOn.comp
        (hAlphaCont n) hSource
    have hPair : ContinuousOn (fun s : Real ↦ (T - s ^ 2, mapped n s))
        (Icc a b) :=
      (continuous_const.sub (continuous_id.pow 2)).continuousOn.prodMk
        hMapCont
    have hMaps : MapsTo (fun s : Real ↦ (T - s ^ 2, mapped n s))
        (Icc a b)
        (X.D.carrier ×ˢ (univ : Set (X.term (subseq (co.φ n))).M)) :=
      fun _ hs ↦ ⟨hTime (hBack hs), mem_univ _⟩
    simpa only [G, Function.comp_def] using
      (X.term (subseq (co.φ n))).isSolution.scalarCont.comp hPair hMaps
  have hScalarConv : TendstoUniformly
      (fun n (s : Icc a b) ↦ G n s.1) (fun s : Icc a b ↦ g s.1) atTop := by
    simpa only [G, g, scalarSeq, scalarLim] using hScalar
  have hPot : Tendsto pot atTop (nhds potLim) := by
    change Tendsto (fun n ↦ ∫ s in a..b, weight s * G n s) atTop
      (nhds (∫ s in a..b, weight s * g s))
    exact lRegularizedAction_potential_integral_tendsto_of_tendstoUniformly
      hWeightCont hScalarLimCont hScalarSeqCont hScalarConv hab
  have hSplit : act =ᶠ[atTop] fun n ↦ kin n + pot n := by
    filter_upwards [hGrow, hKinEqInt] with n hn hkin
    let : TopologicalSpace (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).topology
    let : ChartedSpace H (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).charted
    let : T2Space (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).t2
    let : IsManifold I ∞ (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).smooth
    let : SigmaCompactSpace (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).sigmaCompact
    let : TopologicalSpace.MetrizableSpace
        (X.term (subseq (co.φ n))).M :=
      Manifold.metrizableSpace I (X.term (subseq (co.φ n))).M
    let : UniformSpace (X.term (subseq (co.φ n))).M :=
      TopologicalSpace.pseudoMetrizableSpaceUniformity
        (X.term (subseq (co.φ n))).M
    have hSource : MapsTo (alpha n) (Icc a b) (Phi.source (co.φ n)) :=
      fun s hs ↦ bf.grow_subset (co.φ n) (hn ⟨s, hs⟩)
    have hMapCont : ContinuousOn (mapped n) (Icc a b) := by
      exact (Phi.partialDiffeomorph (co.φ n)).contMDiffOn_toFun.continuousOn.comp
        (hAlphaCont n) hSource
    have hSc : ScalarContinuousOn (I := I)
        (M := (X.term (subseq (co.φ n))).M)
        (X.term (subseq (co.φ n))).S X.D :=
      ⟨(X.term (subseq (co.φ n))).isSolution.scalarCont⟩
    have hPotInt := lScalar_int (I := I) (X.term (subseq (co.φ n))).S
      hSc T a b (mapped n)
      (fun s hs ↦ hTime (hBack (by simpa only [uIcc_of_le hab] using hs)))
      (by simpa only [uIcc_of_le hab] using hMapCont)
    have hKinInt : IntervalIntegrable
        (fun s ↦ (1 / 2 : Real) *
          ((X.term (subseq (co.φ n))).S.metric (T - s ^ 2)).inner
            (mapped n s) (lVelocity (I := I) (mapped n) s)
            (lVelocity (I := I) (mapped n) s)) volume a b := by
      exact hkin.2
    have hAddInt := intervalIntegral.integral_add hKinInt hPotInt
    exact hAddInt
  have hKinNonneg : ∀ n, 0 ≤ kin n := by
    intro n
    let : TopologicalSpace (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).topology
    let : ChartedSpace H (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).charted
    let : T2Space (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).t2
    let : IsManifold I ∞ (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).smooth
    let : SigmaCompactSpace (X.term (subseq (co.φ n))).M :=
      (X.term (subseq (co.φ n))).sigmaCompact
    change 0 ≤ ∫ s in a..b, kinFun n s
    apply intervalIntegral.integral_nonneg hab
    intro s _hs
    dsimp only [kinFun]
    exact regularized_metric_inner_nonneg _ _ _
  have hKinLo : IsBoundedUnder (· ≥ ·) atTop kin :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall hKinNonneg)
  have hKinHi : IsBoundedUnder (· ≤ ·) atTop kin := by
    let A : ℕ → ℝ → E →L[ℝ] E := fun n r =>
      (1 / 2 : ℝ) • Operator.Family.Gram.chartGramOp (I := I) (GSeq n) p (tau r, (u n).toFun r)
    let ALim : ℝ → E →L[ℝ] E := fun r =>
      (1 / 2 : ℝ) • Operator.Family.Gram.chartGramOp (I := I) GInf p (tau r, uLim.toFun r)
    have hACont (n : ℕ) : ContinuousOn (A n) (Icc (0 : ℝ) len) := by
      have h := (Compactness.Fields.continuousOn_chartGramOp_gSeqExt (I := I) (X := X)
        Phi R bf hSrc hTgt (co.φ n) p hKChart).comp
        (hTauCont.prodMk (u n).continuousOn_toFun)
        (fun r hr => ⟨hTime (hTau hr), huK n ⟨r, hr⟩⟩)
      exact h.fun_const_smul (1 / 2 : ℝ)
    have hGInfCont : ContinuousOn (Operator.Family.Gram.chartGramOp (I := I) GInf p) (Icc beta psi ×ˢ K) :=
      co.continuousOn_chartGramOp Phi R bf hSrc hTgt beta psi p hKChart hKc hTime
    have hALimCont : ContinuousOn ALim (Icc (0 : ℝ) len) := by
      have h := hGInfCont.comp (hTauCont.prodMk uLim.continuousOn_toFun)
        (fun r hr => ⟨hTau hr, huLimK ⟨r, hr⟩⟩)
      exact h.fun_const_smul (1 / 2 : ℝ)
    have hGramUnif : TendstoUniformly
        (fun n (r : Icc (0 : ℝ) len) =>
          Operator.Family.Gram.chartGramOp (I := I) (GSeq n) p (tau r.1, (u n).toFun r.1))
        (fun r => Operator.Family.Gram.chartGramOp (I := I) GInf p (tau r.1, uLim.toFun r.1)) atTop := by
      exact co.tendstoUniformly_chartGramOp Phi R bf hSrc beta psi p hKChart hKc hGInfCont
        (tau := fun r : Icc (0 : ℝ) len => tau r.1)
        (u := fun n r => (u n).toFun r.1) (uLim := fun r => uLim.toFun r.1)
        (fun r => hTau r.2) (Eventually.of_forall huK) huLimK hu
    have hconv : TendstoUniformlyOn A ALim atTop (Icc (0 : ℝ) len) := by
      rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
      simpa only [A, ALim, Function.comp_def] using
        (uniformContinuous_const_smul (1 / 2 : ℝ)).comp_tendstoUniformly hGramUnif
    have hb := isBoundedUnder_norm_integral_inner_of_tendstoUniformlyOn
      A ALim hACont hALimCont hconv hLen (fun n => (u n).deriv) uLim.deriv hdu
    have hb' : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖kinChart n‖) := by
      simpa only [kinChart, chartIntegrand, A, smul_apply,
        real_inner_smul_left] using hb
    obtain ⟨B, hB⟩ := hb'
    refine ⟨B, ?_⟩
    change ∀ᶠ n in atTop, kin n ≤ B
    filter_upwards [hB, hKinEq] with n hn heq
    rw [← heq]
    exact (le_abs_self (kinChart n)).trans hn
  have hSum : kinLim + potLim ≤ liminf (fun n => kin n + pot n) atTop := by
    calc
      kinLim + potLim ≤ liminf kin atTop + potLim := add_le_add_left hKin potLim
      _ = liminf kin atTop + liminf pot atTop := by rw [hPot.liminf_eq]
      _ ≤ liminf (fun n => kin n + pot n) atTop := by
        convert (le_liminf_add hKinLo hKinHi
          hPot.isBoundedUnder_ge hPot.isCoboundedUnder_ge) using 1
  have hLiminfAct : liminf act atTop =
      liminf (fun n ↦ kin n + pot n) atTop :=
    Filter.liminf_congr hSplit
  rw [← hLiminfAct] at hSum
  have hKinLimInt : IntervalIntegrable
      (fun s ↦ (1 / 2 : Real) *
        (L.S.metric (T - s ^ 2)).inner (alphaLim s)
          (lVelocity (I := I) alphaLim s) (lVelocity (I := I) alphaLim s))
      volume a b :=
    intervalIntegrable_lKinetic_of_chartH1 L.S L.isSolution.smoothMetric T alphaLim p a b hab uLim
      hLimChart hLimRep (fun s hs ↦ hReg (hBack hs))
  have hLimSplit : lRegularizedAction L.S T alphaLim a b = kinLim + potLim := by
    have hAddIntLim := intervalIntegral.integral_add hKinLimInt hPotLimInt
    exact hAddIntLim
  change lRegularizedAction L.S T alphaLim a b ≤ liminf act atTop
  rw [hLimSplit]
  exact hSum
where
  lRegularizedAction_potential_integral_tendsto_of_tendstoUniformly
      {G : Nat → Real → Real} {g w : Real → Real} {a b : Real}
      (hw : ContinuousOn w (Icc a b))
      (hg : ContinuousOn g (Icc a b))
      (hG : ∀ᶠ n in atTop, ContinuousOn (G n) (Icc a b))
      (hconv : TendstoUniformly (fun n (s : Icc a b) ↦ G n s.1)
        (fun s : Icc a b ↦ g s.1) atTop)
      (hab : a ≤ b) :
      Tendsto (fun n ↦ ∫ s in a..b, w s * G n s) atTop
        (nhds (∫ s in a..b, w s * g s)) := by
    have hboundCont : ContinuousOn (fun s ↦ ‖w s‖ * (‖g s‖ + 1)) (Icc a b) :=
      hw.norm.mul (hg.norm.add continuousOn_const)
    have hboundInt : IntervalIntegrable (fun s ↦ ‖w s‖ * (‖g s‖ + 1)) volume a b := by
      have hcont' : ContinuousOn (fun s ↦ ‖w s‖ * (‖g s‖ + 1)) [[a, b]] := by
        simpa only [uIcc_of_le hab] using hboundCont
      exact hcont'.intervalIntegrable
    have hclose : ∀ᶠ n in atTop, ∀ s ∈ Icc a b, ‖G n s - g s‖ ≤ 1 := by
      have h := Metric.tendstoUniformly_iff.mp hconv 1 zero_lt_one
      filter_upwards [h] with n hn s hs
      have hns := hn ⟨s, hs⟩
      simpa only [dist_eq_norm, norm_sub_rev] using hns.le
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ ‖w s‖ * (‖g s‖ + 1)) ?_ ?_ hboundInt ?_
    · filter_upwards [hG] with n hn
      have hcont : ContinuousOn (fun s ↦ w s * G n s) (Icc a b) := hw.mul hn
      have hmeas : AEStronglyMeasurable (fun s ↦ w s * G n s)
          (volume.restrict (Ι a b)) := by
        simpa only [uIoc_of_le hab] using
          (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable
            (μ := volume) measurableSet_Ioc
      exact hmeas
    · filter_upwards [hG, hclose] with n hn hcl
      refine Eventually.of_forall fun s hs ↦ ?_
      have hs' : s ∈ Ioc a b := by simpa only [uIoc_of_le hab] using hs
      have hsIcc : s ∈ Icc a b := ⟨hs'.1.le, hs'.2⟩
      have hGs : ‖G n s‖ ≤ ‖g s‖ + 1 := by
        have h := hcl s hsIcc
        linarith [norm_le_norm_add_norm_sub' (G n s) (g s)]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hGs (norm_nonneg (w s))
    · refine Eventually.of_forall fun s hs ↦ ?_
      have hs' : s ∈ Ioc a b := by simpa only [uIoc_of_le hab] using hs
      have hgs : Tendsto (fun n ↦ G n s) atTop (nhds (g s)) := by
        simpa only using hconv.tendsto_at ⟨s, Ioc_subset_Icc_self hs'⟩
      exact tendsto_const_nhds.mul hgs

end Sobolev

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action
