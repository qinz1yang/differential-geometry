module

public import DifferentialGeometry.Analysis.Integration.Measure.Chart.Convergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.GramConvergence
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.GramOperator
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.Parametrization
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic

@[expose] public section

noncomputable section

open Set Filter Bundle
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields

open Geometry.Operator DifferentialGeometry.Analysis.Integration.Measure.Chart DifferentialGeometry.Analysis.Multilinear.Coordinates

universe u uE uH

section Density

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
variable {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
variable {subseq : ℕ → ℕ}

theorem FlowMetricConvergenceData.tendstoUniformlyOn_chartDensity
    (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)
    (R : let : TopologicalSpace P.M := P.topology
      let : ChartedSpace H P.M := P.charted
      let : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ)
    (beta psi : ℝ) (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc beta psi)
    (alpha : P.M) {K : Set E}
    (hKchart : let : TopologicalSpace P.M := P.topology
      let : ChartedSpace H P.M := P.charted
      K ⊆ (extChartAt I alpha).target) (hKc : IsCompact K)
    {t : ℝ} (ht : t ∈ Icc beta psi) :
    let : TopologicalSpace P.M := P.topology
    let : ChartedSpace H P.M := P.charted
    let : IsManifold I ∞ P.M := P.smooth
    TendstoUniformlyOn
      (fun k z => chartDensity (gSeqExt (I := I) Φ R bf hsrc (co.φ k) t)
        alpha ((extChartAt I alpha).symm z))
      (fun z => chartDensity (co.gInf t) alpha ((extChartAt I alpha).symm z)) atTop K := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  apply Analysis.Integration.Measure.Chart.tendstoUniformlyOn_chartDensity_of_metricDerivNorm
    (fun k => gSeqExt (I := I) Φ R bf hsrc (co.φ k) t) (co.gInf t) R alpha hKc hKchart
  have hKbase : IsCompact ((extChartAt I alpha).symm '' K) :=
    hKc.image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) alpha).mono hKchart)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := co.convergencePt _ hKbase 0 ε hε
  filter_upwards [eventually_ge_atTop k₀] with k hk
  intro z hz
  have h := hk₀ k hk t ht 0 le_rfl ((extChartAt I alpha).symm z) ⟨z, hz, rfl⟩
  have hn : 0 ≤ DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm 0
      (gSeqExt (I := I) Φ R bf hsrc (co.φ k) t)
      (co.gInf t) R ((extChartAt I alpha).symm z) := Real.sqrt_nonneg _
  simpa only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hn] using h

end Density

section Gram

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
variable {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
variable {subseq : ℕ → ℕ}
variable (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)

theorem FlowMetricConvergenceData.tendstoUniformly_chartDensity
    (R : let : TopologicalSpace P.M := P.topology
      let : ChartedSpace H P.M := P.charted
      let : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ)
    (beta psi : ℝ) (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc beta psi)
    (alpha : P.M) {K : Set E}
    (hKchart : let : TopologicalSpace P.M := P.topology
      let : ChartedSpace H P.M := P.charted
      K ⊆ (extChartAt I alpha).target) (hKc : IsCompact K)
    (hcont : let : TopologicalSpace P.M := P.topology
      let : ChartedSpace H P.M := P.charted
      let : T2Space P.M := P.t2
      let : IsManifold I ∞ P.M := P.smooth
      let : SigmaCompactSpace P.M := P.sigmaCompact
      ContinuousOn (Family.Gram.chartGramOp (I := I)
        ((DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.lcMetricFamily (I := I) (M := P.M) co.gInf).restrict X.D) alpha) (Icc beta psi ×ˢ K))
    {Q : Type*} {tau : Q → ℝ} {u : ℕ → Q → E} {uLim : Q → E}
    (htau : ∀ q, tau q ∈ Icc beta psi)
    (huK : ∀ᶠ k in atTop, ∀ q, u k q ∈ K)
    (hlimK : ∀ q, uLim q ∈ K) (hu : TendstoUniformly u uLim atTop) :
    let : TopologicalSpace P.M := P.topology
    let : ChartedSpace H P.M := P.charted
    let : T2Space P.M := P.t2
    let : IsManifold I ∞ P.M := P.smooth
    let : SigmaCompactSpace P.M := P.sigmaCompact
    TendstoUniformly
      (fun k q => chartDensity (gSeqExt (I := I) Φ R bf hsrc (co.φ k) (tau q))
        alpha ((extChartAt I alpha).symm (u k q)))
      (fun q => chartDensity (co.gInf (tau q)) alpha ((extChartAt I alpha).symm (uLim q)))
      atTop := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let GSeq : ℕ → DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := P.M) X.D := fun k =>
    (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.lcMetricFamily (I := I) (M := P.M)
      (fun t => gSeqExt (I := I) Φ R bf hsrc (co.φ k) t)).restrict X.D
  let GInf : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := P.M) X.D :=
    (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.lcMetricFamily (I := I) (M := P.M) co.gInf).restrict X.D
  apply tendstoUniformly_chartDensity_of_chartGramOp GSeq GInf alpha
    (co.tendstoUniformly_chartGramOp Φ R bf hsrc beta psi alpha
      hKchart hKc hcont htau huK hlimK hu)
  exact ((isCompact_Icc.prod hKc).image_of_continuousOn hcont).isBounded.subset (by
    rintro A ⟨q, rfl⟩
    exact ⟨(tau q, uLim q), ⟨htau q, hlimK q⟩, rfl⟩)

theorem FlowMetricConvergenceData.tendstoUniformly_chartDensity_of_subset_carrier [I.Boundaryless]
    (R : let : TopologicalSpace P.M := P.topology
      let : ChartedSpace H P.M := P.charted
      let : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (beta psi : ℝ) (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc beta psi)
    (alpha : P.M) {K : Set E}
    (hKchart : let : TopologicalSpace P.M := P.topology
      let : ChartedSpace H P.M := P.charted
      K ⊆ (extChartAt I alpha).target) (hKc : IsCompact K)
    (hcarrier : Icc beta psi ⊆ X.D.carrier)
    {Q : Type*} {tau : Q → ℝ} {u : ℕ → Q → E} {uLim : Q → E}
    (htau : ∀ q, tau q ∈ Icc beta psi)
    (huK : ∀ᶠ k in atTop, ∀ q, u k q ∈ K)
    (hlimK : ∀ q, uLim q ∈ K) (hu : TendstoUniformly u uLim atTop) :
    let : TopologicalSpace P.M := P.topology
    let : ChartedSpace H P.M := P.charted
    let : T2Space P.M := P.t2
    let : IsManifold I ∞ P.M := P.smooth
    let : SigmaCompactSpace P.M := P.sigmaCompact
    TendstoUniformly
      (fun k q => chartDensity (gSeqExt (I := I) Φ R bf hsrc (co.φ k) (tau q))
        alpha ((extChartAt I alpha).symm (u k q)))
      (fun q => chartDensity (co.gInf (tau q)) alpha ((extChartAt I alpha).symm (uLim q)))
      atTop := by
  exact co.tendstoUniformly_chartDensity Φ R bf hsrc beta psi alpha hKchart hKc
    (co.continuousOn_chartGramOp Φ R bf hsrc htgt beta psi alpha hKchart hKc hcarrier)
    htau huK hlimK hu

end Gram

section Parametrization

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
variable {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
variable {subseq : ℕ → ℕ}
variable (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)

def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps.chartParametrization (k : ℕ) (alpha : P.M) :
    let : TopologicalSpace P.M := P.topology
    let : ChartedSpace H P.M := P.charted
    let : TopologicalSpace (X.term (subseq k)).M := (X.term (subseq k)).topology
    let : ChartedSpace H (X.term (subseq k)).M := (X.term (subseq k)).charted
    PartialDiffeomorph 𝓘(ℝ, E) I E (X.term (subseq k)).M 1 := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : IsManifold I ∞ P.M := P.smooth
  let : TopologicalSpace (X.term (subseq k)).M := (X.term (subseq k)).topology
  let : ChartedSpace H (X.term (subseq k)).M := (X.term (subseq k)).charted
  exact (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.extChartAt I 1 alpha).symm.trans
    (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.ofLE (Φ.partialDiffeomorph k) (by norm_num))

theorem paramDensity_chartParametrization
    (R : let : TopologicalSpace P.M := P.topology
      let : ChartedSpace H P.M := P.charted
      let : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ)
    (k : ℕ) (t : ℝ) (alpha : P.M) {w : E}
    (hw : let : TopologicalSpace P.M := P.topology
      let : ChartedSpace H P.M := P.charted
      let : TopologicalSpace (X.term (subseq k)).M :=
        (X.term (subseq k)).topology
      let : ChartedSpace H (X.term (subseq k)).M :=
        (X.term (subseq k)).charted
      w ∈ (Foundations.PointedCGHMaps.chartParametrization (I := I) Φ k alpha).source)
    (hOne : let : TopologicalSpace P.M := P.topology
      let : ChartedSpace H P.M := P.charted
      bf.chi k ((extChartAt I alpha).symm w) = 1) :
    let : TopologicalSpace P.M := P.topology
    let : ChartedSpace H P.M := P.charted
    let : T2Space P.M := P.t2
    let : IsManifold I ∞ P.M := P.smooth
    let : SigmaCompactSpace P.M := P.sigmaCompact
    let : TopologicalSpace (X.term (subseq k)).M :=
      (X.term (subseq k)).topology
    let : ChartedSpace H (X.term (subseq k)).M :=
      (X.term (subseq k)).charted
    let : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
    let : IsManifold I ∞ (X.term (subseq k)).M :=
      (X.term (subseq k)).smooth
    let : SigmaCompactSpace (X.term (subseq k)).M :=
      (X.term (subseq k)).sigmaCompact
    Analysis.Integration.Measure.Parametric.paramDensity (I := I) ((X.term (subseq k)).S.metric t)
        (Foundations.PointedCGHMaps.chartParametrization (I := I) Φ k alpha) w =
      chartDensity (I := I) (gSeqExt (I := I) Φ R bf hsrc k t) alpha
        ((extChartAt I alpha).symm w) := by
  classical
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : TopologicalSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).topology
  let : ChartedSpace H (X.term (subseq k)).M :=
    (X.term (subseq k)).charted
  let : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
  let : IsManifold I ∞ (X.term (subseq k)).M :=
    (X.term (subseq k)).smooth
  let : SigmaCompactSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).sigmaCompact
  let chart := (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.extChartAt I 1 alpha).symm
  let pointMap := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.ofLE (Φ.partialDiffeomorph k) (m := 1) (by norm_num)
  let x : P.M := chart w
  have hwParts : w ∈ chart.source ∩ (chart : E → P.M) ⁻¹' pointMap.source := by
    change w ∈ chart.source ∩ (chart : E → P.M) ⁻¹' pointMap.source at hw
    exact hw
  have hwChart : w ∈ chart.source := hwParts.1
  have hxSrc : x ∈ Φ.source k := hwParts.2
  let xsrc : Foundations.SourceDomain (I := I) Φ k := ⟨x, hxSrc⟩
  let : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) :=
    Foundations.sourceDomTop (I := I) Φ k
  let : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) :=
    Foundations.sourceDomCharted (I := I) Φ k
  let : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
  let : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) :=
    Foundations.sourceDomSmooth (I := I) Φ k
  let : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) :=
    Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
  have hMap : Foundations.PointedCGHMaps.chartParametrization (I := I) Φ k alpha w = Φ.map k x := by
    rfl
  have hChartDiff : MDifferentiableAt (modelWithCornersSelf ℝ E) I chart w :=
    chart.mdifferentiableAt one_ne_zero hwChart
  have hPointDiff : MDifferentiableAt I I pointMap x :=
    pointMap.mdifferentiableAt one_ne_zero hxSrc
  have hDeriv :
      mfderiv (modelWithCornersSelf ℝ E) I
          (Foundations.PointedCGHMaps.chartParametrization (I := I) Φ k alpha) w =
        (mfderiv I I pointMap x).comp
          (mfderiv (modelWithCornersSelf ℝ E) I chart w) := by
    change mfderiv 𝓘(ℝ, E) I (pointMap ∘ chart) w =
      (mfderiv I I pointMap x).comp (mfderiv 𝓘(ℝ, E) I chart w)
    exact mfderiv_comp w hPointDiff hChartDiff
  have hRestrict (v : TangentSpace I xsrc) :
      mfderiv I I (fun y : Foundations.SourceDomain (I := I) Φ k ↦
        Φ.map k (y : P.M)) xsrc v =
        mfderiv I I pointMap x v := by
    have hVal : MDifferentiableAt I I
        (fun y : Foundations.SourceDomain (I := I) Φ k ↦ (y : P.M)) xsrc :=
      ContMDiffAt.mdifferentiableAt
        ((contMDiff_subtype_val (I := I) (n := 1)
          (U := Foundations.sourceOpen (I := I) Φ k)).contMDiffAt) (by norm_num)
    have hComp := mfderiv_comp xsrc hPointDiff hVal
    have hvinc :
        mfderiv I I (fun y : Foundations.SourceDomain (I := I) Φ k ↦ (y : P.M)) xsrc v = v := by
      simpa only using
        mfderiv_subtype_val_apply (I := I) (Foundations.sourceOpen (I := I) Φ k) xsrc v
    change mfderiv I I
      (pointMap ∘ (fun y : Foundations.SourceDomain (I := I) Φ k ↦ (y : P.M))) xsrc v =
        mfderiv I I pointMap x v
    rw [congrArg (fun L ↦ L v) hComp]
    change mfderiv I I pointMap (xsrc : P.M)
      (mfderiv I I (fun y : Foundations.SourceDomain (I := I) Φ k ↦ (y : P.M)) xsrc v) =
        mfderiv I I pointMap x v
    rw [hvinc]
  let D := Foundations.SourceDomainMetricData.ofRestrictPullback (I := I)
    (Φ := Φ) (k := k) (hsrc k)
    (fun _ ↦ sourceMetricRestriction (I := I) Φ R k) (fun _ ↦ R)
  have hMetric : sourceMetric (I := I) Φ k t = D.pullbackMetric t := by
    simpa only [sourceMetric, D] using
      Solutions.sourceFlow_metric_eq (I := I) Φ k (hsrc k)
        (fun _ ↦ sourceMetricRestriction (I := I) Φ R k) (fun _ ↦ R) t
  have hSrcInner (v q : TangentSpace I xsrc) :
      (sourceMetric (I := I) Φ k t).inner xsrc v q =
        ((X.term (subseq k)).S.metric t).inner (Φ.map k x)
          (mfderiv I I pointMap x v) (mfderiv I I pointMap x q) := by
    rw [hMetric]
    have hpull := D.pullback_inner t xsrc v q
    exact hpull.trans (congrArg₂
      (fun a b => ((X.term (subseq k)).S.metric t).inner (Φ.map k x) a b)
      (hRestrict v) (hRestrict q))
  have hGram :
      Analysis.Integration.Measure.Parametric.paramGramMatrix (I := I) ((X.term (subseq k)).S.metric t)
          (Foundations.PointedCGHMaps.chartParametrization (I := I) Φ k alpha) w =
        Analysis.Integration.Measure.Parametric.paramGramMatrix (I := I) (gSeqExt (I := I) Φ R bf hsrc k t)
          chart w := by
    ext i j
    simp only [Analysis.Integration.Measure.Parametric.paramGramMatrix_apply]
    let v := mfderiv (modelWithCornersSelf ℝ E) I chart w (chartModelBasis E i)
    let q := mfderiv (modelWithCornersSelf ℝ E) I chart w (chartModelBasis E j)
    rw [hMap, hDeriv]
    change ((X.term (subseq k)).S.metric t).inner (Φ.map k x)
        (mfderiv I I pointMap x v) (mfderiv I I pointMap x q) =
      (gSeqExt (I := I) Φ R bf hsrc k t).inner (chart w) v q
    have hExt := gSeqExt_inner_of_mem (I := I) Φ R bf hsrc k t x hxSrc v q
    have hOne' : bf.chi k x = 1 := hOne
    rw [hOne'] at hExt
    simp only [one_smul, sub_self, zero_smul, add_zero] at hExt
    exact (hSrcInner v q).symm.trans hExt.symm
  have hParam :
      Analysis.Integration.Measure.Parametric.paramDensity (I := I) ((X.term (subseq k)).S.metric t)
          (Foundations.PointedCGHMaps.chartParametrization (I := I) Φ k alpha) w =
        Analysis.Integration.Measure.Parametric.paramDensity (I := I) (gSeqExt (I := I) Φ R bf hsrc k t)
          chart w := by
    unfold Analysis.Integration.Measure.Parametric.paramDensity
    rw [hGram]
  exact hParam.trans (paramDensity_extChartAt_symm
    (gSeqExt (I := I) Φ R bf hsrc k t) alpha hwChart)

end Parametrization

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields
