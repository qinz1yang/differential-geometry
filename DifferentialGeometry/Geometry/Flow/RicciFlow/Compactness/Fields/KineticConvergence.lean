module

public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Quadratic.WeakConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.GramConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PullbackCurve

public section

noncomputable section

open Set Filter Bundle
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData

section Curve

open DifferentialGeometry.Geometry.Metric.Defs

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
variable {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
variable {subseq : ℕ → ℕ}
variable (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)

theorem tendstoUniformlyOn_inner_lVelocity
    (R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ)
    (beta psi : ℝ) (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc beta psi)
    (T a b : ℝ) (alpha : ℝ → P.M)
    (halpha : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    (hback : MapsTo (fun s ↦ T - s) (Icc a b) (Icc beta psi)) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    TendstoUniformlyOn
      (fun k s ↦
        (gSeqExt (I := I) Φ R bf hsrc (co.φ k) (T - s)).inner (alpha s)
          (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s))
      (fun s ↦
        (co.gInf (T - s)).inner (alpha s)
          (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s))
      atTop (Icc a b) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  have hv : Continuous
      (fun s ↦ TotalSpace.mk' E (alpha s) (lVelocity (I := I) alpha s)) := by
    have hone : Continuous
        (fun s : ℝ ↦ (⟨s, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
      rw [continuous_iff_continuousAt]
      intro s
      rw [FiberBundle.continuousAt_totalSpace]
      exact ⟨continuousAt_id, by simpa using continuousAt_const⟩
    exact (halpha.continuous_tangentMap le_rfl).comp hone
  apply SmoothRiemannianMetric.tendstoUniformlyOn_inner_of_isCompact
    (fun k s => gSeqExt (I := I) Φ R bf hsrc (co.φ k) (T - s))
    (fun s => co.gInf (T - s)) R alpha
    (fun s => lVelocity (I := I) alpha s) (fun s => lVelocity (I := I) alpha s)
    isCompact_Icc hv.continuousOn hv.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := co.convergencePt (alpha '' Icc a b)
    (isCompact_Icc.image_of_continuousOn halpha.continuous.continuousOn) 0 ε hε
  filter_upwards [eventually_ge_atTop k₀] with k hk
  intro s hs
  have h := hk₀ k hk (T - s) (hback hs) 0 le_rfl (alpha s) ⟨s, hs, rfl⟩
  have hn : 0 ≤ DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm 0
      (gSeqExt (I := I) Φ R bf hsrc (co.φ k) (T - s))
      (co.gInf (T - s)) R (alpha s) := Real.sqrt_nonneg _
  simpa only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hn] using h

theorem tendstoUniformlyOn_inner_lVelocity_map
    {X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat → Nat}
    (Phi : Foundations.PointedCGHMaps (I := I) X P subseq)
    (R : let : TopologicalSpace P.M := P.topology
      let : ChartedSpace H P.M := P.charted
      let : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Phi) (hsrc : SourceIsSigmaCompact Phi)
    (beta psi : Real) (co : FlowMetricConvergenceData (I := I) Phi R bf hsrc beta psi)
    (T a b : Real) (alpha : Real → P.M)
    (halpha : let : TopologicalSpace P.M := P.topology
      let : ChartedSpace H P.M := P.charted
      let : IsManifold I ∞ P.M := P.smooth
      ContMDiff 𝓘(Real, Real) I 1 alpha)
    (hback : MapsTo (fun s ↦ T - s) (Icc a b) (Icc beta psi)) :
    let : TopologicalSpace P.M := P.topology
    let : ChartedSpace H P.M := P.charted
    let : T2Space P.M := P.t2
    let : IsManifold I ∞ P.M := P.smooth
    let : SigmaCompactSpace P.M := P.sigmaCompact
    TendstoUniformlyOn
      (fun k s ↦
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
          (lVelocity (I := I) (fun r ↦ Phi.map (co.φ k) (alpha r)) s))
      (fun s ↦
        (co.gInf (T - s)).inner (alpha s)
          (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s))
      atTop (Icc a b) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  have hkin := FlowMetricConvergenceData.tendstoUniformlyOn_inner_lVelocity (I := I) Phi R bf hsrc beta psi co
    T a b alpha halpha hback
  let K : Set P.M := alpha '' Icc a b
  have hK : IsCompact K :=
    isCompact_Icc.image_of_continuousOn halpha.continuous.continuousOn
  obtain ⟨k0, hk0⟩ := bf.grow_cover K hK
  apply hkin.congr
  filter_upwards [Filter.eventually_ge_atTop k0] with k hk
  intro s hs
  have hphi : k0 ≤ co.φ k := hk.trans (co.strictMono.id_le k)
  have hgrow : alpha s ∈ bf.grow (co.φ k) :=
    hk0 (co.φ k) hphi ⟨s, hs, rfl⟩
  have hsource : alpha s ∈ Phi.source (co.φ k) :=
    bf.grow_subset (co.φ k) hgrow
  obtain ⟨W, _hWopen, hgrowW, hWone⟩ := bf.chi_one (co.φ k)
  have hchi : bf.chi (co.φ k) (alpha s) = 1 := hWone _ (hgrowW hgrow)
  let : TopologicalSpace (Foundations.SourceDomain (I := I) Phi (co.φ k)) :=
    Foundations.sourceDomTop (I := I) Phi (co.φ k)
  let : ChartedSpace H (Foundations.SourceDomain (I := I) Phi (co.φ k)) :=
    Foundations.sourceDomCharted (I := I) Phi (co.φ k)
  let : IsManifold I ∞ (Foundations.SourceDomain (I := I) Phi (co.φ k)) :=
    Foundations.sourceDomSmooth (I := I) Phi (co.φ k)
  let : TopologicalSpace (X.term (subseq (co.φ k))).M :=
    (X.term (subseq (co.φ k))).topology
  let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
    (X.term (subseq (co.φ k))).charted
  let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
    (X.term (subseq (co.φ k))).smooth
  have hext :
      (gSeqExt (I := I) Phi R bf hsrc (co.φ k) (T - s)).inner
          (alpha s) (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s) =
        (sourceMetric (I := I) Phi (co.φ k) (T - s)).inner
          ⟨alpha s, hsource⟩
          (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s) := by
    rw [gSeqExt_inner_of_mem (I := I) Phi R bf hsrc
      (co.φ k) (T - s) (alpha s) hsource]
    simp only [hchi, one_smul, sub_self, zero_smul, add_zero]
  have hdiff : MDifferentiableAt 𝓘(Real, Real) I alpha s :=
    halpha.contMDiffAt.mdifferentiableAt (by norm_num)
  have hmap := Phi.sourceMetric_inner_lVelocity (I := I) hsrc (co.φ k) (T - s)
    alpha s hsource hdiff
  simpa only [Function.comp_apply] using hext.trans hmap

end Curve

section Energy

open Analysis.Parabolic.TimeSobolev MeasureTheory

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
variable {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
variable {subseq : ℕ → ℕ}
variable (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)

theorem integral_inner_chartGramOp_le_liminf
    (R : let : TopologicalSpace P.M := P.topology
      let : ChartedSpace H P.M := P.charted
      let : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (beta psi : ℝ) (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc beta psi)
    (hcarrier : Icc beta psi ⊆ X.D.carrier)
    (alpha : P.M) {L : ℝ} (hL : 0 ≤ L) (tau : ℝ → ℝ)
    (htauCont : ContinuousOn tau (Icc (0 : ℝ) L))
    (htau : MapsTo tau (Icc (0 : ℝ) L) (Icc beta psi))
    {K : Set E} (hKc : IsCompact K)
    (hKchart : let : TopologicalSpace P.M := P.topology
      let : ChartedSpace H P.M := P.charted
      K ⊆ (extChartAt I alpha).target)
    (u : ℕ → timeH1 E L) (uLim : timeH1 E L)
    (huK : ∀ n (r : Icc (0 : ℝ) L), (u n).toFun r.1 ∈ K)
    (huLimK : ∀ r : Icc (0 : ℝ) L, uLim.toFun r.1 ∈ K)
    (hu : TendstoUniformly
      (fun n (r : Icc (0 : ℝ) L) ↦ (u n).toFun r.1)
      (fun r ↦ uLim.toFun r.1) atTop)
    (hdu : ∀ z : timeL2 E L,
      Tendsto (fun n ↦ inner ℝ (u n).deriv z) atTop
        (nhds (inner ℝ uLim.deriv z))) :
    let : TopologicalSpace P.M := P.topology
    let : ChartedSpace H P.M := P.charted
    let : T2Space P.M := P.t2
    let : IsManifold I ∞ P.M := P.smooth
    let : SigmaCompactSpace P.M := P.sigmaCompact
    (∫ r in (0 : ℝ)..L,
      (1 / 2 : ℝ) * inner ℝ
        (Operator.Family.Gram.chartGramOp (I := I)
          ((DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.lcMetricFamily (I := I) (M := P.M) co.gInf).restrict X.D)
          alpha (tau r, uLim.toFun r) (uLim.deriv r))
        (uLim.deriv r)) ≤
      liminf (fun n ↦ ∫ r in (0 : ℝ)..L,
        (1 / 2 : ℝ) * inner ℝ
          (Operator.Family.Gram.chartGramOp (I := I)
            ((DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.lcMetricFamily (I := I) (M := P.M)
              (fun t ↦ gSeqExt (I := I) Φ R bf hsrc (co.φ n) t)).restrict X.D)
            alpha (tau r, (u n).toFun r) ((u n).deriv r))
          ((u n).deriv r)) atTop := by classical
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let GSeq : ℕ → DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := P.M) X.D := fun n ↦
    (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.lcMetricFamily (I := I) (M := P.M)
      (fun t ↦ gSeqExt (I := I) Φ R bf hsrc (co.φ n) t)).restrict X.D
  let GInf : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := P.M) X.D :=
    (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.lcMetricFamily (I := I) (M := P.M) co.gInf).restrict X.D
  let A : ℕ → ℝ → E →L[ℝ] E := fun n r ↦
    (1 / 2 : ℝ) • Operator.Family.Gram.chartGramOp (I := I) (GSeq n) alpha
      (tau r, (u n).toFun r)
  let ALim : ℝ → E →L[ℝ] E := fun r ↦
    (1 / 2 : ℝ) • Operator.Family.Gram.chartGramOp (I := I) GInf alpha
      (tau r, uLim.toFun r)
  have hpair (n : ℕ) : ContinuousOn
      (fun r ↦ (tau r, (u n).toFun r)) (Icc (0 : ℝ) L) :=
    htauCont.prodMk (u n).continuousOn_toFun
  have hpairLim : ContinuousOn
      (fun r ↦ (tau r, uLim.toFun r)) (Icc (0 : ℝ) L) :=
    htauCont.prodMk uLim.continuousOn_toFun
  have hAcont (n : ℕ) : ContinuousOn (A n) (Icc (0 : ℝ) L) := by
    have h := (continuousOn_chartGramOp_gSeqExt (I := I) (X := X) Φ R bf hsrc htgt
      (co.φ n) alpha hKchart).comp (hpair n) fun r hr ↦
        ⟨hcarrier (htau hr), huK n ⟨r, hr⟩⟩
    exact h.fun_const_smul (1 / 2 : ℝ)
  have hGInfCont : ContinuousOn (Operator.Family.Gram.chartGramOp (I := I) GInf alpha) (Icc beta psi ×ˢ K) :=
    co.continuousOn_chartGramOp Φ R bf hsrc htgt beta psi alpha hKchart hKc hcarrier
  have hALimCont : ContinuousOn ALim (Icc (0 : ℝ) L) := by
    have h := hGInfCont.comp hpairLim fun r hr => ⟨htau hr, huLimK ⟨r, hr⟩⟩
    exact h.fun_const_smul (1 / 2 : ℝ)
  have hGramUnif : TendstoUniformly
      (fun n (r : Icc (0 : ℝ) L) ↦
        Operator.Family.Gram.chartGramOp (I := I) (GSeq n) alpha
          (tau r.1, (u n).toFun r.1))
      (fun r ↦ Operator.Family.Gram.chartGramOp (I := I) GInf alpha
        (tau r.1, uLim.toFun r.1)) atTop := by
    simpa only [GSeq, GInf] using
      (co.tendstoUniformly_chartGramOp Φ R bf hsrc
        beta psi alpha hKchart hKc hGInfCont
        (tau := fun r : Icc (0 : ℝ) L ↦ tau r.1)
        (u := fun n r ↦ (u n).toFun r.1)
        (uLim := fun r ↦ uLim.toFun r.1)
        (fun r ↦ htau r.2) (Eventually.of_forall huK) huLimK hu)
  have hconv : TendstoUniformlyOn A ALim atTop (Icc (0 : ℝ) L) := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    simpa only [A, ALim, Function.comp_def] using
      (uniformContinuous_const_smul (1 / 2 : ℝ)).comp_tendstoUniformly hGramUnif
  have hself : ∀ n, ∀ᵐ r ∂timeMeasure L, IsSelfAdjoint (A n r) := fun n ↦
    Eventually.of_forall fun r ↦ by
      exact (IsSelfAdjoint.all (1 / 2 : ℝ)).smul
        (Operator.Family.Gram.chartGramOp_self (I := I) (GSeq n) alpha (tau r, (u n).toFun r))
  have hpos : ∀ n, ∀ᵐ r ∂timeMeasure L, ∀ x,
      0 ≤ inner ℝ (A n r x) x := fun n ↦ Eventually.of_forall fun r x ↦ by
    dsimp only [A]
    rw [smul_apply, real_inner_smul_left]
    exact mul_nonneg (by norm_num)
      (Operator.Family.Gram.chartGramOp_nonneg (I := I) (GSeq n) alpha (tau r, (u n).toFun r) x)
  have h := integral_inner_le_liminf_of_tendstoUniformlyOn A ALim hAcont hALimCont
    hconv hself hpos hL (fun n => (u n).deriv) uLim.deriv hdu
  dsimp only [A, ALim, GSeq, GInf] at h
  simpa only [smul_apply, real_inner_smul_left] using h

end Energy

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData
