module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.MetricExtension
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.Completeness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PointedPullbackExtensions
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.MetricSlices
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.ClosedInterval
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Locality
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange

public section

section

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

open Filter Set
open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem isSolutionOn_of_time_lipschitz
    (Phi : Foundations.PointedCGHMaps X P subseq) {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi} (htgt : TargetIsSigmaCompact Phi)
    (co : HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcarrier : X.D.carrier = Iic 0) (hregular : Iio 0 ⊆ X.D.regular)
    (htime : ∀ n : ℕ, ∀ K : Set P.M, IsCompact K → ∀ p : ℕ, ∀ᶠ k in atTop,
      ∃ L : ℝ, ∀ s ∈ Icc (-(n : ℝ)) 0, ∀ t ∈ Icc (-(n : ℝ)) 0,
        ∀ q ≤ p, ∀ x ∈ K,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (gSeqExt Phi R bf hsrc k s)
            (gSeqExt Phi R bf hsrc k t) R x ≤ L * |s - t|) :
    IsSolutionOn ({ metric := co.gInf } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := P.M)) (X.D) := by
  let S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := P.M) := { metric := co.gInf }
  apply isSolutionOn_of_closed_backward_windows S hcarrier.subset
  intro n
  have hab : -((n + 1 : ℕ) : ℝ) < 0 := neg_neg_of_pos (by exact_mod_cast Nat.succ_pos n)
  have hcar : Icc (-((n + 1 : ℕ) : ℝ)) 0 ⊆ X.D.carrier := by
    rw [hcarrier]
    exact Icc_subset_Iic_self
  have hreg : Ioo (-((n + 1 : ℕ) : ℝ)) 0 ⊆ X.D.regular :=
    Ioo_subset_Iio_self.trans hregular
  have hsol := (HalfLineMetricConvergenceData.atWindow Phi co (n + 1)).isSolutionOn_closed_interval
    (htgt := htgt) hab hcar hreg (htime (n + 1))
  have htransfer (a : ℝ) (ha : a ≤ 0) (heq : a = -((n + 1 : ℕ) : ℝ)) :
      IsSolutionOn ({ metric := co.gInf } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := P.M)) (Analysis.TimeInterval.RealTimeInterval.closed a 0 ha) := by
    subst a
    exact hsol
  exact htransfer (0 - ((n + 1 : ℕ) : ℝ)) (sub_le_self _ (Nat.cast_nonneg _))
    (zero_sub _)

omit [I.Boundaryless] in
theorem metricComplete_of_eventually_lower
    (Phi : Foundations.PointedCGHMaps X P subseq) {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc)
    (hR : Compactness.CheegerGromov.Pointed.MetricComplete ({ P with metric := R } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)))
    {t c : ℝ} (ht : t ≤ 0) (hc : 0 < c)
    (hlower : ∀ x : P.M, ∀ v : TangentSpace I x, ∀ᶠ k in atTop,
      c * R.inner x v v ≤ (gSeqExt Phi R bf hsrc (co.φ k) t).inner x v v) :
    Compactness.CheegerGromov.Pointed.MetricComplete ({ P with metric := co.gInf t } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨n, hn⟩ := exists_nat_ge (-t)
  have htwin : t ∈ Icc (-(n : ℝ)) 0 := ⟨by linarith, ht⟩
  have hlow : ∀ x : P.M, ∀ v : TangentSpace I x,
      c * R.inner x v v ≤ (co.gInf t).inner x v v := by
    intro x v
    have hinner : Tendsto
        (fun k => (gSeqExt Phi R bf hsrc (co.φ k) t).inner x v v)
        atTop (𝓝 ((co.gInf t).inner x v v)) := by
      apply DifferentialGeometry.Geometry.Metric.Convergence.metricInner_tendsto (fun k => gSeqExt Phi R bf hsrc (co.φ k) t)
        (co.gInf t) R x
      intro epsilon hepsilon
      obtain ⟨N, hN⟩ := (co.convergenceOn n).convergencePt {x} isCompact_singleton 0
        epsilon hepsilon
      exact ⟨N, fun k hk => hN k hk t htwin 0 le_rfl x (mem_singleton x)⟩
    exact ge_of_tendsto hinner (hlower x v)
  exact Compactness.CheegerGromov.Pointed.MetricComplete.complete_of_lower ({ P with metric := R } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I))
    hR (co.gInf t) c hc hlow

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

end

end

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

open Set
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem canonical_metric_convergence
    (Phi : Foundations.PointedCGHMaps X P subseq) {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc)
    {t : ℝ} (ht : t ≤ 0) :
    DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts
      (fun k => gSeqExt Phi R bf hsrc (co.φ k) t) (co.gInf t) (co.gInf t) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨n, hn⟩ := exists_nat_ge (-t)
  have htwin : t ∈ Icc (-(n : ℝ)) 0 := ⟨by linarith, ht⟩
  have hconv : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts
      (fun k => gSeqExt Phi R bf hsrc (co.φ k) t) (co.gInf t) R := by
    intro K hK p epsilon hepsilon
    obtain ⟨N, hN⟩ := (co.convergenceOn n).convergence K hK p epsilon hepsilon
    exact ⟨N, fun k hk => hN k hk t htwin⟩
  exact hconv.change_reference (co.gInf t)

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

end

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

open Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Foundations.PointedFlowData.topology Foundations.PointedFlowData.charted Foundations.PointedFlowData.smooth
  Foundations.PointedFlowData.t2 Foundations.PointedFlowData.sigmaCompact

theorem exists_canonicalMetricConvergenceData
    {X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}
    (Phi : Foundations.PointedCGHMaps X P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc) {t : ℝ} (ht : t ≤ 0) :
    let Psi := (Phi.compSubseq co.φ co.strictMono).atTimeWithMetric t (co.gInf t)
    ∃ C : Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData Psi,
      (∀ k, C.domain k = Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData Psi k) ∧
      (∀ k,
        let D := C.domain k
        letI : TopologicalSpace (Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain Psi k) := D.topology
        letI : ChartedSpace H (Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain Psi k) := D.charted
        letI : IsManifold I ∞ (Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain Psi k) := D.smooth
        D.referenceMetric = D.limitMetric) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let Gseq : ℕ → SmoothRiemannianMetric I P.M :=
    fun k => gSeqExt (I := I) (X := X) (P := P) (subseq := phi)
      Phi R bf hsrc (co.φ k) t
  have hconv : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (I := I) Gseq (co.gInf t) (co.gInf t) :=
    HalfLineMetricConvergenceData.canonical_metric_convergence
      (I := I) (X := X) (P := P) (subseq := phi) Phi co ht
  have hlocal : ∀ K : Set P.M, IsCompact K → ∀ᶠ k in atTop,
      ∃ U : Set P.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source (co.φ k) ∧
        ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (Gseq k).inner x v w = ((X.term (phi (co.φ k))).S.metric t).inner
            (Phi.map (co.φ k) x) (mfderiv I I (Phi.map (co.φ k)) x v)
              (mfderiv I I (Phi.map (co.φ k)) x w) := by
    intro K hK
    have hG := co.strictMono.tendsto_atTop.eventually
      (DifferentialGeometry.RicciFlow.Compactness.Fields.eventually_gSeqExt_eq_pullback
        Phi R bf hsrc K hK)
    filter_upwards [hG] with k hk
    obtain ⟨U, hU, hKU, hUsrc, hGk⟩ := hk
    exact ⟨U, hU, hKU, hUsrc, hGk t⟩
  let Q : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I) :=
    { P with metric := co.gInf t }
  let Psi : Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := I) (X.atTime t) Q (phi ∘ co.φ) :=
    (Phi.compSubseq co.φ co.strictMono).atTimeWithMetric t (co.gInf t)
  refine Compactness.CheegerGromov.Pointed.exists_canonicalMetricConvergenceData_of_metric_extension
    (I := I) (X := X.atTime t) (P := Q) (phi := phi ∘ co.φ) Psi Gseq ?_ ?_
  · change DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts Gseq (co.gInf t) (co.gInf t)
    exact hconv
  · exact hlocal

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

end
