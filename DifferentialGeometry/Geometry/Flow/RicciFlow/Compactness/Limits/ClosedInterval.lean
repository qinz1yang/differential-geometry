module

public import DifferentialGeometry.Geometry.Curvature.Family.Regularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.Regularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.Restriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Regularity
public import DifferentialGeometry.Geometry.Metric.Convergence.Time.ChartJets

public section

section

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Foundations.PointedFlowSeq (I := I)} {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
  {subseq : ℕ → ℕ} {Φ : Foundations.PointedCGHMaps (I := I) X P subseq}

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem isSolutionOn_closed
    {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily Φ} {hsrc : SourceIsSigmaCompact Φ} (htgt : TargetIsSigmaCompact Φ)
    {a b : ℝ} (hab : a < b)
    (hcarrier : X.D.carrier = Icc a b) (hregular : Ioo a b ⊆ X.D.regular)
    (co : FlowMetricConvergenceData Φ R bf hsrc a b)
    (htime : ∀ K : Set P.M, IsCompact K → ∀ p : ℕ, ∀ᶠ k in atTop,
      ∃ L : ℝ, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ q ≤ p, ∀ x ∈ K,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (gSeqExt Φ R bf hsrc k s)
          (gSeqExt Φ R bf hsrc k t) R x ≤ L * |s - t|) :
    IsSolutionOn ({ metric := co.gInf } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := P.M)) (X.D) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : IsManifold I 1 P.M := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold I 2 P.M := IsManifold.of_le (n := ∞) (by decide)
  have hcar : X.D.carrier ⊆ Icc a b := hcarrier.subset
  have hjets := co.gramJets_of_stage (Φ := Φ) (by
    intro r p i j C hC hCt
    have hK : IsCompact ((extChartAt I p).symm '' C) :=
      hC.image_of_continuousOn ((continuousOn_extChartAt_symm (I := I) p).mono hCt)
    filter_upwards [co.strictMono.tendsto_atTop.eventually (htime _ hK r)] with k hk
    obtain ⟨L, hL⟩ := hk
    exact DifferentialGeometry.Geometry.Metric.Convergence.Time.chartGram_jets_continuousOn_of_metric_time_lipschitz
      (gSeqExt Φ R bf hsrc (co.φ k)) R (Icc a b) p r hC hCt hL i j)
  have hgram := co.gramSmoothIcc (htgt := htgt) (Φ := Φ) hab hcar hregular hjets
  apply isSolutionOn_of_reg co.gInf (FlowMetricConvergenceData.metricSmooth (htgt := htgt) (Φ := Φ) hcarrier co)
    (fun t ht x v w => FlowMetricConvergenceData.metricPDE_regular (htgt := htgt) (Φ := Φ) hcar co ht x v w)
  · simpa only [hcarrier] using DifferentialGeometry.Geometry.Curvature.scalarCont_of_joint co.gInf (Icc a b)
      hgram
  · intro t ht x
    rw [hcarrier] at ht ⊢
    exact scalarTime_of_joint co.gInf (Icc a b) (uniqueDiffOn_Icc hab) hgram t ht x
  · simpa only [hcarrier] using
      (DifferentialGeometry.Geometry.Curvature.continuousOn_ricci_riemann_scalar_of_chartGram
        co.gInf (Icc a b) hgram).1
  · simpa only [hcarrier] using DifferentialGeometry.Geometry.Curvature.rm04Cont_of_joint co.gInf (Icc a b)
      hgram

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData

end

end

section

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Foundations.PointedFlowSeq (I := I)} {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
  {subseq : ℕ → ℕ} {Φ : Foundations.PointedCGHMaps (I := I) X P subseq}

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem isSolutionOn_closed_interval
    {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily Φ} {hsrc : SourceIsSigmaCompact Φ} (htgt : TargetIsSigmaCompact Φ)
    {a b : ℝ} (hab : a < b)
    (hcarrier : Icc a b ⊆ X.D.carrier) (hregular : Ioo a b ⊆ X.D.regular)
    (co : FlowMetricConvergenceData Φ R bf hsrc a b)
    (htime : ∀ K : Set P.M, IsCompact K → ∀ p : ℕ, ∀ᶠ k in atTop,
      ∃ L : ℝ, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ q ≤ p, ∀ x ∈ K,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (gSeqExt Φ R bf hsrc k s)
          (gSeqExt Φ R bf hsrc k t) R x ≤ L * |s - t|) :
    IsSolutionOn ({ metric := co.gInf } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := P.M)) (Analysis.TimeInterval.RealTimeInterval.closed a b hab.le) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let D := Analysis.TimeInterval.RealTimeInterval.closed a b hab.le
  let Y : Foundations.PointedFlowSeq (I := I) := {
    D := D
    term := fun i => (X.term i).timeRestrict D hcarrier hregular }
  let Ψ : Foundations.PointedCGHMaps (I := I) Y P subseq := {
    partialDiffeomorph := Φ.partialDiffeomorph
    source_exhausts := Φ.source_exhausts
    base_mem := Φ.base_mem
    basepoint_map := Φ.basepoint_map }
  let cut : BumpFamily Ψ := {
    grow := bf.grow
    grow_compact := bf.grow_compact
    grow_subset := bf.grow_subset
    grow_cover := bf.grow_cover
    chi := bf.chi
    chi_smooth := bf.chi_smooth
    chi_mem_Icc := bf.chi_mem_Icc
    chi_support := bf.chi_support
    chi_one := bf.chi_one }
  have hsrc' : SourceIsSigmaCompact Ψ := hsrc
  have htgt' : TargetIsSigmaCompact Ψ := htgt
  have hG : gSeqExt Ψ R cut hsrc' = gSeqExt Φ R bf hsrc := rfl
  let co' : FlowMetricConvergenceData Ψ R cut hsrc' a b := {
    φ := co.φ
    strictMono := co.strictMono
    gInf := co.gInf
    convergence := by simpa only [hG] using co.convergence
    convergencePt := by simpa only [hG] using co.convergencePt }
  exact co'.isSolutionOn_closed (htgt := htgt') hab rfl Subset.rfl (by simpa only [hG] using htime)

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData

end

end
