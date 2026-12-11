module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.Completeness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PointedLowerBound

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

open Set Filter
open DifferentialGeometry.RicciFlow.Compactness.Fields
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

attribute [local instance] Foundations.PointedFlowData.topology Foundations.PointedFlowData.charted
  Foundations.PointedFlowData.smooth Foundations.PointedFlowData.t2 Foundations.PointedFlowData.sigmaCompact
  Foundations.PointedFlowData.t2TangentBundle Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem metric_lower_on_window_of_pointed_convergence
    (X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I))
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}
    (hphi : Tendsto phi atTop atTop)
    (F : Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := I) (X.atZero (I := I)) P phi)
    (C0 : Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData F)
    (hcanonical : ∀ i, C0.domain i = Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData F i)
    (hlower : ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in atTop, ∀ t ∈ Icc (-T) 0, ∀ x : (X.term i).M,
        ∀ v : TangentSpace I x,
          c * ((X.term i).S.metric 0).inner x v v ≤
            ((X.term i).S.metric t).inner x v v)
    {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (Compactness.Limits.pointedCGHMapsOfManifold X P phi F)}
    {hsrc : SourceIsSigmaCompact (Compactness.Limits.pointedCGHMapsOfManifold X P phi F)}
    (co : HalfLineMetricConvergenceData
      (Compactness.Limits.pointedCGHMapsOfManifold X P phi F) R bf hsrc) :
    ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧
      ∀ t ∈ Icc (-T) 0, ∀ x : P.M, ∀ v : TangentSpace I x,
        c * P.metric.inner x v v ≤ (co.gInf t).inner x v v := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  intro T hT
  obtain ⟨c, hc, hlowerPull⟩ :=
    exists_eventually_pointed_pullback_lower_bound_on_window X hphi F C0 hcanonical hlower T hT
  refine ⟨c, hc, ?_⟩
  intro t ht x v
  obtain ⟨n, hn⟩ := exists_nat_ge (-t)
  have htn : t ∈ Icc (-(n : ℝ)) 0 := ⟨by linarith, ht.2⟩
  have hconv := FlowMetricConvergenceData.metric_convergence_at
    (Compactness.Limits.pointedCGHMapsOfManifold X P phi F) R bf hsrc (-(n : ℝ)) 0
    (co.atWindow (Compactness.Limits.pointedCGHMapsOfManifold X P phi F) n) htn x v v
  apply ge_of_tendsto hconv
  filter_upwards [co.strictMono.tendsto_atTop.eventually
    (hlowerPull {x} isCompact_singleton)] with i hi
  exact hi.2 t ht x (mem_singleton x) v

theorem metric_complete_of_pointed_convergence
    (X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I))
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}
    (hphi : Tendsto phi atTop atTop)
    (F : Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := I) (X.atZero (I := I)) P phi)
    (C0 : Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData F)
    (hcanonical : ∀ i, C0.domain i = Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData F i)
    (hcompleteP : Compactness.CheegerGromov.Pointed.MetricComplete P)
    (hlower : ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in atTop, ∀ t ∈ Icc (-T) 0, ∀ x : (X.term i).M,
        ∀ v : TangentSpace I x,
          c * ((X.term i).S.metric 0).inner x v v ≤
            ((X.term i).S.metric t).inner x v v)
    {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (Compactness.Limits.pointedCGHMapsOfManifold X P phi F)}
    {hsrc : SourceIsSigmaCompact (Compactness.Limits.pointedCGHMapsOfManifold X P phi F)}
    (co : HalfLineMetricConvergenceData
      (Compactness.Limits.pointedCGHMapsOfManifold X P phi F) R bf hsrc)
    {t : ℝ} (ht : t ≤ 0) :
    Compactness.CheegerGromov.Pointed.MetricComplete ({ P with metric := co.gInf t } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)) := by
  obtain ⟨c, hc, hlowerLimit⟩ := metric_lower_on_window_of_pointed_convergence
    X hphi F C0 hcanonical hlower co (1 - t) (by linarith)
  exact Compactness.CheegerGromov.Pointed.MetricComplete.complete_of_lower P hcompleteP (co.gInf t) c hc
    (hlowerLimit t ⟨by linarith, ht⟩)

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData
