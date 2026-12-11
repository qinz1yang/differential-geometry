module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PointedPullbackExtensions
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.Equation

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

open Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Foundations.PointedFlowData.topology Foundations.PointedFlowData.charted Foundations.PointedFlowData.smooth
  Foundations.PointedFlowData.t2 Foundations.PointedFlowData.sigmaCompact

theorem inner_le_of_eventually_source_inner_le
    (Phi : Foundations.PointedCGHMaps X P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc)
    {s t : ℝ} (hs : s ≤ 0) (ht : t ≤ 0)
    (horder : ∀ᶠ k in atTop, ∀ (y : (X.term (phi (co.φ k))).M)
      (w : TangentSpace I y),
      ((X.term (phi (co.φ k))).S.metric s).inner y w w ≤
        ((X.term (phi (co.φ k))).S.metric t).inner y w w)
    (x : P.M) (v : TangentSpace I x) :
    (co.gInf s).inner x v v ≤ (co.gInf t).inner x v v := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hconv (r : ℝ) (hr : r ≤ 0) :
      Tendsto (fun k => (gSeqExt Phi R bf hsrc (co.φ k) r).inner x v v)
        atTop (𝓝 ((co.gInf r).inner x v v)) := by
    obtain ⟨n, hn⟩ := exists_nat_ge (-r)
    have hrwin : r ∈ Icc (-(n : ℝ)) 0 := ⟨by linarith, hr⟩
    apply DifferentialGeometry.Geometry.Metric.Convergence.metricInner_tendsto
      (fun k => gSeqExt Phi R bf hsrc (co.φ k) r) (co.gInf r) R x
    intro epsilon hepsilon
    obtain ⟨N, hN⟩ := (co.convergenceOn n).convergencePt {x} isCompact_singleton 0
      epsilon hepsilon
    exact ⟨N, fun k hk => hN k hk r hrwin 0 le_rfl x (mem_singleton x)⟩
  apply le_of_tendsto_of_tendsto (hconv s hs) (hconv t ht)
  have hpull := co.strictMono.tendsto_atTop.eventually
    (DifferentialGeometry.RicciFlow.Compactness.Fields.eventually_gSeqExt_eq_pullback
      Phi R bf hsrc {x} isCompact_singleton)
  filter_upwards [hpull, horder] with k hk hle
  obtain ⟨U, _hU, hxU, _hsource, heq⟩ := hk
  rw [heq s x (hxU (mem_singleton x)) v v, heq t x (hxU (mem_singleton x)) v v]
  exact hle _ _

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

end
