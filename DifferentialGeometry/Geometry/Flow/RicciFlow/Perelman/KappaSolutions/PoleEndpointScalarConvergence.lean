module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.ClosedIntervalScalarConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RegularPoleRescalings

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

attribute [local instance] Compactness.Foundations.PointedFlowData.topology Compactness.Foundations.PointedFlowData.charted Compactness.Foundations.PointedFlowData.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.tendstoUniformlyOn_poleEndpoint_scalar
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    {a c : ℝ} (ha : 1 ≤ a) {K : Set P.M} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun k (z : ℝ × P.M) =>
        ((U).term (phi (co.φ k))).S.scalar (-z.1) (Phi.map (co.φ k) z.2))
      (fun z => metricScalarAt (co.gInf (1 - z.1)) z.2) atTop (Icc a c ×ˢ K) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨n, hn⟩ := exists_nat_ge (c - 1)
  have hslab : Icc (-(n : ℝ)) 0 ⊆ (Y).D.carrier := by
    intro s hs
    change s ∈ Neck.ancientTimeInterval.carrier
    simpa only [Neck.ancientTimeInterval_carrier, mem_Iic] using hs.2
  have hregular : Ico (-(n : ℝ)) 0 ⊆ (Y).D.regular := by
    intro s hs
    change s ∈ Neck.ancientTimeInterval.regular
    simpa only [Neck.ancientTimeInterval_regular, mem_Iio] using hs.2
  have hconv := Compactness.Fields.FlowMetricConvergenceData.tendstoUniformlyOn_scalar_on_closed_interval
    Phi R bf hsrc htgt (Compactness.Fields.Open.HalfLineMetricConvergenceData.atWindow Phi co n) hslab hregular hK
  rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
  intro epsilon hepsilon
  filter_upwards [hconv epsilon hepsilon] with k hk
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have hs : (1 - t, x) ∈ Icc (-(n : ℝ)) 0 ×ˢ K := by
    exact ⟨⟨by linarith only [ht.2, hn], by linarith only [ht.1, ha]⟩, hx⟩
  have hscalar : ((Y).term (phi (co.φ k))).S.scalar (1 - t)
        (Phi.map (co.φ k) x) =
      ((U).term (phi (co.φ k))).S.scalar (-t) (Phi.map (co.φ k) x) := by
    change metricScalarAt (((Y).term (phi (co.φ k))).S.metric (1 - t))
        (Phi.map (co.φ k) x) =
      metricScalarAt (((U).term (phi (co.φ k))).S.metric (-t))
        (Phi.map (co.φ k) x)
    rw [poleEndpointRescaledFlowSeq_metric_eq_shift]
    have htime : 1 - t - 1 = -t := by ring
    rw [htime]
    rfl
  simpa only [Compactness.Fields.Open.HalfLineMetricConvergenceData.atWindow, Function.comp_apply, hscalar] using
    hk (1 - t, x) hs

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions
