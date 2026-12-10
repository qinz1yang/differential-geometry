module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceScalarContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RegularPoleRescalings

public section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

attribute [local instance] Compactness.Foundations.PointedFlowData.topology Compactness.Foundations.PointedFlowData.charted Compactness.Foundations.PointedFlowData.smooth
  Compactness.Foundations.PointedFlowData.t2 Compactness.Foundations.PointedFlowData.sigmaCompact

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps.eventually_continuousOn_poleEndpoint_scalar_in_chart
    (Φ : Compactness.Foundations.PointedCGHMaps Y P phi) (η : ℕ → ℕ) (hη : Tendsto η atTop atTop)
    (x : P.M) {K : Set E} (hK : IsCompact K)
    (hKchart : K ⊆ (extChartAt I x).target) {a c : ℝ} (ha : 1 ≤ a) :
    ∀ᶠ k in atTop,
      ContinuousOn
        (fun z : E × ℝ =>
          ((U).term (phi (η k))).S.scalar (-z.2)
            (Φ.map (η k) ((extChartAt I x).symm z.1)))
        (K ×ˢ Icc a c) := by
  have hchart : ContinuousOn (extChartAt I x).symm K :=
    (continuousOn_extChartAt_symm (I := I) x).mono hKchart
  have hcompact : IsCompact ((extChartAt I x).symm '' K) :=
    hK.image_of_continuousOn hchart
  have hsource := Φ.eventually_continuousOn_scalar η hη
    (J := (Y).D.carrier) Subset.rfl hcompact
  filter_upwards [hsource] with k hk
  have hpair : ContinuousOn
      (fun z : E × ℝ => (1 - z.2, (extChartAt I x).symm z.1))
      (K ×ˢ Icc a c) :=
    (continuousOn_const.sub continuousOn_snd).prodMk
      (hchart.comp continuousOn_fst (fun _ hz => hz.1))
  have hmaps : MapsTo
      (fun z : E × ℝ => (1 - z.2, (extChartAt I x).symm z.1))
      (K ×ˢ Icc a c) ((Y).D.carrier ×ˢ ((extChartAt I x).symm '' K)) := by
    intro z hz
    refine ⟨?_, mem_image_of_mem _ hz.1⟩
    change 1 - z.2 ∈ Neck.ancientTimeInterval.carrier
    rw [Neck.ancientTimeInterval_carrier]
    change 1 - z.2 ≤ 0
    linarith [hz.2.1]
  have hpull : ContinuousOn
      (fun z : E × ℝ =>
        ((Y).term (phi (η k))).S.scalar (1 - z.2)
          (Φ.map (η k) ((extChartAt I x).symm z.1)))
      (K ×ˢ Icc a c) := by
    simpa only [Function.comp_def] using hk.comp hpair hmaps
  apply hpull.congr
  intro z _
  change metricScalarAt (((U).term (phi (η k))).S.metric (-z.2))
      (Φ.map (η k) ((extChartAt I x).symm z.1)) =
    metricScalarAt (((Y).term (phi (η k))).S.metric (1 - z.2))
      (Φ.map (η k) ((extChartAt I x).symm z.1))
  rw [poleEndpointRescaledFlowSeq_metric_eq_shift]
  have htime : 1 - z.2 - 1 = -z.2 := by ring
  rw [htime]
  rfl

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions
