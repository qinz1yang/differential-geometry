module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedLengthContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointReducedLengthEquicontinuity

import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Topology.MetricSpace.Basic

@[expose] public section

noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open _root_.Bundle Filter _root_.Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

attribute [local instance] PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact

private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem eventually_continuousOn_poleEndpoint_redLength_on_compact_time_interval
    [ConnectedSpace P.M]
    (Phi : PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi} {htgt : TargetIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {A a c : ℝ} (ha : 0 < a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0 p
      (q (phi (co.φ k))) 1 ≤ A) :
    ∀ᶠ k in atTop, ContinuousOn
      (fun z : P.M × ℝ => redLength ((U).term (phi (co.φ k))).S 0 p
        (Phi.map (co.φ k) z.1) z.2) (J ×ˢ Icc a c) := by
  have _hcomplete := hR
  obtain ⟨m, hm⟩ := Phi.source_subset hJ
  refine (hbase.and
    (co.strictMono.tendsto_atTop.eventually (eventually_ge_atTop m))).mono ?_
  rintro k ⟨_hbasek, hk⟩
  have hmap : ContinuousOn (Phi.map (co.φ k)) J :=
    (Phi.partialDiffeomorph (co.φ k)).contMDiffOn_toFun.continuousOn.mono
      (hm (co.φ k) hk)
  have hpair : ContinuousOn
      (fun z : P.M × ℝ => (z.2, Phi.map (co.φ k) z.1)) (J ×ˢ Icc a c) :=
    continuousOn_snd.prodMk
      (hmap.comp continuousOn_fst (fun _ hz => hz.1))
  have hc := continuousOn_redLength_space_time_of_ancient
    (E := E) (H := H) (I := I) ((U).term (phi (co.φ k)))
    (kappa := kappa (phi (co.φ k))) (hancient (phi (co.φ k))) p
  have hsub : MapsTo (fun z : P.M × ℝ => (z.2, Phi.map (co.φ k) z.1))
      (J ×ˢ Icc a c) (Ioi 0 ×ˢ univ) :=
    fun _ hz => ⟨ha.trans_le hz.2.1, mem_univ _⟩
  apply (hc.comp hpair hsub).congr
  intro z _
  rfl

end HalfLineMetricConvergenceData

end DifferentialGeometry.CheegerGromovCompactness
