module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSplitSurface
public import DifferentialGeometry.Geometry.Comparison.Volume.Cylinder
public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientAscrInfinite
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AscrCurvatureNormalization
public import DifferentialGeometry.Geometry.Comparison.Volume.PointedAVR
public import DifferentialGeometry.Geometry.Comparison.Volume.AsymptoticVolumeRatio
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AscrFlowCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AscrLimitGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalNormalizedLine
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

@[expose] public section

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance ancientAscrAllTimesTopology : TopologicalSpace F.M := F.topology
local instance ancientAscrAllTimesCharted : ChartedSpace H F.M := F.charted
local instance ancientAscrAllTimesSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientAscrAllTimesC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)

theorem ancientKappaThree_ascr_eq_top {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (hnoncompact : NoncompactSpace F.M) (t0 : ℝ) (ht0 : t0 ∈ D.carrier) (p : F.M) :
    asymptoticScalarCurvatureRatio (I := I) (F.S.metric t0) p = ⊤ := by
  have ht0le : t0 ≤ 0 := by
    simpa only [hF.carrier_eq, Set.mem_Iic] using ht0
  obtain ⟨hQ, hdata⟩ :=
    ancientKappa_exists_curvatureNormalization_ascr F hF t0 ht0le p
  let G := curvatureNormalizedFlow F hF.carrier_eq hF.regular_eq
    t0 (F.S.scalar t0 p) hQ ht0 p
  have hG : IsAncientKappaSolution (I := I) kappa G := hdata.1
  have hnoncompactG : @NoncompactSpace G.M G.topology := by
    change @NoncompactSpace F.M F.topology
    exact hnoncompact
  have hascr :
      @asymptoticScalarCurvatureRatio E _ _ _ _ H _ I F.M F.topology F.charted F.smooth
      (G.S.metric 0) p =
      asymptoticScalarCurvatureRatio (F.S.metric t0) p := hdata.2.2 p
  calc
    asymptoticScalarCurvatureRatio (F.S.metric t0) p =
        @asymptoticScalarCurvatureRatio E _ _ _ _ H _ I F.M F.topology F.charted F.smooth
          (G.S.metric 0) p :=
      hascr.symm
    _ = ⊤ := ancientKappaThree_terminal_ascr_eq_top G hG hdim hnoncompactG p

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
end

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff ENNReal

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) Neck.ancientTimeInterval)

local instance ancientSplitAvrBaseTopology : TopologicalSpace F.M := F.topology
local instance ancientSplitAvrBaseCharted : ChartedSpace H F.M := F.charted
local instance ancientSplitAvrBaseSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientSplitAvrBaseT2 : T2Space F.M := F.t2
local instance ancientSplitAvrBaseSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance ancientSplitAvrBaseInhabited : Inhabited F.M := ⟨F.basepoint⟩
local instance ancientSplitAvrBaseLocallyPathConnected : LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
local instance ancientSplitAvrBaseSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

theorem ancientKappa_null_plane_asymptoticVolumeRatio_eq_zero {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (x₀ : F.M) (v₀ w₀ : TangentSpace I x₀)
    (hplane : 0 <
      (F.S.metric t₀).inner x₀ v₀ v₀ *
        (F.S.metric t₀).inner x₀ w₀ w₀ -
          ((F.S.metric t₀).inner x₀ v₀ w₀) ^ 2)
    (hnull : F.S.rm04 t₀ x₀ (vec4 (I := I) v₀ w₀ w₀ v₀) = 0) :
    ∀ t : ℝ, t ≤ 0 → ∀ p : F.M,
      DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I) (F.S.metric t) p = 0 := by
  obtain ⟨T, hT, Psi, hproduct⟩ := ancientKappa_null_plane_fixed_round_cylinder
    F hF hdim t₀ ht₀ x₀ v₀ w₀ hplane hnull
  let _ : ConnectedSpace F.M := hF.connected
  intro t ht p
  have hscale : 0 < 2 * (T - t) := by linarith
  let hSphere : SmoothRiemannianMetric (𝓡 2) SphereTwo :=
    scaleMetric (2 * (T - t)) hscale
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
  have hslice : ∀ (x : SphereTwo) (s : ℝ)
      (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      (UniversalCover.liftedMetric (I := I) (F.S.metric t)).inner (Psi (x, s))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (v, a))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (w, b)) =
        hSphere.inner x v w + a * b := by
    intro x s v w a b
    simpa only [hSphere, scaleMetric_inner] using hproduct t ht x s v w a b
  exact DifferentialGeometry.Geometry.Comparison.Volume.cylinderCover_asymptoticVolumeRatio_eq_zero (I := I)
    (F.S.metric t) hdim hSphere Psi hslice p

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section Terminal

variable (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance ancientAvrTerminalTopology : TopologicalSpace F.M := F.topology
local instance ancientAvrTerminalCharted : ChartedSpace H F.M := F.charted
local instance ancientAvrTerminalSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientAvrTerminalT2 : T2Space F.M := F.t2
local instance ancientAvrTerminalSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance ancientAvrTerminalTangentT2 : T2Space (TangentBundle I F.M) :=
  F.t2TangentBundle

theorem ancientKappaThree_terminal_avr_eq_zero {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (hnoncompact : NoncompactSpace F.M) (p : F.M) :
    DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I) (F.S.metric 0) p = 0 := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let _ : ConnectedSpace F.M := hF.connected
  let hK : KLim kappa F := ancientKappaThree_toKLim F hF hdim
  have hcompleteSource : RiemannianMetricComplete (I := I) (F.S.metric 0) :=
    ⟨hF.complete 0 (by simp)⟩
  have hoperator (z : F.M) :
      metricAlgebraicCurvatureTensorAt (I := I) (F.S.metric 0) z ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M) := by
    apply mem_algebraicCurvatureOperatorNonnegativeCone.mpr
    intro n c v w
    have h := hF.nonnegativeCurvatureOperator 0 (by simp) z n c v w
    simpa only [algebraicCurvatureOperatorQuadraticEval,
      metricAlgebraicCurvatureTensorAt, tensor04StandardAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04,
      metricRm04_apply] using h
  have hRicSource : RicciBoundedBelow (I := I) (F.S.metric 0) 0 := by
    intro z v
    rw [zero_mul, ← metricRicciAt_apply_eq_ricciTensor]
    exact metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
      (F.S.metric 0) z (hoperator z) v
  obtain ⟨x, r, eps, hQ, _hr, heps, _hanti, _hepsLimit, _hdisjoint,
      hescape, _hQr, _hratio, hexpand, hscaled, _hlarge, hlocal,
      _hterms, _hbase, _hRm, L, phi, hphi, Phi,
      hconnected, hcomplete, hconv⟩ :=
    ancientKappaThree_exists_ascr_ancient_limit F hF hdim hnoncompact p
  have hlocal4 (i : ℕ) (z : F.M)
      (hz : (riemannianEDistOf (I := I) (F.S.metric 0) z (x i)).toReal < r i) :
      F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i) := by
    exact (hlocal i z hz).trans (mul_le_mul_of_nonneg_right
      (by linarith [(heps i).2]) (hQ i).le)
  have hconvCanonical : ∀ t ≤ (0 : ℝ),
      ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I)
          (Phi.atTime (X := terminalCurvatureNormalizedFlowSeq F hK x hQ)
            (L := L) (phi := phi) t),
        ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
          (I := I) (Phi.atTime (X := terminalCurvatureNormalizedFlowSeq F hK x hQ)
            (L := L) (phi := phi) t) k := by
    intro t ht
    obtain ⟨C, hcanonical, _hreference⟩ := hconv t ht
    exact ⟨C, hcanonical⟩
  have hlimit := terminalCurvatureNormalizedFlowSeq_ancient_limit_geometry
    F hF hK hdim x r hQ hlocal4 hexpand L phi hphi Phi
      hconnected hcomplete hconvCanonical
  let _ : TopologicalSpace L.M := L.topology
  let _ : ChartedSpace H L.M := L.charted
  let _ : IsManifold I ∞ L.M := L.smooth
  let _ : T2Space L.M := L.t2
  let _ : SigmaCompactSpace L.M := L.sigmaCompact
  obtain ⟨C, hcanonical, hreference⟩ := hconv 0 le_rfl
  obtain ⟨a, b, hplane, hnull⟩ :=
    exists_null_plane_of_terminalCurvatureNormalizedFlowSeq_limit
      F hK (by omega) p x hQ hescape hscaled hphi
        (Phi.atTime (X := terminalCurvatureNormalizedFlowSeq F hK x hQ)
          (L := L) (phi := phi) 0) C hcanonical hreference
        (hcomplete 0 le_rfl) hconnected L.basepoint
  have hnullFlow : L.S.rm04 0 L.basepoint (vec4 (I := I) a b b a) = 0 := by
    change metricRm04At (I := I) (L.S.metric 0) L.basepoint
      (vec4 (I := I) a b b a) = 0
    exact (metricRm04StandardAt_apply (I := I) (L.S.metric 0)
      L.basepoint a b b a).symm.trans hnull
  have hzero : DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I) (L.S.metric 0) L.basepoint = 0 :=
    ancientKappa_null_plane_asymptoticVolumeRatio_eq_zero L hlimit.1 hdim
      0 le_rfl L.basepoint a b hplane hnullFlow 0 le_rfl L.basepoint
  let v := DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I) (F.S.metric 0) p
  have hsource (i : ℕ) : v ≤
      @DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio E _ _ _ H _ I F.M F.topology F.charted F.smooth
        F.t2 F.sigmaCompact
      (((terminalCurvatureNormalizedFlowSeq F hK x hQ).atZero (I := I)).obj i).metric
        (x i) := by
    rw [terminalCurvatureNormalizedFlowSeq_metric, DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio_scaleMetric]
    change v ≤ DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio
      (F.S.metric 0) (x i)
    exact (DifferentialGeometry.Geometry.Comparison.Volume.AsymptoticVolumeRatio.asymptoticVolumeRatio_basepoint_eq
      (F.S.metric 0) hcompleteSource hRicSource p (x i)).le
  have hlower := DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio_lower_of_pointed_metric_convergence
    C hreference (hcomplete 0 le_rfl) v hsource
  change v ≤ DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio
    (L.S.metric 0) L.basepoint at hlower
  have hzero' : DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio
      (L.S.metric 0) L.basepoint = 0 := hzero
  rw [hzero'] at hlower
  exact le_antisymm hlower bot_le

end Terminal

section AllTimes

variable {D : Analysis.TimeInterval.RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance ancientAvrAllTimesTopology : TopologicalSpace F.M := F.topology
local instance ancientAvrAllTimesCharted : ChartedSpace H F.M := F.charted
local instance ancientAvrAllTimesSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientAvrAllTimesC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
local instance ancientAvrAllTimesT2 : T2Space F.M := F.t2
local instance ancientAvrAllTimesSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem ancientKappaThree_avr_eq_zero {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (hnoncompact : NoncompactSpace F.M) (t0 : ℝ) (ht0 : t0 ∈ D.carrier) (p : F.M) :
    DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I) (F.S.metric t0) p = 0 := by
  have ht0le : t0 ≤ 0 := by
    simpa only [hF.carrier_eq, Set.mem_Iic] using ht0
  obtain ⟨hQ, hdata⟩ :=
    ancientKappa_exists_curvatureNormalization_ascr F hF t0 ht0le p
  let G := curvatureNormalizedFlow F hF.carrier_eq hF.regular_eq
    t0 (F.S.scalar t0 p) hQ ht0 p
  have hG : IsAncientKappaSolution (I := I) kappa G := hdata.1
  have hnoncompactG : @NoncompactSpace G.M G.topology := by
    change @NoncompactSpace F.M F.topology
    exact hnoncompact
  have havr :
      @DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio E _ _ _ H _ I F.M F.topology F.charted F.smooth
        F.t2 F.sigmaCompact (G.S.metric 0) p =
      DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (F.S.metric t0) p := by
    change DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I) (M := F.M)
      (scaleMetric (F.S.scalar t0 p) hQ
        (F.S.metric (parabolicTime t0 (F.S.scalar t0 p) 0))) p = _
    rw [parabolicTime_zero, DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio_scaleMetric]
  exact havr.symm.trans
    (ancientKappaThree_terminal_avr_eq_zero G hG hdim hnoncompactG p)

theorem ancientKappaThree_ascr_eq_top_and_avr_eq_zero {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (hnoncompact : NoncompactSpace F.M) (t0 : ℝ) (ht0 : t0 ∈ D.carrier) (p : F.M) :
    asymptoticScalarCurvatureRatio (I := I) (F.S.metric t0) p = ⊤ ∧
      DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I) (F.S.metric t0) p = 0 :=
  ⟨ancientKappaThree_ascr_eq_top F hF hdim hnoncompact t0 ht0 p,
    ancientKappaThree_avr_eq_zero F hF hdim hnoncompact t0 ht0 p⟩

end AllTimes

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
