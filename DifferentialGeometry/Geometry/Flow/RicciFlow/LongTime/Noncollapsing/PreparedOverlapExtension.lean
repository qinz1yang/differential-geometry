module

public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeiling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.PreparedDistanceDataPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Backward
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling
public import DifferentialGeometry.Geometry.Metric.PullbackScaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionCompatibleFlows
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.CurveSpeedCalculus
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.ReducedAction
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Topology.LocallyConstant.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.CutLocus.Minimizer.Domain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Ray.SmoothExtension
public import DifferentialGeometry.Topology.Manifold.ZeroDimensional
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
public import DifferentialGeometry.Geometry.Metric.Noncollapsing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionBackwardStep
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryHorizonExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreHistoryExtendAt
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegion
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.TracedRegion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.SurgeryEventControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.InitialScalarUpperBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.PreparedTwoOverlapExtension
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.PreparedTwoOverlapExtension

public section

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.LongTime.Noncollapsing
universe u

private theorem exists_prepared_closed_birth_class_before_quality_with_native_certificate_with_reserve_quality
    (Dstar εReserve : ℝ) (hDstar : 0 < Dstar) (hεReserve : 0 < εReserve)
    (certificate : RetainedCoreHistory.{u} → Prop)
    (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (recenter : ℝ)
    (prepareClass : Surgery.PreparedClassProviderWithNative certificate fixed recenter)
    (ε C1 C2 C1s C2s Cs τmin Cbirth : ℝ) (Ctime Cgrad : ℝ≥0) (hε : 0 < ε)
    (hstr : 1 ≤ C1 ∧ 1 ≤ C2 ∧ 1 ≤ C1s ∧ 1 ≤ C2s ∧ 0 < τmin ∧ ε ≤ εStrong.{u})
    (analytic :
      ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B κ : ℝ), 0 < B → 0 < κ →
      ∃ (qcan qs Qbirth δmax ρmax εcap Dcap : ℝ) (mcap : ℕ),
        0 < qcan ∧ qcan ≤ qs ∧ qs ≤ Cs * qcan ∧
        max 1 (max qcan qs) ≤ Qbirth ∧
        0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧ 0 < Dcap ∧
      ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
        p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
        δbound ≤ δmax → ρbound ≤ ρmax → p₀.recenterConstant * δbound ≤ 1 / 2 →
      ∀ (K : RetainedCoreHistory.{u}) (_I : InitialIdentification P g K.toHistory)
        (p : CutoffParameters) (records : ∀ i, GeometricCutoffRecord K.toHistory i p),
        K.horizon ≤ B → K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
        K.NoncollapsedBefore κ ε K.horizon →
        Surgery.NativeEstimates K ε C1 C2 C1s C2s qcan qs τmin Ctime Cgrad ∧
        ∀ t : Icc (0 : ℝ) K.toHistory.horizon,
          (t : ℝ) < K.horizon → K.time (K.toHistory.activeStage t) = (t : ℝ) →
          K.toHistory.activeStage t ≠ 0 →
          ∀ y : (K.toHistory.stageAt t).Carrier,
            Qbirth < metricScalarAt (K.initialMetric (K.toHistory.activeStage t)) y →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (K.initialMetric (K.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε)
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ Qzero : ℝ, 0 < Qzero ∧
      (∀ (V : EventData.ObservedHistory.{u}), InitialIdentification P g V →
        ∀ y : (V.stage 0).Carrier, metricScalarAt (V.initialMetric 0) y < Qzero) ∧
    ∀ B : ℝ, 0 < B →
    ∃ (p₀ : CutoffParameters) (δb ρb εClass κClass κ qcan qs Qbirth Qall : ℝ),
      Dstar ≤ p₀.modelRadius ∧ p₀.modelAccuracy ≤ εReserve ∧
      2 ≤ p₀.modelOrder ∧ 32 * Qall * ρb ^ 2 ≤ 1 ∧
      (∃ C1h C2h qh : ℝ, 1 ≤ C1h ∧ 1 ≤ C2h ∧ C1h ≤ strongC1.{u} ε C1 ∧
        C2h ≤ strongC2.{u} ε C2 Cgrad ∧ qs ≤ qh ∧
        ∀ (V : RetainedCoreHistory.{u}) (_IV : InitialIdentification P g V.toHistory)
          (pV : CutoffParameters)
          (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
          V.horizon ≤ B → V.IsCanonicalCutoffRecordFamily p₀ δb ρb records →
          RecordHypFar (5 / 4) V records →
          V.EventSlabsStronglyCanonicalFull ε ε C1h C2h qh (Fin.last V.eventCount) ∧
          ∀ hfinal : V.time (Fin.last V.eventCount) < V.horizon,
            V.StronglyCanonicalBeforeFull (Fin.last V.eventCount)
              ((V.finalSlab hfinal).restrictIncoming le_rfl hfinal le_rfl) ε ε C1h C2h qh
              V.horizon) ∧
      p₀.fixed = fixed ∧ p₀.recenterConstant = recenter ∧
      0 < δb ∧ 0 < ρb ∧ 0 < εClass ∧ εClass < 1 / 11 ∧ 0 < κClass ∧ 0 < κ ∧
      0 < qcan ∧ qcan ≤ qs ∧ qs ≤ Cs * qcan ∧
      max 1 (max qcan qs) ≤ Qbirth ∧ Qall = max Qbirth Qzero ∧ 0 < Qall ∧
      DifferentialGeometry.Geometry.Neck.transitionEnd < p₀.modelRadius + 1 ∧
      p₀.recenterConstant * δb ≤ 1 / 2 ∧
      Surgery.PreparedGeometricObservationExtensionWithNative certificate P g B εClass κClass p₀ δb ρb ∧
      ∀ (V : RetainedCoreHistory.{u}) (_IV : InitialIdentification P g V.toHistory)
        (pV : CutoffParameters)
        (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
        V.horizon ≤ B → V.IsCanonicalCutoffRecordFamily p₀ δb ρb records →
        V.NoncollapsedBefore κ ε V.horizon ∧
        Surgery.NativeEstimates V ε C1 C2 C1s C2s qcan qs τmin Ctime Cgrad ∧
        ∀ t : Icc (0 : ℝ) V.toHistory.horizon,
          (t : ℝ) < V.horizon → V.time (V.toHistory.activeStage t) = (t : ℝ) →
          V.toHistory.activeStage t ≠ 0 →
          ∀ y : (V.toHistory.stageAt t).Carrier,
            Qbirth < metricScalarAt (V.initialMetric (V.toHistory.activeStage t)) y →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (V.initialMetric (V.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε := by
  obtain ⟨Qzero, hQzero, zeroBound⟩ := exists_scalar_lt_at_initial_metric P g
  refine ⟨Qzero, hQzero, zeroBound, ?_⟩
  intro B hB
  obtain ⟨εClass, κClass, hεClass, hεClass11, hκClass, prepare⟩ := prepareClass P g B hB
  obtain ⟨κ, hκ, enlarge⟩ :=
    Surgery.History.exists_noncollapsedBefore_radius_enlargement hκClass hεClass hε
  obtain ⟨qcan, qs, Qbirth, δAnal, ρAnal, εAnal, DAnal, mAnal,
    hqcan, hqs, hqsC, hQbirth, hδAnal, hρAnal, hεAnal, _hDAnal, control⟩ :=
    analytic P g B κ hB hκ
  have hU := native_strongFull_uniform_radial_spec.{u} hε hstr.2.2.2.2.2
  obtain ⟨qh, δS, ρS, εS, DS, mS, hqh, hδS, hρS, hεS, hDS, hX⟩ :=
    hU P g B hB C1 C2 C1s C2s qcan qs τmin Ctime Cgrad κ hstr.1 hstr.2.1 hstr.2.2.1
      hstr.2.2.2.1 hqcan hqs hstr.2.2.2.2.1 hκ
  have hQallPos : 0 < max Qbirth Qzero := hQzero.trans_le (le_max_right _ _)
  have hRoot : 0 < Real.sqrt (64 * max Qbirth Qzero) :=
    Real.sqrt_pos.2 (mul_pos (by norm_num) hQallPos)
  obtain ⟨p₀, δb, ρb, hfixed, hrc, hδb, hδAnalBound, hρb, hρRequest,
    haccRequest, hradRequest, hordRequest, hcap, hrec, classNC, extension⟩ :=
    prepare (min δAnal δS) (min (min ρAnal ρS) (Real.sqrt (64 * max Qbirth Qzero))⁻¹)
      (min (min εAnal εS) εReserve) (max (max DAnal DS) Dstar) (max (max mAnal mS) 2)
      (lt_min hδAnal hδS) (lt_min (lt_min hρAnal hρS) (inv_pos.mpr hRoot))
      (lt_min (lt_min hεAnal hεS) hεReserve) (hDstar.trans_le (le_max_right _ _))
  have hδAnalB : δb ≤ δAnal := hδAnalBound.trans (min_le_left _ _)
  have hδSB : δb ≤ δS := hδAnalBound.trans (min_le_right _ _)
  have hρAnalBound : ρb ≤ ρAnal :=
    hρRequest.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρSB : ρb ≤ ρS := hρRequest.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρRoot : ρb ≤ (Real.sqrt (64 * max Qbirth Qzero))⁻¹ :=
    hρRequest.trans (min_le_right _ _)
  have hacc : p₀.modelAccuracy ≤ εAnal :=
    haccRequest.trans ((min_le_left _ _).trans (min_le_left _ _))
  have haccS : p₀.modelAccuracy ≤ εS :=
    haccRequest.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrad : DAnal ≤ p₀.modelRadius :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hradRequest
  have hradS : DS ≤ p₀.modelRadius :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hradRequest
  have hord : mAnal ≤ p₀.modelOrder :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hordRequest
  have hordS : mS ≤ p₀.modelOrder :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hordRequest
  have hReserveRadius : Dstar ≤ p₀.modelRadius := (le_max_right _ _).trans hradRequest
  have hReserveAccuracy : p₀.modelAccuracy ≤ εReserve :=
    haccRequest.trans (min_le_right _ _)
  have hReserveOrder : 2 ≤ p₀.modelOrder := (le_max_right _ _).trans hordRequest
  have hReserveScale : 32 * max Qbirth Qzero * ρb ^ 2 ≤ 1 := by
    have hprod : ρb * Real.sqrt (64 * max Qbirth Qzero) ≤ 1 :=
      (le_div_iff₀ hRoot).mp (by simpa only [one_div] using hρRoot)
    have hprodSq : (ρb * Real.sqrt (64 * max Qbirth Qzero)) ^ 2 ≤ 1 := by
      simpa only [one_pow] using
        pow_le_pow_left₀ (mul_nonneg hρb.le (Real.sqrt_nonneg _)) hprod 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hQallPos.le)] at hprodSq
    nlinarith only [hprodSq]
  refine ⟨p₀, δb, ρb, εClass, κClass, κ, qcan, qs, Qbirth, max Qbirth Qzero,
    hReserveRadius, hReserveAccuracy, hReserveOrder, hReserveScale,
    ⟨strongC1.{u} ε C1, strongC2.{u} ε C2 Cgrad, qh,
      one_le_strongC1 hstr.1 ε, hstr.2.1.trans (C2_le_strongC2 ε C2 Cgrad), le_rfl, le_rfl,
      hqh, ?_⟩,
    hfixed, hrc, hδb, hρb, hεClass, hεClass11, hκClass, hκ,
    hqcan, hqs, hqsC, hQbirth, rfl, hQzero.trans_le (le_max_right _ _),
    hcap, hrec, extension, ?_⟩
  · intro V IV pV records hVB hclass hrecHyp
    have hnc := enlarge V V.horizon (classNC V IV pV records hVB hclass)
    exact hX p₀ δb ρb haccS hradS hordS hδSB hρSB hrec V IV pV records hVB hclass hrecHyp hnc
      (control p₀ δb ρb hacc hrad hord hδAnalB hρAnalBound hrec
        V IV pV records hVB hclass hnc).1
  · intro V IV pV records hVB hclass
    have hnc := enlarge V V.horizon (classNC V IV pV records hVB hclass)
    exact ⟨hnc, control p₀ δb ρb hacc hrad hord hδAnalB hρAnalBound hrec
      V IV pV records hVB hclass hnc⟩

theorem exists_prepared_closed_birth_class_before_quality_with_distance_scalars_with_reserve_quality
    (Dstar εReserve : ℝ) (hDstar : 0 < Dstar) (hεReserve : 0 < εReserve)
    (Cdist : ℝ≥0)
    (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (recenter : ℝ)
    (prepareClass : Surgery.PreparedDistanceClassProvider.{u} fixed recenter Cdist)
    (ε C1 C2 C1s C2s Cs τmin Cbirth : ℝ) (Ctime Cgrad : ℝ≥0) (hε : 0 < ε)
    (hstr : 1 ≤ C1 ∧ 1 ≤ C2 ∧ 1 ≤ C1s ∧ 1 ≤ C2s ∧ 0 < τmin ∧ ε ≤ εStrong.{u})
    (analytic :
      ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B κ : ℝ), 0 < B → 0 < κ →
      ∃ (qcan qs Qbirth δmax ρmax εcap Dcap : ℝ) (mcap : ℕ),
        0 < qcan ∧ qcan ≤ qs ∧ qs ≤ Cs * qcan ∧
        max 1 (max qcan qs) ≤ Qbirth ∧
        0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧ 0 < Dcap ∧
      ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
        p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
        δbound ≤ δmax → ρbound ≤ ρmax → p₀.recenterConstant * δbound ≤ 1 / 2 →
      ∀ (K : RetainedCoreHistory.{u}) (_I : InitialIdentification P g K.toHistory)
        (p : CutoffParameters) (records : ∀ i, GeometricCutoffRecord K.toHistory i p),
        K.horizon ≤ B → K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
        K.NoncollapsedBefore κ ε K.horizon →
        Surgery.NativeEstimates K ε C1 C2 C1s C2s qcan qs τmin Ctime Cgrad ∧
        ∀ t : Icc (0 : ℝ) K.toHistory.horizon,
          (t : ℝ) < K.horizon → K.time (K.toHistory.activeStage t) = (t : ℝ) →
          K.toHistory.activeStage t ≠ 0 →
          ∀ y : (K.toHistory.stageAt t).Carrier,
            Qbirth < metricScalarAt (K.initialMetric (K.toHistory.activeStage t)) y →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (K.initialMetric (K.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε)
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ Qzero : ℝ, 0 < Qzero ∧
      (∀ (V : EventData.ObservedHistory.{u}), InitialIdentification P g V →
        ∀ y : (V.stage 0).Carrier, metricScalarAt (V.initialMetric 0) y < Qzero) ∧
    ∀ B : ℝ, 0 < B →
    ∃ (p₀ : CutoffParameters) (δb ρb εClass κClass κ qcan qs Qbirth Qall : ℝ),
      Dstar ≤ p₀.modelRadius ∧ p₀.modelAccuracy ≤ εReserve ∧
      2 ≤ p₀.modelOrder ∧ 32 * Qall * ρb ^ 2 ≤ 1 ∧
      (∃ C1h C2h qh : ℝ, 1 ≤ C1h ∧ 1 ≤ C2h ∧ C1h ≤ strongC1.{u} ε C1 ∧
        C2h ≤ strongC2.{u} ε C2 Cgrad ∧ qs ≤ qh ∧
        ∀ (V : RetainedCoreHistory.{u}) (_IV : InitialIdentification P g V.toHistory)
          (pV : CutoffParameters)
          (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
          V.horizon ≤ B → V.IsCanonicalCutoffRecordFamily p₀ δb ρb records →
          RecordHypFar (5 / 4) V records →
          V.EventSlabsStronglyCanonicalFull ε ε C1h C2h qh (Fin.last V.eventCount) ∧
          ∀ hfinal : V.time (Fin.last V.eventCount) < V.horizon,
            V.StronglyCanonicalBeforeFull (Fin.last V.eventCount)
              ((V.finalSlab hfinal).restrictIncoming le_rfl hfinal le_rfl) ε ε C1h C2h qh
              V.horizon) ∧
      p₀.fixed = fixed ∧ p₀.recenterConstant = recenter ∧
      0 < δb ∧ 0 < ρb ∧ 0 < εClass ∧ εClass < 1 / 11 ∧ 0 < κClass ∧ 0 < κ ∧
      0 < qcan ∧ qcan ≤ qs ∧ qs ≤ Cs * qcan ∧
      max 1 (max qcan qs) ≤ Qbirth ∧ Qall = max Qbirth Qzero ∧ 0 < Qall ∧
      DifferentialGeometry.Geometry.Neck.transitionEnd < p₀.modelRadius + 1 ∧
      p₀.recenterConstant * δb ≤ 1 / 2 ∧
      Surgery.PreparedGeometricObservationExtensionWithDistance Cdist P g B εClass κClass p₀ δb ρb ∧
      ∀ (V : RetainedCoreHistory.{u}) (_IV : InitialIdentification P g V.toHistory)
        (pV : CutoffParameters)
        (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
        V.horizon ≤ B → V.IsCanonicalCutoffRecordFamily p₀ δb ρb records →
        V.NoncollapsedBefore κ ε V.horizon ∧
        Surgery.NativeEstimates V ε C1 C2 C1s C2s qcan qs τmin Ctime Cgrad ∧
        ∀ t : Icc (0 : ℝ) V.toHistory.horizon,
          (t : ℝ) < V.horizon → V.time (V.toHistory.activeStage t) = (t : ℝ) →
          V.toHistory.activeStage t ≠ 0 →
          ∀ y : (V.toHistory.stageAt t).Carrier,
            Qbirth < metricScalarAt (V.initialMetric (V.toHistory.activeStage t)) y →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (V.initialMetric (V.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε := by
  exact @exists_prepared_closed_birth_class_before_quality_with_native_certificate_with_reserve_quality.{u}
    Dstar εReserve hDstar hεReserve (fun K => ∀ i : Fin K.eventCount,
      (K.toHistory.event i).HasUniformDistanceScalar Cdist) fixed recenter
    prepareClass.toNative ε C1 C2 C1s C2s Cs τmin Cbirth Ctime Cgrad hε hstr analytic P g

private theorem exists_prepared_two_overlap_extension_with_closed_birth_with_native_certificate_with_reserve_quality
    (Dstar εReserve : ℝ) (hDstar : 0 < Dstar) (hεReserve : 0 < εReserve)
    (certificate : RetainedCoreHistory.{u} → Prop)
    (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (recenter : ℝ)
    (prepareClass : Surgery.PreparedClassProviderWithNative certificate fixed recenter)
    (ε C1 C2 C1s C2s Cs τmin Cbirth : ℝ) (Ctime Cgrad : ℝ≥0) (hε : 0 < ε)
    (hstr : 1 ≤ C1 ∧ 1 ≤ C2 ∧ 1 ≤ C1s ∧ 1 ≤ C2s ∧ 0 < τmin ∧ ε ≤ εStrong.{u})
    (analytic :
      ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B κ : ℝ), 0 < B → 0 < κ →
      ∃ (qcan qs Qbirth δmax ρmax εcap Dcap : ℝ) (mcap : ℕ),
        0 < qcan ∧ qcan ≤ qs ∧ qs ≤ Cs * qcan ∧
        max 1 (max qcan qs) ≤ Qbirth ∧
        0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧ 0 < Dcap ∧
      ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
        p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
        δbound ≤ δmax → ρbound ≤ ρmax → p₀.recenterConstant * δbound ≤ 1 / 2 →
      ∀ (K : RetainedCoreHistory.{u}) (_I : InitialIdentification P g K.toHistory)
        (p : CutoffParameters) (records : ∀ i, GeometricCutoffRecord K.toHistory i p),
        K.horizon ≤ B → K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
        K.NoncollapsedBefore κ ε K.horizon →
        Surgery.NativeEstimates K ε C1 C2 C1s C2s qcan qs τmin Ctime Cgrad ∧
        ∀ t : Icc (0 : ℝ) K.toHistory.horizon,
          (t : ℝ) < K.horizon → K.time (K.toHistory.activeStage t) = (t : ℝ) →
          K.toHistory.activeStage t ≠ 0 →
          ∀ y : (K.toHistory.stageAt t).Carrier,
            Qbirth < metricScalarAt (K.initialMetric (K.toHistory.activeStage t)) y →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (K.initialMetric (K.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε)
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (H : RetainedCoreHistory.{u}) (IH : InitialIdentification P g H.toHistory)
    (pH : CutoffParameters)
    (recordsH : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i pH)
    (hfixedH : pH.fixed = fixed) (hrcH : pH.recenterConstant = recenter)
    (hcapH : DifferentialGeometry.Geometry.Neck.transitionEnd < pH.modelRadius + 1)
    (hcontrolH : Surgery.HistoryEventControl H)
    (hwinH : ∀ i b, ((recordsH i).static b).hasCanonicalWindow)
    (κH : ℝ) (hκH : 0 < κH) (hncH : H.NoncollapsedBefore κH ε H.horizon)
    (PK : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (gK : PK.Metric)
    (K : RetainedCoreHistory.{u}) (IK : InitialIdentification PK gK K.toHistory)
    (pOld : CutoffParameters) (δOld ρOld B εOld κClass κOld qOld qsOld QbirthOld : ℝ)
    (hQbirthOld : max 1 (max qOld qsOld) ≤ QbirthOld)
    (pK : CutoffParameters)
    (recordsK : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i pK)
    (hclassK : K.IsCanonicalCutoffRecordFamily pOld δOld ρOld recordsK)
    (hfixedOld : pOld.fixed = fixed) (hrcOld : pOld.recenterConstant = recenter)
    (hcontrolK : Surgery.HistoryEventControl K)
    (oldExtension : Surgery.PreparedGeometricObservationExtensionWithNative certificate PK gK B εOld κClass pOld δOld ρOld)
    (oldControl : ∀ (V : RetainedCoreHistory.{u})
      (_IV : InitialIdentification PK gK V.toHistory) (pV : CutoffParameters)
      (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
      V.horizon ≤ B → V.IsCanonicalCutoffRecordFamily pOld δOld ρOld records →
      V.NoncollapsedBefore κOld ε V.horizon ∧
      Surgery.NativeEstimates V ε C1 C2 C1s C2s qOld qsOld τmin Ctime Cgrad ∧
      ∀ t : Icc (0 : ℝ) V.toHistory.horizon,
        (t : ℝ) < V.horizon → V.time (V.toHistory.activeStage t) = (t : ℝ) →
        V.toHistory.activeStage t ≠ 0 →
        ∀ y : (V.toHistory.stageAt t).Carrier,
          QbirthOld < metricScalarAt (V.initialMetric (V.toHistory.activeStage t)) y →
          ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (V.initialMetric (V.toHistory.activeStage t))
            ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε)
    (c : ℝ) (offset : ℕ)
    (Aold : Surgery.AffineEventPrefix K H c offset (Fin.last K.eventCount))
    (hHhor : H.horizon = K.horizon + c) (hKB : K.horizon < B)
    (Bfuture R : ℝ) (hBfuture : B < Bfuture) (hR : 0 < R) :
    ∃ (pNew : CutoffParameters)
      (δNew ρNew εNew κNewClass κNew qNew qsNew QzeroNew QbirthNew QallNew r κJ : ℝ),
      Dstar ≤ pNew.modelRadius ∧ pNew.modelAccuracy ≤ εReserve ∧
      2 ≤ pNew.modelOrder ∧ 32 * QallNew * ρNew ^ 2 ≤ 1 ∧
      (∃ C1h C2h qh : ℝ, 1 ≤ C1h ∧ 1 ≤ C2h ∧ C1h ≤ strongC1.{u} ε C1 ∧
        C2h ≤ strongC2.{u} ε C2 Cgrad ∧ qsNew ≤ qh ∧
        ∀ (V : RetainedCoreHistory.{u})
          (_IV : InitialIdentification (K.stage (Fin.last K.eventCount))
            (K.initialMetric (Fin.last K.eventCount)) V.toHistory)
          (pV : CutoffParameters)
          (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
          V.horizon ≤ Bfuture - K.time (Fin.last K.eventCount) →
          V.IsCanonicalCutoffRecordFamily pNew δNew ρNew records →
          RecordHypFar (5 / 4) V records →
          V.EventSlabsStronglyCanonicalFull ε ε C1h C2h qh (Fin.last V.eventCount) ∧
          ∀ hfinal : V.time (Fin.last V.eventCount) < V.horizon,
            V.StronglyCanonicalBeforeFull (Fin.last V.eventCount)
              ((V.finalSlab hfinal).restrictIncoming le_rfl hfinal le_rfl) ε ε C1h C2h qh
              V.horizon) ∧
      pNew.fixed = fixed ∧ pNew.recenterConstant = recenter ∧
      0 < δNew ∧ 0 < ρNew ∧ 0 < εNew ∧ εNew < 1 / 11 ∧
      0 < κNewClass ∧ 0 < κNew ∧ 0 < qNew ∧ qNew ≤ qsNew ∧ qsNew ≤ Cs * qNew ∧
      0 < QzeroNew ∧ max 1 (max qNew qsNew) ≤ QbirthNew ∧
      QallNew = max QbirthNew QzeroNew ∧ 0 < QallNew ∧
      0 < r ∧ r ≤ R ∧ QallNew ≤ (r ^ 2)⁻¹ ∧ 0 < κJ ∧
      DifferentialGeometry.Geometry.Neck.transitionEnd < pNew.modelRadius + 1 ∧
      pNew.recenterConstant * δNew ≤ 1 / 2 ∧
      (∀ (V : EventData.ObservedHistory.{u}),
        InitialIdentification (K.stage (Fin.last K.eventCount))
          (K.initialMetric (Fin.last K.eventCount)) V →
        ∀ y : (V.stage 0).Carrier, metricScalarAt (V.initialMetric 0) y < QzeroNew) ∧
      Surgery.PreparedGeometricObservationExtensionWithNative certificate
        (K.stage (Fin.last K.eventCount)) (K.initialMetric (Fin.last K.eventCount))
        (Bfuture - K.time (Fin.last K.eventCount)) εNew κNewClass pNew δNew ρNew ∧
      (∀ (V : RetainedCoreHistory.{u})
        (_IV : InitialIdentification (K.stage (Fin.last K.eventCount))
          (K.initialMetric (Fin.last K.eventCount)) V.toHistory)
        (pV : CutoffParameters)
        (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
        V.horizon ≤ Bfuture - K.time (Fin.last K.eventCount) →
        V.IsCanonicalCutoffRecordFamily pNew δNew ρNew records →
        V.NoncollapsedBefore κNew ε V.horizon ∧
        Surgery.NativeEstimates V ε C1 C2 C1s C2s qNew qsNew τmin Ctime Cgrad ∧
        ∀ t : Icc (0 : ℝ) V.toHistory.horizon,
          (t : ℝ) < V.horizon → V.time (V.toHistory.activeStage t) = (t : ℝ) →
          V.toHistory.activeStage t ≠ 0 →
          ∀ y : (V.toHistory.stageAt t).Carrier,
            QbirthNew < metricScalarAt (V.initialMetric (V.toHistory.activeStage t)) y →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (V.initialMetric (V.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε) ∧
    ∀ (δcut ρcut εcut Dcut : ℝ) (mcut : ℕ),
      0 < δcut → 0 < ρcut → 0 < εcut → 0 < Dcut →
    ∃ (L : RetainedCoreHistory.{u})
      (IL : InitialIdentification (K.stage (Fin.last K.eventCount))
        (K.initialMetric (Fin.last K.eventCount)) L.toHistory)
      (pF : CutoffParameters)
      (native : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pF)
      (hwin : ∀ i b, ((native i).static b).hasLinkedCanonicalWindow)
      (_hrecK : RecordHypFar (5 / 4) L native)
      (hDK : pK.modelRadius ≤ pF.modelRadius)
      (hmK : pK.modelOrder ≤ pF.modelOrder)
      (haccK : pF.modelAccuracy ≤ pK.modelAccuracy)
      (hDH : pH.modelRadius ≤ pF.modelRadius)
      (hmH : pH.modelOrder ≤ pF.modelOrder)
      (haccH : pF.modelAccuracy ≤ pH.modelAccuracy)
      (hDNew : pNew.modelRadius ≤ pF.modelRadius)
      (hmNew : pNew.modelOrder ≤ pF.modelOrder)
      (haccNew : pF.modelAccuracy ≤ pNew.modelAccuracy),
      let a := K.time (Fin.last K.eventCount)
      let b := H.time (Fin.last H.eventCount)
      let pCK := pF.withModelWindow pK.modelRadius pK.modelOrder pK.modelAccuracy
        pK.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccK)
      let coarseK := fun i : Fin L.eventCount =>
        (native i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
            pK.modelRadius_pos hDK hmK haccK
      let qK := pK.spliceAfter (Surgery.translateCutoffParameters pCK a) K.horizon
      let pCH := pF.withModelWindow pH.modelRadius pH.modelOrder pH.modelAccuracy
        pH.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccH)
      let coarseH := fun i : Fin L.eventCount =>
        (native i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
            pH.modelRadius_pos hDH hmH haccH
      let qH := pH.spliceAfter (Surgery.translateCutoffParameters pCH b) H.horizon
      let pReserve := pF.withModelWindow pNew.modelRadius pNew.modelOrder pNew.modelAccuracy
        pNew.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccNew)
      let reserved : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pReserve :=
        fun i => (native i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
            pNew.modelRadius_pos hDNew hmNew haccNew
      ∃ (Kplus : RetainedCoreHistory.{u}) (IKplus : InitialIdentification PK gK Kplus.toHistory)
        (AK : Surgery.AffineEventPrefix L Kplus a K.eventCount (Fin.last L.eventCount))
        (IoldK : Surgery.RawInitialPrefix K Kplus)
        (joinedK : ∀ i : Fin Kplus.eventCount, GeometricCutoffRecord Kplus.toHistory i qK)
        (J : RetainedCoreHistory.{u}) (IJ : InitialIdentification P g J.toHistory)
        (AJ : Surgery.AffineEventPrefix L J b H.eventCount (Fin.last L.eventCount))
        (IoldH : Surgery.RawInitialPrefix H J)
        (joinedH : ∀ i : Fin J.eventCount, GeometricCutoffRecord J.toHistory i qH)
        (hKhor : Kplus.horizon = L.horizon + a) (hJhor : J.horizon = L.horizon + b),
        (InitialIdentification.atZero (K.stage (Fin.last K.eventCount))
          (K.initialMetric (Fin.last K.eventCount))).IsPrefixOf IL ∧
        L.horizon = B - a ∧ Kplus.horizon = B ∧ J.horizon = B + c ∧
        IK.IsPrefixOf IKplus ∧ IH.IsPrefixOf IJ ∧
        certificate L ∧ Surgery.HistoryEventControl L ∧ Surgery.HistoryEventControl Kplus ∧ Surgery.HistoryEventControl J ∧
        L.IsCanonicalCutoffRecordFamily pNew δNew ρNew reserved ∧
        Kplus.IsCanonicalCutoffRecordFamily pOld δOld ρOld joinedK ∧
        L.NoncollapsedBefore κNew ε L.horizon ∧
        Kplus.NoncollapsedBefore κOld ε Kplus.horizon ∧
        J.NoncollapsedBefore κJ ε J.horizon ∧
        pF.fixed = fixed ∧ pF.recenterConstant = recenter ∧
        pF.modelAccuracy ≤ εcut ∧ Dcut ≤ pF.modelRadius ∧ mcut ≤ pF.modelOrder ∧
        (∀ i : Fin L.eventCount,
          pF.delta (L.time i.succ) ≤ δcut ∧ pF.neckRadius (L.time i.succ) ≤ min r ρcut) ∧
        (∀ t : ℝ, HEq (Kplus.toHistory.stageMetric (Fin.last Kplus.eventCount) (t + a))
          (L.toHistory.stageMetric (Fin.last L.eventCount) t)) ∧
        (∀ t : ℝ, HEq (J.toHistory.stageMetric (Fin.last J.eventCount) (t + b))
          (L.toHistory.stageMetric (Fin.last L.eventCount) t)) ∧
        (∀ t : ℝ, t ≤ K.horizon → qK.delta t = pK.delta t ∧
          qK.neckRadius t = pK.neckRadius t ∧ qK.protectedRadius t = pK.protectedRadius t) ∧
        (∀ t : ℝ, t ≤ H.horizon → qH.delta t = pH.delta t ∧
          qH.neckRadius t = pH.neckRadius t ∧ qH.protectedRadius t = pH.protectedRadius t) ∧
        (∀ i b, ((joinedH i).static b).hasCanonicalWindow) ∧
        (∀ i : Fin K.eventCount,
          HEq (joinedK (i.castLE IoldK.count_le)).nominalRadius (recordsK i).nominalRadius ∧
          HEq (joinedK (i.castLE IoldK.count_le)).delta (recordsK i).delta ∧
          HEq (joinedK (i.castLE IoldK.count_le)).order (recordsK i).order ∧
          HEq (joinedK (i.castLE IoldK.count_le)).neck (recordsK i).neck ∧
          HEq (joinedK (i.castLE IoldK.count_le)).static (recordsK i).static) ∧
        (∀ i : Fin H.eventCount,
          HEq (joinedH (i.castLE IoldH.count_le)).nominalRadius (recordsH i).nominalRadius ∧
          HEq (joinedH (i.castLE IoldH.count_le)).delta (recordsH i).delta ∧
          HEq (joinedH (i.castLE IoldH.count_le)).order (recordsH i).order ∧
          HEq (joinedH (i.castLE IoldH.count_le)).neck (recordsH i).neck ∧
          HEq (joinedH (i.castLE IoldH.count_le)).static (recordsH i).static) ∧
        (∀ i : Fin L.eventCount,
          HEq (joinedK (AK.eventIndex i)).nominalRadius (native i).nominalRadius ∧
          HEq (joinedK (AK.eventIndex i)).delta (native i).delta ∧
          HEq (joinedK (AK.eventIndex i)).order (native i).order ∧
          HEq (joinedK (AK.eventIndex i)).neck (native i).neck ∧
          HEq (joinedK (AK.eventIndex i)).static
            (fun b => Surgery.translatePresentedStaticCap (L.coreEvent i) a ((coarseK i).static b))) ∧
        (∀ i : Fin L.eventCount,
          HEq (joinedH (AJ.eventIndex i)).nominalRadius (native i).nominalRadius ∧
          HEq (joinedH (AJ.eventIndex i)).delta (native i).delta ∧
          HEq (joinedH (AJ.eventIndex i)).order (native i).order ∧
          HEq (joinedH (AJ.eventIndex i)).neck (native i).neck ∧
          HEq (joinedH (AJ.eventIndex i)).static
            (fun z => Surgery.translatePresentedStaticCap (L.coreEvent i) b ((coarseH i).static z))) ∧
        (∀ t : Icc (0 : ℝ) L.horizon,
          J.toHistory.stageAt (AJ.shiftTime hJhor t) =
            Kplus.toHistory.stageAt (AK.shiftTime hKhor t) ∧
          HEq (J.toHistory.stageMetric (J.toHistory.activeStage (AJ.shiftTime hJhor t))
              (AJ.shiftTime hJhor t))
            (Kplus.toHistory.stageMetric (Kplus.toHistory.activeStage (AK.shiftTime hKhor t))
              (AK.shiftTime hKhor t))) ∧
        Surgery.NativeEstimates Kplus ε C1 C2 C1s C2s qOld qsOld τmin Ctime Cgrad ∧
        (∀ t : Icc (0 : ℝ) Kplus.toHistory.horizon,
          (t : ℝ) < Kplus.horizon →
          Kplus.time (Kplus.toHistory.activeStage t) = (t : ℝ) →
          Kplus.toHistory.activeStage t ≠ 0 →
          ∀ y : (Kplus.toHistory.stageAt t).Carrier,
            QbirthOld < metricScalarAt (Kplus.initialMetric (Kplus.toHistory.activeStage t)) y →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (Kplus.initialMetric (Kplus.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε) ∧
        Surgery.NativeEstimates L ε C1 C2 C1s C2s qNew qsNew τmin Ctime Cgrad ∧
        (∀ t : Icc (0 : ℝ) L.toHistory.horizon,
          (t : ℝ) < L.horizon → L.time (L.toHistory.activeStage t) = (t : ℝ) →
          L.toHistory.activeStage t ≠ 0 →
          ∀ y : (L.toHistory.stageAt t).Carrier,
            QbirthNew < metricScalarAt (L.initialMetric (L.toHistory.activeStage t)) y →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (L.initialMetric (L.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε) ∧
        ∀ (T : Icc (0 : ℝ) J.horizon) (_hbuffer : (T : ℝ) < J.horizon)
          (t : Icc (0 : ℝ) (J.restrict T).horizon), b < (t : ℝ) →
          ∀ x : ((J.restrict T).toHistory.stageAt t).Carrier,
            QbirthOld < metricScalarAt
              ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t)
                t) x →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
              ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t)
                t) ε (max C1s Cbirth) (max C2s (max Cbirth (Cgrad : ℝ))) x,
              W.capTubeHasNeckChart ε := by
  have hfuture : 0 < Bfuture - K.time (Fin.last K.eventCount) :=
    sub_pos.mpr (K.time_le_horizon.trans_lt (hKB.trans hBfuture))
  obtain ⟨QzeroNew, hQzeroNew, zeroNew, prepareNew⟩ :=
    exists_prepared_closed_birth_class_before_quality_with_native_certificate_with_reserve_quality
      Dstar εReserve hDstar hεReserve certificate fixed recenter prepareClass
      ε C1 C2 C1s C2s Cs τmin Cbirth Ctime Cgrad hε hstr analytic
      (K.stage (Fin.last K.eventCount)) (K.initialMetric (Fin.last K.eventCount))
  obtain ⟨pNew, δNew, ρNew, εNew, κNewClass, κNew,
    prepareRest6⟩ := prepareNew (Bfuture - K.time (Fin.last K.eventCount)) hfuture
  obtain ⟨qNew, qsNew, QbirthNew, QallNew, hprepared⟩ := prepareRest6
  refine ⟨pNew, δNew, ρNew, εNew, κNewClass, κNew, qNew, qsNew,
    QzeroNew, QbirthNew, QallNew, ?_⟩
  obtain ⟨hDReserve, hAccuracyReserve, hOrderReserve, hRadiusReserve, hStrongNew,
    hfixedNew, hpreparedRest7⟩ := hprepared
  obtain ⟨hrcNew, hδNew, hρNew, hεNew, hεNew11, hκNewClass,
    hpreparedRest13⟩ := hpreparedRest7
  obtain ⟨hκNew, hqNew, hqsNew, hqsNewC, hQbirthNew, hQallNew,
    hpreparedRest19⟩ := hpreparedRest13
  obtain ⟨hQallNewPos, hcapNew, hrecNew, newExtension, newControl⟩ := hpreparedRest19
  obtain ⟨r, hr, hrR, hQallr⟩ := DifferentialGeometry.Analysis.Calculus.exists_pos_le_and_le_inv_sq hR hQallNewPos
  refine ⟨r, ?_⟩
  obtain ⟨κJ, hκJ, make⟩ := Surgery.exists_ready_two_overlap_geometric_extension_with_native_certificate
    certificate
    fixed recenter ε hε P g H IH pH recordsH hfixedH hrcH hcapH hcontrolH hwinH
    κH hκH hncH PK gK K IK pOld δOld ρOld B εOld κClass κOld pK recordsK
    hclassK hfixedOld hrcOld hcontrolK oldExtension
    (fun V IV pV records hVB hclass => (oldControl V IV pV records hVB hclass).1)
    c offset Aold hHhor hKB Bfuture hBfuture pNew δNew ρNew κNew r
    hfixedNew hrcNew hδNew hρNew hκNew hr hcapNew
    (fun V IV pV records hVB hclass => (newControl V IV pV records hVB hclass).1)
  refine ⟨κJ, ?_⟩
  refine ⟨hDReserve, hAccuracyReserve, hOrderReserve, hRadiusReserve, hStrongNew, ?_⟩
  refine ⟨hfixedNew, hrcNew, hδNew, hρNew, hεNew, hεNew11,
    hκNewClass, hκNew, hqNew, ?_⟩
  refine ⟨hqsNew, hqsNewC, hQzeroNew, hQbirthNew, hQallNew, hQallNewPos,
    hr, hrR, hQallr, hκJ, ?_⟩
  refine ⟨hcapNew, hrecNew, zeroNew, newExtension, newControl, ?_⟩
  intro δcut ρcut εcut Dcut mcut hδcut hρcut hεcut hDcut
  obtain ⟨L, IL, pF, native, hfineData⟩ :=
    make δcut ρcut εcut Dcut mcut hδcut hρcut hεcut hDcut
  refine ⟨L, IL, pF, native, ?_⟩
  obtain ⟨hwin, hrecK, hDK, hmK, haccK, hDH,
    hfineRest7⟩ := hfineData
  obtain ⟨hmH, haccH, hDNew, hmNew, haccNew, hmake⟩ := hfineRest7
  refine ⟨hwin, hrecK, hDK, hmK, haccK, hDH, hmH, haccH,
    hDNew, hmNew, haccNew, ?_⟩
  dsimp only at hmake ⊢
  obtain ⟨Kplus, IKplus, AK, IoldK, joinedK, J, IJ,
    hmakeRest8⟩ := hmake
  obtain ⟨AJ, IoldH, joinedH, hKhor, hJhor, hgeometry⟩ := hmakeRest8
  refine ⟨Kplus, IKplus, AK, IoldK, joinedK,
    J, IJ, AJ, IoldH, joinedH, hKhor, hJhor, ?_⟩
  obtain ⟨hIL, hLB, hKplusB, hJB, hIKplus, hIJ, hgeometryRest7⟩ := hgeometry
  obtain ⟨hcertificateL, hcontrolL, hcontrolKplus, hcontrolJ, hclassNew, hclassKplus,
    hgeometryRest13⟩ := hgeometryRest7
  obtain ⟨hncL, hncKplus, hncJ, hfixedFine, hrcFine, haccFine,
    hgeometryRest19⟩ := hgeometryRest13
  obtain ⟨hradFine, horderFine, hfine, hfinalKplus, hfinalJ, hpastK,
    hgeometryRest25⟩ := hgeometryRest19
  obtain ⟨hpastH, hwinJ, hOldK, hOldH, hTailK, hTailH, hsame⟩ := hgeometryRest25
  have hLFuture : L.horizon ≤ Bfuture - K.time (Fin.last K.eventCount) :=
    hLB.trans_le (sub_le_sub_right hBfuture.le _)
  obtain ⟨_, hestL, hbirthL⟩ := newControl L IL _ _ hLFuture hclassNew
  obtain ⟨_, hestKplus, hbirthKplus⟩ :=
    oldControl Kplus IKplus _ joinedK hKplusB.le hclassKplus
  have hqsBirthOld : qsOld ≤ QbirthOld :=
    (le_max_right qOld qsOld).trans ((le_max_right 1 (max qOld qsOld)).trans hQbirthOld)
  refine ⟨hIL, hLB, hKplusB, hJB, hIKplus, hIJ, ?_⟩
  refine ⟨hcertificateL, hcontrolL, hcontrolKplus, hcontrolJ, hclassNew, hclassKplus,
    hncL, hncKplus, hncJ, ?_⟩
  refine ⟨hfixedFine, hrcFine, haccFine, hradFine, horderFine, hfine, ?_⟩
  refine ⟨hfinalKplus, hfinalJ, hpastK, hpastH, hwinJ,
    hOldK, hOldH, hTailK, hTailH, hsame, ?_⟩
  refine ⟨hestKplus, hbirthKplus, hestL, hbirthL, ?_⟩
  intro T hbuffer t hbt x hx
  exact Surgery.exists_spatialCanonicalWitness_on_buffered_same_tail_observation_with_birth
    AK AJ hKhor hJhor hfinalKplus hfinalJ hestKplus hqsBirthOld hbirthKplus
    T hbuffer t hbt x hx

private theorem exists_prepared_two_overlap_extension_with_closed_seam_with_native_certificate_with_reserve_quality
    (Dstar εReserve : ℝ) (hDstar : 0 < Dstar) (hεReserve : 0 < εReserve)
    (certificate : RetainedCoreHistory.{u} → Prop)
    (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (recenter : ℝ)
    (prepareClass : Surgery.PreparedClassProviderWithNative certificate fixed recenter)
    (ε C1 C2 C1s C2s Cs τmin Cbirth : ℝ) (Ctime Cgrad : ℝ≥0) (hε : 0 < ε)
    (hstr : 1 ≤ C1 ∧ 1 ≤ C2 ∧ 1 ≤ C1s ∧ 1 ≤ C2s ∧ 0 < τmin ∧ ε ≤ εStrong.{u})
    (analytic :
      ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B κ : ℝ), 0 < B → 0 < κ →
      ∃ (qcan qs Qbirth δmax ρmax εcap Dcap : ℝ) (mcap : ℕ),
        0 < qcan ∧ qcan ≤ qs ∧ qs ≤ Cs * qcan ∧
        max 1 (max qcan qs) ≤ Qbirth ∧
        0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧ 0 < Dcap ∧
      ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
        p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
        δbound ≤ δmax → ρbound ≤ ρmax → p₀.recenterConstant * δbound ≤ 1 / 2 →
      ∀ (K : RetainedCoreHistory.{u}) (_I : InitialIdentification P g K.toHistory)
        (p : CutoffParameters) (records : ∀ i, GeometricCutoffRecord K.toHistory i p),
        K.horizon ≤ B → K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
        K.NoncollapsedBefore κ ε K.horizon →
        Surgery.NativeEstimates K ε C1 C2 C1s C2s qcan qs τmin Ctime Cgrad ∧
        ∀ t : Icc (0 : ℝ) K.toHistory.horizon,
          (t : ℝ) < K.horizon → K.time (K.toHistory.activeStage t) = (t : ℝ) →
          K.toHistory.activeStage t ≠ 0 →
          ∀ y : (K.toHistory.stageAt t).Carrier,
            Qbirth < metricScalarAt (K.initialMetric (K.toHistory.activeStage t)) y →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (K.initialMetric (K.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε)
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (H : RetainedCoreHistory.{u}) (IH : InitialIdentification P g H.toHistory)
    (pH : CutoffParameters)
    (recordsH : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i pH)
    (hfixedH : pH.fixed = fixed) (hrcH : pH.recenterConstant = recenter)
    (hcapH : DifferentialGeometry.Geometry.Neck.transitionEnd < pH.modelRadius + 1)
    (hcontrolH : Surgery.HistoryEventControl H)
    (hwinH : ∀ i b, ((recordsH i).static b).hasCanonicalWindow)
    (κH : ℝ) (hκH : 0 < κH) (hncH : H.NoncollapsedBefore κH ε H.horizon)
    (PK : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (gK : PK.Metric)
    (K : RetainedCoreHistory.{u}) (IK : InitialIdentification PK gK K.toHistory)
    (pOld : CutoffParameters) (δOld ρOld B εOld κClass κOld qOld qsOld QbirthOld QzeroOld QallOld : ℝ)
    (hQbirthOld : max 1 (max qOld qsOld) ≤ QbirthOld)
    (pK : CutoffParameters)
    (recordsK : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i pK)
    (hclassK : K.IsCanonicalCutoffRecordFamily pOld δOld ρOld recordsK)
    (hfixedOld : pOld.fixed = fixed) (hrcOld : pOld.recenterConstant = recenter)
    (hcontrolK : Surgery.HistoryEventControl K)
    (oldExtension : Surgery.PreparedGeometricObservationExtensionWithNative certificate PK gK B εOld κClass pOld δOld ρOld)
    (oldControl : ∀ (V : RetainedCoreHistory.{u})
      (_IV : InitialIdentification PK gK V.toHistory) (pV : CutoffParameters)
      (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
      V.horizon ≤ B → V.IsCanonicalCutoffRecordFamily pOld δOld ρOld records →
      V.NoncollapsedBefore κOld ε V.horizon ∧
      Surgery.NativeEstimates V ε C1 C2 C1s C2s qOld qsOld τmin Ctime Cgrad ∧
      ∀ t : Icc (0 : ℝ) V.toHistory.horizon,
        (t : ℝ) < V.horizon → V.time (V.toHistory.activeStage t) = (t : ℝ) →
        V.toHistory.activeStage t ≠ 0 →
        ∀ y : (V.toHistory.stageAt t).Carrier,
          QbirthOld < metricScalarAt (V.initialMetric (V.toHistory.activeStage t)) y →
          ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (V.initialMetric (V.toHistory.activeStage t))
            ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε)
    (hZeroOld : ∀ (V : EventData.ObservedHistory.{u}), InitialIdentification PK gK V →
      ∀ y : (V.stage 0).Carrier, metricScalarAt (V.initialMetric 0) y < QzeroOld)
    (hQallOld : QallOld = max QbirthOld QzeroOld)
    (c : ℝ) (offset : ℕ)
    (Aold : Surgery.AffineEventPrefix K H c offset (Fin.last K.eventCount))
    (hHhor : H.horizon = K.horizon + c) (hKB : K.horizon < B)
    (Bfuture R : ℝ) (hBfuture : B < Bfuture) (hR : 0 < R) :
    ∃ (pNew : CutoffParameters)
      (δNew ρNew εNew κNewClass κNew qNew qsNew QzeroNew QbirthNew QallNew r κJ : ℝ),
      Dstar ≤ pNew.modelRadius ∧ pNew.modelAccuracy ≤ εReserve ∧
      2 ≤ pNew.modelOrder ∧ 32 * QallNew * ρNew ^ 2 ≤ 1 ∧
      (∃ C1h C2h qh : ℝ, 1 ≤ C1h ∧ 1 ≤ C2h ∧ C1h ≤ strongC1.{u} ε C1 ∧
        C2h ≤ strongC2.{u} ε C2 Cgrad ∧ qsNew ≤ qh ∧
        ∀ (V : RetainedCoreHistory.{u})
          (_IV : InitialIdentification (K.stage (Fin.last K.eventCount))
            (K.initialMetric (Fin.last K.eventCount)) V.toHistory)
          (pV : CutoffParameters)
          (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
          V.horizon ≤ Bfuture - K.time (Fin.last K.eventCount) →
          V.IsCanonicalCutoffRecordFamily pNew δNew ρNew records →
          RecordHypFar (5 / 4) V records →
          V.EventSlabsStronglyCanonicalFull ε ε C1h C2h qh (Fin.last V.eventCount) ∧
          ∀ hfinal : V.time (Fin.last V.eventCount) < V.horizon,
            V.StronglyCanonicalBeforeFull (Fin.last V.eventCount)
              ((V.finalSlab hfinal).restrictIncoming le_rfl hfinal le_rfl) ε ε C1h C2h qh
              V.horizon) ∧
      pNew.fixed = fixed ∧ pNew.recenterConstant = recenter ∧
      0 < δNew ∧ 0 < ρNew ∧ 0 < εNew ∧ εNew < 1 / 11 ∧
      0 < κNewClass ∧ 0 < κNew ∧ 0 < qNew ∧ qNew ≤ qsNew ∧ qsNew ≤ Cs * qNew ∧
      0 < QzeroNew ∧ max 1 (max qNew qsNew) ≤ QbirthNew ∧
      QallNew = max QbirthNew QzeroNew ∧ 0 < QallNew ∧
      0 < r ∧ r ≤ R ∧ QallNew ≤ (r ^ 2)⁻¹ ∧ 0 < κJ ∧
      DifferentialGeometry.Geometry.Neck.transitionEnd < pNew.modelRadius + 1 ∧
      pNew.recenterConstant * δNew ≤ 1 / 2 ∧
      (∀ (V : EventData.ObservedHistory.{u}),
        InitialIdentification (K.stage (Fin.last K.eventCount))
          (K.initialMetric (Fin.last K.eventCount)) V →
        ∀ y : (V.stage 0).Carrier, metricScalarAt (V.initialMetric 0) y < QzeroNew) ∧
      Surgery.PreparedGeometricObservationExtensionWithNative certificate
        (K.stage (Fin.last K.eventCount)) (K.initialMetric (Fin.last K.eventCount))
        (Bfuture - K.time (Fin.last K.eventCount)) εNew κNewClass pNew δNew ρNew ∧
      (∀ (V : RetainedCoreHistory.{u})
        (_IV : InitialIdentification (K.stage (Fin.last K.eventCount))
          (K.initialMetric (Fin.last K.eventCount)) V.toHistory)
        (pV : CutoffParameters)
        (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
        V.horizon ≤ Bfuture - K.time (Fin.last K.eventCount) →
        V.IsCanonicalCutoffRecordFamily pNew δNew ρNew records →
        V.NoncollapsedBefore κNew ε V.horizon ∧
        Surgery.NativeEstimates V ε C1 C2 C1s C2s qNew qsNew τmin Ctime Cgrad ∧
        ∀ t : Icc (0 : ℝ) V.toHistory.horizon,
          (t : ℝ) < V.horizon → V.time (V.toHistory.activeStage t) = (t : ℝ) →
          V.toHistory.activeStage t ≠ 0 →
          ∀ y : (V.toHistory.stageAt t).Carrier,
            QbirthNew < metricScalarAt (V.initialMetric (V.toHistory.activeStage t)) y →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (V.initialMetric (V.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε) ∧
    ∀ (δcut ρcut εcut Dcut : ℝ) (mcut : ℕ),
      0 < δcut → 0 < ρcut → 0 < εcut → 0 < Dcut →
    ∃ (L : RetainedCoreHistory.{u})
      (IL : InitialIdentification (K.stage (Fin.last K.eventCount))
        (K.initialMetric (Fin.last K.eventCount)) L.toHistory)
      (pF : CutoffParameters)
      (native : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pF)
      (hwin : ∀ i b, ((native i).static b).hasLinkedCanonicalWindow)
      (_hrecK : RecordHypFar (5 / 4) L native)
      (hDK : pK.modelRadius ≤ pF.modelRadius)
      (hmK : pK.modelOrder ≤ pF.modelOrder)
      (haccK : pF.modelAccuracy ≤ pK.modelAccuracy)
      (hDH : pH.modelRadius ≤ pF.modelRadius)
      (hmH : pH.modelOrder ≤ pF.modelOrder)
      (haccH : pF.modelAccuracy ≤ pH.modelAccuracy)
      (hDNew : pNew.modelRadius ≤ pF.modelRadius)
      (hmNew : pNew.modelOrder ≤ pF.modelOrder)
      (haccNew : pF.modelAccuracy ≤ pNew.modelAccuracy),
      let a := K.time (Fin.last K.eventCount)
      let b := H.time (Fin.last H.eventCount)
      let pCK := pF.withModelWindow pK.modelRadius pK.modelOrder pK.modelAccuracy
        pK.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccK)
      let coarseK := fun i : Fin L.eventCount =>
        (native i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
            pK.modelRadius_pos hDK hmK haccK
      let qK := pK.spliceAfter (Surgery.translateCutoffParameters pCK a) K.horizon
      let pCH := pF.withModelWindow pH.modelRadius pH.modelOrder pH.modelAccuracy
        pH.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccH)
      let coarseH := fun i : Fin L.eventCount =>
        (native i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
            pH.modelRadius_pos hDH hmH haccH
      let qH := pH.spliceAfter (Surgery.translateCutoffParameters pCH b) H.horizon
      let pReserve := pF.withModelWindow pNew.modelRadius pNew.modelOrder pNew.modelAccuracy
        pNew.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccNew)
      let reserved : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pReserve :=
        fun i => (native i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
            pNew.modelRadius_pos hDNew hmNew haccNew
      ∃ (Kplus : RetainedCoreHistory.{u}) (IKplus : InitialIdentification PK gK Kplus.toHistory)
        (AK : Surgery.AffineEventPrefix L Kplus a K.eventCount (Fin.last L.eventCount))
        (IoldK : Surgery.RawInitialPrefix K Kplus)
        (joinedK : ∀ i : Fin Kplus.eventCount, GeometricCutoffRecord Kplus.toHistory i qK)
        (J : RetainedCoreHistory.{u}) (IJ : InitialIdentification P g J.toHistory)
        (AJ : Surgery.AffineEventPrefix L J b H.eventCount (Fin.last L.eventCount))
        (IoldH : Surgery.RawInitialPrefix H J)
        (joinedH : ∀ i : Fin J.eventCount, GeometricCutoffRecord J.toHistory i qH)
        (hKhor : Kplus.horizon = L.horizon + a) (hJhor : J.horizon = L.horizon + b),
        (InitialIdentification.atZero (K.stage (Fin.last K.eventCount))
          (K.initialMetric (Fin.last K.eventCount))).IsPrefixOf IL ∧
        L.horizon = B - a ∧ Kplus.horizon = B ∧ J.horizon = B + c ∧
        IK.IsPrefixOf IKplus ∧ IH.IsPrefixOf IJ ∧
        certificate L ∧ Surgery.HistoryEventControl L ∧ Surgery.HistoryEventControl Kplus ∧ Surgery.HistoryEventControl J ∧
        L.IsCanonicalCutoffRecordFamily pNew δNew ρNew reserved ∧
        Kplus.IsCanonicalCutoffRecordFamily pOld δOld ρOld joinedK ∧
        L.NoncollapsedBefore κNew ε L.horizon ∧
        Kplus.NoncollapsedBefore κOld ε Kplus.horizon ∧
        J.NoncollapsedBefore κJ ε J.horizon ∧
        pF.fixed = fixed ∧ pF.recenterConstant = recenter ∧
        pF.modelAccuracy ≤ εcut ∧ Dcut ≤ pF.modelRadius ∧ mcut ≤ pF.modelOrder ∧
        (∀ i : Fin L.eventCount,
          pF.delta (L.time i.succ) ≤ δcut ∧ pF.neckRadius (L.time i.succ) ≤ min r ρcut) ∧
        (∀ t : ℝ, HEq (Kplus.toHistory.stageMetric (Fin.last Kplus.eventCount) (t + a))
          (L.toHistory.stageMetric (Fin.last L.eventCount) t)) ∧
        (∀ t : ℝ, HEq (J.toHistory.stageMetric (Fin.last J.eventCount) (t + b))
          (L.toHistory.stageMetric (Fin.last L.eventCount) t)) ∧
        (∀ t : ℝ, t ≤ K.horizon → qK.delta t = pK.delta t ∧
          qK.neckRadius t = pK.neckRadius t ∧ qK.protectedRadius t = pK.protectedRadius t) ∧
        (∀ t : ℝ, t ≤ H.horizon → qH.delta t = pH.delta t ∧
          qH.neckRadius t = pH.neckRadius t ∧ qH.protectedRadius t = pH.protectedRadius t) ∧
        (∀ i b, ((joinedH i).static b).hasCanonicalWindow) ∧
        (∀ i : Fin K.eventCount,
          HEq (joinedK (i.castLE IoldK.count_le)).nominalRadius (recordsK i).nominalRadius ∧
          HEq (joinedK (i.castLE IoldK.count_le)).delta (recordsK i).delta ∧
          HEq (joinedK (i.castLE IoldK.count_le)).order (recordsK i).order ∧
          HEq (joinedK (i.castLE IoldK.count_le)).neck (recordsK i).neck ∧
          HEq (joinedK (i.castLE IoldK.count_le)).static (recordsK i).static) ∧
        (∀ i : Fin H.eventCount,
          HEq (joinedH (i.castLE IoldH.count_le)).nominalRadius (recordsH i).nominalRadius ∧
          HEq (joinedH (i.castLE IoldH.count_le)).delta (recordsH i).delta ∧
          HEq (joinedH (i.castLE IoldH.count_le)).order (recordsH i).order ∧
          HEq (joinedH (i.castLE IoldH.count_le)).neck (recordsH i).neck ∧
          HEq (joinedH (i.castLE IoldH.count_le)).static (recordsH i).static) ∧
        (∀ i : Fin L.eventCount,
          HEq (joinedK (AK.eventIndex i)).nominalRadius (native i).nominalRadius ∧
          HEq (joinedK (AK.eventIndex i)).delta (native i).delta ∧
          HEq (joinedK (AK.eventIndex i)).order (native i).order ∧
          HEq (joinedK (AK.eventIndex i)).neck (native i).neck ∧
          HEq (joinedK (AK.eventIndex i)).static
            (fun b => Surgery.translatePresentedStaticCap (L.coreEvent i) a ((coarseK i).static b))) ∧
        (∀ i : Fin L.eventCount,
          HEq (joinedH (AJ.eventIndex i)).nominalRadius (native i).nominalRadius ∧
          HEq (joinedH (AJ.eventIndex i)).delta (native i).delta ∧
          HEq (joinedH (AJ.eventIndex i)).order (native i).order ∧
          HEq (joinedH (AJ.eventIndex i)).neck (native i).neck ∧
          HEq (joinedH (AJ.eventIndex i)).static
            (fun z => Surgery.translatePresentedStaticCap (L.coreEvent i) b ((coarseH i).static z))) ∧
        (∀ t : Icc (0 : ℝ) L.horizon,
          J.toHistory.stageAt (AJ.shiftTime hJhor t) =
            Kplus.toHistory.stageAt (AK.shiftTime hKhor t) ∧
          HEq (J.toHistory.stageMetric (J.toHistory.activeStage (AJ.shiftTime hJhor t))
              (AJ.shiftTime hJhor t))
            (Kplus.toHistory.stageMetric (Kplus.toHistory.activeStage (AK.shiftTime hKhor t))
              (AK.shiftTime hKhor t))) ∧
        Surgery.NativeEstimates Kplus ε C1 C2 C1s C2s qOld qsOld τmin Ctime Cgrad ∧
        (∀ t : Icc (0 : ℝ) Kplus.toHistory.horizon,
          (t : ℝ) < Kplus.horizon →
          Kplus.time (Kplus.toHistory.activeStage t) = (t : ℝ) →
          Kplus.toHistory.activeStage t ≠ 0 →
          ∀ y : (Kplus.toHistory.stageAt t).Carrier,
            QbirthOld < metricScalarAt (Kplus.initialMetric (Kplus.toHistory.activeStage t)) y →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (Kplus.initialMetric (Kplus.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε) ∧
        Surgery.NativeEstimates L ε C1 C2 C1s C2s qNew qsNew τmin Ctime Cgrad ∧
        (∀ t : Icc (0 : ℝ) L.toHistory.horizon,
          (t : ℝ) < L.horizon → L.time (L.toHistory.activeStage t) = (t : ℝ) →
          L.toHistory.activeStage t ≠ 0 →
          ∀ y : (L.toHistory.stageAt t).Carrier,
            QbirthNew < metricScalarAt (L.initialMetric (L.toHistory.activeStage t)) y →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (L.initialMetric (L.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε) ∧
        (∀ (T : Icc (0 : ℝ) J.horizon) (_hbuffer : (T : ℝ) < J.horizon)
          (t : Icc (0 : ℝ) (J.restrict T).horizon), b ≤ (t : ℝ) →
          ∀ x : ((J.restrict T).toHistory.stageAt t).Carrier,
            QallOld < metricScalarAt
              ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t)
                t) x →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
              ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t)
                t) ε (max C1s Cbirth) (max C2s (max Cbirth (Cgrad : ℝ))) x,
              W.capTubeHasNeckChart ε) ∧
        ∃ (T : Icc (0 : ℝ) J.horizon)
          (hHT : H.horizon < (T : ℝ)) (_hbuffer : (T : ℝ) < J.horizon),
          (T : ℝ) = (H.horizon + J.horizon) / 2 ∧
          0 < (T : ℝ) - H.horizon ∧ 0 < J.horizon - (T : ℝ) ∧
          let O := J.restrict T
          let IO : InitialIdentification P g O.toHistory := IJ.restrict T
          IO.IsPrefixOf IJ ∧ O.horizon = (T : ℝ) ∧
          (∀ t : Icc (0 : ℝ) O.horizon,
            HEq (O.toHistory.stageMetric (O.toHistory.activeStage t) t)
              (J.toHistory.stageMetric
                (J.toHistory.activeStage
                  ⟨(t : ℝ), t.property.1, t.property.2.trans T.property.2⟩) t)) ∧
          let spatialAt : Icc (0 : ℝ) O.horizon → Prop := fun t =>
            ∀ x : (O.toHistory.stageAt t).Carrier,
              QallOld < metricScalarAt
                (O.toHistory.stageMetric (O.toHistory.activeStage t) t) x →
              ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
                (O.toHistory.stageMetric (O.toHistory.activeStage t) t)
                ε (max C1s Cbirth) (max C2s (max Cbirth (Cgrad : ℝ))) x,
                W.capTubeHasNeckChart ε
          let tSeam : Icc (0 : ℝ) O.horizon :=
            ⟨b, H.toHistory.time_nonneg _, H.time_le_horizon.trans hHT.le⟩
          let tOld : Icc (0 : ℝ) O.horizon := ⟨H.horizon, H.horizon_nonneg, hHT.le⟩
          spatialAt tSeam ∧ spatialAt tOld := by
  obtain ⟨pNew, δNew, ρNew, εNew, κNewClass, κNew, qNew, qsNew, QzeroNew, QbirthNew, QallNew, r, κJ, preparedData⟩ :=
    exists_prepared_two_overlap_extension_with_closed_birth_with_native_certificate_with_reserve_quality
      Dstar εReserve hDstar hεReserve certificate fixed recenter prepareClass
      ε C1 C2 C1s C2s Cs τmin Cbirth Ctime Cgrad hε hstr analytic
      P g H IH pH recordsH hfixedH hrcH hcapH hcontrolH hwinH κH hκH hncH
      PK gK K IK pOld δOld ρOld B εOld κClass κOld qOld qsOld QbirthOld hQbirthOld
      pK recordsK hclassK hfixedOld hrcOld hcontrolK oldExtension oldControl
      c offset Aold hHhor hKB Bfuture R hBfuture hR
  have hDReserve := preparedData.1
  have preparedDataTail1 := preparedData.2
  have hAccuracyReserve := preparedDataTail1.1
  have preparedDataTail2 := preparedDataTail1.2
  have hOrderReserve := preparedDataTail2.1
  have preparedDataTail3 := preparedDataTail2.2
  have hRadiusReserve := preparedDataTail3.1
  have preparedDataTail4 := preparedDataTail3.2
  have hStrongNew := preparedDataTail4.1
  have preparedDataTail5 := preparedDataTail4.2
  have hfixedNew := preparedDataTail5.1
  have preparedDataTail6 := preparedDataTail5.2
  have hrcNew := preparedDataTail6.1
  have preparedDataTail7 := preparedDataTail6.2
  have hδNew := preparedDataTail7.1
  have preparedDataTail8 := preparedDataTail7.2
  have hρNew := preparedDataTail8.1
  have preparedDataTail9 := preparedDataTail8.2
  have hεNew := preparedDataTail9.1
  have preparedDataTail10 := preparedDataTail9.2
  have hεNew11 := preparedDataTail10.1
  have preparedDataTail11 := preparedDataTail10.2
  have hκNewClass := preparedDataTail11.1
  have preparedDataTail12 := preparedDataTail11.2
  have hκNew := preparedDataTail12.1
  have preparedDataTail13 := preparedDataTail12.2
  have hqNew := preparedDataTail13.1
  have preparedDataTail14 := preparedDataTail13.2
  have hqsNew := preparedDataTail14.1
  have preparedDataTail15 := preparedDataTail14.2
  have hqsNewC := preparedDataTail15.1
  have preparedDataTail16 := preparedDataTail15.2
  have hQzeroNew := preparedDataTail16.1
  have preparedDataTail17 := preparedDataTail16.2
  have hQbirthNew := preparedDataTail17.1
  have preparedDataTail18 := preparedDataTail17.2
  have hQallNew := preparedDataTail18.1
  have preparedDataTail19 := preparedDataTail18.2
  have hQallNewPos := preparedDataTail19.1
  have preparedDataTail20 := preparedDataTail19.2
  have hr := preparedDataTail20.1
  have preparedDataTail21 := preparedDataTail20.2
  have hrR := preparedDataTail21.1
  have preparedDataTail22 := preparedDataTail21.2
  have hQallr := preparedDataTail22.1
  have preparedDataTail23 := preparedDataTail22.2
  have hκJ := preparedDataTail23.1
  have preparedDataTail24 := preparedDataTail23.2
  have hcapNew := preparedDataTail24.1
  have preparedDataTail25 := preparedDataTail24.2
  have hrecNew := preparedDataTail25.1
  have preparedDataTail26 := preparedDataTail25.2
  have zeroNew := preparedDataTail26.1
  have preparedDataTail27 := preparedDataTail26.2
  have newExtension := preparedDataTail27.1
  have preparedDataTail28 := preparedDataTail27.2
  have newControl := preparedDataTail28.1
  have preparedDataTail29 := preparedDataTail28.2
  have make := preparedDataTail29
  refine ⟨pNew, δNew, ρNew, εNew, κNewClass, κNew, qNew, qsNew,
    QzeroNew, QbirthNew, QallNew, r, κJ,
    hDReserve, hAccuracyReserve, hOrderReserve, hRadiusReserve, hStrongNew, hfixedNew, hrcNew,
    hδNew, hρNew, hεNew, hεNew11, hκNewClass, hκNew, hqNew, hqsNew, hqsNewC,
    hQzeroNew, hQbirthNew, hQallNew, hQallNewPos, hr, hrR, hQallr, hκJ,
    hcapNew, hrecNew, zeroNew, newExtension, newControl, ?_⟩
  intro δcut ρcut εcut Dcut mcut hδcut hρcut hεcut hDcut
  obtain ⟨L, IL, pF, native, hwin, hrecK, hDK, hmK, haccK, hDH, hmH, haccH, hDNew, hmNew, haccNew, Kplus, IKplus, AK, IoldK, joinedK, J, IJ, AJ, IoldH, joinedH, hKhor, hJhor, joinedData⟩ :=
    make δcut ρcut εcut Dcut mcut hδcut hρcut hεcut hDcut
  have hIL := joinedData.1
  have joinedDataTail1 := joinedData.2
  have hLB := joinedDataTail1.1
  have joinedDataTail2 := joinedDataTail1.2
  have hKplusB := joinedDataTail2.1
  have joinedDataTail3 := joinedDataTail2.2
  have hJB := joinedDataTail3.1
  have joinedDataTail4 := joinedDataTail3.2
  have hIKplus := joinedDataTail4.1
  have joinedDataTail5 := joinedDataTail4.2
  have hIJ := joinedDataTail5.1
  have joinedDataTail6 := joinedDataTail5.2
  have hcertificateL := joinedDataTail6.1
  have joinedDataTail7 := joinedDataTail6.2
  have hcontrolL := joinedDataTail7.1
  have joinedDataTail8 := joinedDataTail7.2
  have hcontrolKplus := joinedDataTail8.1
  have joinedDataTail9 := joinedDataTail8.2
  have hcontrolJ := joinedDataTail9.1
  have joinedDataTail10 := joinedDataTail9.2
  have hclassNew := joinedDataTail10.1
  have joinedDataTail11 := joinedDataTail10.2
  have hclassKplus := joinedDataTail11.1
  have joinedDataTail12 := joinedDataTail11.2
  have hncL := joinedDataTail12.1
  have joinedDataTail13 := joinedDataTail12.2
  have hncKplus := joinedDataTail13.1
  have joinedDataTail14 := joinedDataTail13.2
  have hncJ := joinedDataTail14.1
  have joinedDataTail15 := joinedDataTail14.2
  have hfixedFine := joinedDataTail15.1
  have joinedDataTail16 := joinedDataTail15.2
  have hrcFine := joinedDataTail16.1
  have joinedDataTail17 := joinedDataTail16.2
  have haccFine := joinedDataTail17.1
  have joinedDataTail18 := joinedDataTail17.2
  have hradFine := joinedDataTail18.1
  have joinedDataTail19 := joinedDataTail18.2
  have horderFine := joinedDataTail19.1
  have joinedDataTail20 := joinedDataTail19.2
  have hfine := joinedDataTail20.1
  have joinedDataTail21 := joinedDataTail20.2
  have hfinalKplus := joinedDataTail21.1
  have joinedDataTail22 := joinedDataTail21.2
  have hfinalJ := joinedDataTail22.1
  have joinedDataTail23 := joinedDataTail22.2
  have hpastK := joinedDataTail23.1
  have joinedDataTail24 := joinedDataTail23.2
  have hpastH := joinedDataTail24.1
  have joinedDataTail25 := joinedDataTail24.2
  have hwinJ := joinedDataTail25.1
  have joinedDataTail26 := joinedDataTail25.2
  have hOldK := joinedDataTail26.1
  have joinedDataTail27 := joinedDataTail26.2
  have hOldH := joinedDataTail27.1
  have joinedDataTail28 := joinedDataTail27.2
  have hTailK := joinedDataTail28.1
  have joinedDataTail29 := joinedDataTail28.2
  have hTailH := joinedDataTail29.1
  have joinedDataTail30 := joinedDataTail29.2
  have hsame := joinedDataTail30.1
  have joinedDataTail31 := joinedDataTail30.2
  have hestKplus := joinedDataTail31.1
  have joinedDataTail32 := joinedDataTail31.2
  have hbirthKplus := joinedDataTail32.1
  have joinedDataTail33 := joinedDataTail32.2
  have hestL := joinedDataTail33.1
  have joinedDataTail34 := joinedDataTail33.2
  have hbirthL := joinedDataTail34.1
  have joinedDataTail35 := joinedDataTail34.2
  have hqsBirthOld : qsOld ≤ QbirthOld :=
    (le_max_right qOld qsOld).trans ((le_max_right 1 (max qOld qsOld)).trans hQbirthOld)
  have closed := Surgery.exists_spatialCanonicalWitness_on_buffered_same_tail_observation_with_closed_seam
    AK AJ hKhor hJhor hfinalKplus hfinalJ PK gK IKplus
    hestKplus hqsBirthOld hbirthKplus hZeroOld hQallOld
  have hHJ : H.horizon < J.horizon := by
    rw [hHhor, hJB]
    exact add_lt_add_of_lt_of_le hKB le_rfl
  let T : Icc (0 : ℝ) J.horizon :=
    ⟨(H.horizon + J.horizon) / 2,
      by linarith only [H.horizon_nonneg, hHJ], by linarith only [hHJ]⟩
  have hHT : H.horizon < (T : ℝ) := by
    change H.horizon < (H.horizon + J.horizon) / 2
    linarith only [hHJ]
  have hbuffer : (T : ℝ) < J.horizon := by
    change (H.horizon + J.horizon) / 2 < J.horizon
    linarith only [hHJ]
  refine ⟨L, IL, pF, native, hwin, hrecK, hDK, hmK, haccK, hDH, hmH, haccH,
    hDNew, hmNew, haccNew, Kplus, IKplus, AK, IoldK, joinedK,
    J, IJ, AJ, IoldH, joinedH, hKhor, hJhor, hIL, hLB, hKplusB, hJB,
    hIKplus, hIJ, hcertificateL, hcontrolL, hcontrolKplus, hcontrolJ, hclassNew, hclassKplus,
    hncL, hncKplus, hncJ, hfixedFine, hrcFine, haccFine, hradFine, horderFine,
    hfine, hfinalKplus, hfinalJ, hpastK, hpastH, hwinJ,
    hOldK, hOldH, hTailK, hTailH, hsame, hestKplus, hbirthKplus, hestL, hbirthL,
    closed, T, hHT, hbuffer, rfl, sub_pos.mpr hHT, sub_pos.mpr hbuffer,
    IJ.restrict_isPrefixOf T, rfl, ?_, ?_⟩
  · intro t
    exact J.toHistory.restrict_sliceMetric T t
  · dsimp only
    constructor
    · exact closed T hbuffer
        ⟨H.time (Fin.last H.eventCount), H.toHistory.time_nonneg _,
          H.time_le_horizon.trans hHT.le⟩ le_rfl
    · exact closed T hbuffer ⟨H.horizon, H.horizon_nonneg, hHT.le⟩ H.time_le_horizon
end DifferentialGeometry.RicciFlow.LongTime.Noncollapsing
