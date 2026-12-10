module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TwoLevelConstants

public section

set_option autoImplicit false


open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_prepared_class_reserve_order
    (Dstar εReserve : ℝ) (hDstar : 0 < Dstar) (hεReserve : 0 < εReserve) (mmod : ℕ)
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
      2 ≤ p₀.modelOrder ∧ mmod ≤ p₀.modelOrder ∧ 32 * Qall * ρb ^ 2 ≤ 1 ∧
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
      (min (min εAnal εS) εReserve) (max (max DAnal DS) Dstar) (max (max mAnal mS) (max 2 mmod))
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
  have hReserveOrder : 2 ≤ p₀.modelOrder :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hordRequest
  have hRequestOrder : mmod ≤ p₀.modelOrder :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hordRequest
  have hReserveScale : 32 * max Qbirth Qzero * ρb ^ 2 ≤ 1 := by
    have hprod : ρb * Real.sqrt (64 * max Qbirth Qzero) ≤ 1 :=
      (le_div_iff₀ hRoot).mp (by simpa only [one_div] using hρRoot)
    have hprodSq : (ρb * Real.sqrt (64 * max Qbirth Qzero)) ^ 2 ≤ 1 := by
      simpa only [one_pow] using
        pow_le_pow_left₀ (mul_nonneg hρb.le (Real.sqrt_nonneg _)) hprod 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hQallPos.le)] at hprodSq
    nlinarith only [hprodSq]
  refine ⟨p₀, δb, ρb, εClass, κClass, κ, qcan, qs, Qbirth, max Qbirth Qzero,
    hReserveRadius, hReserveAccuracy, hReserveOrder, hRequestOrder, hReserveScale,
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

theorem exists_prepared_class_distance_reserve_order
    (Dstar εReserve : ℝ) (hDstar : 0 < Dstar) (hεReserve : 0 < εReserve) (mmod : ℕ)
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
      2 ≤ p₀.modelOrder ∧ mmod ≤ p₀.modelOrder ∧ 32 * Qall * ρb ^ 2 ≤ 1 ∧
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
  exact @exists_prepared_class_reserve_order.{u}
    Dstar εReserve hDstar hεReserve mmod (fun K => ∀ i : Fin K.eventCount,
      (K.toHistory.event i).HasUniformDistanceScalar Cdist) fixed recenter
    prepareClass.toNative ε C1 C2 C1s C2s Cs τmin Cbirth Ctime Cgrad hε hstr analytic P g

end DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.RicciFlow.Surgery

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_blockSteps (Dstar : ℝ) (hDstar : 0 < Dstar) (cMax : ℝ)
    (hcMax : 0 < cMax) (εcap : ℝ) (hεcap : 0 < εcap) :
    ∃ Cdist : ℝ≥0, 1 ≤ Cdist ∧ ∃ C : ClosedBirthConstants,
    C.epsilon ≤ εStrong.{u} ∧ C.epsilon ≤ εcap ∧
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (Rmod : ℝ) (mmod : ℕ) (εReserve : ℝ),
      0 < εReserve →
    ∃ (pBase : CutoffParameters) (prepared : History.ClosedBirthPreparedClass pBase C P g 1),
      prepared.parameters = pBase ∧ prepared.HasDistanceExtension Cdist ∧
      prepared.HasReserveQuality Dstar εReserve ∧
      (Rmod ≤ pBase.modelRadius ∧ mmod ≤ pBase.modelOrder) ∧
      collarAdmitsAllOrders.{u} pBase.fixed.collarLength pBase.fixed.collar_pos ∧
      ∀ j : ℕ, BlockStep pBase C P g Cdist cMax Dstar εReserve j := by
  obtain ⟨Cdist, hCdist, fixed, recenter, C, hεcap', hεs, ⟨-, A, hA, hfix, hcol⟩, prepareClass,
      analytic, -⟩ := exists_closedBirthConstants_strong_accuracy.{u} Dstar 1 εcap hDstar
      one_pos hεcap
  refine ⟨Cdist, hCdist, C, hεs, hεcap', fun P g Rmod mmod εReserve hεReserve => ?_⟩
  have hD' : 0 < max Dstar Rmod := hDstar.trans_le (le_max_left _ _)
  obtain ⟨Qzero, hQzero, zeroBound, prepareInitial⟩ :=
    exists_prepared_class_distance_reserve_order
      (max Dstar Rmod) εReserve hD' hεReserve mmod Cdist fixed recenter prepareClass
      C.epsilon C.C1 C.C2 C.C1s C.C2s C.Cs C.tauMin C.Cbirth C.Ctime C.Cgrad C.epsilon_pos
      ⟨C.C1_ge_one, C.C2_ge_one, C.C1spatial_ge_one, C.C2spatial_ge_one, C.tauMin_pos, hεs⟩ analytic P g
  obtain ⟨pBase, δb, ρb, εClass, κClass, κ, qcan, qs, Qbirth, Qall,
    hDReserve, hεReserveBound, hmReserve, hmRequest, hscaleReserve, hStrong,
    hfixed, hrc, hδb, hρb, hεClass, hεClass11, hκClass, hκ,
    hqcan, hqs, hqsC, hQbirth, hQall, hQallPos,
    hcap, hrec, extension, control⟩ := prepareInitial 1 one_pos
  obtain ⟨C1h, C2h, qh, hC1h, hC2h, hC1hb, hC2hb, hqh, hStrongV⟩ := hStrong
  let prepared : History.ClosedBirthPreparedClass pBase C P g 1 := {
    parameters := pBase
    deltaBound := δb
    radiusBound := ρb
    epsilonClass := εClass
    kappaClass := κClass
    kappa := κ
    qcan := qcan
    qs := qs
    Qzero := Qzero
    Qbirth := Qbirth
    Qall := Qall
    fixed_eq := rfl
    recenter_eq := rfl
    deltaBound_pos := hδb
    radiusBound_pos := hρb
    epsilonClass_pos := hεClass
    epsilonClass_small := hεClass11
    kappaClass_pos := hκClass
    kappa_pos := hκ
    qcan_pos := hqcan
    qcan_le_qs := hqs
    qs_le := hqsC
    Qzero_pos := hQzero
    Qbirth_ge := hQbirth
    Qall_eq := hQall
    Qall_pos := hQallPos
    modelRadius_bound := hcap
    recenter_bound := hrec
    zero_bound := zeroBound
    extension := extension.forget
    control := control
    epsilon_strong := hεs
    eventSlabRadiusCoefficient := C1h
    eventSlabScalarComparison := C2h
    qStrong := qh
    eventSlabRadiusCoefficient_ge_one := hC1h
    eventSlabScalarComparison_ge_one := hC2h
    eventSlabRadiusCoefficient_le := hC1hb
    eventSlabScalarComparison_le := hC2hb
    qs_le_qStrong := hqh
    strongControl := hStrongV }
  have hprep : PreparedDistanceClassProvider.{u} pBase.fixed pBase.recenterConstant Cdist := by
    rw [hfixed, hrc]
    exact prepareClass
  have hcollar : collarAdmitsAllOrders.{u} pBase.fixed.collarLength
      pBase.fixed.collar_pos := by
    subst hfixed
    exact collarAdmitsAllOrders_of_fixed_ofCollarLength
      ⟨A, hA, hfix, collarAdmitsAllOrders_of_staticCollarAdmits hcol⟩
  exact ⟨pBase, prepared, rfl, extension,
    ⟨(le_max_left _ _).trans hDReserve, hεReserveBound, hmReserve, hscaleReserve⟩,
    ⟨(le_max_right _ _).trans hDReserve, hmRequest⟩, hcollar,
    blockStep_of_astra Dstar εReserve hDstar hεReserve Cdist cMax hcMax hprep analytic⟩

theorem exists_baseParameters_of_accuracy (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (εcap : ℝ)
    (hεcap : 0 < εcap) :
    ∃ (Cdist : ℝ≥0) (Γ : ClosedBirthConstants), Γ.epsilon ≤ εStrong.{u} ∧ Γ.epsilon ≤ εcap ∧
      ∀ (Rmod : ℝ) (mmod : ℕ) (εReserve : ℝ), 0 < εReserve →
      ∃ (pB : CutoffParameters) (prepared : History.ClosedBirthPreparedClass pB Γ P g 1),
        prepared.parameters = pB ∧ prepared.HasDistanceExtension Cdist ∧
        prepared.HasReserveQuality (capWindowRadius + 1) εReserve ∧
        (Rmod ≤ pB.modelRadius ∧ mmod ≤ pB.modelOrder) ∧
        collarAdmitsAllOrders.{u} pB.fixed.collarLength pB.fixed.collar_pos ∧
        ∀ j : ℕ, BlockStep pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve j := by
  have hD : 0 < capWindowRadius + 1 := by
    have := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
    unfold capWindowRadius
    positivity
  obtain ⟨Cdist, -, C, hεs, hεc, hmake⟩ :=
    exists_blockSteps.{u} (capWindowRadius + 1) hD 1 one_pos εcap hεcap
  exact ⟨Cdist, C, hεs, hεc, fun Rmod mmod ε hε => hmake P g Rmod mmod ε hε⟩

theorem hpbaseTwoLevel_eps (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (εW : ℝ)
    (hεW : 0 < εW) :
    ∃ (Cdist : ℝ≥0) (Γ Γf : ClosedBirthConstants), FineOf.{u} Γf Γ ∧
      Γ.epsilon ≤ εStrong.{u} ∧ Γ.epsilon ≤ εW ∧
      Γf.epsilon ≤ εStrong.{u} ∧ Γf.epsilon ≤ εW ∧
      ∀ (Rmod : ℝ) (mmod : ℕ) (εReserve : ℝ), 0 < εReserve →
      ∃ (pB : CutoffParameters) (prepared : History.ClosedBirthPreparedClass pB Γf P g 1),
        prepared.parameters = pB ∧ prepared.HasDistanceExtension Cdist ∧
        prepared.HasReserveQuality (capWindowRadius + 1) εReserve ∧
        (Rmod ≤ pB.modelRadius ∧ mmod ≤ pB.modelOrder) ∧
        collarAdmitsAllOrders.{u} pB.fixed.collarLength pB.fixed.collar_pos ∧
        ∀ j : ℕ, BlockStep pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve j := by
  have hc0 : 0 < epsCoarse.{u} εW := epsCoarse_pos hεW
  have hc1 : epsCoarse.{u} εW < 1 / 100 :=
    (min_le_left _ _).trans_lt (by norm_num)
  have hccone : epsCoarse.{u} εW ≤ coneAccuracy :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hcs : epsCoarse.{u} εW ≤ εStrong.{u} :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcW : epsCoarse.{u} εW ≤ εW :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcap : 0 < min εW (p6FineEta (epsCoarse.{u} εW)) :=
    lt_min hεW (p6FineEta_pos hc0)
  obtain ⟨Cdist, Γf, hfs, hfcap, hmake⟩ := exists_baseParameters_of_accuracy.{u} P g _ hcap
  refine ⟨Cdist, coarsenTo.{u} Γf (epsCoarse.{u} εW) hc0 hc1 hccone, Γf,
    fineOf_coarsenTo Γf _ hc0 hc1 hccone (hfcap.trans (min_le_right _ _)), hcs, hcW, hfs,
    hfcap.trans (min_le_left _ _), hmake⟩

theorem exists_twoLevelBaseParameters (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ (Cdist : ℝ≥0) (Γ Γf : ClosedBirthConstants), FineOf.{u} Γf Γ ∧
      Γ.epsilon ≤ εStrong.{u} ∧ Γ.epsilon ≤ epsW.{u} ∧
      Γf.epsilon ≤ εStrong.{u} ∧ Γf.epsilon ≤ epsW.{u} ∧
      ∀ (Rmod : ℝ) (mmod : ℕ) (εReserve : ℝ), 0 < εReserve →
      ∃ (pB : CutoffParameters) (prepared : History.ClosedBirthPreparedClass pB Γf P g 1),
        prepared.parameters = pB ∧ prepared.HasDistanceExtension Cdist ∧
        prepared.HasReserveQuality (capWindowRadius + 1) εReserve ∧
        (Rmod ≤ pB.modelRadius ∧ mmod ≤ pB.modelOrder) ∧
        collarAdmitsAllOrders.{u} pB.fixed.collarLength pB.fixed.collar_pos ∧
        ∀ j : ℕ, BlockStep pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve j :=
  hpbaseTwoLevel_eps P g epsW.{u} epsW_pos.{u}

end DifferentialGeometry.RicciFlow.LongTime
