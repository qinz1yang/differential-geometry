module

public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordAccuracy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialStatePort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.DistanceData

public section

section BasePortSource

set_option autoImplicit false
noncomputable section

open Set
open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial
universe u

theorem exists_prepared_spatial_base_with_small_test_margin
    (cMax : ℝ) (hcMax : 0 < cMax)
    (pBase : CutoffParameters) (C : Surgery.ClosedBirthConstants)
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (prepared : ClosedBirthPreparedClass pBase C P g 1)
    (hbase : prepared.parameters = pBase) :
    ∃ S : PreparedSpatialState pBase C P g 0 1,
      S.history = RetainedCoreHistory.atZero P g ∧
      HEq S.initial (InitialIdentification.atZero P g) ∧
      S.nativeStage = P ∧ HEq S.nativeMetric g ∧
      S.native = RetainedCoreHistory.atZero P g ∧
      HEq S.nativeInitial (InitialIdentification.atZero P g) ∧
      S.nativeParameters = prepared.parameters ∧ HEq S.prepared prepared ∧
      S.shift = 0 ∧ S.offset = 0 ∧ S.radius ≤ 1 ∧
      S.radius * Real.sqrt S.prepared.Qall ≤ 100 * cMax ∧
      S.parameters.delta = (fun _ => (1 : ℝ) / 2) ∧
      (∀ t : ℝ, S.parameters.neckRadius t = S.radius) := by
  classical
  have htransport : ∀ {b b' : ℝ} (h : b = b')
      (K : ClosedBirthPreparedClass pBase C P g b),
      let K' : ClosedBirthPreparedClass pBase C P g b' := h ▸ K
      K'.parameters = K.parameters ∧ K'.Qall = K.Qall ∧ HEq K' K ∧
        K'.qStrong = K.qStrong := by
    intro b b' h K
    cases h
    exact ⟨rfl, rfl, HEq.rfl, rfl⟩
  let prepared₀ : ClosedBirthPreparedClass pBase C P g ((1 : ℝ) - 0) :=
    (sub_zero (1 : ℝ)).symm ▸ prepared
  have hsame := htransport (sub_zero (1 : ℝ)).symm prepared
  have hparameters : prepared₀.parameters = prepared.parameters := hsame.1
  have hQ : prepared₀.Qall = prepared.Qall := hsame.2.1
  have hprepared : HEq prepared₀ prepared := hsame.2.2.1
  have hqStrong : prepared₀.qStrong = prepared.qStrong := hsame.2.2.2
  have hroot : 0 < Real.sqrt prepared.Qall := Real.sqrt_pos.mpr prepared.Qall_pos
  have hmargin : 0 < 100 * cMax / Real.sqrt prepared.Qall :=
    div_pos (mul_pos (by norm_num) hcMax) hroot
  obtain ⟨r, hr, hrceiling, hthreshold⟩ :=
    DifferentialGeometry.Analysis.Calculus.exists_pos_le_and_le_inv_sq
      (R := min 1 (100 * cMax / Real.sqrt prepared.Qall))
      (lt_min one_pos hmargin) (lt_max_of_lt_left prepared.Qall_pos : 0 < max prepared.Qall
        prepared.qStrong)
  have hrone : r ≤ 1 := hrceiling.trans (min_le_left _ _)
  have hfit : r * Real.sqrt prepared.Qall ≤ 100 * cMax :=
    (le_div_iff₀ hroot).mp (hrceiling.trans (min_le_right _ _))
  let H := RetainedCoreHistory.atZero P g
  let p : CutoffParameters := { prepared.parameters with
    delta := fun _ => (1 : ℝ) / 2
    delta_pos := fun _ _ => by norm_num
    delta_lt_one := fun _ _ => by norm_num
    neckRadius := fun _ => r
    neckRadius_pos := fun _ _ => hr }
  let nativeRecords : ∀ i : Fin H.eventCount,
      GeometricCutoffRecord H.toHistory i prepared.parameters := fun i => Fin.elim0 i
  have hclass : H.IsCanonicalCutoffRecordFamily prepared₀.parameters
      prepared₀.deltaBound prepared₀.radiusBound nativeRecords := by
    unfold RetainedCoreHistory.IsCanonicalCutoffRecordFamily
    rw [hparameters]
    exact ⟨rfl, rfl, rfl, rfl, rfl,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  let S : PreparedSpatialState pBase C P g 0 1 := {
    history := H
    initial := InitialIdentification.atZero P g
    horizon_eq := rfl
    parameters := p
    records := fun i => Fin.elim0 i
    static_eq := by
      change prepared.parameters.fixed = pBase.fixed ∧
        prepared.parameters.modelRadius = pBase.modelRadius ∧
        prepared.parameters.modelOrder = pBase.modelOrder ∧
        prepared.parameters.modelAccuracy = pBase.modelAccuracy ∧
        prepared.parameters.recenterConstant = pBase.recenterConstant
      rw [hbase]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    modelRadius_bound := prepared.modelRadius_bound
    eventControl := fun i => Fin.elim0 i
    windows := fun i => Fin.elim0 i
    linked := fun i => Fin.elim0 i
    radial := fun i => Fin.elim0 i
    kappa := 1
    kappa_pos := one_pos
    noncollapsed := H.noncollapsedBefore_zero 1 C.epsilon
    nativeStage := P
    nativeMetric := g
    native := H
    nativeInitial := InitialIdentification.atZero P g
    nativeParameters := prepared.parameters
    nativeRecords := nativeRecords
    shift := 0
    offset := 0
    prepared := prepared₀
    nativeClass := hclass
    nativeRecordHyp := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    nativeEventControl := fun i => Fin.elim0 i
    affine := {
      count_eq := rfl
      time_eq := fun _ => (add_zero (0 : ℝ)).symm
      stage_eq := fun _ => rfl
      initialMetric_heq := fun _ => HEq.rfl
      event_heq := fun i => Fin.elim0 i }
    horizon_affine := (add_zero (0 : ℝ)).symm
    native_lt_capacity := by change (0 : ℝ) < 1 - 0; norm_num
    finalMetric_heq := by
      intro t
      rw [add_zero]
    radius := r
    radius_pos := hr
    threshold_le := by rw [hQ]; exact (le_max_left _ _).trans hthreshold
    radius_antitone := fun _ _ _ _ _ => le_rfl
    radius_after := fun _ _ => rfl
    delta_antitone := fun _ _ _ _ _ => le_rfl
    canonical := by
      intro t ht
      exact False.elim ((not_lt_of_ge t.2.1) ht)
    spatialRadiusCoefficient := 1
    spatialScalarComparison := 1
    spatialRadiusCoefficient_ge_one := le_rfl
    spatialScalarComparison_ge_one := le_rfl
    spatialRadiusCoefficient_le := one_le_strongC1 C.C1_ge_one _
    spatialScalarComparison_le := C.C2_ge_one.trans (C2_le_strongC2 _ _ _)
    strong_threshold_le := by
      rw [hqStrong]
      exact (le_max_right _ _).trans hthreshold
    strong := by
      intro t ht
      exact False.elim ((not_lt_of_ge t.2.1) ht) }
  have hfitS : S.radius * Real.sqrt S.prepared.Qall ≤ 100 * cMax := by
    change r * Real.sqrt prepared₀.Qall ≤ 100 * cMax
    rw [hQ]
    exact hfit
  exact ⟨S, rfl, HEq.rfl, rfl, HEq.rfl, rfl, HEq.rfl, rfl, hprepared,
    rfl, rfl, hrone, hfitS, rfl, fun _ => rfl⟩

end DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial
end
end BasePortSource

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial
universe u

private theorem distance_extension_of_same_prepared_class
    {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants} {Cdist : ℝ≥0}
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {g' : Q.Metric} {B B' : ℝ}
    {K : ClosedBirthPreparedClass pBase C P g B}
    {K' : ClosedBirthPreparedClass pBase C Q g' B'}
    (hP : P = Q) (hg : HEq g g') (hB : B = B') (hK : HEq K K')
    (h : K.HasDistanceExtension Cdist) : K'.HasDistanceExtension Cdist := by
  cases hP
  cases (eq_of_heq hg)
  cases hB
  cases (eq_of_heq hK)
  exact h

theorem exists_prepared_spatial_base_with_distance_scalars_and_small_test_margin
    (Cdist : ℝ≥0) (cMax : ℝ) (hcMax : 0 < cMax)
    (pBase : CutoffParameters) (C : Surgery.ClosedBirthConstants)
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (prepared : ClosedBirthPreparedClass pBase C P g 1)
    (hbase : prepared.parameters = pBase)
    (hprepared : prepared.HasDistanceExtension Cdist) :
    ∃ S : PreparedSpatialState pBase C P g 0 1, S.DistanceData Cdist ∧
      S.history = RetainedCoreHistory.atZero P g ∧
      HEq S.initial (InitialIdentification.atZero P g) ∧
      S.nativeStage = P ∧ HEq S.nativeMetric g ∧
      S.native = RetainedCoreHistory.atZero P g ∧
      HEq S.nativeInitial (InitialIdentification.atZero P g) ∧
      S.nativeParameters = prepared.parameters ∧ HEq S.prepared prepared ∧
      S.shift = 0 ∧ S.offset = 0 ∧ S.radius ≤ 1 ∧
      S.radius * Real.sqrt S.prepared.Qall ≤ 100 * cMax ∧
      S.parameters.delta = (fun _ => (1 : ℝ) / 2) ∧
      (∀ t : ℝ, S.parameters.neckRadius t = S.radius) := by
  obtain ⟨S, hS⟩ :=
    exists_prepared_spatial_base_with_small_test_margin cMax hcMax pBase C P g prepared hbase
  refine ⟨S, ?_, hS⟩
  rcases hS with ⟨hHistory, _, hStage, hMetric, hNative, _, _, hPrepared,
    hShift, _, _, _, _, _⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hi : i.val < 0 := by simpa only [hHistory] using i.isLt
    exact (Nat.not_lt_zero i.val hi).elim
  · intro i
    have hi : i.val < 0 := by simpa only [hNative] using i.isLt
    exact (Nat.not_lt_zero i.val hi).elim
  · exact distance_extension_of_same_prepared_class hStage.symm hMetric.symm
      (by rw [hShift, sub_zero]) hPrepared.symm hprepared

theorem exists_prepared_spatial_base_with_distance_scalars
    (Cdist : ℝ≥0)
    (pBase : CutoffParameters) (C : Surgery.ClosedBirthConstants)
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (prepared : ClosedBirthPreparedClass pBase C P g 1)
    (hbase : prepared.parameters = pBase)
    (hprepared : prepared.HasDistanceExtension Cdist) :
    ∃ S : PreparedSpatialState pBase C P g 0 1, S.DistanceData Cdist ∧
      S.history = RetainedCoreHistory.atZero P g ∧
      HEq S.initial (InitialIdentification.atZero P g) ∧
      S.nativeStage = P ∧ HEq S.nativeMetric g ∧
      S.native = RetainedCoreHistory.atZero P g ∧
      HEq S.nativeInitial (InitialIdentification.atZero P g) ∧
      S.nativeParameters = prepared.parameters ∧ HEq S.prepared prepared ∧
      S.shift = 0 ∧ S.offset = 0 ∧ S.radius ≤ 1 ∧
      S.parameters.delta = (fun _ => (1 : ℝ) / 2) ∧
      (∀ t : ℝ, S.parameters.neckRadius t = S.radius) := by
  obtain ⟨S, hDistance, hHistory, hInitial, hStage, hMetric, hNative, hNativeInitial,
    hParameters, hPrepared, hShift, hOffset, hRadius, _, hDelta, hNeck⟩ :=
    exists_prepared_spatial_base_with_distance_scalars_and_small_test_margin
      Cdist 1 one_pos pBase C P g prepared hbase hprepared
  exact ⟨S, hDistance, hHistory, hInitial, hStage, hMetric, hNative, hNativeInitial,
    hParameters, hPrepared, hShift, hOffset, hRadius, hDelta, hNeck⟩

end DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial
