module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.ReserveBallPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.StepRetention
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IdentifiedHistoryPinching
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.UniformPinchingPort
public import DifferentialGeometry.Analysis.Order.SmallConstants

public section

section


set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial
universe u

theorem PreparedSpatialStepRetention.oldNative_hasCanonicalWindows
    {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {E B Bnext d eta εcut Dcut : ℝ} {mcut : ℕ}
    {L : PreparedSpatialState pBase C P g E B}
    {R : PreparedSpatialState pBase C P g B Bnext}
    (W : PreparedSpatialStepRetention L R d eta εcut Dcut mcut) :
    ∀ i b, ((W.oldNativeRecords i).static b).hasCanonicalWindow := by
  exact W.oldNative_class.2.2.2.2.2.1

theorem exists_old_native_cap_scalar_quality
    (Dstar : ℝ) (hDstar : DifferentialGeometry.Geometry.Neck.transitionEnd < Dstar) :
    ∃ εcap : ℝ, 0 < εcap ∧
    ∀ {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
      {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
      {E B Bnext d eta εcut Dcut : ℝ} {mcut : ℕ}
      {L : PreparedSpatialState pBase C P g E B}
      {R : PreparedSpatialState pBase C P g B Bnext}
      (W : PreparedSpatialStepRetention L R d eta εcut Dcut mcut),
      Dstar ≤ L.prepared.parameters.modelRadius →
      L.prepared.parameters.modelAccuracy ≤ εcap →
      2 ≤ L.prepared.parameters.modelOrder →
      ∀ i b z, ((W.oldNativeRecords i).static b).neck.scale / 2 ≤
        metricScalarAt ((W.oldNativeRecords i).static b).witness.metric
          (((W.oldNativeRecords i).static b).witness.cap z) := by
  obtain ⟨εcap, hεcap, hcap⟩ :=
    exists_presented_cap_scalar_lower_bound_of_canonical_window_core.{u} Dstar hDstar
  refine ⟨εcap, hεcap, ?_⟩
  intro pBase C P g E B Bnext d eta εcut Dcut mcut L R W hD hε hm i b z
  have hD' : Dstar ≤ W.oldNativeParameters.modelRadius := by
    rw [W.oldNative_class.2.1]
    exact hD
  have hε' : W.oldNativeParameters.modelAccuracy ≤ εcap := by
    rw [W.oldNative_class.2.2.2.1]
    exact hε
  have hm' : 2 ≤ W.oldNativeParameters.modelOrder := by
    rw [W.oldNative_class.2.2.1]
    exact hm
  exact hcap (W.oldNative.toHistory.event i) hD' hε' hm'
    ((W.oldNativeRecords i).static b) (W.oldNative_hasCanonicalWindows i b) z

theorem PreparedSpatialStepRetention.static_scale_gt_sixteen_own_threshold_of_class_bound
    {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {E B Bnext d eta εcut Dcut : ℝ} {mcut : ℕ}
    {L : PreparedSpatialState pBase C P g E B}
    {R : PreparedSpatialState pBase C P g B Bnext}
    (W : PreparedSpatialStepRetention L R d eta εcut Dcut mcut)
    (hsmall : 32 * L.prepared.Qall * L.prepared.radiusBound ^ 2 ≤ 1) :
    ∀ (i : Fin W.oldNative.eventCount)
      (b : (W.oldNative.toHistory.event i).RetainedBoundaryIndex),
      16 * L.prepared.Qall < ((W.oldNativeRecords i).static b).neck.scale := by
  intro i b
  have hpos : 0 < 2 * L.prepared.radiusBound ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_pos L.prepared.radiusBound_pos)
  have hbound : 16 * L.prepared.Qall ≤ (2 * L.prepared.radiusBound ^ 2)⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hpos).mpr
    nlinarith only [hsmall]
  exact hbound.trans_lt
    (W.oldNative_class.inv_two_mul_sq_lt_static_scale L.prepared.recenter_bound i b)

theorem _root_.DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialState.exists_pinching_for_old_native_extensions
    {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {E B : ℝ}
    (L : PreparedSpatialState pBase C P g E B) :
    ∃ phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi ∧
    ∀ {Bnext d eta εcut Dcut : ℝ} {mcut : ℕ}
      {R : PreparedSpatialState pBase C P g B Bnext}
      (W : PreparedSpatialStepRetention L R d eta εcut Dcut mcut),
      W.oldNative.EventSlabsPinched phi ∧
      ∀ hfinal : W.oldNative.time (Fin.last W.oldNative.eventCount) < W.oldNative.horizon,
        Perelman.PhiAlmostNonnegative (W.oldNative.finalSlab hfinal).flow
          (Icc (W.oldNative.time (Fin.last W.oldNative.eventCount)) W.oldNative.horizon) phi := by
  obtain ⟨phi, hphi, hpinch⟩ :=
    exists_pinching_certificates_for_identified_histories L.nativeStage L.nativeMetric
  refine ⟨phi, hphi, ?_⟩
  intro Bnext d eta εcut Dcut mcut R W
  exact hpinch W.oldNative W.oldNativeInitial W.oldNativeParameters W.oldNativeRecords

end DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial
end
end


set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial
universe u

theorem exists_same_native_reserve_ball_control_of_retained_class_quality
    (Dstar : ℝ) (hDstar : DifferentialGeometry.Geometry.Neck.transitionEnd < Dstar) :
    ∃ εcap : ℝ, 0 < εcap ∧
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (C : Surgery.ClosedBirthConstants),
    ∃ phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi ∧
    ∃ cMax : ℝ, 0 < cMax ∧
    ∀ {pBase : CutoffParameters}
      {E B Bnext activation eta d εcut Dcut : ℝ} {mcut : ℕ}
      {L : PreparedSpatialState pBase C P g E B}
      {R : PreparedSpatialState pBase C P g B Bnext}
      (W : PreparedSpatialStepRetention L R d eta εcut Dcut mcut)
      (_hLR : PreparedSpatialSuccessor L R activation eta d)
      (_hshift : R.shift = L.history.time (Fin.last L.history.eventCount))
      (_hoffset : R.offset = L.history.eventCount)
      (_hshift_nonneg : 0 ≤ L.shift)
      (_hmodelRadius : Dstar ≤ L.prepared.parameters.modelRadius)
      (_hmodelAccuracy : L.prepared.parameters.modelAccuracy ≤ εcap)
      (_hmodelOrder : 2 ≤ L.prepared.parameters.modelOrder)
      (_hclassScale : 32 * L.prepared.Qall * L.prepared.radiusBound ^ 2 ≤ 1)
      (_hfit : L.radius * Real.sqrt L.prepared.Qall ≤ 100 * cMax)
      (t : Icc (0 : ℝ) W.oldNative.horizon) (_htop : (t : ℝ) < W.oldNative.horizon)
      (y : (W.oldNative.toHistory.stageAt t).Carrier)
      (_hRle : metricScalarAt
        (W.oldNative.toHistory.stageMetric (W.oldNative.toHistory.activeStage t) t) y ≤
          L.prepared.Qall)
      (_hback : (L.radius / 100) ^ 2 ≤ (t : ℝ)),
      W.oldNative.toHistory.isParabolicallyRmControlledBall t y (L.radius / 100) := by
  obtain ⟨εcap, hεcap, hcap⟩ := exists_old_native_cap_scalar_quality.{u} Dstar hDstar
  refine ⟨εcap, hεcap, ?_⟩
  intro P g C
  obtain ⟨phi, hphi, hpinch⟩ := exists_uniform_pinching_for_same_full_native_steps P g
  let Kphi : ℝ := 32 * Real.sqrt 3 * (1 + phi 1 + phi 0)
  obtain ⟨cMax, hcMax, hcBounds⟩ :=
    DifferentialGeometry.Analysis.Order.exists_pos_forall_mul_pow_le
      (i := Fin 3)
      (fun j => ![(C.Cgrad : ℝ), 4 * (C.Ctime : ℝ), Kphi ^ 2] j)
      (fun j => ![1, 2, 4] j)
      (fun j => ![1 / 4, 1 / 2, 1] j)
      (by
        intro j
        fin_cases j
        · change 0 ≤ (C.Cgrad : ℝ)
          exact C.Cgrad.coe_nonneg
        · change 0 ≤ 4 * (C.Ctime : ℝ)
          positivity
        · change 0 ≤ Kphi ^ 2
          positivity)
      (by intro j; fin_cases j <;> norm_num)
      (by intro j; fin_cases j <;> norm_num)
  have hGradCap : (C.Cgrad : ℝ) * cMax ≤ 1 / 4 := by
    have h := hcBounds (0 : Fin 3)
    simpa using h
  have hTimeCap : 4 * (C.Ctime : ℝ) * cMax ^ 2 ≤ 1 / 2 := by
    have h := hcBounds (1 : Fin 3)
    simpa using h
  have hPinchCap : Kphi ^ 2 * cMax ^ 4 ≤ 1 := by
    have h := hcBounds (2 : Fin 3)
    simpa using h
  refine ⟨phi, hphi, cMax, hcMax, ?_⟩
  intro pBase E B Bnext activation eta d εcut Dcut mcut L R W hLR hshift hoffset
    hshift_nonneg hmodelRadius hmodelAccuracy hmodelOrder hclassScale hfit t htop y hRle hback
  have hpinchW := hpinch W hLR hshift hoffset hshift_nonneg
  let M : ℝ := L.prepared.Qall
  let b : ℝ := L.radius / 100
  have hM : 0 < M := L.prepared.Qall_pos
  have hb : 0 < b := div_pos L.radius_pos (by norm_num)
  have hfit' : b * Real.sqrt M ≤ cMax := by
    dsimp only [b, M]
    nlinarith only [hfit]
  have hcNonneg : 0 ≤ b * Real.sqrt M := mul_nonneg hb.le (Real.sqrt_nonneg _)
  have hgradScale : (C.Cgrad : ℝ) * b * Real.sqrt M ≤ 1 / 4 := by
    calc
      (C.Cgrad : ℝ) * b * Real.sqrt M = C.Cgrad * (b * Real.sqrt M) := by ring
      _ ≤ C.Cgrad * cMax := mul_le_mul_of_nonneg_left hfit' C.Cgrad.coe_nonneg
      _ ≤ 1 / 4 := hGradCap
  have htimeScale : (C.Ctime : ℝ) * (4 * M) * b ^ 2 ≤ 1 / 2 := by
    calc
      (C.Ctime : ℝ) * (4 * M) * b ^ 2 =
          4 * C.Ctime * (b * Real.sqrt M) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hM.le]
        ring
      _ ≤ 4 * C.Ctime * cMax ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcNonneg hfit' 2) (by positivity)
      _ ≤ 1 / 2 := hTimeCap
  have hsqrtFour : Real.sqrt M ^ 4 = M ^ 2 := by
    calc
      Real.sqrt M ^ 4 = (Real.sqrt M ^ 2) ^ 2 := by ring
      _ = M ^ 2 := by rw [Real.sq_sqrt hM.le]
  have hpinchScale : b ^ 4 *
      (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * (4 * M)) ^ 2 ≤ 1 := by
    calc
      b ^ 4 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * (4 * M)) ^ 2 =
          Kphi ^ 2 * (b * Real.sqrt M) ^ 4 := by
        dsimp only [Kphi]
        simp only [mul_pow, hsqrtFour]
        ring
      _ ≤ Kphi ^ 2 * cMax ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcNonneg hfit' 4) (sq_nonneg _)
      _ ≤ 1 := hPinchCap
  have hlast : W.oldNative.toHistory.activeStage t = Fin.last W.oldNative.eventCount →
      ∃ h : W.oldNative.time (Fin.last W.oldNative.eventCount) < W.oldNative.horizon,
        Perelman.PhiAlmostNonnegative (W.oldNative.finalSlab h).flow
          (Icc (W.oldNative.time (Fin.last W.oldNative.eventCount)) W.oldNative.horizon) phi := by
    intro hlast
    have hstart : W.oldNative.time (Fin.last W.oldNative.eventCount) ≤ (t : ℝ) := by
      simpa only [hlast] using W.oldNative.toHistory.activeStage_time_le t
    have hfinal := hstart.trans_lt htop
    exact ⟨hfinal, hpinchW.2 hfinal⟩
  exact W.isParabolicallyRmControlledBall_at_reserve_of_scalar_le
    W.oldNative_hasCanonicalWindows
    (hcap W hmodelRadius hmodelAccuracy hmodelOrder) hphi hpinchW.1
    t htop hlast y hRle hback hgradScale htimeScale hpinchScale
    (fun i _ b' => W.static_scale_gt_sixteen_own_threshold_of_class_bound hclassScale i b')

end DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial
