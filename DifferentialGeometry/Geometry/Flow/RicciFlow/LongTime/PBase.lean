module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileDefs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ClosedBirthConstantsStrong
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.RecursionPort

public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem modelConstraints_capRadius_of_reserve {pBase : CutoffParameters}
    {C : ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {B : ℝ}
    (prepared : History.ClosedBirthPreparedClass pBase C P g B) (hpar : prepared.parameters = pBase)
    (hres : prepared.HasReserveQuality (capWindowRadius + 1) εProf.{u}) :
    ModelConstraintsSupply pBase εProf.{u} ∧
      capWindowRadius + 1 ≤ pBase.modelRadius := by
  obtain ⟨hD, hacc, hord, -⟩ := hres
  rw [hpar] at hD hacc hord
  refine ⟨⟨hacc, hord, ?_⟩, hD⟩
  have hte := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
  unfold capWindowRadius at hD
  linarith

theorem collarWindowSupply_of_provider_fixed {pBase : CutoffParameters}
    {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} (hfixed : pBase.fixed = fixed)
    (hcollar : collarAdmitsAllOrders.{u} fixed.collarLength fixed.collar_pos)
    (hrad : capWindowRadius + 1 ≤ pBase.modelRadius) :
    CollarWindowSupply.{u} pBase := by
  have key : ∀ (A A' : ℝ) (hA : 0 < A) (hA' : 0 < A'), A = A' →
      collarAdmitsAllOrders.{u} A hA → collarAdmitsAllOrders.{u} A' hA' := by
    intro A A' _ _ e h
    subst e
    exact h
  exact ⟨key _ _ _ _ (congrArg DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold.collarLength hfixed.symm) hcollar, hrad⟩

theorem exists_prepared_spatial_chains_from_initial_pBase :
    ∃ (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (C : ClosedBirthConstants),
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric),
    ∃ (pBase : CutoffParameters) (base : History.PreparedSpatialState pBase C P g 0 1),
      pBase.fixed = fixed ∧ ModelConstraintsSupply pBase εProf.{u} ∧
      capWindowRadius + 1 ≤ pBase.modelRadius ∧
      base.history = RetainedCoreHistory.atZero P g ∧ base.radius ≤ 1 ∧
      ∀ (budget : ∀ (n : ℕ)
      (L : History.PreparedSpatialState pBase C P g (preparedSpatialHorizon n) ((3 : ℝ) ^ n)),
      History.ClosedBirthPreparedClass pBase C
        (L.native.stage (Fin.last L.native.eventCount))
        (L.native.initialMetric (Fin.last L.native.eventCount))
        ((3 : ℝ) ^ (n + 1) - L.history.time (Fin.last L.history.eventCount)) → ℝ → ℝ),
      (∀ n L future r, 0 < budget n L future r) →
    ∃ S : History.PreparedSpatialChain pBase C P g,
      S.state 0 = base ∧
      ∀ n, ∃ (future : History.ClosedBirthPreparedClass pBase C
          ((S.state n).native.stage (Fin.last (S.state n).native.eventCount))
          ((S.state n).native.initialMetric (Fin.last (S.state n).native.eventCount))
          ((3 : ℝ) ^ (n + 1) -
            (S.state n).history.time (Fin.last (S.state n).history.eventCount))) (r : ℝ),
        0 < r ∧ (S.state (n + 1)).radius = r ∧
        HEq (S.state (n + 1)).prepared future ∧ S.accuracy n ≤ budget n (S.state n) future r := by
  have hD : 0 < capWindowRadius + 1 := by
    have hte := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
    unfold capWindowRadius
    positivity
  obtain ⟨Cdist, hCdist, fixed, recenter, C, -, _, prepareClass, analytic, makeBase⟩ :=
    exists_closedBirthConstants_strong.{u}
      (capWindowRadius + 1) εProf.{u} hD εProf_pos.{u}
  refine ⟨fixed, C, ?_⟩
  intro P g
  obtain ⟨pBase, prepared, base, hquality, _, hfixed, hrc, hpar, hprepared, hDistance, hS⟩ :=
    makeBase P g
  rcases hS with ⟨hbase, _, _, _, _, _, _, _, _, _, hrbase, _, _⟩
  obtain ⟨hprof, hrad⟩ := modelConstraints_capRadius_of_reserve prepared hpar hquality
  refine ⟨pBase, base, hfixed, hprof, hrad, hbase, hrbase, ?_⟩
  intro budget hbudget
  obtain ⟨S, hS0, -, hfut⟩ := History.PreparedSpatial.exists_prepared_spatial_chain_with_distance_scalars Cdist pBase C
    (by simpa only [hfixed, hrc] using prepareClass)
    analytic base hbase hDistance hrbase budget hbudget
  exact ⟨S, hS0, hfut⟩

end DifferentialGeometry.RicciFlow.LongTime
