module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PBase

public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem collarAdmitsAllOrders_of_staticCollarAdmits {A : ℝ} {hA : 0 < A}
    (h : DifferentialGeometry.RicciFlow.Surgery.StandardCap.StaticCollarAdmits.{0, 0, u} A hA) :
    collarAdmitsAllOrders.{u} A hA := by
  intro D hD m ε hε
  obtain ⟨δ₀, hδ₀, -, hb⟩ := h D hD m ε hε
  exact ⟨δ₀, hδ₀, fun δ' hδ' hle M _ _ _ _ g x₀ d => hb δ' hδ' hle g x₀ d⟩

theorem collarAdmitsAllOrders_of_fixed_ofCollarLength {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold}
    (h : ∃ (A : ℝ) (hA : 0 < A), fixed = DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold.ofCollarLength A hA ∧
      collarAdmitsAllOrders.{u} A hA) :
    collarAdmitsAllOrders.{u} fixed.collarLength fixed.collar_pos := by
  obtain ⟨A, hA, rfl, hcol⟩ := h
  exact hcol

theorem exists_prepared_spatial_chains_from_initial_pBaseCollar :
    ∃ (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (C : ClosedBirthConstants),
    C.epsilon ≤ εStrong.{u} ∧
    (∃ (A : ℝ) (hA : 0 < A), fixed = DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold.ofCollarLength A hA ∧
      collarAdmitsAllOrders.{u} A hA) ∧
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
  obtain ⟨Cdist, hCdist, fixed, recenter, C, hεs, ⟨-, A, hA, hfix, hcol⟩, prepareClass, analytic,
      makeBase⟩ :=
    exists_closedBirthConstants_strong.{u}
      (capWindowRadius + 1) εProf.{u} hD εProf_pos.{u}
  refine ⟨fixed, C, hεs, ⟨A, hA, hfix, collarAdmitsAllOrders_of_staticCollarAdmits hcol⟩,
    ?_⟩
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

theorem exists_prepared_spatial_chains_from_initial_pBaseSupplies :
    ∃ C : ClosedBirthConstants, C.epsilon ≤ εStrong.{u} ∧
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric),
    ∃ (pBase : CutoffParameters) (base : History.PreparedSpatialState pBase C P g 0 1),
      CollarWindowSupply.{u} pBase ∧ ModelConstraintsSupply pBase εProf.{u} ∧
      base.history = RetainedCoreHistory.atZero P g ∧ base.radius ≤ 1 := by
  obtain ⟨fixed, C, hεs, hpkg, hchain⟩ :=
    exists_prepared_spatial_chains_from_initial_pBaseCollar.{u}
  refine ⟨C, hεs, fun P g => ?_⟩
  obtain ⟨pBase, base, hfixed, hprof, hrad, hhist, hrbase, -⟩ := hchain P g
  exact ⟨pBase, base,
    collarWindowSupply_of_provider_fixed hfixed
      (collarAdmitsAllOrders_of_fixed_ofCollarLength hpkg) hrad,
    hprof, hhist, hrbase⟩

end DifferentialGeometry.RicciFlow.LongTime
