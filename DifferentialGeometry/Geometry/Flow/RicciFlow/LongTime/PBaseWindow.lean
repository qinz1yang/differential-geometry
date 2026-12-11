module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PBaseAccuracy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.RecordsCoarsen

public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem four_transitionEnd_add_six_le_capWindowRadius_add_one :
    4 * DifferentialGeometry.Geometry.Neck.transitionEnd + 6 ≤ capWindowRadius + 1 := by
  have hte := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
  unfold capWindowRadius
  linarith

theorem exists_prepared_spatial_chain_with_localKappaWindow :
    ∃ (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (C : ClosedBirthConstants),
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric),
    ∃ (pBase : CutoffParameters) (S : History.PreparedSpatialChain pBase C P g),
      pBase.fixed = fixed ∧ ModelConstraintsSupply pBase εProf.{u} ∧
      capWindowRadius + 1 ≤ pBase.modelRadius ∧
      ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = S.tower ∧
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) ∧
        (LocalKappaWideSupply F q.delta (diagonalAccuracy q.delta) q.neckRadius →
          ∀ A : ℝ, 0 < A → ∃ κ'' : ℝ, 0 < κ'' ∧
            LocalKappaWindowAt F (fun _ => 0) A κ'') := by
  have hD := four_transitionEnd_add_six_le_capWindowRadius_add_one
  let Nof : ∀ P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}, ℕ :=
    fun P => (exists_uniform_stageDegreeBound P).choose
  let chainEntry := fun (C : ClosedBirthConstants) (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) =>
    localKappaWindow_of_chain.{u} (capWindowRadius + 1) hD C (Nof P)
      (exists_uniform_stageDegreeBound P).choose_spec.1
  let ε₀ : ClosedBirthConstants → ∀ P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}, P.Metric → ℝ := fun C P _ =>
    Classical.choose (chainEntry C P)
  let εSpec := fun (C : ClosedBirthConstants) (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) =>
    Classical.choose_spec (chainEntry C P)
  have hε₀ : ∀ C P g, 0 < ε₀ C P g := fun C P _ => (εSpec C P).1
  obtain ⟨fixed, C, hex⟩ := exists_prepared_spatial_chains_from_initial_with_prescribed_accuracy.{u} ε₀ hε₀
  refine ⟨fixed, C, fun P g => ?_⟩
  obtain ⟨pBase, base, hfixed, hprof, hacc, hrad, -, -, hS⟩ := hex P g
  obtain ⟨S, -, -⟩ := hS (fun _ _ _ _ => 1) (fun _ _ _ _ => one_pos)
  refine ⟨pBase, S, hfixed, hprof, hrad, ?_⟩
  exact (εSpec C P).2 S hrad hacc hprof.2.1
    (fun F n j => (exists_uniform_stageDegreeBound P).choose_spec.2 F n j)

end DifferentialGeometry.RicciFlow.LongTime
