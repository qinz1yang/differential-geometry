import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.PBaseAccuracyC12X
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Outer.RecordsCoarsenC11W7

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem capWindow_ge_smallvol_C12X :
    4 * StandardCap.transitionEnd + 6 ≤ capWindowRadius_C11E + 1 := by
  have hte := StandardCap.transitionEnd_pos
  unfold capWindowRadius_C11E
  linarith

theorem exists_chain_localKappaWindow_C12X :
    ∃ (fixed : StaticCapScaffold) (C : ClosedBirthConstants),
    ∀ (P : OrientedThreeStage.{u}) (g : P.Metric),
    ∃ (pBase : CutoffParameters) (S : PreparedSpatialChain pBase C P g),
      pBase.fixed = fixed ∧ ModelConstraintsSupply_C11E pBase εProf_C11E.{u} ∧
      capWindowRadius_C11E + 1 ≤ pBase.modelRadius ∧
      ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = S.tower ∧
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A S).delta t ∧
          q.neckRadius t = (chainDiagonal_C11A S).neckRadius t) ∧
        (LocalKappaWideSupply_C11Q F q.delta (diagonalAccuracy_C11S q.delta) q.neckRadius →
          ∀ A : ℝ, 0 < A → ∃ κ'' : ℝ, 0 < κ'' ∧
            LocalKappaWindowAt_P6B F (fun _ => 0) A κ'') := by
  have hD := capWindow_ge_smallvol_C12X
  let Nof : ∀ P : OrientedThreeStage.{u}, ℕ :=
    fun P => (exists_uniform_stageDegreeBound_C11W7 P).choose
  let chainEntry := fun (C : ClosedBirthConstants) (P : OrientedThreeStage.{u}) =>
    localKappaWindow_of_chain_C11W7.{u} (capWindowRadius_C11E + 1) hD C (Nof P)
      (exists_uniform_stageDegreeBound_C11W7 P).choose_spec.1
  let ε₀ : ClosedBirthConstants → ∀ P : OrientedThreeStage.{u}, P.Metric → ℝ := fun C P _ =>
    Classical.choose (chainEntry C P)
  let εSpec := fun (C : ClosedBirthConstants) (P : OrientedThreeStage.{u}) =>
    Classical.choose_spec (chainEntry C P)
  have hε₀ : ∀ C P g, 0 < ε₀ C P g := fun C P _ => (εSpec C P).1
  obtain ⟨fixed, C, hex⟩ := exists_prepared_spatial_chains_from_initial_pBase_acc_C12X.{u} ε₀ hε₀
  refine ⟨fixed, C, fun P g => ?_⟩
  obtain ⟨pBase, base, hfixed, hprof, hacc, hrad, -, -, hS⟩ := hex P g
  obtain ⟨S, -, -⟩ := hS (fun _ _ _ _ => 1) (fun _ _ _ _ => one_pos)
  refine ⟨pBase, S, hfixed, hprof, hrad, ?_⟩
  exact (εSpec C P).2 S hrad hacc hprof.2.1
    (fun F n j => (exists_uniform_stageDegreeBound_C11W7 P).choose_spec.2 F n j)

end DifferentialGeometry.RicciFlow.LongTime
