module

public import DifferentialGeometry.Topology.ThreeManifold.Surgery.DiscardedSideGeometryWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.DiscardedSideGeometry
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransitionInstance
import all Mathlib.Algebra.Group.Action.Units
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Algebra.Ring.Units
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Module.Connected
import all Mathlib.CategoryTheory.FinCategory.Basic
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.LinearAlgebra.Ray
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Connected.Separation
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.NoetherianSpace
import all Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature (admitsConstantPositiveSectionalCurvature_of_diffeomorph_sphereThree)

@[instance_reducible]
noncomputable instance emptyChartedSpacePEmptyULift :
    ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (PEmpty.{u + 1}) :=
  ChartedSpace.empty DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (PEmpty.{u + 1})

noncomputable def emptyStageULift : ThreeManifold.EventData.OrientedThreeStage.{u} where
  Carrier := PEmpty.{u + 1}
  orientation :=
    { orientation := fun x => PEmpty.elim x
      locally_constant := fun p _ _ => PEmpty.elim p }

@[simp] theorem emptyStageULift_carrier :
    (emptyStageULift.{u}).Carrier = PEmpty.{u + 1} := rfl

noncomputable def discardedOnlyStage (D : ThreeManifold.EventData.OrientedThreeStage.{u}) : ThreeManifold.EventData.OrientedThreeStage.{u} :=
  emptyStageULift.sum D

@[simp] theorem discardedOnlyStage_carrier (D : ThreeManifold.EventData.OrientedThreeStage.{u}) :
    (discardedOnlyStage D).Carrier = (PEmpty.{u + 1} ⊕ D.Carrier) := rfl

noncomputable def discardedOnlyTubes (D : ThreeManifold.EventData.OrientedThreeStage.{u}) :
    @ThreeManifold.TubeSystem (discardedOnlyStage D).Carrier (discardedOnlyStage D).topology :=
  @ThreeManifold.Surgery.emptyTubeSystem (discardedOnlyStage D).Carrier (discardedOnlyStage D).topology

theorem discardedOnlyTubes_core (D : ThreeManifold.EventData.OrientedThreeStage.{u}) :
    (discardedOnlyTubes D).core = univ :=
  @ThreeManifold.Surgery.emptyTubeSystem_core (discardedOnlyStage D).Carrier (discardedOnlyStage D).topology

theorem discardedOnlyTubes_index_isEmpty (D : ThreeManifold.EventData.OrientedThreeStage.{u}) :
    IsEmpty (discardedOnlyTubes D).Index :=
  ⟨fun a => PEmpty.elim a⟩

theorem discardedOnlyTubes_boundary_isEmpty (D : ThreeManifold.EventData.OrientedThreeStage.{u}) :
    IsEmpty (discardedOnlyTubes D).Boundary :=
  ⟨fun b => PEmpty.elim b.1⟩

noncomputable def discardedOnlyTrace (D : ThreeManifold.EventData.OrientedThreeStage.{u}) (hd : Nonempty D.Carrier) :
    @ThreeManifold.CutCapTopology (discardedOnlyStage D).Carrier emptyStageULift.Carrier D.Carrier
      (discardedOnlyStage D).Carrier (discardedOnlyStage D).topology emptyStageULift.topology
      D.topology (discardedOnlyStage D).topology where
  tubes := discardedOnlyTubes D
  capping := @ThreeManifold.Surgery.emptyTubeCapping (discardedOnlyStage D).Carrier (discardedOnlyStage D).topology
  presentation := Homeomorph.refl _
  nontrivial := Or.inr hd

theorem discardedOnlyTrace_core (D : ThreeManifold.EventData.OrientedThreeStage.{u}) (hd : Nonempty D.Carrier) :
    (discardedOnlyTrace D hd).tubes.core = univ :=
  discardedOnlyTubes_core D

theorem discardedOnlyTrace_boundary_isEmpty (D : ThreeManifold.EventData.OrientedThreeStage.{u})
    (hd : Nonempty D.Carrier) :
    IsEmpty (discardedOnlyTrace D hd).tubes.Boundary :=
  ⟨fun b => PEmpty.elim b.1⟩

theorem isOpen_discardedOnlyTrace_core (D : ThreeManifold.EventData.OrientedThreeStage.{u}) (hd : Nonempty D.Carrier) :
    IsOpen (discardedOnlyTrace D hd).tubes.core :=
  (discardedOnlyTrace_core D hd).symm ▸ isOpen_univ

theorem discardedOnlyTrace_coreInclusion_eq (D : ThreeManifold.EventData.OrientedThreeStage.{u}) (hd : Nonempty D.Carrier) :
    (⇑(discardedOnlyTrace D hd).capping.coreInclusion :
      (discardedOnlyTrace D hd).tubes.core → (discardedOnlyStage D).Carrier) = Subtype.val := rfl

noncomputable def smoothCutCapTransitionOfDiscarded (D : ThreeManifold.EventData.OrientedThreeStage.{u})
    (hd : Nonempty D.Carrier) :
    ThreeManifold.Surgery.SmoothCutCapTransition (discardedOnlyStage D) emptyStageULift D
      (discardedOnlyStage D) := by
  letI : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩
  letI : ChartedSpace (EuclideanHalfSpace 3) Manifold.ThreeBall := ThreeManifold.Surgery.threeBallChartedSpace
  letI : IsManifold (𝓡∂ 3) ∞ Manifold.ThreeBall := ThreeManifold.Surgery.threeBall_isManifold
  letI : ChartedSpace (EuclideanHalfSpace 3) (discardedOnlyTrace D hd).tubes.core :=
    ThreeManifold.Surgery.subsetChartedSpace (discardedOnlyTrace D hd).tubes.core (isOpen_discardedOnlyTrace_core D hd)
  letI : IsManifold (𝓡∂ 3) ∞ (discardedOnlyTrace D hd).tubes.core :=
    ThreeManifold.Surgery.subsetIsManifold (discardedOnlyTrace D hd).tubes.core (isOpen_discardedOnlyTrace_core D hd)
  refine
    { trace := discardedOnlyTrace D hd
      source_nonempty := ⟨Sum.inr hd.some⟩
      tube_smooth := fun a => PEmpty.elim a
      coreCharts := ThreeManifold.Surgery.subsetChartedSpace (discardedOnlyTrace D hd).tubes.core
        (isOpen_discardedOnlyTrace_core D hd)
      coreSmooth := ThreeManifold.Surgery.subsetIsManifold (discardedOnlyTrace D hd).tubes.core
        (isOpen_discardedOnlyTrace_core D hd)
      core_induced := ThreeManifold.Surgery.subset_inclusion_isSmoothEmbedding (discardedOnlyTrace D hd).tubes.core
        (isOpen_discardedOnlyTrace_core D hd)
      core_boundary := ?_
      core_inclusion_smooth := ThreeManifold.Surgery.subset_inclusion_isSmoothEmbedding
        (discardedOnlyTrace D hd).tubes.core (isOpen_discardedOnlyTrace_core D hd)
      ballCharts := ThreeManifold.Surgery.threeBallChartedSpace
      ballSmooth := ThreeManifold.Surgery.threeBall_isManifold
      ball_induced := ThreeManifold.Surgery.isSmoothEmbedding_threeBall_inclusion
      ball_boundary := ThreeManifold.Surgery.threeBall_boundary_eq_sphere
      cap_smooth := fun b => ((discardedOnlyTrace_boundary_isEmpty D hd).false b).elim
      attaching := fun b => ((discardedOnlyTrace_boundary_isEmpty D hd).false b).elim
      attaching_eq := fun b => ((discardedOnlyTrace_boundary_isEmpty D hd).false b).elim
      core_positive := ?_
      cap_positive := fun b => ((discardedOnlyTrace_boundary_isEmpty D hd).false b).elim
      presentation := Diffeomorph.refl DifferentialGeometry.Topology.Manifold.Background.ThreeModel (discardedOnlyStage D).Carrier ∞
      presentation_eq := rfl
      presentation_positive := ?_ }
  · rw [ThreeManifold.Surgery.subset_boundary_eq_empty (discardedOnlyTrace D hd).tubes.core
      (isOpen_discardedOnlyTrace_core D hd)]
    exact (Set.iUnion_eq_empty.mpr fun b =>
      ((discardedOnlyTrace_boundary_isEmpty D hd).false b).elim).symm
  · intro x hx
    have hi : Function.Bijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (Subtype.val : (discardedOnlyTrace D hd).tubes.core →
          (discardedOnlyStage D).Carrier) x) :=
      ThreeManifold.Surgery.bijective_mfderiv_subtype_val (discardedOnlyTrace D hd).tubes.core
        (isOpen_discardedOnlyTrace_core D hd) x hx
    rw [discardedOnlyTrace_coreInclusion_eq D hd]
    refine ⟨hi, hi, ?_⟩
    have hcomp : (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (Subtype.val : (discardedOnlyTrace D hd).tubes.core →
            (discardedOnlyStage D).Carrier) x).toLinearMap hi).symm.trans
        (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (Subtype.val : (discardedOnlyTrace D hd).tubes.core →
            (discardedOnlyStage D).Carrier) x).toLinearMap hi) =
        LinearEquiv.refl ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := by
      apply LinearEquiv.ext
      intro v
      simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      rfl
    rw [hcomp]
    erw [Orientation.map_refl]
    rfl
  · intro x
    have hbij : Function.Bijective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (Diffeomorph.refl DifferentialGeometry.Topology.Manifold.Background.ThreeModel (discardedOnlyStage D).Carrier ∞) x) := by
      rw [Diffeomorph.coe_refl, mfderiv_id]
      exact ⟨fun _ _ hab => hab, fun y => ⟨y, rfl⟩⟩
    refine ⟨hbij, ?_⟩
    have hlin : LinearEquiv.ofBijective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (Diffeomorph.refl DifferentialGeometry.Topology.Manifold.Background.ThreeModel (discardedOnlyStage D).Carrier ∞) x).toLinearMap hbij =
        LinearEquiv.refl ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) := by
      apply LinearEquiv.ext
      intro v
      rw [LinearEquiv.ofBijective_apply, Diffeomorph.coe_refl, mfderiv_id]
      rfl
    erw [hlin]
    erw [Orientation.map_refl]
    cases x <;> rfl

theorem nonempty_smoothCutCapTransition_of_discarded (D : ThreeManifold.EventData.OrientedThreeStage.{u})
    (hd : Nonempty D.Carrier) :
    Nonempty (ThreeManifold.Surgery.SmoothCutCapTransition (discardedOnlyStage D) emptyStageULift D
      (discardedOnlyStage D)) :=
  ⟨smoothCutCapTransitionOfDiscarded D hd⟩

theorem nonempty_smoothCutCapTransition_of_discarded_sphereStage :
    Nonempty (ThreeManifold.Surgery.SmoothCutCapTransition (discardedOnlyStage ThreeManifold.Surgery.sphereThreeStage) emptyStageULift ThreeManifold.Surgery.sphereThreeStage
      (discardedOnlyStage ThreeManifold.Surgery.sphereThreeStage)) :=
  nonempty_smoothCutCapTransition_of_discarded ThreeManifold.Surgery.sphereThreeStage
    ⟨(⟨EuclideanSpace.single 0 1, by simp⟩ : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3)⟩

theorem discardedComponentsRoundOrSphereProduct_of_isEmpty
    (D : ClosedOrientedManifold.{u} 3) [IsEmpty D.Carrier] :
    Contract.DiscardedComponentsRoundOrSphereProduct D := by
  have hEmpty : IsEmpty (ConnectedComponents D.Carrier) :=
    ConnectedComponents.isEmpty_iff_isEmpty.mpr inferInstance
  exact fun C => (hEmpty.false C).elim

noncomputable def sphereStageConnected : ConnectedClosedOrientedManifold.{0} 3 where
  toClosedOrientedManifold := ThreeManifold.Surgery.sphereThreeStage.toClosedOrientedManifold
  connected := isConnected_iff_connectedSpace.mp (by
    simpa using (isConnected_sphere (E := EuclideanSpace ℝ (Fin 4))
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 (r := 1) (by norm_num) :
        IsConnected (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3)))

theorem discardedComponentsRoundOrSphereProduct_sphereStage :
    Contract.DiscardedComponentsRoundOrSphereProduct ThreeManifold.Surgery.sphereThreeStage.toClosedOrientedManifold := by
  intro C
  exact Or.inl (admitsConstantPositiveSectionalCurvature_of_diffeomorph_sphereThree
    (ThreeManifold.Surgery.sphereThreeStage.toClosedOrientedManifold.component C)
    (sphereStageConnected.componentOrientedDiffeomorph C).1)

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.Topology

universe u

variable {M Q : ClosedOrientedManifold.{u} 3}

theorem SphericalCutCapTransition.not_isEmpty_discarded_of_isEmpty_index
    (E : SphericalCutCapTransition M Q) [IsEmpty E.tubes.Index] :
    ¬ IsEmpty E.discarded.Carrier := by
  intro h
  rcases E.nontrivial with hindex | hdiscarded
  · exact IsEmpty.false hindex.some
  · exact h.false hdiscarded.some

theorem SphericalCutCapTransition.nonempty_connectedComponents_discarded_of_isEmpty_index
    (E : SphericalCutCapTransition M Q) [IsEmpty E.tubes.Index] :
    Nonempty (ConnectedComponents E.discarded.Carrier) := by
  have hd := E.not_isEmpty_discarded_of_isEmpty_index
  exact ⟨ConnectedComponents.mk (Classical.choice (not_isEmpty_iff.mp hd))⟩

end DifferentialGeometry.Topology
