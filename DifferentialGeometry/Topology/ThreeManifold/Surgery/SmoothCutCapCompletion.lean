module

public import DifferentialGeometry.Topology.ThreeManifold.ClosedOrientedStage
public import DifferentialGeometry.Topology.Embedding.Diffeomorph
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingOpenTarget
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandard
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation

public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

universe u

theorem core_ofSmoothCutCapTransition {P Q D N : EventData.OrientedThreeStage.{u}}
    (X : SmoothCutCapTransition P Q D N) :
    (SmoothCutCapCompletion.Defs.SphericalTubeSystem.ofSmoothCutCapTransition X).core = X.trace.tubes.core := rfl

theorem removedBand_ofSmoothCutCapTransition
    {P Q D N : EventData.OrientedThreeStage.{u}} (X : SmoothCutCapTransition P Q D N)
    (a : X.trace.tubes.Index) :
    (SmoothCutCapCompletion.Defs.SphericalTubeSystem.ofSmoothCutCapTransition X).removedBand a =
      X.trace.tubes.removedBand a := rfl

theorem mem_surgeryRegion_ofSmoothCutCapTransition
    {P Q D N : EventData.OrientedThreeStage.{u}} (X : SmoothCutCapTransition P Q D N)
    (x : X.trace.tubes.core) :
    x.1 ∈ (SmoothCutCapCompletion.Defs.SphericalTubeSystem.ofSmoothCutCapTransition X).surgeryRegion ↔
      ∃ a : X.trace.tubes.Index,
        x.1 ∈ X.trace.tubes.tube a ''
          {z : DifferentialGeometry.Topology.ThreeManifold.TubeDomain |
            (-2 : ℝ) < z.2.1 ∧ z.2.1 < 2} := by
  rw [DifferentialGeometry.Topology.SphericalTubeSystem.surgeryRegion]
  exact Set.mem_iUnion

theorem SmoothCutCapTransition.presentation_linearEquiv_eq {P Q D N : EventData.OrientedThreeStage.{u}}
    (X : SmoothCutCapTransition P Q D N) (x : N.Carrier)
    (hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel X.presentation x)) :
    (X.presentation.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv =
      LinearEquiv.ofBijective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel X.presentation x).toLinearMap hf := by
  ext v
  rw [LinearEquiv.ofBijective_apply]
  change (X.presentation.mfderivToContinuousLinearEquiv (by simp) x :
    TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x → TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (X.presentation x)) v =
    mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel X.presentation x v
  rfl

theorem SmoothCutCapTransition.presentation_positive_toSurgery {P Q D N : EventData.OrientedThreeStage.{u}}
    (X : SmoothCutCapTransition P Q D N) :
    ∀ x : N.Carrier, (Orientation.map (Fin 3)
      ((X.presentation.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv))
      (N.toClosedOrientedManifold.orientation.orientation x) =
    match X.presentation x with
    | Sum.inl q => Q.toClosedOrientedManifold.orientation.orientation q
    | Sum.inr d => D.toClosedOrientedManifold.orientation.orientation d := by
  intro x
  obtain ⟨hf, hfx⟩ := X.presentation_positive x
  rw [X.presentation_linearEquiv_eq x hf]
  exact hfx

theorem ofSmoothCutCapTransition_tubes
    {P Q D N : EventData.OrientedThreeStage.{u}}
    (X : SmoothCutCapTransition P Q D N) (h : SmoothCutCapCompletion X) :
    (SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition
        X h).tubes = SmoothCutCapCompletion.Defs.SphericalTubeSystem.ofSmoothCutCapTransition X := rfl

theorem ofSmoothCutCapTransition_presentation
    {P Q D N : EventData.OrientedThreeStage.{u}}
    (X : SmoothCutCapTransition P Q D N) (h : SmoothCutCapCompletion X) :
    ((SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition
        X h).presentation : N.Carrier → Q.Carrier ⊕ D.Carrier) = X.presentation := rfl

theorem ofSmoothCutCapTransition_coreInclusion
    {P Q D N : EventData.OrientedThreeStage.{u}}
    (X : SmoothCutCapTransition P Q D N) (h : SmoothCutCapCompletion X)
    (x : X.trace.tubes.core) :
    (SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition
        X h).capping.coreInclusion x = X.trace.capping.coreInclusion x :=
  h.coreInclusion_eq x

theorem retainedCore_iff {P Q D N : EventData.OrientedThreeStage.{u}}
    (X : SmoothCutCapTransition P Q D N) (h : SmoothCutCapCompletion X)
    (x : X.trace.tubes.core) :
    x ∈ (SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition
        X h).retainedCore ↔ x ∈ X.trace.retainedCore := by
  rw [DifferentialGeometry.Topology.SphericalCutCapTransition.retainedCore,
    DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.retainedCore,
    Surgery.ofSmoothCutCapTransition_presentation]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, by
      rw [Surgery.ofSmoothCutCapTransition_coreInclusion X h x,
        X.presentation_eq] at hq
      exact hq⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, by
      rw [Surgery.ofSmoothCutCapTransition_coreInclusion X h x,
        X.presentation_eq]
      exact hq⟩

theorem ofSmoothCutCapTransition_poincareControlled
    {P Q D N : EventData.OrientedThreeStage.{u}} (X : SmoothCutCapTransition P Q D N)
    (h : SmoothCutCapCompletion X)
    (hD : ∀ c : ConnectedComponents D.Carrier,
      DifferentialGeometry.Topology.isPoincareStandard
        (D.toClosedOrientedManifold.component c).Carrier) :
    (SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition X h).poincareControlled := hD

end DifferentialGeometry.Topology.ThreeManifold.Surgery

end
