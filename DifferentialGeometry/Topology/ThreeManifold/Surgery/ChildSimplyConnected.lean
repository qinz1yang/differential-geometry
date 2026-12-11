module

public import DifferentialGeometry.Topology.ClosedBall.OpenAnnulus
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.TubeSystemCoreRetraction
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Module.LocallyConvex
import all Mathlib.Topology.Connected.LocallyConnected
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Topology.ThreeManifold.CutBandFrontier
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildCoreComponentRetraction
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutCapCompletion
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.PuncturedCoreTwoCover
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.TubeSystemDeformationRetract

@[expose] public section

section ChildCoreSimplyConnectedMerge

noncomputable section

open Set

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

namespace TubeSystem

variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)

end TubeSystem

end DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

end

noncomputable section

open Set

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

universe u



variable {P Q D N : EventData.OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)



end DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

end

noncomputable section

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

universe u

variable {P Q D N : EventData.OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

end DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

end

noncomputable section

open Set
open scoped unitInterval

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

namespace TubeSystem

variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)

end TubeSystem



universe u

variable {P Q D N : EventData.OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem puncturedCoreComponent_mem_parent (c : ConnectedComponents Q.Carrier)
    (x : E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c)) :
    ConnectedComponents.mk (x.1.1 : P.Carrier) = E.childParent c := by
  let y : E.ChildCore c :=
    ⟨⟨E.trace.tubes.coreFun ((1 : I), x.1.1),
      E.trace.tubes.coreFun_mem_core (p := ((1 : I), (x.1 : P.Carrier))) x.1.2⟩, x.2⟩
  exact (E.trace.tubes.mk_coreFun 1 x.1.1).symm.trans (E.childCore_mem_parent c y)



end DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

end

noncomputable section
open Set

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
universe u

variable {P Q D N : EventData.OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem puncturedCoreComponent_connected (c : ConnectedComponents Q.Carrier) :
    ConnectedSpace (E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c)) := by
  let : LocallyConnectedSpace E.trace.tubes.core := E.core_locallyConnected
  obtain ⟨u, hu⟩ := E.trace.tubes.puncturedCoreComponent_eq_connectedComponent
    (fun a => E.tube_smooth a) (E.childCoreComponent c)
  exact isConnected_iff_connectedSpace.mp (hu ▸ isConnected_connectedComponent)


end DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

end

noncomputable section

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

universe u

variable {P Q D N : EventData.OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

end DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

end
end ChildCoreSimplyConnectedMerge

noncomputable section

open Set
open DifferentialGeometry.Topology.ThreeManifold.Surgery

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

universe u



variable {P Q D N : EventData.OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)



end DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
