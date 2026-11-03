module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryKernelParent
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MultiSeamInjective
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCapInterior
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildSimplicityFrontierReduction
public import DifferentialGeometry.Topology.VanKampen.ConnectedSumNeckHomotopy

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Manifold DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology DifferentialGeometry.RicciFlow.Surgery

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section Child

variable {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem isClopen_component (c : ConnectedComponents Q.Carrier) :
    IsClopen {y : Q.Carrier | ConnectedComponents.mk y = c} := by
  have : LocallyConnectedSpace Q.Carrier := ChartedSpace.locallyConnectedSpace ThreeSpace Q.Carrier
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have h : {y : Q.Carrier | ConnectedComponents.mk y = ConnectedComponents.mk x} =
      connectedComponent x := by
    ext y
    rw [Set.mem_ofPred_eq, ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_mem]
  rw [h]
  exact isClopen_connectedComponent

def childCoreToQ (c : ConnectedComponents Q.Carrier) : C(E.ChildCore c, Q.Carrier) :=
  ⟨fun y => (E.childCoreInclusion c y).1,
    continuous_subtype_val.comp (E.childCoreInclusion c).continuous⟩

theorem injective_childCoreInclusion (c : ConnectedComponents Q.Carrier)
    (x : E.ChildCore c) :
    Function.Injective (FundamentalGroup.map (E.childCoreInclusion c) x) := by
  classical
  let r : ℝ := 1 / 2
  have hr : 0 ≤ r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  let H := E.childCoreNeighborhoodHomotopyEquiv c hr hr1
  let : PathConnectedSpace (E.ChildCore c) := SmoothCutCapTransition.pathConnectedSpace_childCore E c
  let : PathConnectedSpace (E.childCoreNeighborhood c r) :=
    ThreeManifold.pathConnectedSpace_of_homotopyEquiv H
  have hsc : ∀ b : E.ChildCapBoundary c,
      SimplyConnectedSpace ↥(E.childCoreNeighborhood c r ∩ E.childCapInterior c b) :=
    fun b => E.simplyConnectedSpace_childCoreNeighborhood_inter_childCapInterior c b hr1
  let j : C(E.ChildCore c, E.childCoreNeighborhood c r) :=
    E.childCoreInclusionRestrict c (E.range_childCoreInclusion_subset_childCoreNeighborhood c hr1)
  have hU : Function.Injective (FundamentalGroup.map
      (subsetToAmbient (E.childCoreNeighborhood c r)) (j x)) :=
    injective_of_thin_overlap (E.childCoreNeighborhood c r)
      (⋃ b : E.ChildCapBoundary c, E.childCapInterior c b)
      (E.isOpen_childCoreNeighborhood c r)
      (isOpen_iUnion fun b => E.isOpen_childCapInterior c b)
      (E.childCoreNeighborhood_union_iUnion_childCapInterior c hr1)
      (fun b : E.ChildCapBoundary c => E.childCoreNeighborhood c r ∩ E.childCapInterior c b)
      (fun b => (E.isOpen_childCoreNeighborhood c r).inter (E.isOpen_childCapInterior c b))
      (fun b b' hbb => (E.pairwise_disjoint_childCapInterior c hbb).mono inter_subset_right
        inter_subset_right)
      hsc (by rw [inter_iUnion]) (j x)
  have hH : Function.Injective (FundamentalGroup.map j x) :=
    injective_fundamentalGroup_map_of_leftInverse _
      (E.childCoreNeighborhoodRetraction c hr hr1)
      (fun y => E.childCoreNeighborhoodRetraction_childCoreInclusion c hr hr1 y) x
  exact injective_comp j (subsetToAmbient (E.childCoreNeighborhood c r)) x hH hU

theorem injective_childCoreToQ (c : ConnectedComponents Q.Carrier) (x : E.ChildCore c) :
    Function.Injective (FundamentalGroup.map (childCoreToQ E c) x) := by
  have h1 := injective_childCoreInclusion E c x
  have h2 := ThreeManifold.Seifert.injective_subsetToAmbient_of_isClopen {y : Q.Carrier | ConnectedComponents.mk y = c}
    (isClopen_component c) (E.childCoreInclusion c x)
  exact injective_comp (E.childCoreInclusion c)
    (subsetToAmbient {y : Q.Carrier | ConnectedComponents.mk y = c}) x h1 h2

end Child

end DifferentialGeometry.RicciFlow.LongTime
