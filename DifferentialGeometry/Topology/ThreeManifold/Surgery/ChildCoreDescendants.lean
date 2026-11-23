module

public import Mathlib.Topology.Connected.Clopen
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutCapCompletion
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import DifferentialGeometry.Topology.ThreeManifold.CappingCover
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
public import DifferentialGeometry.Geometry.Manifold.OrientedThreeStage.Components
public import DifferentialGeometry.Topology.VanKampen.SimplyConnectedUnion
public import DifferentialGeometry.Topology.Manifold.ImmersionImageNhds
public import DifferentialGeometry.Topology.Manifold.InteriorConnected
public import DifferentialGeometry.Topology.VanKampen.SimplyConnectedStarCover

@[expose] public section

noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace DescendantInterior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

end DescendantInterior

namespace SmoothCutCapTransition

variable {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem childCore_nonempty (c : ConnectedComponents Q.Carrier) : Nonempty (E.ChildCore c) := by
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (E.childCoreComponent c)
  exact ⟨⟨x, hx⟩⟩

theorem childCore_connected (c : ConnectedComponents Q.Carrier) : ConnectedSpace (E.ChildCore c) := by
  apply isConnected_iff_connectedSpace.mp
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (E.childCoreComponent c)
  have he : {y : E.trace.tubes.core | ConnectedComponents.mk y = E.childCoreComponent c} =
      connectedComponent x := by
    ext y
    rw [← hx]
    exact ConnectedComponents.coe_eq_coe'
  change IsConnected {y : E.trace.tubes.core | ConnectedComponents.mk y = E.childCoreComponent c}
  rw [he]
  exact isConnected_connectedComponent

theorem childCore_isOpen (c : ConnectedComponents Q.Carrier) :
    IsOpen {x : E.trace.tubes.core | ConnectedComponents.mk x = E.childCoreComponent c} := by
  let := E.core_locallyConnected
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (E.childCoreComponent c)
  have he : {y : E.trace.tubes.core | ConnectedComponents.mk y = E.childCoreComponent c} =
      connectedComponent x := by
    ext y
    rw [← hx]
    exact ConnectedComponents.coe_eq_coe'
  rw [he]
  exact isOpen_connectedComponent

def childCoreOpen (c : ConnectedComponents Q.Carrier) : TopologicalSpace.Opens E.trace.tubes.core :=
  ⟨{x | ConnectedComponents.mk x = E.childCoreComponent c}, E.childCore_isOpen c⟩

@[instance_reducible] def childCoreCharts (c : ConnectedComponents Q.Carrier) :
    ChartedSpace (EuclideanHalfSpace 3) (E.ChildCore c) :=
  let := E.coreCharts
  inferInstanceAs (ChartedSpace (EuclideanHalfSpace 3) (E.childCoreOpen c))

theorem childCore_isManifold (c : ConnectedComponents Q.Carrier) :
    let := E.childCoreCharts c
    IsManifold (𝓡∂ 3) ∞ (E.ChildCore c) := by
  let := E.coreCharts
  let := E.coreSmooth
  exact inferInstanceAs (IsManifold (𝓡∂ 3) ∞ (E.childCoreOpen c))

theorem childCore_interior_nonempty (c : ConnectedComponents Q.Carrier) :
    let := E.childCoreCharts c
    ((𝓡∂ 3).interior (E.ChildCore c)).Nonempty := by
  let := E.childCoreCharts c
  let := E.childCore_isManifold c
  let := E.childCore_nonempty c
  obtain ⟨x⟩ := (inferInstance : Nonempty (E.ChildCore c))
  obtain ⟨v, hv⟩ := interior_extChartAt_target_nonempty (𝓡∂ 3) x
  have hvt : v ∈ (extChartAt (𝓡∂ 3) x).target := interior_subset hv
  let y := (extChartAt (𝓡∂ 3) x).symm v
  have hy : y ∈ (chartAt (EuclideanHalfSpace 3) x).source := by
    simpa only [extChartAt_source] using (extChartAt (𝓡∂ 3) x).map_target hvt
  refine ⟨y, ?_⟩
  apply ((𝓡∂ 3).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas (EuclideanHalfSpace 3) x) hy).mpr
  change (extChartAt (𝓡∂ 3) x) y ∈ interior (extChartAt (𝓡∂ 3) x).target
  simpa only [y, (extChartAt (𝓡∂ 3) x).right_inv hvt] using hv

theorem childCore_interior_connected (c : ConnectedComponents Q.Carrier) :
    let := E.childCoreCharts c
    IsConnected ((𝓡∂ 3).interior (E.ChildCore c)) := by
  let := E.childCoreCharts c
  let := E.childCore_isManifold c
  let := E.childCore_connected c
  exact ModelWithCorners.isConnected_interior (I := 𝓡∂ 3)

theorem childParent_unique (c : ConnectedComponents Q.Carrier) :
    ∃! parent : ConnectedComponents P.Carrier,
      ∀ x : E.ChildCore c, ConnectedComponents.mk x.1.1 = parent := by
  refine ⟨E.childParent c, E.childCore_mem_parent c, ?_⟩
  intro parent hp
  obtain ⟨x⟩ := E.childCore_nonempty c
  exact (hp x).symm.trans (E.childCore_mem_parent c x)

theorem rfs_descendants (c : ConnectedComponents Q.Carrier) :
    let := E.childCoreCharts c
    Nonempty (E.ChildCore c) ∧ CompactSpace (E.ChildCore c) ∧ ConnectedSpace (E.ChildCore c) ∧
      IsManifold (𝓡∂ 3) ∞ (E.ChildCore c) ∧
      IsConnected ((𝓡∂ 3).interior (E.ChildCore c)) :=
  ⟨E.childCore_nonempty c, E.childCore_compactSpace c, E.childCore_connected c,
    E.childCore_isManifold c, E.childCore_interior_connected c⟩

end SmoothCutCapTransition
end DifferentialGeometry.RicciFlow.Surgery.Topology

section ChildCarrierStarCover

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Topology.VanKampen in
theorem child_simplyConnected_of_starCover {P Q D N : OrientedThreeStage.{u}}
    (E : SmoothCutCapTransition P Q D N) (c : ConnectedComponents Q.Carrier)
    (U : Set (SmoothCutCapTransition.ChildCarrier c)) (V : E.ChildCapBoundary c → Set (SmoothCutCapTransition.ChildCarrier c))
    (hU : IsOpen U) (hV : ∀ b, IsOpen (V b))
    (hcover : U ∪ ⋃ b, V b = univ)
    (hdisj : Pairwise fun b b' => Disjoint (V b) (V b'))
    [hUsc : SimplyConnectedSpace ↥U] [hVsc : ∀ b, SimplyConnectedSpace ↥(V b)]
    [hInt : ∀ b, SimplyConnectedSpace ↥(U ∩ V b)] :
    SimplyConnectedSpace (Q.component c).Carrier :=
  @simplyConnectedSpace_of_open_cover_of_pairwise_disjoint_of_fintype
    (SmoothCutCapTransition.ChildCarrier c) _ (E.ChildCapBoundary c) _ U V hU hV hcover hdisj
    hUsc hVsc hInt

end DifferentialGeometry.Topology.ThreeManifold.Surgery

end

end ChildCarrierStarCover
