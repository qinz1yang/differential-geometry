module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCarrierCollaredStarCover
public import DifferentialGeometry.Topology.Homology.CubeSphereGeneratorComputation
public import DifferentialGeometry.Topology.Homology.LowDegreeHurewicz
public import DifferentialGeometry.Topology.Homology.HurewiczLowDegreeFrontier

@[expose] public section

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def RfsHurewiczFrontier (M : Type u) [TopologicalSpace M] : Prop :=
  Subsingleton (DifferentialGeometry.Topology.integralSingularHomology 2 M) ∧
    DifferentialGeometry.Topology.SphereHurewiczTwoCanonical M ∧
      DifferentialGeometry.Topology.SphereHurewiczThreeCanonical M

theorem exists_isSphereHomologyGenerator_one_liftedHomotopySphere :
    ∃ c : DifferentialGeometry.Topology.integralSingularHomology 2
        (DifferentialGeometry.Topology.liftedHomotopySphere.{u} 1),
      DifferentialGeometry.Topology.IsSphereHomologyGenerator.{u} 1 c :=
  ⟨DifferentialGeometry.Topology.integralLiftedSphereGenerator.{u} 1,
    DifferentialGeometry.Topology.integralLiftedSphereGenerator_isGenerator 1⟩

variable {M : Type u} [TopologicalSpace M]

theorem subsingleton_homotopyGroup_two_of_hurewiczFrontier (h : RfsHurewiczFrontier M)
    (hdeg : DifferentialGeometry.Topology.CubeSphereCollapseIsGenerator.{u}) :
    ∀ q : M, Subsingleton (HomotopyGroup (Fin 2) M q) :=
  fun q => (DifferentialGeometry.Topology.rfs_homotopy_groups_of_sphereHurewiczCanonical
    q h.1 hdeg h.2.1 h.2.2).1

theorem bijective_hurewiczThree_of_hurewiczFrontier (h : RfsHurewiczFrontier M)
    (hdeg : DifferentialGeometry.Topology.CubeSphereCollapseIsGenerator.{u}) (q : M) :
    Function.Bijective (Topology.hurewiczThree q) :=
  (DifferentialGeometry.Topology.rfs_homotopy_groups_of_sphereHurewiczCanonical
    q h.1 hdeg h.2.1 h.2.2).2

theorem nonempty_mulEquiv_homotopyGroup_three_of_hurewiczFrontier (h : RfsHurewiczFrontier M)
    (hdeg : DifferentialGeometry.Topology.CubeSphereCollapseIsGenerator.{u}) (q : M) :
    Nonempty (HomotopyGroup (Fin 3) M q ≃* Multiplicative (Topology.IntegralHomology M 3)) :=
  ⟨MulEquiv.ofBijective (Topology.hurewiczThreeHom q)
    (bijective_hurewiczThree_of_hurewiczFrontier h hdeg q)⟩

theorem rfsHurewiczFrontier_of_lowDegreeFrontier
    (h : DifferentialGeometry.Topology.HurewiczLowDegreeFrontier M)
    (hH₂ : Subsingleton (DifferentialGeometry.Topology.integralSingularHomology 2 M)) :
    RfsHurewiczFrontier M :=
  ⟨hH₂, h.1, h.2⟩

theorem rfsHurewiczFrontier_punit : RfsHurewiczFrontier PUnit.{u + 1} :=
  ⟨DifferentialGeometry.Topology.integralSingularHomology_subsingleton_of_contractible 2
      (by norm_num) PUnit.{u + 1},
    DifferentialGeometry.Topology.hurewiczLowDegreeFrontier_punit.1,
    DifferentialGeometry.Topology.hurewiczLowDegreeFrontier_punit.2⟩

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]

theorem rfs_homotopy_groups_of_hurewiczFrontier (h : RfsHurewiczFrontier M)
    (hdeg : DifferentialGeometry.Topology.CubeSphereCollapseIsGenerator.{u})
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (q : M) :
    Subsingleton (HomotopyGroup (Fin 2) M q) ∧ Function.Bijective (Topology.hurewiczThree q) := by
  let _ := o
  exact DifferentialGeometry.Topology.rfs_homotopy_groups_of_sphereHurewiczCanonical
    q h.1 hdeg h.2.1 h.2.2

namespace SmoothCutCapTransition

variable {P Q D N : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}

def _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.ChildSimplicityFrontier (E : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D N) : Prop :=
  E.childCollaredStarCoverExists ∧ E.ComponentwisePuncturedCoreOfParent

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.child_simplyConnected_of_childSimplicityFrontier (E : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D N)
    (h : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.ChildSimplicityFrontier E) (c : ConnectedComponents Q.Carrier)
    [SimplyConnectedSpace (P.component (E.childParent c)).Carrier] :
    SimplyConnectedSpace (Q.component c).Carrier :=
  E.child_simplyConnected_of_collaredStarCoverExists_and_componentwisePuncturedCoreOfParent h.1 h.2 c

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.childSimplicityFrontier_of_isEmpty_childCapBoundary
    (E : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D N)
    [∀ c : ConnectedComponents Q.Carrier, IsEmpty (E.ChildCapBoundary c)]
    (hcore : E.ChildCoreSimplyConnected) : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.ChildSimplicityFrontier E :=
  ⟨fun c _ => E.nonempty_childCarrierCollaredStarCover_of_isEmpty_childCapBoundary c,
    (E.componentwisePuncturedCoreOfParent_iff_childCoreSimplyConnectedOfParent).mpr
      (E.childCoreSimplyConnectedOfParent_of_childCoreSimplyConnected hcore)⟩

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.childSimplicityFrontier_of_childCoreSimplyConnected
    (E : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D N) (hcover : E.childCollaredStarCoverExists)
    (hcore : E.ChildCoreSimplyConnected) : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.ChildSimplicityFrontier E :=
  ⟨hcover,
    (E.componentwisePuncturedCoreOfParent_iff_childCoreSimplyConnectedOfParent).mpr
      (E.childCoreSimplyConnectedOfParent_of_childCoreSimplyConnected hcore)⟩

end SmoothCutCapTransition

end DifferentialGeometry.RicciFlow.Surgery.Topology
