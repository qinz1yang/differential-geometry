module

public import DifferentialGeometry.Topology.Homology.HurewiczLowDegree
public import DifferentialGeometry.Topology.Homotopy.ManifoldVanishing
public import DifferentialGeometry.Topology.ThreeManifold.Homology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set
open scoped Topology unitInterval Simplicial Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [hT2 : T2Space M] [hCompact : CompactSpace M]
    [hConnected : ConnectedSpace M] [hSimplyConnected : SimplyConnectedSpace M]

include hT2 hCompact hSimplyConnected
omit hConnected

theorem rfs_homotopy_groups (q : M) :
    Subsingleton (HomotopyGroup (Fin 2) M q) ∧ Function.Bijective (Topology.hurewiczThree q) := by
  have htwo : Subsingleton (HomotopyGroup (Fin 2) M q) :=
    DifferentialGeometry.Topology.homotopyGroup_two_subsingleton_of_simplyConnected_of_finrank_eq_three
      (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]) q
  exact ⟨htwo,
    DifferentialGeometry.Topology.hurewiczThree_bijective_of_sphereHurewiczThreeCanonical
      q htwo DifferentialGeometry.Topology.cubeSphereFundamentalClass_isSphereHomologyGenerator
      DifferentialGeometry.Topology.sphereHurewiczThreeCanonical_of_hurewicz_three_isomorphism⟩

def positiveHurewiczEquiv (q : M) :
    HomotopyGroup (Fin 3) M q ≃* Multiplicative (Topology.IntegralHomology M 3) :=
  MulEquiv.ofBijective (Topology.hurewiczThreeHom q) (rfs_homotopy_groups q).2

theorem exists_unique_positiveHomotopyClass (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (q : M) :
    ∃! alpha : HomotopyGroup (Fin 3) M q,
      Topology.hurewiczThree q alpha = fundamentalClass o := by
  exact (rfs_homotopy_groups q).2.existsUnique _

def positiveHomotopyClass (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (q : M) :
    HomotopyGroup (Fin 3) M q :=
  Classical.choose (exists_unique_positiveHomotopyClass o q)

theorem positiveHomotopyClass_hurewicz (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (q : M) :
    Topology.hurewiczThree q (positiveHomotopyClass o q) = fundamentalClass o :=
  (Classical.choose_spec (exists_unique_positiveHomotopyClass o q)).1

include hConnected

theorem positiveHomotopyClass_infiniteOrder (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (q : M) :
    Function.Injective (fun z : ℤ => positiveHomotopyClass o q ^ z) := by
  intro m n h
  apply (fundamentalClass_generator o).injective
  simpa only [Topology.hurewiczThree_zpow, positiveHomotopyClass_hurewicz] using
    congrArg (Topology.hurewiczThree q) h

variable {N : Type u} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] [SimplyConnectedSpace N]

omit hConnected in
theorem rfs_degree_class_transport (oM : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M)
    (oN : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection N) (f : C(M, N)) (p : M) :
    Topology.basedHomotopyMap f p (positiveHomotopyClass oM p) =
      positiveHomotopyClass oN (f p) ^ orientedDegree oM oN f := by
  apply (rfs_homotopy_groups (f p)).2.injective
  rw [Topology.hurewiczThree_natural, positiveHomotopyClass_hurewicz, orientedDegree_spec,
    Topology.hurewiczThree_zpow, positiveHomotopyClass_hurewicz]

end DifferentialGeometry.Topology.ThreeManifold
