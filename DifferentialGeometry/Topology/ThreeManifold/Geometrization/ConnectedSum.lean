module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.PrimeSummand
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SphereExample
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.FiniteCongruence
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.FiniteLawInstances
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Statement

@[expose] public section

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.ThreeManifold
universe u

theorem Smooth.Incompressible.toPiece
    {C : CompactCarrier.{u}} {G : TorusGluing C} {S : Smooth G}
    {P : ConnectedClosedOrientedManifold.{u} 3} {r : S.Reconstruction P}
    (h : S.Incompressible r) (i : Fin G.count)
    {Y : Type*} [TopologicalSpace Y] (port : C(Torus, Y)) (inclusion : C(Y, P.Carrier))
    (hmap : inclusion.comp port = S.torusInPrime r i) (x : Torus) :
    Function.Injective (FundamentalGroup.map port x) := by
  apply injective_inner_of_composite port inclusion x
  rw [hmap]
  exact h i x

def GeometricDecomposition.transport
    {M N : ConnectedClosedOrientedManifold.{u} 3} (D : GeometricDecomposition M)
    (e : ClosedOrientedManifold.OrientedDiffeomorph M.toClosedOrientedManifold N.toClosedOrientedManifold) :
    GeometricDecomposition N where
  carrier := D.carrier
  components := D.components
  boundary := D.boundary
  smoothGluing := D.smoothGluing
  reconstruction := D.reconstruction.trans e
  incompressible := by
    intro i x
    let f : C(M.Carrier, N.Carrier) := ⟨e.val, e.val.continuous⟩
    let b : C(N.Carrier, M.Carrier) := ⟨e.val.symm, e.val.symm.continuous⟩
    have hf : Function.Injective (FundamentalGroup.map f (D.smoothGluing.torusInPrime D.reconstruction i x)) := by
      exact injective_fundamentalGroup_map_of_leftInverse f b e.val.symm_apply_apply _
    change Function.Injective (FundamentalGroup.map (f.comp (D.smoothGluing.torusInPrime D.reconstruction i)) x)
    rw [fundamentalGroup_map_comp]
    exact hf.comp (D.incompressible i x)
  leftPiece := D.leftPiece
  rightPiece := D.rightPiece
  left_owned := D.left_owned
  right_owned := D.right_owned
  geometry := D.geometry

end DifferentialGeometry.Topology.ThreeManifold
end

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

theorem geometricDecomposition_of_finiteConnectedSum_of_isPrime
    {P : ConnectedClosedOrientedManifold.{u} 3} (hP : IsPrime P)
    (L : List (ConnectedClosedOrientedManifold.{u} 3))
    (hL : ∀ Q ∈ L, Nonempty (GeometricDecomposition Q))
    (e : ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum L).toClosedOrientedManifold P.toClosedOrientedManifold) :
    Nonempty (GeometricDecomposition P) := by
  induction L with
  | nil =>
    rw [finiteConnectedSum_nil] at e
    exact ⟨(Geometrization.geometricDecomposition standardThreeSphereLift sphereLiftStructure).transport e⟩
  | cons Q L ih =>
    rcases diffeomorph_sphere_or_orientedDiffeomorph_of_finiteConnectedSum_of_isPrime hP e
      ⟨0, Nat.succ_pos _⟩ with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · obtain ⟨s⟩ := nonempty_orientedDiffeomorph_standardThreeSphereLift_of_diffeomorph Q f
      obtain ⟨a⟩ : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          (finiteConnectedSum (Q :: L)).toClosedOrientedManifold
          (connectedSum Q (finiteConnectedSum L)).toClosedOrientedManifold) :=
        DifferentialGeometry.Topology.finiteConnectedSum_append_orientedDiffeomorph [Q] L
      obtain ⟨c⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph s
        (ClosedOrientedManifold.OrientedDiffeomorph.refl
          (finiteConnectedSum L).toClosedOrientedManifold)
      obtain ⟨l⟩ := connectedSum_sphere_left (finiteConnectedSum L)
      exact ih (fun R hR => hL R (List.mem_cons_of_mem Q hR)) ((a.trans (c.trans l)).symm.trans e)
    · obtain ⟨DQ⟩ := hL Q List.mem_cons_self
      exact ⟨DQ.transport f⟩

end DifferentialGeometry.Topology.ThreeManifold
