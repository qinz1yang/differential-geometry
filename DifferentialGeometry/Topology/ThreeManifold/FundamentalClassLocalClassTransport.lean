module

public import DifferentialGeometry.Topology.Homology.Punctures.FundamentalClassInputReduction
public import DifferentialGeometry.Topology.ThreeManifold.LocalClassRealizationTransport

@[expose] public section

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology

universe u

theorem exists_unique_fundamentalClass_sphereThree_of_localClassTransport
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection SphereThree) (h : localClassTransport o) :
    ∃! z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology SphereThree 3, ∀ x : SphereThree,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative SphereThree ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x :=
  exists_unique_fundamentalClass_of_local_realization o
    (localClassRealizationLocallyConstant_of_localClassTransport o h)
    sphereThreeNorth
    ((DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_surjective_of_subsingleton_punctured sphereThreeNorth
      (DifferentialGeometry.RicciFlow.Surgery.Topology.subsingleton_integralSingularHomology_two_punctured_threeSphere sphereThreeNorth))
      (DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o sphereThreeNorth))
    (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_compl_singleton_injective_of_subsingleton sphereThreeNorth
      (DifferentialGeometry.RicciFlow.Surgery.Topology.subsingleton_integralSingularHomology_three_punctured_threeSphere sphereThreeNorth))

end DifferentialGeometry.Topology.ThreeManifold

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let ns : Name := `DifferentialGeometry.Topology.ThreeManifold
  for s in ["exists_unique_fundamentalClass_sphereThree_of_localClassTransport"] do
    let n := ns.str s
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => allowed.contains a) do
      throwError "unexpected axioms for {n}: {axs}"
