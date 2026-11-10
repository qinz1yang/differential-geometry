module

public import DifferentialGeometry.Topology.Homology.Punctures.FundamentalClassInputReduction
public import DifferentialGeometry.Topology.ThreeManifold.LocalClassRealizationTransport

@[expose] public section

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology

universe u

theorem exists_unique_fundamentalClass_sphereThree_of_localClassTransport
    (o : TangentOrientationSection SphereThree) (h : localClassTransport o) :
    ∃! z : IntegralHomology SphereThree 3, ∀ x : SphereThree,
      absoluteToRelative SphereThree ({x}ᶜ) 3 z = localOrientationClass o x :=
  exists_unique_fundamentalClass_sphereThree_of_localClassRealizationLocallyConstant o
    (localClassRealizationLocallyConstant_of_localClassTransport o h)

end DifferentialGeometry.RicciFlow.Surgery.Topology

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let ns : Name := `DifferentialGeometry.RicciFlow.Surgery.Topology
  for s in ["exists_unique_fundamentalClass_sphereThree_of_localClassTransport"] do
    let n := ns.str s
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => allowed.contains a) do
      throwError "unexpected axioms for {n}: {axs}"
