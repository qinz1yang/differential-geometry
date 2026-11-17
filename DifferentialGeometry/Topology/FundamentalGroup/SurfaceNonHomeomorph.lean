module

public import DifferentialGeometry.Topology.FundamentalGroup.Sphere
public import DifferentialGeometry.Topology.FundamentalGroup.Torus

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Topology

theorem false_of_homeomorph_sphereTwo_of_homeomorph_torus {X : Type*} [TopologicalSpace X]
    (φ : X ≃ₜ SphereTwo) (ψ : X ≃ₜ Circle × Circle) : False := by
  let e : Torus ≃ₜ SphereTwo := ψ.symm.trans φ
  have h : SimplyConnectedSpace Torus := e.toHomotopyEquiv.simplyConnectedSpace
  have h2 : Subsingleton (FundamentalGroup Torus (1, 1)) := inferInstance
  obtain ⟨a, b, hab⟩ := nontrivial_torus (1, 1)
  exact hab (Subsingleton.elim a b)

end DifferentialGeometry.Topology
