module

public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereTopHomology

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Topology

universe u

theorem nontrivial_integralSingularHomology_one_of_homotopyEquiv_circle
    {E S : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace S]
    (hd : Module.finrank ℝ E = 2)
    (e : ContinuousMap.HomotopyEquiv S (Metric.sphere (0 : E) 1)) :
    Nonempty (integralSingularHomology 1 S ≃ₗ[ℤ] ℤ) := by
  have hfin : Module.finrank ℝ E = 0 + 2 := by omega
  let eH : integralSingularHomology 1 S ≃ₗ[ℤ] ℤ :=
    (integralSingularHomologyHomotopyEquiv 1 e).trans
      (integralSphereTopHomologyEquiv 0 E hfin)
  exact ⟨eH⟩

end DifferentialGeometry.Topology
