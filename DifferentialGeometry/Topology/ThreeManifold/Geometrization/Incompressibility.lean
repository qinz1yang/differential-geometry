module

public import DifferentialGeometry.Analysis.ODE.AreaUpperBarrier
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SmoothTorusReconstruction

@[expose] public section

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Analysis Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold

theorem incompressible_of_shifted_area_barriers
    {C : DifferentialGeometry.Topology.ThreeManifold.CompactCarrier} {G : DifferentialGeometry.Topology.ThreeManifold.TorusGluing C}
    (S : DifferentialGeometry.Topology.ThreeManifold.Smooth G)
    {P : ConnectedClosedOrientedManifold 3} (r : S.Reconstruction P)
    (harea : ∀ i : Fin G.count, ∀ x : DifferentialGeometry.Topology.Torus,
      ¬ Function.Injective (FundamentalGroup.map (S.torusInPrime r i) x) →
      ∃ (T c : ℝ) (A : ℝ → ℝ), 0 ≤ T ∧ 0 < c ∧
        ContinuousOn A (Ici T) ∧ (∀ t ∈ Ici T, 0 ≤ A t) ∧
        (∀ t ∈ Ici T, hasLocalSmoothUpperBarrier A (Ici T) t
          (3 * A t / (4 * (t + c)) - Real.pi))) :
    S.Incompressible r := by
  intro i x
  by_contra h
  obtain ⟨T, c, A, hT, hc, hcont, hn, hb⟩ := harea i x h
  exact not_nonnegative_area_upper_barriers_pi_shift A T c (by linarith) hcont hn hb

end DifferentialGeometry.Topology.ThreeManifold
