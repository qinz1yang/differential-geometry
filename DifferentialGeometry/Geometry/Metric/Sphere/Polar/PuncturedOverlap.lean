module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import DifferentialGeometry.Topology.Connected.SphereComplement

@[expose] public section

set_option autoImplicit false

noncomputable section

open Function Metric Set
open scoped RealInnerProductSpace

namespace DifferentialGeometry
namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

theorem sphere_compl_two_points_isPreconnected
    (hn : 1 < n) (p q : sphere (0 : E) 1) (hpq : p ≠ q) :
    IsPreconnected {x : sphere (0 : E) 1 | x ≠ p ∧ x ≠ q} := by
  have _ : p ≠ q := hpq
  have hdim : 2 < Module.finrank ℝ E := by
    have hf : Module.finrank ℝ E = n + 1 := Fact.out
    omega
  have hfinite : ({p, q} : Set (sphere (0 : E) 1)).Finite := by
    simp
  have hpath := DifferentialGeometry.Topology.isPathConnected_sphere_compl_finite
    (n := n) hdim ({p, q} : Set (sphere (0 : E) 1)) hfinite
  have hset : ({p, q}ᶜ : Set (sphere (0 : E) 1)) = {x | x ≠ p ∧ x ≠ q} := by
    ext x
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or, mem_ofPred_eq]
  rw [← hset]
  exact hpath.isConnected.isPreconnected

end Geometry
end DifferentialGeometry
