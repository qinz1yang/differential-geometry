module

public import Mathlib.Geometry.Manifold.BumpFunction
public import DifferentialGeometry.Geometry.Boundary.DefiningFunction.FaceFunctions
public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Topology.Manifold.Corner
public import DifferentialGeometry.Geometry.Boundary.DefiningFunction.Comparison
public import DifferentialGeometry.Analysis.Calculus.SupportedMultiplication

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

theorem eventually_pos_chartLine {z : M} (v : EuclideanSpace ℝ (Fin 2)) {f : M → ℝ}
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) f z) (hf0 : f z = 0)
    (hv : 0 < DifferentialGeometry.Topology.Manifold.dirDeriv (𝓡 2) f z v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f (DifferentialGeometry.Topology.Manifold.chartLine (𝓡 2) z v t) := by
  have hneg : DifferentialGeometry.Topology.Manifold.dirDeriv (𝓡 2) (-f) z v < 0 := by
    unfold DifferentialGeometry.Topology.Manifold.dirDeriv DifferentialGeometry.Topology.Manifold.mderivR
    rw [mfderiv_neg]
    change -(DifferentialGeometry.Topology.Manifold.dirDeriv (𝓡 2) f z v) < 0
    linarith
  have h := DifferentialGeometry.Topology.Manifold.eventually_lt_chartLine (BoundarylessManifold.isInteriorPoint (I := 𝓡 2)) v
    hf.neg hneg
  filter_upwards [h] with t ht
  simp only [Pi.neg_apply, hf0, neg_zero, neg_lt_zero] at ht
  exact ht

theorem not_pos_of_sublevel {K : Set M} {z : M} {φ ψ : M → ℝ}
    (hφd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) φ z) (hψd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) ψ z)
    (hφ0 : φ z = 0) (hψ0 : ψ z = 0) (hφK : ∀ᶠ u in 𝓝 z, u ∈ K ↔ φ u ≤ 0)
    (hψK : ∀ᶠ u in 𝓝 z, u ∈ K ↔ ψ u ≤ 0) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : DifferentialGeometry.Topology.Manifold.dirDeriv (𝓡 2) φ z v < 0) : ¬ 0 < DifferentialGeometry.Topology.Manifold.dirDeriv (𝓡 2) ψ z v := by
  change ¬ 0 < DifferentialGeometry.Geometry.Boundary.realMfderiv (𝓡 2) ψ z v
  apply DifferentialGeometry.Geometry.Boundary.not_pos_of_sublevel (I := 𝓡 2)
    hφd hψd hφ0 hψ0 hφK hψK
  change DifferentialGeometry.Geometry.Boundary.realMfderiv (𝓡 2) φ z v < 0 at hv
  exact hv

theorem hasMFDerivAt_mul_of_tsupport {β ψ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hβU : tsupport β ⊆ U) (hβ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ β)
    (hψ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ ψ U) {z : M} (hz0 : z ∈ U → ψ z = 0) :
    HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun u => β u * ψ u) z (β z • DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) ψ z) := by
  change HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun u => β u * ψ u) z
    (β z • mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ψ z)
  exact DifferentialGeometry.Analysis.hasMFDerivAt_mul_of_tsupport
    (I := 𝓡 2) hU hβU hβ hψ hz0

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
