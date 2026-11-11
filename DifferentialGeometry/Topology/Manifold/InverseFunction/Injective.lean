module

public import DifferentialGeometry.Topology.Manifold.InverseFunction.ContDiffOn

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E F H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F H'} [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

theorem isLocalDiffeomorphAt_of_injective_mfderiv {f : M → N} {U : Set M}
    (hf : ContMDiffOn I J ∞ f U) (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hinj : Function.Injective (mfderiv I J f x)) : IsLocalDiffeomorphAt I J ∞ f x := by
  have hd : MDifferentiableAt I J f x :=
    (hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  let D : E →L[ℝ] F := mfderiv I J f x
  have hD : Function.Injective D := hinj
  let A : E ≃L[ℝ] F :=
    (LinearMap.linearEquivOfInjective (D : E →ₗ[ℝ] F) hD hdim).toContinuousLinearEquiv
  refine isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
    f hf hU x hx A ?_
  have hA : (A : E →L[ℝ] F) = D := by
    ext v
    rfl
  rw [hA]
  exact hd.hasMFDerivAt

end DifferentialGeometry.Topology.Manifold
