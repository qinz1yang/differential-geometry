module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Topology.Separation.Hausdorff
public import DifferentialGeometry.Topology.Manifold.Interval.Immersion

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

theorem isSmoothEmbedding_Icc_of_injective_of_injective_mfderiv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {a b : ℝ} [Fact (a < b)] {f : Set.Icc a b → F}
    (hf : ContMDiff (𝓡∂ 1) 𝓘(ℝ, F) ∞ f) (hinj : Function.Injective f)
    (hmf : ∀ t, Function.Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, F) f t)) :
    IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, F) ∞ f :=
  ⟨isImmersion_Icc_of_injective_mfderiv hf hmf,
    hf.continuous.isClosedEmbedding hinj |>.isEmbedding⟩

end DifferentialGeometry.Topology.Manifold
