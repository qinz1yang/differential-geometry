module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import DifferentialGeometry.Geometry.Submanifold.ProductChart

@[expose] public section

set_option autoImplicit false

open Set Function Manifold
open scoped ContDiff Manifold

open DifferentialGeometry.Geometry.Submanifold

noncomputable section

namespace DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {EF HF F : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ EF HF} [TopologicalSpace F] [ChartedSpace HF F]
  {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]

theorem finrank_slicePlane {φ : E × F → M}
    (hφ : IsSmoothEmbedding (𝓘(ℝ, E).prod IF) I ∞ φ) (x₀ : E) (w₀ : F) :
    Module.finrank ℝ (slicePlane (IF := IF) (I := I) φ x₀ w₀) = Module.finrank ℝ EF := by
  exact _root_.DifferentialGeometry.Geometry.Submanifold.finrank_slicePlane hφ x₀ w₀

theorem mfderiv_eq_zero_of_mem_slicePlane {φ : E × F → M} {x₀ : E} {w₀ : F}
    (hφ : MDifferentiableAt (𝓘(ℝ, E).prod IF) I φ (x₀, w₀))
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {G : M → EG}
    (hG : MDifferentiableAt I 𝓘(ℝ, EG) G (φ (x₀, w₀)))
    (hconst : ∀ w, G (φ (x₀, w)) = G (φ (x₀, w₀))) :
    ∀ v ∈ slicePlane (IF := IF) (I := I) φ x₀ w₀, mfderiv I 𝓘(ℝ, EG) G (φ (x₀, w₀)) v = 0 := by
  exact _root_.DifferentialGeometry.Geometry.Submanifold.mfderiv_eq_zero_of_mem_slicePlane
    hφ hG hconst

end DifferentialGeometry.Topology
