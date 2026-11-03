module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

@[expose] public section

set_option autoImplicit false

open Set Function Manifold
open scoped ContDiff Manifold

noncomputable section

namespace DifferentialGeometry.Geometry.Submanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {EF HF F : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ EF HF} [TopologicalSpace F] [ChartedSpace HF F]
  {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]

def slicePlane (φ : E × F → M) (x₀ : E) (w₀ : F) :
    Submodule ℝ (TangentSpace I (φ (x₀, w₀))) :=
  Submodule.map (mfderiv (𝓘(ℝ, E).prod IF) I φ (x₀, w₀)).toLinearMap
    (LinearMap.range (LinearMap.inr ℝ E EF))

private theorem slicePlane_eq_map (φ : E × F → M) (x₀ : E) (w₀ : F) :
    slicePlane (IF := IF) (I := I) φ x₀ w₀ =
      Submodule.map (mfderiv (𝓘(ℝ, E).prod IF) I φ (x₀, w₀)).toLinearMap
        (LinearMap.range (LinearMap.inr ℝ E EF)) := rfl

theorem finrank_slicePlane {φ : E × F → M}
    (hφ : IsSmoothEmbedding (𝓘(ℝ, E).prod IF) I ∞ φ) (x₀ : E) (w₀ : F) :
    Module.finrank ℝ (slicePlane (IF := IF) (I := I) φ x₀ w₀) = Module.finrank ℝ EF := by
  have hinj := hφ.isImmersion.mfderiv_injective (by simp) (x₀, w₀)
  rw [slicePlane_eq_map]
  rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq]
  exact LinearMap.finrank_range_of_inj LinearMap.inr_injective

theorem mfderiv_eq_zero_of_mem_slicePlane {φ : E × F → M} {x₀ : E} {w₀ : F}
    (hφ : MDifferentiableAt (𝓘(ℝ, E).prod IF) I φ (x₀, w₀))
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {G : M → EG}
    (hG : MDifferentiableAt I 𝓘(ℝ, EG) G (φ (x₀, w₀)))
    (hconst : ∀ w, G (φ (x₀, w)) = G (φ (x₀, w₀))) :
    ∀ v ∈ slicePlane (IF := IF) (I := I) φ x₀ w₀,
      mfderiv I 𝓘(ℝ, EG) G (φ (x₀, w₀)) v = 0 := by
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
  have hι : MDifferentiableAt IF (𝓘(ℝ, E).prod IF) (fun w : F => (x₀, w)) w₀ :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hφι : MDifferentiableAt IF I (φ ∘ fun w : F => (x₀, w)) w₀ := hφ.comp w₀ hι
  have h1 := mfderiv_comp w₀ (hG : MDifferentiableAt I 𝓘(ℝ, EG) G (φ ((fun w : F => (x₀, w)) w₀)))
    hφι
  have h2 := mfderiv_comp w₀ hφ hι
  have h3' : mfderiv IF (𝓘(ℝ, E).prod IF) (fun w : F => (x₀, w)) w₀ =
      (0 : TangentSpace IF w₀ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ (TangentSpace IF w₀)) :=
    ((hasMFDerivAt_const (I := IF) (I' := 𝓘(ℝ, E)) x₀ w₀).prodMk (hasMFDerivAt_id w₀)).mfderiv
  have hc : G ∘ (φ ∘ fun w : F => (x₀, w)) = fun _ => G (φ (x₀, w₀)) := funext hconst
  have h4 : mfderiv IF 𝓘(ℝ, EG) (G ∘ (φ ∘ fun w : F => (x₀, w))) w₀ (u : TangentSpace IF w₀) =
      0 := by
    rw [hc, mfderiv_const]
    rfl
  rw [h1, h2, h3'] at h4
  exact h4

end DifferentialGeometry.Geometry.Submanifold
