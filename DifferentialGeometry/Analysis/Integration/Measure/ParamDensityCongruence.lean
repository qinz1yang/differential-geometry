module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Function.Jacobian
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Defs

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem paramGramMatrix_eq_of_eventuallyEq
    (g : SmoothRiemannianMetric I M)
    {Ψ Φ : E → M} {x : E}
    (h : Ψ =ᶠ[𝓝 x] Φ) :
    paramGramMatrix g Ψ x = paramGramMatrix g Φ x := by
  have hm := h.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := I)
  have hx := h.eq_of_nhds
  ext i j
  simp only [paramGramMatrix_apply]
  rw [hm, hx]
  rfl

theorem paramDensity_eq_of_eventuallyEq
    (g : SmoothRiemannianMetric I M)
    {Ψ Φ : E → M} {x : E}
    (h : Ψ =ᶠ[𝓝 x] Φ) :
    paramDensity g Ψ x = paramDensity g Φ x := by
  rw [paramDensity_apply, paramDensity_apply, paramGramMatrix_eq_of_eventuallyEq g h]

theorem paramGramMatrix_eventuallyEq
    (g : SmoothRiemannianMetric I M)
    {Ψ Φ : E → M} {x : E}
    (h : Ψ =ᶠ[𝓝 x] Φ) :
    paramGramMatrix g Ψ =ᶠ[𝓝 x] paramGramMatrix g Φ :=
  h.eventuallyEq_nhds.mono fun _ hy => paramGramMatrix_eq_of_eventuallyEq g hy

theorem paramDensity_eventuallyEq
    (g : SmoothRiemannianMetric I M)
    {Ψ Φ : E → M} {x : E}
    (h : Ψ =ᶠ[𝓝 x] Φ) :
    paramDensity g Ψ =ᶠ[𝓝 x] paramDensity g Φ :=
  h.eventuallyEq_nhds.mono fun _ hy => paramDensity_eq_of_eventuallyEq g hy

section

variable {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E H₂}
variable {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

theorem paramDensity_comp_of_inner_eq
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I₂ M₂)
    {f : M → M₂} {Ψ : E → M} {w : E} (hf : MDifferentiableAt I I₂ f (Ψ w))
    (hΨ : MDifferentiableAt 𝓘(ℝ, E) I Ψ w)
    (hmet : ∀ v v' : TangentSpace I (Ψ w),
      h.inner (f (Ψ w)) (mfderiv I I₂ f (Ψ w) v) (mfderiv I I₂ f (Ψ w) v') =
        g.inner (Ψ w) v v') :
    paramDensity h (f ∘ Ψ) w = paramDensity g Ψ w := by
  simp only [paramDensity_apply]
  congr 2
  ext i j
  have hc (v : E) : (mfderiv 𝓘(ℝ, E) I₂ (f ∘ Ψ) w v : E) =
      mfderiv I I₂ f (Ψ w) (mfderiv 𝓘(ℝ, E) I Ψ w v) := mfderiv_comp_apply w hf hΨ v
  exact (congrArg₂ (fun a b : E => h.inner (f (Ψ w)) a b) (hc _) (hc _)).trans (hmet _ _)

end

end DifferentialGeometry.Integral.Measure
