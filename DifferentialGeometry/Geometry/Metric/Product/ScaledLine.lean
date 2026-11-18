module

public import DifferentialGeometry.Geometry.Metric.Product
public import DifferentialGeometry.Geometry.Metric.Scaling
public import DifferentialGeometry.Geometry.Metric.Euclidean

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem SmoothRiemannianMetric.exists_prod_metric [T2Space M]
    (g : SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda) :
    ∃ ĝ : SmoothRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) (M × ℝ),
      ∀ (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p),
        ĝ.inner p v w = g.inner p.1 v.1 w.1 + lambda ^ 2 * (inner ℝ v.2 w.2) := by
  let h : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ :=
    scaleMetric (I := 𝓘(ℝ, ℝ)) (lambda ^ 2) (pow_pos hlambda 2)
      (euclideanMetric (E := ℝ))
  refine ⟨g.prod h, ?_⟩
  intro p v w
  rw [SmoothRiemannianMetric.prod_inner (I := I) (J := 𝓘(ℝ, ℝ))]
  set v2 : TangentSpace 𝓘(ℝ, ℝ) p.2 := v.2
  set w2 : TangentSpace 𝓘(ℝ, ℝ) p.2 := w.2
  have hinner : h.inner p.2 v2 w2 = lambda ^ 2 * (inner ℝ v2 w2) := by
    dsimp only [h]
    rw [scaleMetric_inner, euclideanMetric_inner]
  rw [hinner]
  rfl

end DifferentialGeometry
