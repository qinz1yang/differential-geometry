module

public import DifferentialGeometry.Geometry.Normal.Projector

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace DifferentialGeometry.Geometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {k : ℕ} {Z : Set H} [ChartedSpace (Fin k → ℝ) Z]
  [IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ Z]

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.Normal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] {k : ℕ} {Z : Set H} [ChartedSpace (Fin k → ℝ) Z]
  [IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ Z]

abbrev actualEmbeddingTangentCoordinates (k : ℕ) (Z : Set H)
    [ChartedSpace (Fin k → ℝ) Z] [IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ Z]
    (p x : Z) : EuclideanSpace ℝ (Fin k) →L[ℝ] H :=
  DifferentialGeometry.Geometry.embeddingTangentCoordinates k Z p x

omit [FiniteDimensional ℝ H] in
theorem actualEmbeddingTangentCoordinates_eq (p x : Z) :
    (inTangentCoordinates 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) id (Subtype.val : Z → H)
      (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) Subtype.val) p x).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _i : Fin k => ℝ)).toContinuousLinearMap =
      DifferentialGeometry.Geometry.embeddingTangentCoordinates k Z p x := rfl

omit [FiniteDimensional ℝ H] in
theorem actualEmbeddingTangentCoordinates_range (p x : Z)
    (hx : x ∈ (chartAt (Fin k → ℝ) p).source) :
    LinearMap.range (actualEmbeddingTangentCoordinates k Z p x).toLinearMap =
      actualZeroSetTangentSpace k Z x := by
  exact DifferentialGeometry.Geometry.embeddingTangentCoordinates_range p x hx

omit [FiniteDimensional ℝ H] in
theorem actualEmbeddingTangentCoordinates_injective
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H))
    (p x : Z) (hx : x ∈ (chartAt (Fin k → ℝ) p).source) :
    Function.Injective (actualEmbeddingTangentCoordinates k Z p x) := by
  exact DifferentialGeometry.Geometry.embeddingTangentCoordinates_injective hemb p x hx

theorem actualNormalProjector_eq_normalGram
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H))
    (p x : Z) (hx : x ∈ (chartAt (Fin k → ℝ) p).source) :
    actualZeroSetNormalProjector k Z x =
      Analysis.InnerProductSpace.normalGramProjector (actualEmbeddingTangentCoordinates k Z p x) := by
  exact (DifferentialGeometry.Geometry.contMDiff_normalProjector hemb).2 p x hx

theorem contMDiff_actualZeroSetNormalProjector
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H)) :
    ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H →L[ℝ] H) ∞
      (actualZeroSetNormalProjector k Z) := by
  exact (DifferentialGeometry.Geometry.contMDiff_normalProjector hemb).1
end DifferentialGeometry.Geometry.Normal
