module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import DifferentialGeometry.Geometry.Normal.NormalRelationClosed
public import DifferentialGeometry.Geometry.Metric.NearestPoint.NearestNormalDiscCoordinates

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Metric Manifold
open scoped ContDiff Topology
open DifferentialGeometry.Geometry.Normal
namespace DifferentialGeometry.Geometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {k : ℕ} {Z : Set H} [ChartedSpace (Fin k → ℝ) Z]

def normalDiscProjection (k : ℕ) (Z : Set H) [ChartedSpace (Fin k → ℝ) Z]
    (V : Set Z) (ρ : ℝ) : DifferentialGeometry.Geometry.Metric.NearestPoint.actualNormalDisc k Z V ρ → V :=
  fun yn => ⟨yn.val.1, yn.property.1⟩

def normalDiscCompactCoordinates (V : Set Z) (ρ : ℝ) :
    DifferentialGeometry.Geometry.Metric.NearestPoint.actualNormalDisc k Z V ρ ≃ₜ
      {yn : V × closedBall (0 : H) ρ |
        (yn.2 : H) ∈ (actualZeroSetTangentSpace k Z (yn.1 : Z))ᗮ} where
  toFun yn := ⟨(⟨yn.val.1, yn.property.1⟩,
    ⟨yn.val.2, by simpa only [mem_closedBall, dist_zero_right] using yn.property.2.2⟩),
      yn.property.2.1⟩
  invFun yn := ⟨((yn.val.1 : Z), (yn.val.2 : H)), yn.val.1.property, yn.property,
    by simpa only [mem_closedBall, dist_zero_right] using yn.val.2.property⟩
  left_inv yn := by rfl
  right_inv yn := by rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem isProperMap_normalDiscProjection [FiniteDimensional ℝ H]
    [IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ Z]
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H))
    (V : Set Z) (ρ : ℝ) : IsProperMap (normalDiscProjection k Z V ρ) := by
  have hc : IsClosed {yn : V × closedBall (0 : H) ρ |
      (yn.2 : H) ∈ (actualZeroSetTangentSpace k Z (yn.1 : Z))ᗮ} :=
    (isClosed_actualNormalRelation hemb).preimage
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hp := (isProperMap_fst_of_compactSpace (X := V) (Y := closedBall (0 : H) ρ)).comp
    hc.isProperMap_subtypeVal
  exact hp.comp (normalDiscCompactCoordinates V ρ).isProperMap

theorem normalDiscProjection_surjective (V : Set Z) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    Function.Surjective (normalDiscProjection k Z V ρ) := by
  intro y
  exact ⟨⟨((y : Z), 0), y.property, Submodule.zero_mem _, by simpa only [norm_zero] using hρ⟩, rfl⟩

end DifferentialGeometry.Geometry
