module

public import DifferentialGeometry.Geometry.Normal.NormalDiscProjectionProper

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Metric Manifold
open scoped ContDiff Topology
namespace DifferentialGeometry.Geometry.Normal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {k : ℕ} {Z : Set H} [ChartedSpace (Fin k → ℝ) Z]

def actualNormalDiscProjection (k : ℕ) (Z : Set H) [ChartedSpace (Fin k → ℝ) Z]
    (V : Set Z) (ρ : ℝ) : DifferentialGeometry.Geometry.Metric.NearestPoint.actualNormalDisc k Z V ρ → V :=
  DifferentialGeometry.Geometry.normalDiscProjection k Z V ρ

theorem actualNormalDiscProjection_eq_normalDiscProjection (V : Set Z) (ρ : ℝ) :
    actualNormalDiscProjection k Z V ρ =
      DifferentialGeometry.Geometry.normalDiscProjection k Z V ρ := rfl

def actualNormalDiscCompactCoordinates (V : Set Z) (ρ : ℝ) :
    DifferentialGeometry.Geometry.Metric.NearestPoint.actualNormalDisc k Z V ρ ≃ₜ
      {yn : V × closedBall (0 : H) ρ |
        (yn.2 : H) ∈ (actualZeroSetTangentSpace k Z (yn.1 : Z))ᗮ} where
  toFun := (DifferentialGeometry.Geometry.normalDiscCompactCoordinates V ρ).toFun
  invFun := (DifferentialGeometry.Geometry.normalDiscCompactCoordinates V ρ).invFun
  left_inv := (DifferentialGeometry.Geometry.normalDiscCompactCoordinates V ρ).left_inv
  right_inv := (DifferentialGeometry.Geometry.normalDiscCompactCoordinates V ρ).right_inv
  continuous_toFun :=
    (DifferentialGeometry.Geometry.normalDiscCompactCoordinates V ρ).continuous_toFun
  continuous_invFun :=
    (DifferentialGeometry.Geometry.normalDiscCompactCoordinates V ρ).continuous_invFun

theorem actualNormalDiscCompactCoordinates_eq_normalDiscCompactCoordinates
    (V : Set Z) (ρ : ℝ) :
    actualNormalDiscCompactCoordinates (k := k) (Z := Z) V ρ =
      DifferentialGeometry.Geometry.normalDiscCompactCoordinates (k := k) (Z := Z) V ρ := rfl

theorem isProperMap_actualNormalDiscProjection [FiniteDimensional ℝ H]
    [IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ Z]
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H))
    (V : Set Z) (ρ : ℝ) : IsProperMap (actualNormalDiscProjection k Z V ρ) := by
  exact DifferentialGeometry.Geometry.isProperMap_normalDiscProjection hemb V ρ

theorem actualNormalDiscProjection_surjective (V : Set Z) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    Function.Surjective (actualNormalDiscProjection k Z V ρ) := by
  exact DifferentialGeometry.Geometry.normalDiscProjection_surjective V ρ hρ

def nearestDiscProjection (Ω : TopologicalSpace.Opens H) (p : Ω → Z)
    (V : Set Z) (ρ : ℝ) : DifferentialGeometry.Geometry.Metric.NearestPoint.nearestDiscDomain Ω Z p V ρ → V :=
  fun z => ⟨p z.val, z.property.1⟩

theorem isProperMap_nearestDiscProjection [FiniteDimensional ℝ H]
    [IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ Z]
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H))
    (Ω : TopologicalSpace.Opens H) (p : Ω → Z) (V : Set Z) (ρ : ℝ)
    (e : DifferentialGeometry.Geometry.Metric.NearestPoint.nearestDiscDomain Ω Z p V ρ ≃ₜ DifferentialGeometry.Geometry.Metric.NearestPoint.actualNormalDisc k Z V ρ)
    (he : ∀ z, (e z : Z × H) = DifferentialGeometry.Geometry.Metric.NearestPoint.nearestResidualCoordinates Ω Z p z) :
    IsProperMap (nearestDiscProjection Ω p V ρ) := by
  have heq : DifferentialGeometry.Geometry.normalDiscProjection k Z V ρ ∘ e =
      nearestDiscProjection Ω p V ρ := by
    funext z
    apply Subtype.ext
    exact congrArg Prod.fst (he z)
  rw [← heq]
  exact (DifferentialGeometry.Geometry.isProperMap_normalDiscProjection hemb V ρ).comp e.isProperMap

theorem nearestDiscProjection_surjective
    (Ω : TopologicalSpace.Opens H) (p : Ω → Z) (V : Set Z) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (e : DifferentialGeometry.Geometry.Metric.NearestPoint.nearestDiscDomain Ω Z p V ρ ≃ₜ DifferentialGeometry.Geometry.Metric.NearestPoint.actualNormalDisc k Z V ρ)
    (he : ∀ z, (e z : Z × H) = DifferentialGeometry.Geometry.Metric.NearestPoint.nearestResidualCoordinates Ω Z p z) :
    Function.Surjective (nearestDiscProjection Ω p V ρ) := by
  intro y
  obtain ⟨yn, hyn⟩ :=
    DifferentialGeometry.Geometry.normalDiscProjection_surjective (k := k) V ρ hρ y
  refine ⟨e.symm yn, ?_⟩
  apply Subtype.ext
  have hh := congrArg Prod.fst (he (e.symm yn))
  rw [e.apply_symm_apply] at hh
  exact hh.symm.trans (congrArg Subtype.val hyn)

end DifferentialGeometry.Geometry.Normal
