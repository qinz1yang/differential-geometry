module

public import DifferentialGeometry.Analysis.FiniteDimensional.OfFactFinrank
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ShrinkingCylinderSolution
public import DifferentialGeometry.Geometry.Metric.CylinderRotation
public import DifferentialGeometry.Geometry.Curvature.AffineRicciFamily

public section


set_option autoImplicit false
noncomputable section
open Set TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2 + 1)]

open scoped FiniteDimensional

private theorem shrinkingCylinderMetric_affine_eval {t : ℝ} (ht : t < 1)
    (x : Metric.sphere (0 : E) 1 × ℝ)
    (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x) :
    (shrinkingCylinderMetric (E := E) t).inner x v w =
      (shrinkingCylinderMetric (E := E) 0).inner x v w -
        (2 * t) * ricciTensor (shrinkingCylinderMetric (E := E) 0) x v w := by
  have h := congrFun (shrinkingCylinderMetric_affine (E := E) ht) x
  exact congrArg (fun b => b v w) h

theorem localPullMetric_shrinkingCylinderMetric_of_initial
    (U V : Opens (Metric.sphere (0 : E) 1 × ℝ)) (f : U → V)
    (hf : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ f)
    (hzero : localPullMetric ((shrinkingCylinderMetric (E := E) 0).restrictOpen V) f hf =
      (shrinkingCylinderMetric (E := E) 0).restrictOpen U)
    {t : ℝ} (ht : t < 1) :
    localPullMetric ((shrinkingCylinderMetric (E := E) t).restrictOpen V) f hf =
      (shrinkingCylinderMetric (E := E) t).restrictOpen U :=
  DifferentialGeometry.Geometry.Curvature.localPullMetric_affineRicci_of_initial
    (G := fun s => shrinkingCylinderMetric (E := E) s) (t := t)
    (fun x v w => shrinkingCylinderMetric_affine_eval ht x v w) U V f hf hzero

theorem pullback_shrinkingCylinderMetric_of_initial
    (U V : Opens (Metric.sphere (0 : E) 1 × ℝ))
    (Φ : U ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯ V)
    (hzero : DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
      ((shrinkingCylinderMetric (E := E) 0).restrictOpen V) Φ =
        (shrinkingCylinderMetric (E := E) 0).restrictOpen U)
    {t : ℝ} (ht : t < 1) :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric ((shrinkingCylinderMetric (E := E) t).restrictOpen V) Φ =
      (shrinkingCylinderMetric (E := E) t).restrictOpen U := by
  have hlocal (s : ℝ) :
      localPullMetric ((shrinkingCylinderMetric (E := E) s).restrictOpen V)
          Φ Φ.isLocalDiffeomorph =
        DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric ((shrinkingCylinderMetric (E := E) s).restrictOpen V) Φ := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [localPullMetric_inner, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner]
  have h := localPullMetric_shrinkingCylinderMetric_of_initial U V Φ
    Φ.isLocalDiffeomorph ((hlocal 0).trans hzero) ht
  rw [hlocal t] at h
  exact h

theorem pullback_shrinkingCylinderMetric_roundCylinderRestrict
    (e : E ≃ₗᵢ[ℝ] E) (a : ℝ) (U : Opens (Metric.sphere (0 : E) 1 × ℝ))
    {t : ℝ} (ht : t < 1) :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
      ((shrinkingCylinderMetric (E := E) t).restrictOpen
        (roundCylinderImage (n := 2) e a U))
      (roundCylinderRestrict (n := 2) e a U) =
        (shrinkingCylinderMetric (E := E) t).restrictOpen U := by
  apply pullback_shrinkingCylinderMetric_of_initial U
    (roundCylinderImage (n := 2) e a U) (roundCylinderRestrict (n := 2) e a U) _ ht
  simpa only [shrinkingCylinderMetric_zero] using
    pullback_roundCylinderMetric_roundCylinderRestrict (n := 2) e a U

end DifferentialGeometry.RicciFlow

end
