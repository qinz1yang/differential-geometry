module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Metric.Pullback.Basic
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric
public import DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction

public section

noncomputable section

open Bundle Manifold Set Metric Module
open scoped Manifold Topology ContDiff RealInnerProductSpace

namespace DifferentialGeometry
namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} [Fact (finrank ℝ E = n + 1)]

private theorem mfderiv_lie_apply (e : E ≃ₗᵢ[ℝ] E) (y w : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (⇑e) y w = e w := by
  have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (⇑e) y = e.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv, show (⇑e : E → E) = ⇑(e.toContinuousLinearMap) from rfl]
    simp only [ContinuousLinearMap.fderiv]
    rfl
  rw [h]; rfl

theorem mfderiv_incl_sphereDiffeo (e : E ≃ₗᵢ[ℝ] E) (x : sphere (0 : E) 1)
    (v : TangentSpace (𝓡 n) x) :
    dIncl (n := n) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e x)
        (mfderiv (𝓡 n) (𝓡 n) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e) x v)
      = e (dIncl (n := n) x v) := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  have hφ : MDifferentiableAt (𝓡 n) (𝓡 n) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e) x :=
    (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e).contMDiff.mdifferentiableAt h0
  have hι_φx : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E)
      (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e x) := contMDiff_coe_sphere.mdifferentiableAt h0
  have hι_x : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) x :=
    contMDiff_coe_sphere.mdifferentiableAt h0
  have he : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (⇑e) ((x : sphere (0 : E) 1) : E) :=
    e.toContinuousLinearMap.contMDiff.mdifferentiableAt h0
  have hcomp : ((↑) : sphere (0 : E) 1 → E) ∘ ⇑(DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e)
      = ⇑e ∘ ((↑) : sphere (0 : E) 1 → E) := by
    funext y; exact DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo_coe e y
  have e1 := mfderiv_comp x hι_φx hφ
  have e2 := mfderiv_comp x he hι_x
  change mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e x)
        (mfderiv (𝓡 n) (𝓡 n) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e) x v)
      = e (mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) x v)
  rw [← ContinuousLinearMap.comp_apply, ← e1, hcomp, e2]
  exact mfderiv_lie_apply e _ _

theorem roundInner_sphereDiffeo (e : E ≃ₗᵢ[ℝ] E) (x : sphere (0 : E) 1)
    (v w : TangentSpace (𝓡 n) x) :
    roundInner (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e x)
        (mfderiv (𝓡 n) (𝓡 n) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e) x v)
        (mfderiv (𝓡 n) (𝓡 n) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e) x w)
      = roundInner (n := n) x v w := by
  rw [roundInner_apply, roundInner_apply,
    mfderiv_incl_sphereDiffeo, mfderiv_incl_sphereDiffeo]
  exact e.inner_map_map _ _

theorem pullbackMetric_round_eq (e : E ≃ₗᵢ[ℝ] E) :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (roundMetric (E := E) (n := n)) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e)
      = roundMetric := by
  have hinner : (fun x => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackInner (roundMetric (E := E) (n := n))
        (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e) x) = (roundMetric (E := E) (n := n)).inner := by
    funext x
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    change (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (roundMetric (E := E) (n := n))
        (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e)).inner x v w = (roundMetric (E := E) (n := n)).inner x v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner]
    exact roundInner_sphereDiffeo e x v w
  unfold DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
  congr 1

namespace Metric

theorem exists_linearIsometry_sphereDiffeo_eq
    (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) A x = y := by
  let A := Submodule.reflection (ℝ ∙ ((x : EuclideanSpace ℝ (Fin 3)) -
    (y : EuclideanSpace ℝ (Fin 3))))ᗮ
  refine ⟨A, ?_⟩
  apply Subtype.ext
  apply Submodule.reflection_sub
  have hx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using x.property
  have hy : ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using y.property
  exact hx.trans hy.symm

end Metric

end Geometry

end DifferentialGeometry
