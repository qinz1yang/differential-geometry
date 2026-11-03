module

public import DifferentialGeometry.Geometry.Operator.Gradient.Basic

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem gradFun_mul
    (g : SmoothRiemannianMetric I M)
    {ρ u : M → ℝ} {x : M}
    (hρ : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ x)
    (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u x) :
    gradFun (I := I) g (fun y : M => ρ y * u y) x =
      ρ x • gradFun (I := I) g u x + u x • gradFun (I := I) g ρ x := by
  classical
  apply DifferentialGeometry.Geometry.Operator.metricFlatLinear_injective
    (I := I) g x
  ext v
  change g.inner x
      (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g
        (fun y : M => ρ y * u y) x) v =
    g.inner x
      (ρ x • DifferentialGeometry.Geometry.Operator.gradFun (I := I) g u x +
        u x • DifferentialGeometry.Geometry.Operator.gradFun (I := I) g ρ x) v
  rw [DifferentialGeometry.Geometry.Operator.inner_gradFun (I := I) g _ x v]
  have h_fun_eq : (fun y : M => ρ y * u y) = ρ * u := by funext y; rfl
  set d_ρ : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) ρ x with hd_ρ_def
  set d_u : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) u x with hd_u_def
  have h_mfderiv_mul : mfderiv I 𝓘(ℝ, ℝ) (fun y : M => ρ y * u y) x v =
      ρ x * d_u v + u x * d_ρ v := by
    rw [h_fun_eq]
    have h_ρ_at : HasMFDerivAt I 𝓘(ℝ, ℝ) ρ x d_ρ := hρ.hasMFDerivAt
    have h_u_at : HasMFDerivAt I 𝓘(ℝ, ℝ) u x d_u := hu.hasMFDerivAt
    have hAt : HasMFDerivAt I 𝓘(ℝ, ℝ) (ρ * u) x
        ((ρ x • d_u + u x • d_ρ : TangentSpace I x →L[ℝ] ℝ)) :=
      h_ρ_at.mul h_u_at
    rw [hAt.mfderiv]
    change ((ρ x • d_u + u x • d_ρ : TangentSpace I x →L[ℝ] ℝ)) v =
        ρ x * d_u v + u x * d_ρ v
    rw [add_apply, smul_apply,
        smul_apply]
    simp [smul_eq_mul]
  rw [h_mfderiv_mul]
  symm
  have h1 : (g.inner x)
      (ρ x • DifferentialGeometry.Geometry.Operator.gradFun (I := I) g u x +
       u x • DifferentialGeometry.Geometry.Operator.gradFun (I := I) g ρ x) =
      (g.inner x) (ρ x • DifferentialGeometry.Geometry.Operator.gradFun
        (I := I) g u x) +
      (g.inner x) (u x • DifferentialGeometry.Geometry.Operator.gradFun
        (I := I) g ρ x) :=
    (g.inner x).map_add _ _
  change ((g.inner x)
      (ρ x • DifferentialGeometry.Geometry.Operator.gradFun (I := I) g u x +
       u x • DifferentialGeometry.Geometry.Operator.gradFun (I := I) g ρ x)) v =
    ρ x * d_u v + u x * d_ρ v
  rw [h1]
  rw [show (((g.inner x) (ρ x • DifferentialGeometry.Geometry.Operator.gradFun
      (I := I) g u x)) + ((g.inner x) (u x •
      DifferentialGeometry.Geometry.Operator.gradFun (I := I) g ρ x))) v =
      ((g.inner x) (ρ x • DifferentialGeometry.Geometry.Operator.gradFun
        (I := I) g u x)) v +
      ((g.inner x) (u x • DifferentialGeometry.Geometry.Operator.gradFun
        (I := I) g ρ x)) v from rfl]
  rw [(g.inner x).map_smul, (g.inner x).map_smul]
  rw [show (ρ x • (g.inner x) (DifferentialGeometry.Geometry.Operator.gradFun
        (I := I) g u x)) v = ρ x • ((g.inner x)
        (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g u x)) v from rfl]
  rw [show (u x • (g.inner x) (DifferentialGeometry.Geometry.Operator.gradFun
        (I := I) g ρ x)) v = u x • ((g.inner x)
        (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g ρ x)) v from rfl]
  simp only [smul_eq_mul]
  rw [show ((g.inner x) (DifferentialGeometry.Geometry.Operator.gradFun
        (I := I) g u x)) v = d_u v from by
    rw [hd_u_def]
    exact DifferentialGeometry.Geometry.Operator.inner_gradFun (I := I) g u x v]
  rw [show ((g.inner x) (DifferentialGeometry.Geometry.Operator.gradFun
        (I := I) g ρ x)) v = d_ρ v from by
    rw [hd_ρ_def]
    exact DifferentialGeometry.Geometry.Operator.inner_gradFun (I := I) g ρ x v]

end Operator
end Geometry
end DifferentialGeometry

end
