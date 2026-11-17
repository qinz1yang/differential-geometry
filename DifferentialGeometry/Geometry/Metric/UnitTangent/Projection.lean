module

public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Analysis.InnerProductSpace.Projection

@[expose] public section

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

theorem inner_sub_smul_self (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (p : Q)
    (W T : TangentSpace 𝓘(ℝ, E) p) (a : ℝ) :
    g.inner p (W - a • T) (W - a • T) =
      g.inner p W W - 2 * a * g.inner p W T + a ^ 2 * g.inner p T T := by
  rw [map_sub (g.inner p), map_smul (g.inner p), sub_apply,
    smul_apply, smul_eq_mul]
  simp only [map_sub, map_smul, smul_eq_mul, g.symm p T W]
  ring

theorem inner_sub_smul_self_eq_orthogonalProjection_add
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (p : Q)
    (W T : TangentSpace 𝓘(ℝ, E) p) (hT : 0 < g.inner p T T) :
    g.inner p (W - g.inner p W T • T) (W - g.inner p W T • T) =
      g.inner p (W - (g.inner p W T / g.inner p T T) • T)
        (W - (g.inner p W T / g.inner p T T) • T) +
      (g.inner p W ((Real.sqrt (g.inner p T T))⁻¹ • T)) ^ 2 *
        (g.inner p T T - 1) ^ 2 := by
  have hsqrt : Real.sqrt (g.inner p T T) ^ 2 = g.inner p T T := Real.sq_sqrt hT.le
  have ht : g.inner p W ((Real.sqrt (g.inner p T T))⁻¹ • T) =
      (Real.sqrt (g.inner p T T))⁻¹ * (g.inner p W T) := by
    rw [map_smul, smul_eq_mul]
  rw [inner_sub_smul_self, inner_sub_smul_self, ht]
  field_simp
  ring_nf
  rw [hsqrt]
  ring

theorem inner_sub_smul_self_orthogonalProjection_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (p : Q)
    (W T : TangentSpace 𝓘(ℝ, E) p) (hT : 0 < g.inner p T T) :
    g.inner p (W - (g.inner p W T / g.inner p T T) • T)
        (W - (g.inner p W T / g.inner p T T) • T) ≤
      g.inner p (W - g.inner p W T • T) (W - g.inner p W T • T) := by
  let cd : InnerProductSpace.Core ℝ (TangentSpace 𝓘(ℝ, E) p) :=
    g.toRiemannianMetric.toCore p
  have hinner : ∀ x y, cd.inner x y = g.inner p x y := fun x y => rfl
  have h := InnerProductSpace.Core.inner_sub_smul_self_projection_le cd W T
    (by simpa only [hinner] using hT)
  simpa only [hinner] using h

theorem sqrt_inner_sub_smul_self_orthogonalProjection_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (p : Q)
    (W T : TangentSpace 𝓘(ℝ, E) p) (hT : 0 < g.inner p T T) :
    Real.sqrt (g.inner p (W - (g.inner p W T / g.inner p T T) • T)
        (W - (g.inner p W T / g.inner p T T) • T)) ≤
      Real.sqrt (g.inner p (W - g.inner p W T • T) (W - g.inner p W T • T)) :=
  Real.sqrt_le_sqrt (inner_sub_smul_self_orthogonalProjection_le g p W T hT)

theorem orthogonalProjection_smul_eq_unitTangentProjection
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (p : Q)
    (W T : TangentSpace 𝓘(ℝ, E) p) (a : ℝ) (ha : a ≠ 0) :
    W - (g.inner p W (a • T) / g.inner p (a • T) (a • T)) • (a • T) =
      W - g.inner p W ((Real.sqrt (g.inner p T T))⁻¹ • T) •
        ((Real.sqrt (g.inner p T T))⁻¹ • T) := by
  let cd : InnerProductSpace.Core ℝ (TangentSpace 𝓘(ℝ, E) p) :=
    g.toRiemannianMetric.toCore p
  have hinner : ∀ x y, cd.inner x y = g.inner p x y := fun x y => rfl
  have h := InnerProductSpace.Core.sub_smul_self_div_eq_sub_smul_self_sqrt_inv_smul_of_smul
    cd W T (a := a) ha
  simpa only [hinner] using h

theorem orthogonalProjection_eq_unitTangentProjection
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (p : Q)
    (W T : TangentSpace 𝓘(ℝ, E) p) :
    W - (g.inner p W T / g.inner p T T) • T =
      W - g.inner p W ((Real.sqrt (g.inner p T T))⁻¹ • T) •
        ((Real.sqrt (g.inner p T T))⁻¹ • T) := by
  let cd : InnerProductSpace.Core ℝ (TangentSpace 𝓘(ℝ, E) p) :=
    g.toRiemannianMetric.toCore p
  have hinner : ∀ x y, cd.inner x y = g.inner p x y := fun x y => rfl
  have h := InnerProductSpace.Core.sub_smul_self_div_eq_sub_smul_self_sqrt_inv_smul cd W T
  simpa only [hinner] using h

end DifferentialGeometry.Geometry.Metric
