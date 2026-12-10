module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation.Basic

open DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry
open DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def curveSpeed (g : SmoothRiemannianMetric I M) (c : ℝ → M) (t : ℝ) : ℝ :=
  Real.sqrt (g.inner (c t) (mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ))
    (mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ)))

def curveCurvature (g : SmoothRiemannianMetric I M) (c : ℝ → M) (t : ℝ) :
    TangentSpace I (c t) :=
  (curveSpeed g c t)⁻¹ •
    covDerivAlong g c (fun s => (curveSpeed g c s)⁻¹ •
      mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ)) t

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.Geodesic

open DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem acceleration_eq_curvatureVector_add_tangent
    (g : SmoothRiemannianMetric I M) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I 2 c) (himm : ∀ x, mfderiv 𝓘(ℝ, ℝ) I c x 1 ≠ 0)
    (x : ℝ) :
    (curveSpeed g c x)⁻¹ ^ 2 •
        covDerivAlong g c (fun y => mfderiv 𝓘(ℝ, ℝ) I c y 1) x =
      curveCurvature g c x +
        (deriv (fun y => curveSpeed g c y) x /
          (curveSpeed g c x) ^ 3) •
        mfderiv 𝓘(ℝ, ℝ) I c x 1 := by
  classical
  have hspos : 0 < curveSpeed g c x := by
    exact Real.sqrt_pos.mpr (g.pos (c x) (mfderiv 𝓘(ℝ, ℝ) I c x 1) (himm x))
  have hne : curveSpeed g c x ≠ 0 := ne_of_gt hspos
  have hrep : DifferentiableAt ℝ
      (chartRepAt (I := I) c (fun s : ℝ => mfderiv 𝓘(ℝ, ℝ) I c s 1) x) x :=
    Connection.ParallelTransport.Derivative.differentiableAt_chartRepAt_curveVelocity (I := I) hc.contMDiffAt
  have hpair : HasDerivAt
      (fun s : ℝ => g.inner (c s) (mfderiv 𝓘(ℝ, ℝ) I c s 1)
        (mfderiv 𝓘(ℝ, ℝ) I c s 1))
      (g.inner (c x) (covDerivAlong g c (fun y => mfderiv 𝓘(ℝ, ℝ) I c y 1) x)
          (mfderiv 𝓘(ℝ, ℝ) I c x 1) +
        g.inner (c x) (mfderiv 𝓘(ℝ, ℝ) I c x 1)
          (covDerivAlong g c (fun y => mfderiv 𝓘(ℝ, ℝ) I c y 1) x)) x :=
    inner_deriv_at (I := I) (n := 2) (by norm_num) g c
      (fun y => mfderiv 𝓘(ℝ, ℝ) I c y 1)
      (fun y => mfderiv 𝓘(ℝ, ℝ) I c y 1) x hc.contMDiffAt hrep hrep
  have hF : HasDerivAt
      (fun s : ℝ => g.inner (c s) (mfderiv 𝓘(ℝ, ℝ) I c s 1)
        (mfderiv 𝓘(ℝ, ℝ) I c s 1))
      (2 * g.inner (c x) (mfderiv 𝓘(ℝ, ℝ) I c x 1)
        (covDerivAlong g c (fun y => mfderiv 𝓘(ℝ, ℝ) I c y 1) x)) x := by
    have hval : g.inner (c x)
        (covDerivAlong g c (fun y => mfderiv 𝓘(ℝ, ℝ) I c y 1) x)
        (mfderiv 𝓘(ℝ, ℝ) I c x 1) +
      g.inner (c x) (mfderiv 𝓘(ℝ, ℝ) I c x 1)
        (covDerivAlong g c (fun y => mfderiv 𝓘(ℝ, ℝ) I c y 1) x) =
        2 * g.inner (c x) (mfderiv 𝓘(ℝ, ℝ) I c x 1)
          (covDerivAlong g c (fun y => mfderiv 𝓘(ℝ, ℝ) I c y 1) x) := by
      rw [g.symm (c x) (mfderiv 𝓘(ℝ, ℝ) I c x 1)
        (covDerivAlong g c (fun y => mfderiv 𝓘(ℝ, ℝ) I c y 1) x)]
      ring
    exact hval ▸ hpair
  have hneF : g.inner (c x) (mfderiv 𝓘(ℝ, ℝ) I c x 1)
      (mfderiv 𝓘(ℝ, ℝ) I c x 1) ≠ 0 := by
    intro h0
    exact himm x (by simpa [h0] using g.pos (c x) (mfderiv 𝓘(ℝ, ℝ) I c x 1))
  have hspeed : HasDerivAt (fun y : ℝ => curveSpeed g c y)
      ((2 * g.inner (c x) (mfderiv 𝓘(ℝ, ℝ) I c x 1)
        (covDerivAlong g c (fun y => mfderiv 𝓘(ℝ, ℝ) I c y 1) x)) /
        (2 * curveSpeed g c x)) x := hF.sqrt hneF
  have hspd : deriv (fun y : ℝ => curveSpeed g c y) x =
      g.inner (c x) (mfderiv 𝓘(ℝ, ℝ) I c x 1)
        (covDerivAlong g c (fun y => mfderiv 𝓘(ℝ, ℝ) I c y 1) x) /
        curveSpeed g c x := by
    rw [hspeed.deriv]
    field_simp
  have hinv : HasDerivAt (fun y : ℝ => (curveSpeed g c y)⁻¹)
      (-(2 * (g.inner (c x) (mfderiv 𝓘(ℝ, ℝ) I c x 1)
          (covDerivAlong g c (fun y => mfderiv 𝓘(ℝ, ℝ) I c y 1) x)) /
          (2 * curveSpeed g c x)) /
        curveSpeed g c x ^ 2) x :=
    hspeed.inv hne
  have hsmul := Connection.ParallelTransport.Derivative.covDerivAlong_smulFun g c
    (fun y : ℝ => (curveSpeed g c y)⁻¹)
    (fun s : ℝ => mfderiv 𝓘(ℝ, ℝ) I c s 1) x hinv.differentiableAt hrep
  rw [show curveCurvature g c x = (curveSpeed g c x)⁻¹ •
      covDerivAlong g c
        (fun s : ℝ => (curveSpeed g c s)⁻¹ •
          mfderiv 𝓘(ℝ, ℝ) I c s 1) x from rfl]
  rw [hsmul, hinv.deriv, hspd]
  have hz : (curveSpeed g c x)⁻¹ ^ 2 =
      (curveSpeed g c x)⁻¹ * (curveSpeed g c x)⁻¹ := by
    rw [pow_two]
  have hcoef : (curveSpeed g c x)⁻¹ *
        (-(2 * (g.inner (c x) (mfderiv 𝓘(ℝ, ℝ) I c x 1)
            (covDerivAlong g c (fun y => mfderiv 𝓘(ℝ, ℝ) I c y 1) x)) /
            (2 * curveSpeed g c x)) /
          curveSpeed g c x ^ 2) +
      (g.inner (c x) (mfderiv 𝓘(ℝ, ℝ) I c x 1)
        (covDerivAlong g c (fun y => mfderiv 𝓘(ℝ, ℝ) I c y 1) x) /
        curveSpeed g c x / curveSpeed g c x ^ 3) = 0 := by
    field_simp
    ring
  have hdi : (curveSpeed g c x)⁻¹ *
        (-(2 * (g.inner (c x) (mfderiv 𝓘(ℝ, ℝ) I c x 1)
            (covDerivAlong g c (fun y => mfderiv 𝓘(ℝ, ℝ) I c y 1) x)) /
            (2 * curveSpeed g c x)) /
          curveSpeed g c x ^ 2) =
      -((g.inner (c x) (mfderiv 𝓘(ℝ, ℝ) I c x 1)
        (covDerivAlong g c (fun y => mfderiv 𝓘(ℝ, ℝ) I c y 1) x) /
        curveSpeed g c x / curveSpeed g c x ^ 3)) := by
    linarith [hcoef]
  rw [hz, smul_add, smul_smul, smul_smul, hdi, neg_smul]
  abel

end DifferentialGeometry.Geometry.Geodesic
