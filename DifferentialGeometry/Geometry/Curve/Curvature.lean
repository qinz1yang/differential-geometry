module

public import DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation.Basic

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

namespace DifferentialGeometry.Geometry.Curve.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def velocity (γ : ℝ → M) (x : ℝ) : TangentSpace I (γ x) :=
  mfderiv 𝓘(ℝ, ℝ) I γ x (1 : ℝ)

def speed (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (x : ℝ) : ℝ :=
  Real.sqrt (g.inner (γ x) (velocity γ x) (velocity γ x))

def unitTangent (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (x : ℝ) :
    TangentSpace I (γ x) :=
  (speed g γ x)⁻¹ • velocity γ x

theorem speed_nonneg (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (x : ℝ) :
    0 ≤ speed g γ x :=
  Real.sqrt_nonneg _

theorem speed_pos {g : SmoothRiemannianMetric I M} {γ : ℝ → M} {x : ℝ}
    (h : velocity (I := I) γ x ≠ 0) : 0 < speed g γ x :=
  Real.sqrt_pos.mpr (g.pos _ _ h)

variable [FiniteDimensional ℝ E]

def curvatureVector (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (x : ℝ) :
    TangentSpace I (γ x) :=
  (speed g γ x)⁻¹ • covDerivAlong g γ (fun y => unitTangent g γ y) x

def curvature (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (x : ℝ) : ℝ :=
  Real.sqrt (g.inner (γ x) (curvatureVector g γ x) (curvatureVector g γ x))

theorem curvature_nonneg (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (x : ℝ) :
    0 ≤ curvature g γ x :=
  Real.sqrt_nonneg _

theorem curvatureVector_eq_speed_inv_sq_smul_covDerivAlong_sub
    {γ : ℝ → M} {g : SmoothRiemannianMetric I M} {x : ℝ}
    [I.Boundaryless] (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ x) :
    curvatureVector g γ x =
      (speed g γ x) ^ (-2 : ℤ) • covDerivAlong g γ (velocity γ) x -
        (g.inner (γ x) (velocity γ x) (covDerivAlong g γ (velocity γ) x) /
          (speed g γ x) ^ 4) • velocity γ x := by
  by_cases hx : velocity (I := I) γ x = 0
  · have hs0 : speed g γ x = 0 := by simp [speed, hx]
    simp [curvatureVector, hs0, hx]
  · have hi : velocity γ x ≠ 0 := hx
    have hpos : 0 < g.inner (γ x) (velocity γ x) (velocity γ x) :=
      g.pos _ _ hi
    have hspos : 0 < speed g γ x := Real.sqrt_pos.mpr hpos
    have hne : speed g γ x ≠ 0 := hspos.ne'
    have hrep : DifferentiableAt ℝ
        (chartRepAt (I := I) γ (velocity γ) x) x :=
      Connection.ParallelTransport.Derivative.differentiableAt_chartRepAt_curveVelocity (I := I) (γ := γ) hγ
    have hpair := DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation.inner_deriv_at
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2) g γ (velocity γ) (velocity γ) x
      hγ hrep hrep
    have hF : HasDerivAt (fun y => g.inner (γ y) (velocity γ y) (velocity γ y))
        (2 * g.inner (γ x) (velocity γ x) (covDerivAlong g γ (velocity γ) x)) x := by
      convert hpair using 1
      rw [g.symm (γ x) (covDerivAlong g γ (velocity γ) x) (velocity γ x)]
      ring
    have hs : HasDerivAt (fun y => speed g γ y)
        ((2 * g.inner (γ x) (velocity γ x) (covDerivAlong g γ (velocity γ) x)) /
          (2 * speed g γ x)) x := by
      simpa only [speed] using hF.sqrt hpos.ne'
    have hinv : HasDerivAt (fun y => (speed g γ y)⁻¹)
        (-(2 * g.inner (γ x) (velocity γ x) (covDerivAlong g γ (velocity γ) x) /
          (2 * speed g γ x)) / (speed g γ x) ^ 2) x :=
      hs.inv hne
    have hsmul := Connection.ParallelTransport.Derivative.covDerivAlong_smulFun g γ (fun y => (speed g γ y)⁻¹)
      (velocity γ) x hinv.differentiableAt hrep
    change (speed g γ x)⁻¹ • covDerivAlong g γ
      (fun y => (speed g γ y)⁻¹ • velocity γ y) x = _
    rw [hsmul, hinv.deriv, smul_add, smul_smul, smul_smul]
    have hcoef : (speed g γ x)⁻¹ *
        (-(2 * g.inner (γ x) (velocity γ x) (covDerivAlong g γ (velocity γ) x) /
          (2 * speed g γ x)) / (speed g γ x) ^ 2) =
        -(g.inner (γ x) (velocity γ x) (covDerivAlong g γ (velocity γ) x) /
          (speed g γ x) ^ 4) := by
      field_simp
    have hz : (speed g γ x) ^ (-2 : ℤ) =
        (speed g γ x)⁻¹ * (speed g γ x)⁻¹ := by
      rw [zpow_neg, zpow_ofNat, pow_two, mul_inv]
    rw [hcoef, hz, neg_smul]
    change -((g.inner (γ x) (velocity γ x) (covDerivAlong g γ (velocity γ) x) /
        (speed g γ x) ^ 4) • velocity γ x) +
      ((speed g γ x)⁻¹ * (speed g γ x)⁻¹) •
        covDerivAlong g γ (velocity γ) x = _
    abel

theorem norm_covDerivAlong_unitTangent_eq_curvature_mul_speed
    {γ : ℝ → M} {g : SmoothRiemannianMetric I M} {x : ℝ}
    (himm : velocity (I := I) γ x ≠ 0) :
    Real.sqrt (g.inner (γ x) (covDerivAlong g γ (fun y => unitTangent g γ y) x)
      (covDerivAlong g γ (fun y => unitTangent g γ y) x)) =
        curvature g γ x * speed g γ x := by
  have hpos : 0 < g.inner (γ x) (velocity γ x) (velocity γ x) := g.pos _ _ himm
  have hspos : 0 < speed g γ x := Real.sqrt_pos.mpr hpos
  have hcv : curvatureVector g γ x = (speed g γ x)⁻¹ •
      covDerivAlong g γ (fun y => unitTangent g γ y) x := rfl
  have hsq : g.inner (γ x) (curvatureVector g γ x) (curvatureVector g γ x) =
      (speed g γ x)⁻¹ * (speed g γ x)⁻¹ *
        g.inner (γ x) (covDerivAlong g γ (fun y => unitTangent g γ y) x)
          (covDerivAlong g γ (fun y => unitTangent g γ y) x) := by
    rw [hcv]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hcurv : curvature g γ x = (speed g γ x)⁻¹ *
      Real.sqrt (g.inner (γ x) (covDerivAlong g γ (fun y => unitTangent g γ y) x)
        (covDerivAlong g γ (fun y => unitTangent g γ y) x)) := by
    rw [curvature, hsq]
    rw [Real.sqrt_mul (mul_nonneg (inv_nonneg.mpr hspos.le) (inv_nonneg.mpr hspos.le))]
    rw [show (speed g γ x)⁻¹ * (speed g γ x)⁻¹ = ((speed g γ x)⁻¹) ^ 2 by ring,
      Real.sqrt_sq (inv_nonneg.mpr hspos.le)]
  rw [hcurv]
  field_simp

end DifferentialGeometry.Geometry.Curve.Curvature
