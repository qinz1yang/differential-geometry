import Mathlib
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.PartialDiffeomorph
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.LocalIsometry

set_option autoImplicit false

noncomputable section

open Bundle Filter
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] [T2Space M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] [T2Space M₂]

theorem partialIsometry_reflects_parallel
    (g : SmoothRiemannianMetric I₁ M₁) (h : SmoothRiemannianMetric I₂ M₂)
    (Φ : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞)
    (hmet : ∀ x ∈ Φ.source, ∀ v w : TangentSpace I₁ x,
      h.inner (Φ x) (mfderiv I₁ I₂ Φ x v) (mfderiv I₁ I₂ Φ x w) =
        g.inner x v w)
    (γ : ℝ → M₁) (V : ∀ s, TangentSpace I₁ (γ s)) {t : ℝ}
    (ht : γ t ∈ Φ.source)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I₁ γ t)
    (hV : DifferentiableAt ℝ (chartRepAt (I := I₁) γ V t) t)
    (hparallel : covDerivAlong h (fun s => Φ (γ s))
      (fun s => mfderiv I₁ I₂ Φ (γ s) (V s)) t = 0) :
    covDerivAlong g γ V t = 0 := by
  exact (DifferentialGeometry.Geometry.Connection.covDerivAlong_eq_zero_iff_of_is_local_isometry
    g h Φ hmet γ V ht hγ hV).mpr hparallel

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

end
