import DifferentialGeometry.Geometry.Curvature.LocalPullbackRicci
import DifferentialGeometry.Geometry.Curvature.RicciRestriction
import DifferentialGeometry.Topology.SigmaCompactOpen

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Set TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

theorem localPullMetric_affineRicci_of_initial
    (G : ℝ → SmoothRiemannianMetric I M) (t : ℝ)
    (hG : ∀ (x : M) (v w : TangentSpace I x),
      (G t).inner x v w = (G 0).inner x v w - 2 * t * ricciTensor (G 0) x v w)
    (U V : Opens M) (f : U → V)
    (hf : IsLocalDiffeomorph I I ∞ f)
    (h0 : localPullMetric ((G 0).restrictOpen V) f hf = (G 0).restrictOpen U) :
    localPullMetric ((G t).restrictOpen V) f hf = (G t).restrictOpen U := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (isSigmaCompact_of_isOpen I U.isOpen)
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (isSigmaCompact_of_isOpen I V.isOpen)
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hric : ricciTensor (G 0) (f x)
      (mfderiv I I f x v) (mfderiv I I f x w) =
      ricciTensor (G 0) x v w := by
    have h := ricciTensor_localPullMetric ((G 0).restrictOpen V) f hf x v w
    rw [h0, ricciTensor_restrictOpen, ricciTensor_restrictOpen] at h
    simpa only [mfderiv_subtype_val_apply] using h.symm
  have hz : (G 0).inner (f x) (mfderiv I I f x v) (mfderiv I I f x w) =
      (G 0).inner x v w := by
    have h := congrArg
      (fun g : SmoothRiemannianMetric I U => g.inner x v w) h0
    rw [localPullMetric_inner, SmoothRiemannianMetric.restrictOpen_inner,
      SmoothRiemannianMetric.restrictOpen_inner] at h
    exact h
  rw [localPullMetric_inner, SmoothRiemannianMetric.restrictOpen_inner,
    SmoothRiemannianMetric.restrictOpen_inner,
    hG (f x) (mfderiv I I f x v) (mfderiv I I f x w),
    hG x v w, hz, hric]

end DifferentialGeometry.Geometry.Curvature
