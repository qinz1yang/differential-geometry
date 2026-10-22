import Mathlib.Geometry.Manifold.LocalDiffeomorph
import DifferentialGeometry.Geometry.Metric.Approximation.BufferedImageContainment
import DifferentialGeometry.Geometry.Metric.RiemannianShortCurves

set_option autoImplicit false

open Set Filter Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric

theorem isOpen_image_of_isLocalHomeomorphOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} {s : Set X} (hf : IsLocalHomeomorphOn f s) (hs : IsOpen s) :
    IsOpen (f '' s) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨e, hxe, hfe⟩ := hf x hx
  refine ⟨e '' (e.source ∩ s), ?_, e.isOpen_image_source_inter hs, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz.2, by rw [hfe]⟩
  · exact ⟨x, ⟨hxe, hx⟩, by rw [hfe]⟩

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : ℕ → Type*} [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, IsManifold I ∞ (X i)] [∀ i, T2Space (TangentBundle I (X i))]
  [∀ i, SigmaCompactSpace (X i)] [∀ i, CompleteSpace (X i)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem eventually_riemannian_ball_subset_image_of_distortion
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    {N : Type*} [MetricSpace N] [ProperSpace N] (f : ∀ i, N → X i) (p : N) (q : ∀ i, X i)
    (hp : ∀ i, f i p = q i) {R : ℝ}
    (hloc : ∀ᶠ i in atTop, IsLocalHomeomorphOn (f i) (ball p R))
    (hdist : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball p R, ∀ y ∈ ball p R,
      |dist (f i x) (f i y) - dist x y| < ε)
    {r : ℝ} (hr : r < R) : ∀ᶠ i in atTop, ball (q i) r ⊆ f i '' ball p R :=
  DifferentialGeometry.MetricGeometry.eventually_ball_subset_image_of_distortion f p q hp
    (hloc.mono fun _ h => h.continuousOn)
    (hloc.mono fun _ h => isOpen_image_of_isLocalHomeomorphOn h isOpen_ball) hdist
    (fun i a b _ hη => exists_arbitrarily_short_riemannian_curve (g i) (hmetric i) a b hη) hr

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem eventually_riemannian_ball_subset_image_of_localDiffeomorph
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {n : WithTop ℕ∞}
    {N : Type*} [MetricSpace N] [ProperSpace N] [ChartedSpace H' N]
    (f : ∀ i, N → X i) (p : N) (q : ∀ i, X i) (hp : ∀ i, f i p = q i) {R : ℝ}
    (hloc : ∀ᶠ i in atTop, IsLocalDiffeomorphOn I' I n (f i) (ball p R))
    (hdist : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball p R, ∀ y ∈ ball p R,
      |dist (f i x) (f i y) - dist x y| < ε)
    {r : ℝ} (hr : r < R) : ∀ᶠ i in atTop, ball (q i) r ⊆ f i '' ball p R :=
  eventually_riemannian_ball_subset_image_of_distortion g hmetric f p q hp
    (hloc.mono fun _ h => h.isLocalHomeomorphOn) hdist hr

end DifferentialGeometry.Geometry.Metric
