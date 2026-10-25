import DifferentialGeometry.Geometry.Metric.Distance.CompactMinimizer
import DifferentialGeometry.Topology.SphereSeparation.ComplementPair
import DifferentialGeometry.Topology.MetricSpace.MinimizingCrossing

set_option autoImplicit false
noncomputable section

open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Topology.SphereSeparation

variable {E H M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [TopologicalSpace A]

theorem exists_minimizing_segment_across_open_embedding_sides
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) (E : A ≃ₜ U)
    {S : Set A} (d : ComplementPair S) (o : M) (a b : A)
    (ha : a ∈ d.left) (hb : b ∈ d.right) {R : ℝ} (hR : 0 ≤ R)
    (hdistA : riemannianEDistOf g o (E a) ≤ ENNReal.ofReal R)
    (hdistB : riemannianEDistOf g o (E b) ≤ ENNReal.ofReal R)
    (hcompact : IsCompact (riemannianClosedBallOf g o (3 * R + 1)))
    (hcapture : riemannianClosedBallOf g o (3 * R) ⊆ U) :
    ∃ gamma : ℝ → M,
      let length := (riemannianEDistOf g (E a) (E b)).toReal
      gamma 0 = E a ∧ gamma length = E b ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I ∞ gamma (Icc 0 length) ∧
      (∀ t ∈ Icc 0 length, gamma t ∈ riemannianClosedBallOf g o (3 * R)) ∧
      (∀ t ∈ Icc 0 length, ∀ u ∈ Icc 0 length,
        riemannianEDistOf g (gamma t) (gamma u) = ENNReal.ofReal |t - u|) ∧
      ∃ t ∈ Icc 0 length, gamma t ∈ (fun z => (E z : M)) '' S := by
  obtain ⟨gamma, hstart, hend, hsmooth, hmem, hmin⟩ :=
    exists_distance_parametrized_minimizer_in_closedBall g o (E a) (E b)
      hR hdistA hdistB hcompact
  refine ⟨gamma, hstart, hend, hsmooth, hmem, hmin, ?_⟩
  let length := (riemannianEDistOf g (E a) (E b)).toReal
  have hlength : 0 ≤ length := ENNReal.toReal_nonneg
  have hγU : ∀ t ∈ Icc 0 length, gamma t ∈ U := fun t ht => hcapture (hmem t ht)
  obtain ⟨t, ht, htS⟩ := Metric.exists_mem_separator_of_continuousOn U E d a b hlength
    hstart hend hsmooth.continuousOn hγU ha hb
  exact ⟨t, ht, htS⟩

end DifferentialGeometry.Geometry.Riemannian
