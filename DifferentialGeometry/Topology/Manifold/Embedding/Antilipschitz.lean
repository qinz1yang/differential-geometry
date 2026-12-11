module

public import Mathlib.Topology.MetricSpace.Antilipschitz
public import DifferentialGeometry.Geometry.Metric.CompactSourceNeighborhood
public import DifferentialGeometry.Geometry.Metric.Comparison.CompactBilipschitz
public import DifferentialGeometry.Topology.Manifold.Embedding.CompactRetraction

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology Bundle NNReal ENNReal

namespace DifferentialGeometry.Topology

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (modelWithCornersSelf ℝ E) ∞ M] [CompactSpace M] [ConnectedSpace M]
  [SigmaCompactSpace M] [T2Space M]

theorem exists_antilipschitzWith_of_smooth_embedding
    [PseudoEMetricSpace M]
    (g : SmoothRiemannianMetric (modelWithCornersSelf ℝ E) M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {e : M → F} (he : ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ F) ∞ e)
    (hemb : _root_.Topology.IsEmbedding e)
    (hinj : ∀ p, Function.Injective
      (mfderiv (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ F) e p)) :
    ∃ L : ℝ≥0, AntilipschitzWith L e := by
  classical
  by_cases hM : Nonempty M
  · obtain ⟨r, U, hU, heU, hr, hleft⟩ :=
      DifferentialGeometry.Topology.Manifold.Embedding.exists_smooth_neighborhood_retraction_of_isCompact
        (I := modelWithCornersSelf ℝ E) he hemb hinj (K := Set.univ) isCompact_univ
    have heU' : ∀ x : M, e x ∈ U := fun x =>
      heU (Set.mem_image_of_mem e (Set.mem_univ x))
    have hr1 : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r U := hr.of_le (by simp)
    obtain ⟨η, C, hη, hloc⟩ :=
      DifferentialGeometry.Geometry.exists_uniform_local_source_metric_bound_near_compact
        g hU hr1 (isCompact_range he.continuous) (by simpa [Set.range] using heU)
    obtain ⟨d, hd⟩ :=
      DifferentialGeometry.exists_riemannianEDistOf_le_of_compact
        (I := modelWithCornersSelf ℝ E) g
    let D : ℝ≥0 := ⟨max d 0, le_max_right d 0⟩
    let ηNN : ℝ≥0 := ⟨η, hη.le⟩
    let K : ℝ≥0 := max C (D / ηNN)
    have hD : ∀ x y : M, riemannianEDistOf g x y ≤ (D : ℝ≥0∞) := by
      intro x y
      refine (hd x y).trans ?_
      rw [show (D : ℝ≥0∞) = ENNReal.ofReal (D : ℝ) from (ENNReal.ofReal_coe_nnreal).symm]
      exact ENNReal.ofReal_le_ofReal (le_max_left d 0)
    refine ⟨K, ?_⟩
    intro x y
    rw [hmetric]
    by_cases hnear : edist (e x) (e y) ≤ (ηNN : ℝ≥0∞)
    · have hlocx := hloc (e x) ⟨x, rfl⟩
      have hball : Metric.closedBall (e x) η ⊆ U := hlocx.1
      have hlip := hlocx.2.1
      have hnear' : edist (e x) (e y) ≤ ENNReal.ofReal η := by
        rwa [← ENNReal.ofReal_coe_nnreal] at hnear
      have hdist : dist (e x) (e y) ≤ η := by
        rw [← ENNReal.ofReal_le_ofReal_iff hη.le, ← edist_dist]
        exact hnear'
      have hy : e y ∈ Metric.closedBall (e x) η := Metric.mem_closedBall.mpr (by simpa [dist_comm] using hdist)
      have hx : e x ∈ Metric.closedBall (e x) η :=
        Metric.mem_closedBall.mpr (by simpa using hη.le)
      have hxy : riemannianEDistOf g x y ≤ C * edist (e x) (e y) := by
        simpa only [hleft x (heU' x), hleft y (heU' y)] using hlip (e x) hx (e y) hy
      exact hxy.trans (by
        exact mul_le_mul_left (by exact_mod_cast le_max_left C (D / ηNN)) _)
    · have hηcoe : (ηNN : ℝ≥0∞) = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_coe_nnreal]
        congr 1
      have hnear' : ¬ edist (e x) (e y) ≤ ENNReal.ofReal η := by
        simpa only [hηcoe] using hnear
      have hfar : (ENNReal.ofReal η) < edist (e x) (e y) := lt_of_not_ge hnear'
      have hDxy : riemannianEDistOf g x y ≤ (D : ℝ≥0∞) := hD x y
      have hηNNpos : (0 : ℝ≥0) < ηNN := hη
      have hηne : (ηNN : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast ne_of_gt hηNNpos
      have hηNNne : ηNN ≠ 0 := ne_of_gt hηNNpos
      have hcancel : (D : ℝ≥0∞) =
          ((D : ℝ≥0∞) / (ηNN : ℝ≥0∞)) * (ηNN : ℝ≥0∞) :=
        (ENNReal.div_mul_cancel hηne ENNReal.coe_ne_top).symm
      have hDle : (D : ℝ≥0∞) ≤ (K : ℝ≥0∞) * edist (e x) (e y) := by
        calc
          (D : ℝ≥0∞) = ((D : ℝ≥0∞) / (ηNN : ℝ≥0∞)) * (ηNN : ℝ≥0∞) := hcancel
          _ ≤ ((D : ℝ≥0∞) / (ηNN : ℝ≥0∞)) * edist (e x) (e y) := by
            simpa only [hηcoe] using mul_le_mul_right hfar.le
              ((D : ℝ≥0∞) / (ηNN : ℝ≥0∞))
          _ = ((D / ηNN : ℝ≥0) : ℝ≥0∞) * edist (e x) (e y) := by
            rw [ENNReal.coe_div hηNNne]
          _ ≤ (K : ℝ≥0∞) * edist (e x) (e y) := by
            exact mul_le_mul_left (by exact_mod_cast le_max_right C (D / ηNN)) _
      exact hDxy.trans hDle
  · exact ⟨1, fun x y => (hM ⟨x⟩).elim⟩

end DifferentialGeometry.Topology
