module

public import Mathlib.Topology.Algebra.GroupWithZero
public import DifferentialGeometry.Geometry.Metric.ConeDistance
public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import DifferentialGeometry.Topology.Homeomorph.EmbeddedNeighborhood

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric

variable {E H M Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MetricSpace Y]

theorem exists_local_distance_cone_of_scaled_embedding
    (g : SmoothRiemannianMetric I M) {D : Set (ℝ × Y)} (hD : IsOpen D)
    (hpos : ∀ x ∈ D, 0 < x.1) (F : D → M) (hF : Topology.IsEmbedding F)
    (o : D) (honto : range F ∈ 𝓝 (F o)) {lambda : ℝ} (hlambda : 0 < lambda)
    (hdist : ∀ x z : D, (riemannianEDistOf g (F x) (F z)).toReal =
      lambda * Metric.coneDistance (x : ℝ × Y) (z : ℝ × Y)) :
    ∃ e : OpenPartialHomeomorph M (ℝ × Y), F o ∈ e.source ∧
      e (F o) = (lambda * (o : ℝ × Y).1, (o : ℝ × Y).2) ∧
      (∀ x ∈ e.source, 0 < (e x).1) ∧
      (∀ x ∈ e.source, ∀ z ∈ e.source,
        (riemannianEDistOf g x z).toReal = Metric.coneDistance (e x) (e z)) ∧
      ∀ x ∈ e.source, ∃ y : D, F y = x ∧
        e x = (lambda * (y : ℝ × Y).1, (y : ℝ × Y).2) := by
  obtain ⟨e, ho, heo, hetarget, heforward⟩ :=
    hF.exists_openPartialHomeomorph_of_range_mem_nhds hD honto
  let scale : (ℝ × Y) ≃ₜ (ℝ × Y) :=
    (Homeomorph.mulLeft₀ lambda hlambda.ne').prodCongr (Homeomorph.refl Y)
  let e' := e.transHomeomorph scale
  have heEval (x : M) : e' x = (lambda * (e x).1, (e x).2) := rfl
  have heSource : e'.source = e.source := rfl
  refine ⟨e', ho, ?_, ?_, ?_, ?_⟩
  · rw [heEval, heo]
  · intro x hx
    rw [heEval]
    exact mul_pos hlambda (hpos (e x) (hetarget (e.map_source hx)))
  · intro x hx z hz
    obtain ⟨y, rfl, hey⟩ := heforward x hx
    obtain ⟨w, rfl, hew⟩ := heforward z hz
    rw [hdist, heEval, heEval, hey, hew, Metric.coneDistance_radial_mul, abs_of_pos hlambda]
  · intro x hx
    obtain ⟨y, hy, hey⟩ := heforward x hx
    exact ⟨y, hy, (heEval x).trans (congrArg (fun z : ℝ × Y => (lambda * z.1, z.2)) hey)⟩

end DifferentialGeometry.Geometry.Metric
