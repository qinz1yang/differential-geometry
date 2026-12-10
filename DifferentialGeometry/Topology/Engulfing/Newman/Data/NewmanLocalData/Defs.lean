module

public import DifferentialGeometry.Topology.Engulfing.Local.Charts.LocalOptimalApproximation
public import DifferentialGeometry.Topology.SimplicialComplex.Stellar.CoverRefinement

@[expose] public section

namespace DifferentialGeometry.Topology.Engulfing

open Set Metric _root_.Geometry
open scoped _root_.Topology ContinuousMap

section LocalData

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] {n p : ℕ}

structure BufferedChart (M : Type*) [TopologicalSpace M] (n : ℕ) where
  chart : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))
  center : EuclideanSpace ℝ (Fin n)
  innerRadius : ℝ
  outerRadius : ℝ
  inner_pos : 0 < innerRadius
  radii_lt : innerRadius < outerRadius
  outer_subset : closedBall center outerRadius ⊆ chart.target

noncomputable def BufferedChart.core (b : BufferedChart M n) : Set M :=
  b.chart.source ∩ b.chart ⁻¹' ball b.center b.innerRadius

structure AdaptedPiecewiseLinearChart (K L : SimplicialComplex ℝ E) (g : C(K.space, M))
    (X : Set M) (n p : ℕ) extends BufferedChart M n where
  fixed_affine : ∀ s ∈ L.faces, ∃ A : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
    ∀ x : K.space, x.1 ∈ convexHull ℝ (s : Set E) → g x ∈ toBufferedChart.core →
      chart (g x) = A x.1
  fixed_injective : InjOn (fun x : K.space => chart (g x))
    (Subtype.val ⁻¹' L.space ∩ g ⁻¹' toBufferedChart.core)
  obstacle : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))
  obstacle_finite : obstacle.faces.Finite
  obstacle_dimension : ∀ s ∈ obstacle.faces, s.card ≤ p + 1
  obstacle_contains : chart '' (X ∩ toBufferedChart.core) ⊆ obstacle.space

structure FiniteAdaptedPiecewiseLinearCover (K L : SimplicialComplex ℝ E) (g : C(K.space, M))
    (X : Set M) (n p : ℕ) where
  count : ℕ
  data : Fin count → AdaptedPiecewiseLinearChart K L g X n p
  covers : ∀ x : K.space, ∃ i, g x ∈ (data i).toBufferedChart.core
  obstacle_closed : IsClosed X

def AdaptedPiecewiseLinearChart.withMap {K L : SimplicialComplex ℝ E} {g : C(K.space, M)} {X : Set M}
    (b : AdaptedPiecewiseLinearChart K L g X n p) (f : C(K.space, M))
    (hfix : ∀ x : K.space, x.1 ∈ L.space → f x = g x) : AdaptedPiecewiseLinearChart K L f X n p where
  toBufferedChart := b.toBufferedChart
  fixed_affine := by
    intro s hs
    obtain ⟨T, hT⟩ := b.fixed_affine s hs
    refine ⟨T, fun x hx hsource => ?_⟩
    have heq := hfix x (L.convexHull_subset_space hs hx)
    rw [heq]
    exact hT x hx (heq ▸ hsource)
  fixed_injective := by
    intro x hx y hy hxy
    have hxfix := hfix x hx.1
    have hyfix := hfix y hy.1
    change b.chart (f x) = b.chart (f y) at hxy
    rw [hxfix, hyfix] at hxy
    have hxcore : g x ∈ b.toBufferedChart.core := by rw [← hxfix]; exact hx.2
    have hycore : g y ∈ b.toBufferedChart.core := by rw [← hyfix]; exact hy.2
    exact b.fixed_injective ⟨hx.1, hxcore⟩ ⟨hy.1, hycore⟩ hxy
  obstacle := b.obstacle
  obstacle_finite := b.obstacle_finite
  obstacle_dimension := b.obstacle_dimension
  obstacle_contains := b.obstacle_contains

def FiniteAdaptedPiecewiseLinearCover.withMap {K L : SimplicialComplex ℝ E} {g : C(K.space, M)} {X : Set M}
    (b : FiniteAdaptedPiecewiseLinearCover K L g X n p) (f : C(K.space, M))
    (hfix : ∀ x : K.space, x.1 ∈ L.space → f x = g x)
    (hcover : ∀ x : K.space, ∃ i, f x ∈ (b.data i).toBufferedChart.core) :
    FiniteAdaptedPiecewiseLinearCover K L f X n p where
  count := b.count
  data i := (b.data i).withMap f hfix
  covers := hcover
  obstacle_closed := b.obstacle_closed

end LocalData

section LocalModification

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [PseudoMetricSpace M] {n p d : ℕ}

structure LocalOptimalModel (K : SimplicialComplex ℝ E)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (G : C(K.space, M))
    (A : Set E) (d : ℕ) where
  source : SimplicialComplex ℝ E
  source_finite : source.faces.Finite
  source_refines : DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines source K
  source_dimension : ∀ s ∈ source.faces, s.card ≤ d + 1
  core_subset : A ⊆ source.space
  inclusion : C(source.space, K.space)
  inclusion_val : ∀ x, (inclusion x).1 = x.1
  neighborhood : Set K.space
  neighborhood_closed : IsClosed neighborhood
  core_interior : (Subtype.val ⁻¹' A : Set K.space) ⊆ interior neighborhood
  vertices : E → EuclideanSpace ℝ (Fin n)
  correction : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)
  general_position : ∀ s : Finset E, (s : Set E) ⊆ source.vertices → s.card ≤ n + 1 →
    AffineIndependent ℝ (fun x : s => vertices x)
  image_in_chart : ∀ x, G (inclusion x) ∈ e.source
  eq_candidate : ∀ x, inclusion x ∈ neighborhood →
    e (G (inclusion x)) = PiecewiseLinear.Approximation.correctedInterpolant source source_finite vertices correction x
  affine_refinement : ∃ Q : SimplicialComplex ℝ E, Q.faces.Finite ∧ Q.space = source.space ∧
    DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines Q source ∧ (∀ s ∈ Q.faces, s.card ≤ d + 1) ∧
    ∀ s ∈ Q.faces,
      (∀ x : source.space, x.1 ∈ convexHull ℝ (s : Set E) → inclusion x ∈ neighborhood) →
      ∃ T : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
        ∀ x : source.space, x.1 ∈ convexHull ℝ (s : Set E) → e (G (inclusion x)) = T x.1

end LocalModification

end DifferentialGeometry.Topology.Engulfing
