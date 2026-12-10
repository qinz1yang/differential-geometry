module

public import DifferentialGeometry.Geometry.Metric.Pullback.FiniteRegularityProof
public import DifferentialGeometry.Geometry.Metric.Approximation.NonnegativeSectionalCarrier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.NonnegativeSectional
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Comparison DifferentialGeometry.Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree

open DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet (coefficientSectional)
open DifferentialGeometry.Geometry.Metric.Convergence.Curvature (coefficientRm04 coefficientGram jet2_congr_of_eventuallyEq)

section Germ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end Germ

section Rechart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

end Rechart

section Main

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [BoundarylessManifold I M]

theorem exists_smooth_sectional_nonneg_of_finite_metric_of_boundarylessManifold
    [ConnectedSpace M] (hdim : Module.finrank ℝ E = 3) {n : ℕ∞ω} (hn : (2 : ℕ∞ω) ≤ n)
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (hsec : ∀ x (v w : TangentSpace I x), 0 ≤ g.sectionalCurvature x v w) :
    ∃ h : SmoothRiemannianMetric I M, SectionalBoundedBelow h 0 := by
  let := interiorChartedSpace I ∞ (M := M)
  let := interiorIsManifold I ∞ (M := M)
  let Ψ := (interiorAtlasDiffeomorph I ∞ (M := M)).symm
  let g' := DifferentialGeometry.Geometry.finitePullbackMetric (m := (2 : ℕ∞ω)) g Ψ hn
    (by simp)
  have hsec' : ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), 0 ≤ g'.sectionalCurvature x v w := by
    intro x v w
    rw [DifferentialGeometry.Geometry.Metric.Approximation.sectionalCurvature_finitePullback_interiorAtlas g g'
      (fun y a b => DifferentialGeometry.Geometry.finitePullbackMetric_inner g Ψ hn _ y a b)
      x v w]
    exact hsec _ _ _
  obtain ⟨h', hh'⟩ := exists_smooth_sectional_nonneg_of_finite_metric (I := 𝓘(ℝ, E)) (M := M)
    hdim le_rfl g' hsec'
  exact Curvature.Naturality.Pullback.exists_sectionalBoundedBelow_of_diffeomorph (interiorAtlasDiffeomorph I ∞ (M := M)) h' hh'

end Main

end DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree

universe v

theorem CompactCarrier.exists_smooth_sectional_nonneg_of_finite_metric_of_boundary_eq_empty
    (W : CompactCarrier.{v}) [ConnectedSpace W.Carrier]
    (hclosed : W.model.boundary W.Carrier = ∅) {n : ℕ∞ω} (hn : (2 : ℕ∞ω) ≤ n)
    (g : Bundle.ContMDiffRiemannianMetric W.model n (EuclideanSpace ℝ (Fin 3))
      (TangentSpace W.model : W.Carrier → Type _))
    (hsec : ∀ x (v w : TangentSpace W.model x), 0 ≤ g.sectionalCurvature x v w) :
    ∃ h : SmoothRiemannianMetric W.model W.Carrier, SectionalBoundedBelow h 0 := by
  let := ModelWithCorners.Boundaryless.of_boundary_eq_empty hclosed
  exact exists_smooth_sectional_nonneg_of_finite_metric_of_boundarylessManifold
    finrank_euclideanSpace_fin hn g hsec

theorem CompactCarrier.exists_smooth_sectional_nonneg_of_metric2_of_boundary_eq_empty
    (W : CompactCarrier.{v}) [ConnectedSpace W.Carrier]
    (hclosed : W.model.boundary W.Carrier = ∅)
    (g : Bundle.ContMDiffRiemannianMetric W.model (2 : ℕ∞ω) (EuclideanSpace ℝ (Fin 3))
      (TangentSpace W.model : W.Carrier → Type _))
    (hsec : ∀ x (v w : TangentSpace W.model x), 0 ≤ g.sectionalCurvature x v w) :
    ∃ h : SmoothRiemannianMetric W.model W.Carrier, SectionalBoundedBelow h 0 :=
  W.exists_smooth_sectional_nonneg_of_finite_metric_of_boundary_eq_empty hclosed le_rfl g hsec

theorem CompactCarrier.exists_smooth_sectional_nonneg_of_metric2_of_forall_isInteriorPoint
    (W : CompactCarrier.{v}) [ConnectedSpace W.Carrier]
    (hint : ∀ x : W.Carrier, W.model.IsInteriorPoint x)
    (g : Bundle.ContMDiffRiemannianMetric W.model (2 : ℕ∞ω) (EuclideanSpace ℝ (Fin 3))
      (TangentSpace W.model : W.Carrier → Type _))
    (hsec : ∀ x (v w : TangentSpace W.model x), 0 ≤ g.sectionalCurvature x v w) :
    ∃ h : SmoothRiemannianMetric W.model W.Carrier, SectionalBoundedBelow h 0 := by
  refine W.exists_smooth_sectional_nonneg_of_metric2_of_boundary_eq_empty ?_ g hsec
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  exact fun hx => (W.model.isInteriorPoint_iff_not_isBoundaryPoint x).mp (hint x) hx

end DifferentialGeometry.Topology.ThreeManifold
