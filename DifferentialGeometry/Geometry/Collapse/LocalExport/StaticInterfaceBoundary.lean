module

public import DifferentialGeometry.Geometry.Collapse.GraphManifold
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Refinement
public import DifferentialGeometry.Geometry.Collapse.ClosedCutGeometry
public import DifferentialGeometry.Geometry.Collapse.UniformDerivativeBounds
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Collapse
universe u

theorem exists_common_control_staticCollapseHypotheses_iff (K : ℕ)
    (ι : ℕ → Type*) [∀ j, Finite (ι j)]
    (W : (j : ℕ) → ι j → CompactCarrier.{u})
    (g : (j : ℕ) → (i : ι j) → SmoothRiemannianMetric (W j i).model (W j i).Carrier)
    (eventual_bound : ∀ w : ℝ, 0 < w → w < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume →
      ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ j, N ≤ j → ∀ (i : ι j) (p : (W j i).Carrier) (r : ℝ), 0 < r →
          ENNReal.ofReal r < CurvatureRadius.curvatureRadius (g j i) p →
          ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (g j i) p r →
          ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf (g j i) p r,
            curvatureDerivativeNorm (g j i) k q ≤ C * (r ^ (k + 2))⁻¹) :
    ∃ A : ℝ → ℝ, (∀ w, 0 < w → 0 < A w) ∧
      ∀ j (i : ι j) (w₀ : ℝ), 0 < w₀ →
        (boundaryCollapseHypotheses (W j i) (g j i) K A w₀ ↔
          Nonempty (NearlyCuspidalBoundary (W j i) (g j i) K w₀) ∧
            boundaryVolumeCollapsed (W j i) (g j i) w₀) ∧
        (staticCollapseHypotheses (W j i) (g j i) K A w₀ ↔
          ((W j i).model.boundary (W j i).Carrier = ∅ ∧
              ∀ p, CurvatureRadius.VolumeScale.volumeCollapsedAtCurvatureScale (g j i) w₀ p) ∨
            (Nonempty (NearlyCuspidalBoundary (W j i) (g j i) K w₀) ∧
              boundaryVolumeCollapsed (W j i) (g j i) w₀)) := by
  obtain ⟨A, hA, hcontrol⟩ :=
    exists_common_curvature_derivative_bound_of_eventual K ι W g eventual_bound
  refine ⟨A, hA, fun j i w₀ hw₀ => ?_⟩
  have hb : boundaryCollapseHypotheses (W j i) (g j i) K A w₀ ↔
      Nonempty (NearlyCuspidalBoundary (W j i) (g j i) K w₀) ∧
        boundaryVolumeCollapsed (W j i) (g j i) w₀ :=
    ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hcontrol j i w₀ hw₀⟩⟩
  have hc : closedCollapseHypotheses (W j i) (g j i) K A w₀ ↔
      (W j i).model.boundary (W j i).Carrier = ∅ ∧
        ∀ p, CurvatureRadius.VolumeScale.volumeCollapsedAtCurvatureScale (g j i) w₀ p :=
    ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hcontrol j i w₀ hw₀⟩⟩
  exact ⟨hb, or_congr hc hb⟩

theorem exists_threshold_components_rawGraph (K : ℕ)
    (ι : ℕ → Type*) [∀ j, Finite (ι j)]
    (W : (j : ℕ) → ι j → CompactCarrier.{u}) [∀ j i, ConnectedSpace (W j i).Carrier]
    (g : (j : ℕ) → (i : ι j) → SmoothRiemannianMetric (W j i).model (W j i).Carrier)
    (eventual_bound : ∀ w : ℝ, 0 < w → w < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume →
      ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ j, N ≤ j → ∀ (i : ι j) (p : (W j i).Carrier) (r : ℝ), 0 < r →
          ENNReal.ofReal r < CurvatureRadius.curvatureRadius (g j i) p →
          ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (g j i) p r →
          ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf (g j i) p r,
            curvatureDerivativeNorm (g j i) k q ≤ C * (r ^ (k + 2))⁻¹)
    (static : ∀ A : ℝ → ℝ, (∀ w, 0 < w → w < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → 0 < A w) →
      ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
        ∀ (V : CompactCarrier.{u}) [ConnectedSpace V.Carrier]
          (h : SmoothRiemannianMetric V.model V.Carrier),
          staticCollapseHypotheses V h K A w₀ → Nonempty (Geometrization.GraphPresentation.RawGraphPresentation V)) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      (∀ j (i : ι j), (W j i).model.boundary (W j i).Carrier = ∅ →
        (∀ p, CurvatureRadius.VolumeScale.volumeCollapsedAtCurvatureScale (g j i) w₀ p) →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (W j i))) ∧
      (∀ j (i : ι j) (B : NearlyCuspidalBoundary (W j i) (g j i) K w₀),
        boundaryVolumeCollapsed (W j i) (g j i) w₀ →
        ∃ G : Geometrization.GraphPresentation.RawGraphPresentation (W j i), ∃ e : Fin B.count ≃ Fin G.externalCount,
          ∀ k, Set.range (G.external.torusMap (e k)) = B.component k) := by
  obtain ⟨A, hA, hiff⟩ := exists_common_control_staticCollapseHypotheses_iff K ι W g eventual_bound
  obtain ⟨w₀, hw₀, hwc, hstatic⟩ := static A fun w hw _ => hA w hw
  refine ⟨w₀, hw₀, hwc, fun j i hb hv => ?_, fun j i B hv => ?_⟩
  · exact hstatic (W j i) (g j i) (((hiff j i w₀ hw₀).2).mpr (Or.inl ⟨hb, hv⟩))
  · obtain ⟨G⟩ := hstatic (W j i) (g j i) (((hiff j i w₀ hw₀).2).mpr (Or.inr ⟨⟨B⟩, hv⟩))
    exact ⟨G, G.external_matching B⟩

theorem HyperbolicOrCollapsed.nonempty_hyperbolicOrGraph
    {M : ConnectedClosedOrientedManifold.{u} 3} {g : SmoothRiemannianMetric (𝓡 3) M.Carrier}
    {D : TorusDecomposition M} {K : ℕ} {A : ℝ → ℝ} {w₀ : ℝ} {i : Fin D.components.count}
    (piece : HyperbolicOrCollapsed g D K A w₀ i)
    (collapse : ∀ (V : CompactCarrier.{u}) [ConnectedSpace V.Carrier]
      (h : SmoothRiemannianMetric V.model V.Carrier),
      staticCollapseHypotheses V h K A w₀ → Nonempty (Geometrization.GraphPresentation.RawGraphPresentation V))
    (nonneg : ∀ (V : CompactCarrier.{u}) [ConnectedSpace V.Carrier]
      (h : SmoothRiemannianMetric V.model V.Carrier),
      V.model.boundary V.Carrier = ∅ →
      DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelow h 0 →
      Nonempty (Geometrization.GraphPresentation.RawGraphPresentation V)) :
    Nonempty (HyperbolicOrGraph D.carrier D.components i) := by
  have : ConnectedSpace (D.component i).Carrier := D.components.connected i
  cases piece with
  | hyperbolic geometry model_eq => exact ⟨.hyperbolic geometry model_eq⟩
  | collapsed h _ hh =>
    obtain ⟨G⟩ := collapse (D.component i) h hh
    exact ⟨.graph G⟩
  | nonnegative h _ hclosed hcurvature =>
    obtain ⟨G⟩ := nonneg (D.component i) h hclosed hcurvature
    exact ⟨.graph G⟩

end DifferentialGeometry.Geometry.Collapse
