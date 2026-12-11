module

public import DifferentialGeometry.Geometry.Collapse.GraphManifold
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Refinement
public import DifferentialGeometry.Geometry.Collapse.ClosedCutGeometry
public import DifferentialGeometry.Geometry.Metric.Pullback.CrossSymmetry
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Sectional
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Refinement
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Thurston.NonnegativeClassificationProof

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

universe u

theorem raw_or_closedGeometric_of_raw_or_aux_nonneg (W : CompactCarrier.{u})
    [ConnectedSpace W.Carrier]
    (h : Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
      (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
        Comparison.SectionalBoundedBelow g' 0)) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
      (W.model.boundary W.Carrier = ∅ ∧
        ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
          G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) := by
  rcases h with h | ⟨hclosed, g', hsec⟩
  · exact Or.inl h
  · exact Or.inr ⟨hclosed,
      DifferentialGeometry.Geometry.closed_nonnegative_sectional_classification W g' hclosed hsec⟩

theorem finite_scales_disj_of_raw_or_aux_nonneg {K : ℕ} {A : ℝ → ℝ} {w₀ : ℝ}
    (hDI : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
      (g : SmoothRiemannianMetric W.model W.Carrier),
      (∀ p, Curvature.CurvatureRadius.curvatureRadius g p ≠ ⊤) → Collapse.closedCollapseHypotheses W g K A w₀ →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            Comparison.SectionalBoundedBelow g' 0))
    (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier)
    (hfin : ∀ p, Curvature.CurvatureRadius.curvatureRadius g p ≠ ⊤) (hcol : Collapse.closedCollapseHypotheses W g K A w₀) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
      ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
        G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean :=
  (raw_or_closedGeometric_of_raw_or_aux_nonneg W (hDI W g hfin hcol)).imp id fun h => h.2

theorem closed_threshold_disj_of_finite_scales_disj {K : ℕ} {A : ℝ → ℝ} {w₀ : ℝ}
    (hfinite : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
      (g : SmoothRiemannianMetric W.model W.Carrier),
      (∀ p, Curvature.CurvatureRadius.curvatureRadius g p ≠ ⊤) → Collapse.closedCollapseHypotheses W g K A w₀ →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
            G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean)
    (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) (hcol : Collapse.closedCollapseHypotheses W g K A w₀) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
      ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
        G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean := by
  by_cases hsec : Comparison.SectionalBoundedBelow g 0
  · exact Or.inr
      (DifferentialGeometry.Geometry.closed_nonnegative_sectional_classification W g hcol.1 hsec)
  · exact hfinite W g (fun p hp => hsec ((Curvature.CurvatureRadius.curvatureRadius_eq_top_iff p).mp hp)) hcol

theorem exists_closed_graph_threshold_disj_of_finite_scales_disj {K : ℕ} {A : ℝ → ℝ}
    (hfinite : ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, Curvature.CurvatureRadius.curvatureRadius g p ≠ ⊤) → Collapse.closedCollapseHypotheses W g K A w₀ →
          Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
            ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
              G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        Collapse.closedCollapseHypotheses W g K A w₀ →
          Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
            ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
              G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean := by
  obtain ⟨w₀, hw₀, hwupper, hfin⟩ := hfinite
  exact ⟨w₀, hw₀, hwupper, fun W _ g hcol => closed_threshold_disj_of_finite_scales_disj hfin W g hcol⟩

theorem _root_.DifferentialGeometry.Geometry.Collapse.HyperbolicOrCollapsed.hyperbolicOrGraph_or_closedGeometric_disj
    {M : ConnectedClosedOrientedManifold.{u} 3} {g : SmoothRiemannianMetric (𝓡 3) M.Carrier}
    {D : TorusDecomposition M} {K : ℕ} {A : ℝ → ℝ} {w₀ : ℝ} {i : Fin D.components.count}
    (piece : Collapse.HyperbolicOrCollapsed g D K A w₀ i)
    (collapse : ∀ (V : CompactCarrier.{u}) [ConnectedSpace V.Carrier]
      (h : SmoothRiemannianMetric V.model V.Carrier),
      Collapse.staticCollapseHypotheses V h K A w₀ →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation V) ∨
          (V.model.boundary V.Carrier = ∅ ∧
            ∃ G : DifferentialGeometry.Geometry.GeometricStructure V.model V.Carrier,
              G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean)) :
    Nonempty (HyperbolicOrGraph D.carrier D.components i) ∨
      ((D.component i).model.boundary (D.component i).Carrier = ∅ ∧
        ∃ G : DifferentialGeometry.Geometry.GeometricStructure (D.component i).model (D.component i).Carrier,
          G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) := by
  have : ConnectedSpace (D.component i).Carrier := D.components.connected i
  cases piece with
  | hyperbolic geometry model_eq => exact Or.inl ⟨.hyperbolic geometry model_eq⟩
  | collapsed h _ hh =>
    exact (collapse (D.component i) h hh).imp (fun ⟨G⟩ => ⟨.graph G⟩) id
  | nonnegative h _ hclosed hcurvature =>
    exact Or.inr ⟨hclosed, DifferentialGeometry.Geometry.closed_nonnegative_sectional_classification
      (D.component i) h hclosed hcurvature⟩

theorem geometrizes_of_closedGeometric_cut_piece (M : ConnectedClosedOrientedManifold.{u} 3)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (hclosed : (D.component i).model.boundary (D.component i).Carrier = ∅)
    (G : DifferentialGeometry.Geometry.GeometricStructure (D.component i).model (D.component i).Carrier)
    (hG : G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) :
    Geometrizes M := by
  obtain ⟨e, -⟩ := Collapse.exists_diffeomorph_of_closed_cut_component M D i hclosed
  have hmodel : (G.pullback e.symm).model = G.model := rfl
  rcases hG with hG | hG | hG
  · exact Geometrization.Thurston.geometrizes_of_sphericalStructure M (G.pullback e.symm) (hmodel.trans hG)
  · exact Geometrization.Thurston.geometrizes_of_sphericalProductStructure
      DifferentialGeometry.Geometry.Thurston.sphericalProductStandardConnectedSum
      M (G.pullback e.symm) (hmodel.trans hG)
  · exact Thurston.geometrizes_of_euclideanStructure Geometrization.Thurston.flatStructurePrime M (G.pullback e.symm)
      (hmodel.trans hG)

theorem geometrizes_of_hyperbolicOrGraph_or_closedGeometric
    (M : ConnectedClosedOrientedManifold.{u} 3) (D : TorusDecomposition M)
    (incompressible : D.reconstructionAtlas.Incompressible D.reconstruction)
    (pieces : ∀ i : Fin D.components.count,
      Nonempty (HyperbolicOrGraph D.carrier D.components i) ∨
        ((D.component i).model.boundary (D.component i).Carrier = ∅ ∧
          ∃ G : DifferentialGeometry.Geometry.GeometricStructure (D.component i).model (D.component i).Carrier,
            G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean)) :
    Geometrizes M := by
  by_cases hgeom : ∃ i : Fin D.components.count,
      (D.component i).model.boundary (D.component i).Carrier = ∅ ∧
        ∃ G : DifferentialGeometry.Geometry.GeometricStructure (D.component i).model (D.component i).Carrier,
          G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean
  · obtain ⟨i, hclosed, G, hG⟩ := hgeom
    exact geometrizes_of_closedGeometric_cut_piece M D i hclosed G hG
  · have hraw : ∀ i : Fin D.components.count,
        Nonempty (HyperbolicOrGraph D.carrier D.components i) := fun i =>
      (pieces i).resolve_right fun h => hgeom ⟨i, h⟩
    exact Geometrization.GraphManifold.geometrizes_of_hyperbolicOrGraph M D incompressible fun i => Classical.choice (hraw i)

theorem geometrizes_of_hyperbolicOrCollapsed_disj
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (K : ℕ) (A : ℝ → ℝ) (w₀ : ℝ)
    (collapse : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
      (h : SmoothRiemannianMetric W.model W.Carrier),
      Collapse.staticCollapseHypotheses W h K A w₀ →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧
            ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
              G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean))
    (incompressible : D.reconstructionAtlas.Incompressible D.reconstruction)
    (pieces : (i : Fin D.components.count) → Collapse.HyperbolicOrCollapsed g D K A w₀ i) :
    Geometrizes M :=
  geometrizes_of_hyperbolicOrGraph_or_closedGeometric M D incompressible fun i =>
    (pieces i).hyperbolicOrGraph_or_closedGeometric_disj collapse

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
