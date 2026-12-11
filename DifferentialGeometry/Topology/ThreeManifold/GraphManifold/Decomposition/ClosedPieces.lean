module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CertificateApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ClosedModelApplications
public import DifferentialGeometry.Topology.Manifold.SmoothApproximation.Boundary.InverseSmooth
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TorusBundleRawApplications
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Sectional

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace PieceEmbedding

variable {W : CompactCarrier.{u}} (P : PieceEmbedding W)

theorem isInteriorPoint_map {q : P.Piece} (hq : (𝓡∂ 3).IsInteriorPoint q) :
    W.model.IsInteriorPoint (P.map q) :=
  (P.smooth.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
    (P.mfderiv_bijective q).2 hq

theorem isInteriorPoint_of_boundary_eq_empty (h : (𝓡∂ 3).boundary P.Piece = ∅) (q : P.Piece) :
    (𝓡∂ 3).IsInteriorPoint q := by
  rcases (𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint q with hq | hq
  · exact hq
  · have hb : q ∈ (𝓡∂ 3).boundary P.Piece := hq
    rw [h] at hb
    exact hb.elim

theorem isOpen_range_of_boundary_eq_empty (h : (𝓡∂ 3).boundary P.Piece = ∅) :
    IsOpen (range P.map) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨q, rfl⟩
  have hq := P.isInteriorPoint_of_boundary_eq_empty h q
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := rfl
  have hn := DifferentialGeometry.Topology.Manifold.image_mem_nhds_of_mfderiv_injective P.smooth hq (P.isInteriorPoint_map hq)
    (P.mfderiv_bijective q).1 hdim Filter.univ_mem
  rwa [image_univ] at hn

theorem range_eq_univ_of_boundary_eq_empty [ConnectedSpace W.Carrier]
    (h : (𝓡∂ 3).boundary P.Piece = ∅) : range P.map = univ :=
  (IsClopen.eq_univ ⟨P.isClosed_range, P.isOpen_range_of_boundary_eq_empty h⟩ P.range_nonempty)

theorem boundary_eq_empty_of_range_eq_univ (h : (𝓡∂ 3).boundary P.Piece = ∅)
    (hr : range P.map = univ) : W.model.boundary W.Carrier = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨q, rfl⟩ : x ∈ range P.map := hr ▸ mem_univ x
  exact (W.model.isInteriorPoint_iff_not_isBoundaryPoint _).1
    (P.isInteriorPoint_map (P.isInteriorPoint_of_boundary_eq_empty h q)) hx

theorem bijective_map_of_range_eq_univ (hr : range P.map = univ) : Bijective P.map :=
  ⟨P.injective, range_eq_univ.mp hr⟩

def homeomorphOfRangeEqUniv (hr : range P.map = univ) : P.Piece ≃ₜ W.Carrier :=
  P.continuous_map.homeoOfEquivCompactToT2 (f := Equiv.ofBijective P.map
    (P.bijective_map_of_range_eq_univ hr))

def diffeomorphOfRangeEqUniv (hr : range P.map = univ) :
    P.Piece ≃ₘ⟮𝓡∂ 3, W.model⟯ W.Carrier where
  toEquiv := Equiv.ofBijective P.map (P.bijective_map_of_range_eq_univ hr)
  contMDiff_toFun := P.smooth
  contMDiff_invFun := by
    rw [← contMDiffOn_univ]
    exact DifferentialGeometry.Topology.Manifold.SmoothApproximation.contMDiffOn_of_leftInverse_of_bijective_mfderiv isOpen_univ isOpen_univ
      P.smooth.contMDiffOn (mapsTo_univ _ _) (mapsTo_univ _ _)
      (fun y _ => (Equiv.ofBijective P.map (P.bijective_map_of_range_eq_univ hr)).apply_symm_apply y)
      (fun x _ => (Equiv.ofBijective P.map (P.bijective_map_of_range_eq_univ hr)).symm_apply_apply x)
      (P.homeomorphOfRangeEqUniv hr).symm.continuous.continuousOn
      (fun x _ => P.mfderiv_bijective x)

@[simp]
theorem diffeomorphOfRangeEqUniv_apply (hr : range P.map = univ) (q : P.Piece) :
    P.diffeomorphOfRangeEqUniv hr q = P.map q :=
  rfl

end PieceEmbedding

theorem ClosedZeroPiece.boundary_eq_empty_and_exists_nonneg {W : CompactCarrier.{u}}
    [ConnectedSpace W.Carrier] (C : ClosedZeroPiece W) :
    W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
      DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelow g' 0 := by
  have hr := C.piece.range_eq_univ_of_boundary_eq_empty C.boundary_empty
  refine ⟨C.boundary_eq_empty_of_range_eq_univ hr, ?_⟩
  let Φ : W.Carrier ≃ₘ⟮W.model, 𝓡 3⟯ C.Q.Carrier :=
    (C.piece.diffeomorphOfRangeEqUniv hr).symm.trans C.ident
  exact ⟨DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross C.metric Φ,
    DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.sectionalBoundedBelow_pullbackMetricCross C.metric Φ
      C.nonneg⟩

theorem exists_rawGraphPresentation_of_slimCircle {W : CompactCarrier.{u}}
    [ConnectedSpace W.Carrier] (P : PieceEmbedding W) (p : P.Piece → Circle)
    (hp : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ p) (hsub : ∀ q, Surjective (mfderiv (𝓡∂ 3) (𝓡 1) p q))
    (fib : SlimFibre P p) (hcl : (𝓡∂ 3).boundary P.Piece = ∅) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) := by
  have hr := P.range_eq_univ_of_boundary_eq_empty hcl
  have hfibre : (∃ f : Torus → P.toCarrier.Carrier,
      IsSmoothEmbedding torusModel P.toCarrier.model ∞ f ∧ range f = p ⁻¹' {1}) ∨
      ∃ f : ClosureSphere.{u} → P.toCarrier.Carrier,
        IsSmoothEmbedding (𝓡 2) P.toCarrier.model ∞ f ∧ range f = p ⁻¹' {1} := by
    cases fib with
    | sphere f hf hr' => exact Or.inr ⟨f, hf, hr'⟩
    | torus f hf hr' => exact Or.inl ⟨f, hf, hr'⟩
  obtain ⟨G⟩ := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.exists_rawGraphPresentation_of_circleBundle P.toCarrier hcl p hp hsub hfibre
  exact Geometrization.nonempty_rawGraphPresentation_of_carrierDiffeomorph G
    (P.diffeomorphOfRangeEqUniv hr)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
