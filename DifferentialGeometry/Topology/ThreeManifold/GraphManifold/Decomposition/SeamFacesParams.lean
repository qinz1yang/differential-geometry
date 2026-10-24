import DifferentialGeometry.Topology.Manifold.ImmersionCriterionInteriorTarget
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.BoundaryFaceEmbedding

set_option autoImplicit false

noncomputable section

open Set Function Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance boundaryNonempty_GSF : Nonempty (HasSmoothBoundary.boundaryH (𝓡∂ 3)) :=
  show Nonempty (EuclideanSpace ℝ (Fin 2)) from inferInstance

local instance boundaryCharts_GSF {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] :
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) (BoundaryManifold (𝓡∂ 3) M) :=
  BoundaryManifold.chartedSpace (I := 𝓡∂ 3)

local instance boundarySmooth_GSF {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] :
    IsManifold (𝓡 2) ∞ (BoundaryManifold (𝓡∂ 3) M) :=
  BoundaryManifold.isManifold (I := 𝓡∂ 3)

theorem isSmoothEmbedding_of_interior (W : CompactCarrier.{u}) {ES HS : Type*}
    [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES] [Nontrivial ES]
    [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} [IS.Boundaryless] {S : Type*}
    [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S] {g : S → W.Carrier}
    (hg : ContMDiff IS W.model ∞ g) (hemb : IsEmbedding g)
    (hmf : ∀ z, Injective (mfderiv IS W.model g z)) (hint : ∀ z, g z ∈ W.interior) :
    IsSmoothEmbedding IS W.model ∞ g :=
  DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_injective_mfderiv_of_interior
    (by simp) hg hemb hmf hint

theorem isSmoothEmbedding_piece_comp {W : CompactCarrier.{u}} (P : PieceEmbedding W)
    {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
    [Nontrivial ES] [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} [IS.Boundaryless]
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S] [CompactSpace S]
    {ζ : S → P.Piece} (hζ : IsSmoothEmbedding IS (𝓡∂ 3) ∞ ζ)
    (hint : ∀ z, P.map (ζ z) ∈ W.interior) :
    IsSmoothEmbedding IS W.model ∞ (P.map ∘ ζ) :=
  DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_piece_comp P hζ hint

theorem isSmoothEmbedding_coe_of_boundary_opens
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] (U : TopologicalSpace.Opens (BoundaryManifold (𝓡∂ 3) M))
    [Nonempty U] :
    IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (fun x : U => ((x : BoundaryManifold (𝓡∂ 3) M) : M)) :=
  DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_boundary_opens U

section BoundaryFace

variable {W : CompactCarrier.{u}} (P : PieceEmbedding W) (m : ModelBoundaryFace P)

def boundaryFaceSet : Set (BoundaryManifold (𝓡∂ 3) P.Piece) :=
  {p | (p : P.Piece) ∈ m.1}

theorem boundaryFaceSet_eq :
    ∃ y : BoundaryManifold (𝓡∂ 3) P.Piece, boundaryFaceSet P m = connectedComponent y := by
  obtain ⟨x, hx, hm⟩ := m.2
  refine ⟨⟨x, hx⟩, ?_⟩
  ext p
  change (p : P.Piece) ∈ m.1 ↔ _
  rw [hm, connectedComponentIn_eq_image hx]
  constructor
  · rintro ⟨q, hq, hqp⟩
    have : q = p := Subtype.ext hqp
    rw [← this]
    exact hq
  · intro hp
    exact ⟨p, hp, rfl⟩

theorem isOpen_boundaryFaceSet : IsOpen (boundaryFaceSet P m) := by
  have _ : LocallyConnectedSpace (BoundaryManifold (𝓡∂ 3) P.Piece) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  obtain ⟨y, hy⟩ := boundaryFaceSet_eq P m
  rw [hy]
  exact isOpen_connectedComponent

theorem isClosed_boundaryFaceSet : IsClosed (boundaryFaceSet P m) := by
  obtain ⟨y, hy⟩ := boundaryFaceSet_eq P m
  rw [hy]
  exact isClosed_connectedComponent

def boundaryFaceOpens : TopologicalSpace.Opens (BoundaryManifold (𝓡∂ 3) P.Piece) :=
  ⟨boundaryFaceSet P m, isOpen_boundaryFaceSet P m⟩

def boundaryFaceIncl : boundaryFaceOpens P m → P.Piece :=
  fun x => ((x : BoundaryManifold (𝓡∂ 3) P.Piece) : P.Piece)

instance nonempty_boundaryFaceOpens : Nonempty (boundaryFaceOpens P m) := by
  obtain ⟨x, hx, hm⟩ := m.2
  refine ⟨⟨⟨x, hx⟩, ?_⟩⟩
  change x ∈ m.1
  rw [hm]
  exact mem_connectedComponentIn hx

instance compactSpace_boundaryManifold : CompactSpace (BoundaryManifold (𝓡∂ 3) P.Piece) :=
  (isClosedEmbedding_boundaryInclusion (I := 𝓡∂ 3) (M := P.Piece)).compactSpace

instance compactSpace_boundaryFaceOpens : CompactSpace (boundaryFaceOpens P m) :=
  isCompact_iff_compactSpace.mp (isClosed_boundaryFaceSet P m).isCompact

theorem isSmoothEmbedding_boundaryFaceIncl :
    IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (boundaryFaceIncl P m) :=
  isSmoothEmbedding_coe_of_boundary_opens (boundaryFaceOpens P m)

theorem range_boundaryFaceIncl : range (boundaryFaceIncl P m) = m.1 := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact x.2
  · intro hq
    exact ⟨⟨⟨q, m.subset hq⟩, hq⟩, rfl⟩

end BoundaryFace

theorem exists_sideParam {W : CompactCarrier.{u}} (P : PieceEmbedding W)
    (m : ModelBoundaryFace P) {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {param : S → W.Carrier} (hparam : IsSmoothEmbedding (𝓡 2) W.model ∞ param)
    (hrange : range param = P.map '' m.1) (hint : range param ⊆ W.interior) :
    ∃ ψ : S → P.Piece, IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ ψ ∧ range ψ = m.1 ∧
      ∀ z, P.map (ψ z) = param z := by
  exact DifferentialGeometry.Topology.Manifold.exists_smoothEmbedding_factor_of_range_eq P m hparam hrange hint

def torusModelLinearEquiv :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

def torusModelHomeomorph :
    ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  torusModelLinearEquiv.toHomeomorph

theorem torusModelHomeomorph_compat
    (y : ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) :
    (𝓡 2) (torusModelHomeomorph y) = torusModelLinearEquiv (torusModel y) :=
  rfl

theorem exists_sideParam_torus {W : CompactCarrier.{u}} (P : PieceEmbedding W)
    (m : ModelBoundaryFace P) {param : Torus → W.Carrier}
    (hparam : IsSmoothEmbedding torusModel W.model ∞ param)
    (hrange : range param = P.map '' m.1) (hint : range param ⊆ W.interior) :
    ∃ ψ : Torus → P.Piece, IsSmoothEmbedding torusModel (𝓡∂ 3) ∞ ψ ∧ range ψ = m.1 ∧
      ∀ t, P.map (ψ t) = param t := by
  let _ := DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph (M := Torus)
    torusModelHomeomorph
  have _ : IsManifold (𝓡 2) ∞ Torus :=
    DifferentialGeometry.Manifold.isManifold_transHomeomorph torusModel (𝓡 2)
      torusModelHomeomorph torusModelLinearEquiv torusModelHomeomorph_compat
  have hparam' : IsSmoothEmbedding (𝓡 2) W.model ∞ param :=
    (DifferentialGeometry.Manifold.isSmoothEmbedding_chartedSpaceTransHomeomorph_source_iff
      torusModel (𝓡 2) torusModelHomeomorph torusModelLinearEquiv
      torusModelHomeomorph_compat W.model).mpr hparam
  obtain ⟨ψ, hψ, hψr, hψm⟩ := exists_sideParam P m hparam' hrange hint
  refine ⟨ψ, ?_, hψr, hψm⟩
  exact (DifferentialGeometry.Manifold.isSmoothEmbedding_chartedSpaceTransHomeomorph_source_iff
    torusModel (𝓡 2) torusModelHomeomorph torusModelLinearEquiv
    torusModelHomeomorph_compat (𝓡∂ 3)).mp hψ

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
