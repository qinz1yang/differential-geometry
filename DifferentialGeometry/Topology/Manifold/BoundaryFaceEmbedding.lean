module

public import DifferentialGeometry.Geometry.Boundary.Model.NonemptyBoundaryH
public import DifferentialGeometry.Topology.Manifold.ImmersionCriterionInteriorTarget
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base
public import DifferentialGeometry.Topology.Embedding.Diffeomorph
public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryAnnulusEmbedding

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
open DifferentialGeometry.Geometry.Boundary.Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.Manifold

local instance boundaryManifoldChartedSpace {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] :
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) (BoundaryManifold (𝓡∂ 3) M) :=
  BoundaryManifold.chartedSpace (I := 𝓡∂ 3)

local instance boundaryManifold_isManifold {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] :
    IsManifold (𝓡 2) ∞ (BoundaryManifold (𝓡∂ 3) M) :=
  BoundaryManifold.isManifold (I := 𝓡∂ 3)

theorem isSmoothEmbedding_piece_comp {W : CompactCarrier.{u}} (P : PieceEmbedding W)
    {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
    [Nontrivial ES] [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} [IS.Boundaryless]
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    {ζ : S → P.Piece} (hζ : IsSmoothEmbedding IS (𝓡∂ 3) ∞ ζ)
    (hint : ∀ z, P.map (ζ z) ∈ W.interior) :
    IsSmoothEmbedding IS W.model ∞ (P.map ∘ ζ) := by
  refine DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_injective_mfderiv_of_interior
    (by simp) (P.smooth.comp hζ.contMDiff)
    (P.isClosedEmbedding_map.isEmbedding.comp hζ.isEmbedding) (fun z => ?_) hint
  rw [mfderiv_comp z (P.mdifferentiable_map (ζ z)) (hζ.contMDiff.mdifferentiableAt (by simp))]
  exact (P.mfderiv_bijective (ζ z)).injective.comp (hζ.isImmersion.mfderiv_injective (by simp) z)

theorem isSmoothEmbedding_boundary_opens {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (U : TopologicalSpace.Opens (BoundaryManifold (𝓡∂ 3) M)) [Nonempty U] :
    IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞
      (fun x : U => ((x : BoundaryManifold (𝓡∂ 3) M) : M)) := by
  classical
  let F : OpenPartialHomeomorph U (BoundaryManifold (𝓡∂ 3) M) :=
    U.openPartialHomeomorphSubtypeCoe inferInstance
  have hFs : F.source = univ := rfl
  have hF : ContMDiffOn (𝓡 2) (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) ∞ F univ :=
    contMDiff_subtype_val.contMDiffOn
  have hFi : ContMDiffOn (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) (𝓡 2) ∞ F.symm F.target := by
    intro y hy
    have hyU : y ∈ U := by
      have h := hy
      rwa [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target] at h
    have hfun : (fun z : U => F.symm z) = id := by
      funext z
      exact F.left_inv (mem_univ z)
    have h1 : ContMDiffAt (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) (𝓡 2) ∞
        (fun z : U => F.symm z) ⟨y, hyU⟩ := by
      rw [hfun]
      exact contMDiffAt_id
    exact (contMDiffAt_subtype_iff.mp h1).contMDiffWithinAt
  refine ⟨?_, IsEmbedding.subtypeVal.comp (F.isOpenEmbedding hFs).isEmbedding⟩
  apply IsImmersionOfComplement.isImmersion (F := ℝ)
  intro x
  set y := F x with hydef
  let b := chartAt (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryH (I := 𝓡∂ 3)) y
  have hb : b ∈ IsManifold.maximalAtlas (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) ∞
      (BoundaryManifold (𝓡∂ 3) M) := IsManifold.chart_mem_maximalAtlas y
  have hbeq : b = BoundaryManifold.boundaryChart (I := 𝓡∂ 3) y :=
    BoundaryManifold.defaultBoundaryChart_eq_boundaryChart (I := 𝓡∂ 3) y
  let ψ := chartAt (EuclideanHalfSpace 3) (y : M)
  let α : OpenPartialHomeomorph U (EuclideanSpace ℝ (Fin 2)) := F.trans b
  have hαs : α.source = F.source ∩ F ⁻¹' b.source := OpenPartialHomeomorph.trans_source F b
  have hαt : α.target = b.target ∩ b.symm ⁻¹' F.target := OpenPartialHomeomorph.trans_target F b
  have hxα : x ∈ α.source := by
    rw [hαs]
    exact ⟨hFs ▸ mem_univ x, mem_chart_source _ y⟩
  have hbsm : ContMDiffOn (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryI (I := 𝓡∂ 3))
      (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) ∞ b b.source :=
    contMDiffOn_of_mem_maximalAtlas hb
  have hbsi : ContMDiffOn (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryI (I := 𝓡∂ 3))
      (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) ∞ b.symm b.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hb
  have hαmax : α ∈ IsManifold.maximalAtlas (𝓡 2) ∞ U := by
    refine DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn α ?_ ?_
    · rw [hαs]
      exact hbsm.comp (hF.mono (subset_univ _)) fun z hz => hz.2
    · rw [hαt]
      exact hFi.comp (hbsi.mono inter_subset_left) fun u hu => hu.2
  have hψmax : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hsrcM : ∀ p : BoundaryManifold (𝓡∂ 3) M, p ∈ b.source → (p : M) ∈ ψ.source := by
    intro p hp
    rw [hbeq] at hp
    exact hp
  refine IsImmersionAtOfComplement.mk_of_charts (normalFirstEquiv 2) α ψ hxα
    (hsrcM y (mem_chart_source _ y)) hαmax hψmax (fun z hz => ?_) fun u hu => ?_
  · rw [hαs] at hz
    exact hsrcM _ hz.2
  · have hu' : u ∈ α.target := hu.2
    rw [hαt] at hu'
    obtain ⟨hwb, hwF⟩ := hu'
    have hFeq : F (α.symm u) = b.symm u := by
      change F (F.symm (b.symm u)) = _
      rw [F.right_inv hwF]
    have hmemψ : ((b.symm u : BoundaryManifold (𝓡∂ 3) M) : M) ∈ ψ.source :=
      hsrcM _ (b.map_target hwb)
    have hincl := BoundaryManifold.inclH_boundaryChart_apply (I := 𝓡∂ 3) y (b.symm u) hmemψ
    rw [← hbeq, b.right_inv hwb] at hincl
    change (𝓡∂ 3) (ψ ((F (α.symm u)) : M)) = normalFirstEquiv 2 (u, 0)
    rw [hFeq, ← hincl]
    exact PiecewiseLinear.inclEuclidean_three_eq_normalFirstEquiv u

theorem isOpen_boundaryFaceSet {W : CompactCarrier.{u}} (P : PieceEmbedding W)
    (m : ModelBoundaryFace P) :
    IsOpen {p : BoundaryManifold (𝓡∂ 3) P.Piece | (p : P.Piece) ∈ m.1} := by
  have : LocallyConnectedSpace (BoundaryManifold (𝓡∂ 3) P.Piece) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  obtain ⟨x, hx, hm⟩ := m.2
  have hset : {p : BoundaryManifold (𝓡∂ 3) P.Piece | (p : P.Piece) ∈ m.1} =
      connectedComponent ⟨x, hx⟩ := by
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
  rw [hset]
  exact isOpen_connectedComponent

theorem exists_smoothEmbedding_factor_of_range_eq {W : CompactCarrier.{u}} (P : PieceEmbedding W)
    (m : ModelBoundaryFace P) {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {param : S → W.Carrier} (hparam : IsSmoothEmbedding (𝓡 2) W.model ∞ param)
    (hrange : range param = P.map '' m.1) (hint : range param ⊆ W.interior) :
    ∃ ψ : S → P.Piece, IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ ψ ∧ range ψ = m.1 ∧
      ∀ z, P.map (ψ z) = param z := by
  let U : TopologicalSpace.Opens (BoundaryManifold (𝓡∂ 3) P.Piece) :=
    ⟨{p | (p : P.Piece) ∈ m.1}, isOpen_boundaryFaceSet P m⟩
  have hUne : Nonempty U := by
    obtain ⟨x, hx, hm⟩ := m.2
    exact ⟨⟨⟨x, hx⟩, by
      change x ∈ m.1
      rw [hm]
      exact mem_connectedComponentIn hx⟩⟩
  let incl : U → P.Piece := fun x => ((x : BoundaryManifold (𝓡∂ 3) P.Piece) : P.Piece)
  have hincl : IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ incl :=
    isSmoothEmbedding_boundary_opens U
  have hrangeIncl : range incl = m.1 := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      exact x.2
    · intro hq
      exact ⟨⟨⟨q, m.subset hq⟩, hq⟩, rfl⟩
  have hmap : IsSmoothEmbedding (𝓡 2) W.model ∞ (P.map ∘ incl) := by
    refine _root_.DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_piece_comp P hincl fun x => ?_
    have hx : P.map (incl x) ∈ P.map '' m.1 := ⟨incl x, x.2, rfl⟩
    rw [← hrange] at hx
    exact hint hx
  have hr : range param = range (P.map ∘ incl) := by
    rw [hrange, range_comp, hrangeIncl]
  let D := hparam.diffeomorphOfRangeEq hmap hr
  refine ⟨incl ∘ D, hincl.comp_diffeomorph D, ?_, fun z => hparam.comp_diffeomorphOfRangeEq hmap hr z⟩
  have hD : Set.range (D : S → U) = Set.univ := Set.range_eq_univ.mpr D.surjective
  rw [range_comp, hD, image_univ, hrangeIncl]

end DifferentialGeometry.Topology.Manifold
