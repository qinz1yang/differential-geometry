module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLandingExitsOfBufferedDecomposition
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.BoundaryExitsKernel

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

section Bridge

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

def BoundaryDecompositionSourceBufferedFive.exitsData (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut
    bder κ) (dec : BoundaryDecompositionSourceBufferedFive C) :
    BoundaryExitsData W (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      S.boundaryCollar.cusp.count S.ZeroIdx where
  q0 := C.stageMap 0
  q1 := C.stageMap 1
  q2 := C.stageMap 2
  src0 := dec.bases.source 0
  src1 := dec.bases.source 1
  src2 := dec.bases.source 2
  eParent := dec.bases.edgeParent
  base0 := dec.bases.base 0
  base1 := dec.bases.base 1
  height := C.heightRatio
  lvl := 4 * Δ
  Dset := dec.slim.K₃ ∩ dec.bases.slimBaseDomain
  slimPiece := dec.slim.piece
  edgePiece := dec.slim.edgePiece
  remainder := dec.slim.remainder
  M₁ := C.zeroDomainCuspCoreInteriorComplement
  M₂ := dec.slim.M₂
  zdom := C.actualZeroDomain
  zdef := dec.zero.defFn
  cuspCore := C.cuspCore
  cuspFront := C.cuspFront
  cuspFn := fun i x => chainBoundaryU C.E i x - 40 * chainBoundaryV C.E i x

def BoundaryLandingExitsOfBufferedDecomposition.toKernel {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
    {dec : BoundaryDecompositionSourceBufferedFive C} (X : BoundaryLandingExitsOfBufferedDecomposition C dec)
    (geom : BoundaryGeometricExportsSourceBufferedFive C dec) :
    BoundaryExitsKernel (dec.exitsData C) S.boundaryCollar.cusp.component where
  Et := X.zc.Et
  labels_eq := X.zc.labels
  zero := X.zc.zero
  zero_link := X.zc.zero_link
  cusp := X.zc.cusp
  cusp_link := X.zc.cusp_link
  slim := X.stages.slim
  edge := X.stages.edge
  circle := X.stages.circle
  ιslim := X.stages.ιslim
  ιedge := X.stages.ιedge
  ιcircle := X.stages.ιcircle
  slim_ident := X.stages.slim_ident
  edge_ident := X.stages.edge_ident
  circle_ident := X.stages.circle_ident
  edge_range := X.stages.edge_range
  circle_range := X.stages.circle_range
  edge_height := X.stages.edge_height
  edge_level := X.stages.edge_level
  cut := X.stages.cut
  cut_D₃ := X.stages.cut_D₃
  cut_C₂ := X.stages.cut_C₂
  cut_C₁ := X.stages.cut_C₁
  comp := X.stages.comp
  comp_eq := X.stages.comp_eq
  edgePiece_eq := X.stages.edgePiece_eq
  geometry := X.geometry
  src1_eq := dec.bases.parent.edgeParent_cut
  slimPiece_eq := rfl
  M₁_eq := rfl
  M₂_eq := rfl
  remainder_eq := rfl
  remainder_sat := geom.pieces.2.2.2.2.2.2.1

theorem BoundaryLandingExitsOfBufferedDecomposition.rows_link {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
    {dec : BoundaryDecompositionSourceBufferedFive C} (X : BoundaryLandingExitsOfBufferedDecomposition C dec)
    (geom : BoundaryGeometricExportsSourceBufferedFive C dec) :
    ∃ Rw : Rows W X.zc.Et,
      (∃ σ : Fin Rw.zero.count ≃ S.ZeroIdx, ∀ k,
        range (Rw.zero.piece k).map = C.actualZeroDomain (σ k) ∧
          Rw.zero.ratio k = dec.zero.defFn (σ k)) ∧
      (∀ i, range (Rw.cusp.piece i).map = C.cuspCore i ∧
        (range fun t => (Rw.cusp.piece i).map (Rw.cusp.product i (t, iccEnd true))) =
          C.cuspFront i ∧ ∀ x ∈ Rw.cusp.near i,
          Rw.cusp.cuspFn i x =
            chainBoundaryU C.E i x - 40 * chainBoundaryV C.E i x) ∧
      (Rw.slim.union = dec.slim.piece ∧
        ∃ σ : Fin Rw.slim.count ≃ Component (dec.slim.K₃ ∩ dec.bases.slimBaseDomain),
          ∀ j, range (Rw.slim.piece j).map = dec.bases.source 2 ∩ C.stageMap 2 ⁻¹' (σ j).1) ∧
      zeroCuspComplement Rw.zero Rw.cusp = C.zeroDomainCuspCoreInteriorComplement ∧ slimExcisedRegion Rw.slim = dec.slim.M₂ ∧
        edgeExcisedRegion Rw.slim Rw.edge = dec.slim.remainder := by
  obtain ⟨Rw, hz, hc, hs, -, -, h1, h2, h3⟩ := (X.toKernel geom).rows_link
  exact ⟨Rw, hz, hc, hs, h1, h2, h3⟩

end Bridge

end DifferentialGeometry.Geometry.Collapse
