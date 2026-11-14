module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeFaces
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryFrontierSlimCut
public import DifferentialGeometry.Geometry.Collapse.BoundaryRemovalApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageFaceDisjoint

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

attribute [local instance] interiorCharted interiorManifold

attribute [local instance] DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc
  DifferentialGeometry.Topology.Handle.closedCellIsManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

section EdgeFaces

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
  {dec : BoundaryDecompositionSourceBufferedFive C.toChain} {zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec}
  (P : BoundaryStageGeometryOfBufferedDecomposition zc) (R : CutRows P.stageGeometry P.cut)

include C in
theorem edge_faces_rows {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (cov : CutCoverFacts P.stageGeometry P.cut)
    (horizontal : R.edge.EdgeEnd → R.slimPieces.ResidualFace)
    (horizontal_disk : ∀ e, R.edge.disk e.1 ⊆ R.slimPieces.residualSet (horizontal e))
    (hfr : frontier P.cut.M₂ = R.slimPieces.residualBoundary)
    (hdisj : ∀ {Fl Fl' : R.slimPieces.ResidualFace}, Fl ≠ Fl' →
      Disjoint (R.slimPieces.residualSet Fl) (R.slimPieces.residualSet Fl'))
    (Fl : R.slimPieces.ResidualFace) :
    P.cut.edgeSet ∩ R.slimPieces.residualSet Fl =
      ⋃ (e : R.edge.EdgeEnd) (_ : horizontal e = Fl), R.edge.disk e.1 :=
  R.edge_inter_residualSet horizontal horizontal_disk hfr
    (C.edgeSet_frontier_subset_disks P R hrd hrd4 hrdc hprem hθ cov) hdisj Fl

include C in
theorem horizontalDisks_eq {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (cov : CutCoverFacts P.stageGeometry P.cut) :
    R.edge.horizontalDisks = dec.slim.horizontalFace := by
  have hM2 : P.cut.M₂ = dec.slim.M₂ := (C.cut_M₂_M₃_eq P).1
  ext x
  constructor
  · intro hx
    obtain ⟨e, hxe⟩ := mem_iUnion.1 hx
    have hfrx := C.disk_subset_frontier_M₂ P R hrd hrd4 hrdc hprem hθ cov e hxe
    obtain ⟨z, ⟨-, hz2⟩, rfl⟩ := hxe
    exact ⟨hM2 ▸ hfrx, C.mem_source_one_of_edge P R z hz2⟩
  · rintro ⟨hxfr, hx1⟩
    have hxM : x ∈ dec.slim.M₂ := (isClosed_sdiff_relInterior C.toChain.isClosed_M₁
      dec.slim.piece).frontier_subset hxfr
    have hxE : x ∈ P.cut.edgeSet := by
      rw [C.cut_edgeSet_eq P]
      exact ⟨hxM, hx1⟩
    exact mem_iUnion.2 (C.edgeSet_frontier_subset_disks P R hrd hrd4 hrdc hprem hθ cov x
      ⟨hxE, hM2 ▸ hxfr⟩)

include C in
theorem region_boundary_rows (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (cov : CutCoverFacts P.stageGeometry P.cut)
    (hfr : frontier P.cut.M₂ = R.slimPieces.residualBoundary) :
    P.cut.M₃ ∩ R.slimPieces.residualBoundary =
      R.slimPieces.residualBoundary \ Topology.relInterior R.slimPieces.residualBoundary R.edge.horizontalDisks := by
  rw [← hfr, C.horizontalDisks_eq P R hrd hrd4 hrdc hprem hθ cov,
    (C.cut_M₂_M₃_eq P).2, (C.cut_M₂_M₃_eq P).1]
  exact geom.pieces.2.2.2.2.2.1

include C in
theorem exists_faces (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (cov : CutCoverFacts P.stageGeometry P.cut)
    (hfree : ∀ e : R.slimPieces.NewEnd, ∀ x ∈ R.slimPieces.endSet e.1,
      x ∉ frontier (zeroCuspComplement P.stageGeometry.zero P.stageGeometry.cusp))
    (hend : ∀ x ∈ P.cut.slimSet ∩ frontier (zeroCuspComplement P.stageGeometry.zero P.stageGeometry.cusp),
      ∃ e F', R.slimPieces.endKind e = some F' ∧ x ∈ R.slimPieces.endSet e) :
    Nonempty (JunctionFaceFacts P.stageGeometry P.cut R) := by
  have hfr := C.frontier_M₂_rows P R geom cov hfree hend
  have hslim := C.slimSet_inter_regionAfterSlim_eq_iUnion_endSet P R geom cov hfree
  have hNew : ∀ e : R.slimPieces.NewEnd, R.slimPieces.endSet e.1 ⊆ P.cut.M₂ := by
    intro e x hx
    have : x ∈ P.cut.slimSet ∩ P.cut.M₂ := hslim ▸ mem_iUnion.2 ⟨e, hx⟩
    exact this.2
  have hdisj : ∀ {Fl Fl' : R.slimPieces.ResidualFace}, Fl ≠ Fl' →
      Disjoint (R.slimPieces.residualSet Fl) (R.slimPieces.residualSet Fl') :=
    fun hne => C.residualSet_disjoint_rows P R geom cov hNew hne
  obtain ⟨horizontal, hh⟩ := C.exists_horizontal P R hrd hrd4 hrdc hprem hθ cov hfr hdisj
  exact ⟨{ horizontal := horizontal
           horizontal_disk := hh
           edge_faces := C.edge_faces_rows P R hrd hrd4 hrdc hprem hθ cov horizontal hh hfr
             hdisj
           frontier_M2 := hfr
           region_boundary := C.region_boundary_rows P R geom hrd hrd4 hrdc hprem hθ cov hfr
           slim_M2 := hslim
           shared_removed := C.shared_removed_rows P R geom }⟩

end BoundaryStageChainWithBounds

end EdgeFaces

end DifferentialGeometry.Geometry.Collapse
