module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspBaseEquation
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCutCover
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CuspFaceModels
public import DifferentialGeometry.Topology.RelativeInterior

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

theorem relInt_slimPiece_of_faces {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {Xs A : Set X} (hXs : IsOpen Xs) {Bs K D : Set Y}
    (hmap : ∀ y ∈ Xs, f y ∈ Bs) (hD : Xs ∩ f ⁻¹' D = A ∩ Xs) {x : X} (hx : x ∈ Xs)
    (hxA : x ∈ A)
    (hfx : f x ∈ Subtype.val '' interior (Subtype.val ⁻¹' K : Set Bs)) :
    x ∈ Topology.relInterior A (Xs ∩ f ⁻¹' (K ∩ D)) := by
  obtain ⟨q, hq, hqx⟩ := hfx
  obtain ⟨t, hts, hto, hqt⟩ := mem_interior.1 hq
  obtain ⟨U, hU, hUt⟩ := isOpen_induced_iff.1 hto
  have hqU : q.val ∈ U := (congrArg (fun s : Set Bs => q ∈ s) hUt).mpr hqt
  refine mem_relInt_iff_exists_open.2
    ⟨hxA, Xs ∩ f ⁻¹' U, hXs.inter (hU.preimage hf),
      ⟨hx, (congrArg (fun z : Y => z ∈ U) hqx).mp hqU⟩, ?_⟩
  intro y hy
  have hyT : (⟨f y, hmap y hy.1.1⟩ : Bs) ∈ t := hUt ▸ hy.1.2
  have hyD : y ∈ Xs ∩ f ⁻¹' D := hD.symm ▸ (show y ∈ A ∩ Xs from ⟨hy.2, hy.1.1⟩)
  exact ⟨hy.1.1, hts hyT, hyD.2⟩

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

section Removal

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
  {dec : BoundaryDecompositionSourceBufferedFive C.toChain} {zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec}

include C in
theorem frontier_slim_relInt (zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec) {x : W.Carrier}
    (hxf : x ∈ frontier C.toChain.zeroDomainCuspCoreInteriorComplement) (hxs : x ∈ dec.slim.piece) :
    x ∈ Topology.relInterior C.toChain.zeroDomainCuspCoreInteriorComplement dec.slim.piece := by
  have hM1c : IsClosed C.toChain.zeroDomainCuspCoreInteriorComplement :=
    (C.zeroCuspComplement_eq zc) ▸ DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.isClosed_zeroCuspComplement zc.zero zc.cusp
  have hxX : x ∈ dec.bases.source 2 := hxs.1
  have hfx := dec.slim.faces_subset ⟨x, ⟨hxf, hxX⟩, rfl⟩
  exact relInt_slimPiece_of_faces (f := C.toChain.stageMap 2)
    (C.contMDiff_stageMap 2).continuous (dec.bases.isOpen_source 2 (by decide))
    (fun y hy => (dec.bases.image_eq 2) ▸ ⟨y, hy, rfl⟩)
    (dec.zero.slimSource_inter_preimage) hxX (hM1c.frontier_subset hxf) hfx

include C in
theorem neighbourSet_inter_slimSet_subset_relInt (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (P : BoundaryStageGeometryOfBufferedDecomposition zc) :
    ∀ F : NeighbourFace P.stageGeometry.zero P.stageGeometry.cusp,
      neighbourSet F ∩ P.cut.slimSet ⊆
        Topology.relInterior (zeroCuspComplement P.stageGeometry.zero P.stageGeometry.cusp) P.cut.slimSet := by
  intro F x ⟨hxF, hxs⟩
  have hM1 : zeroCuspComplement P.stageGeometry.zero P.stageGeometry.cusp = C.toChain.zeroDomainCuspCoreInteriorComplement :=
    C.zeroCuspComplement_eq zc
  have hS : P.cut.slimSet = dec.slim.piece := C.cut_slimSet_eq P
  refine (congrArg₂ Topology.relInterior hM1 hS).symm ▸
    C.frontier_slim_relInt zc ?_ (hS ▸ hxs)
  rw [geom.frontierM₁]
  rcases F with ⟨i, Fm⟩ | ⟨b, Fb⟩
  · obtain ⟨σ, hσ⟩ := zc.zero_link
    obtain ⟨p, hp, rfl⟩ := hxF
    have hb : (zc.zero.piece i).map p ∈ pieceBoundary (zc.zero.piece i) := by
      refine ⟨p, ?_, rfl⟩
      obtain ⟨y, -, hm⟩ := Fm.2
      rw [hm] at hp
      exact connectedComponentIn_subset _ _ hp
    rw [zc.zero.boundary_eq i, mem_ofPred_eq] at hb
    refine Or.inl (mem_iUnion.2 ⟨σ i, ?_⟩)
    rw [dec.zero.face_eq (σ i), mem_ofPred_eq, ← (hσ i).2]
    exact hb
  · refine Or.inr (mem_iUnion.2 ⟨b, ?_⟩)
    have hfr : neighbourSet (cuspFrontFace zc.zero zc.cusp b) = cuspFront zc.cusp b :=
      neighbourSet_cuspFrontFace zc.zero zc.cusp b
    obtain ⟨Fm, hFm⟩ := Fb
    subst hFm
    have hx' : x ∈ neighbourSet (cuspFrontFace zc.zero zc.cusp b) := hxF
    rw [hfr] at hx'
    exact ((zc.cusp_link b).2.1) ▸ hx'

end BoundaryStageChainWithBounds

end Removal

end DifferentialGeometry.Geometry.Collapse
