module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainsExistence
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLandingExitsOfBufferedDecomposition
public import DifferentialGeometry.Geometry.Collapse.SlimZeroEndFace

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

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem cuspFront_eq_neighbourSet (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec) (i : Fin S.boundaryCollar.cusp.count) :
    ∃ F : NeighbourFace zc.zero zc.cusp, neighbourSet F = C.toChain.cuspFront i :=
  ⟨Sum.inr ⟨i, ⟨zc.cusp.internalModelFace i, rfl⟩⟩, by
    change (zc.cusp.piece i).map '' (zc.cusp.internalModelFace i).1 = _
    rw [zc.cusp.internalModelFace_eq i, ← (zc.cusp_link i).2.1, ← range_comp]
    rfl⟩

include C in
theorem zeroFace_neighbourFace (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec) (k : S.ZeroIdx) {s : Set W.Carrier}
    (hs : IsPreconnected s) (hne : s.Nonempty) (hk : s = C.toChain.actualZeroFace k) :
    ∃ F : NeighbourFace zc.zero zc.cusp, s = neighbourSet F := by
  obtain ⟨σ, hσ⟩ := zc.zero_link
  refine exists_zeroFace_of_preconnected74 (σ.symm k) hs hne ?_
  rw [hk, zc.zero.boundary_eq, dec.zero.face_eq]
  have h2 := (hσ (σ.symm k)).2
  rw [σ.apply_symm_apply] at h2
  rw [h2]

include C in
theorem exists_neighbourFace_of_face (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec) (hεr : εr < 1 / 2) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hy : y ∈ C.toChain.stageMap 2 '' (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2))
    (hs : IsPreconnected (dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {y})) :
    ∃ F : NeighbourFace zc.zero zc.cusp,
      dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {y} = neighbourSet F := by
  obtain ⟨p, ⟨hpf, hpX⟩, rfl⟩ := hy
  have hne : (dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {C.toChain.stageMap 2 p}).Nonempty :=
    ⟨p, hpX, rfl⟩
  rw [C.frontier_M₁ dec.zero hrd hrd4 hrdc hprem hθ] at hpf
  rcases hpf with hz | hc
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hz
    obtain ⟨y', -, hfib⟩ := C.zeroFace_eq_slimFibre_direct dec.fibres hεr k ⟨p, hk, hpX⟩
    have hpy : p ∈ dec.bases.fibre 2 y' := hfib ▸ hk
    have hy' : C.toChain.stageMap 2 p = y' := hpy.2
    have hfy : dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {C.toChain.stageMap 2 p} =
        C.toChain.actualZeroFace k := by
      rw [hfib, hy']
      rfl
    exact C.zeroFace_neighbourFace dec zc k hs hne hfy
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hc
    obtain ⟨y', -, hfib⟩ := C.cuspFront_eq_fibre_of_nonempty_inter_source dec.fibres hrd hrd4 hrdc hprem
      hθ i ⟨p, hi, hpX⟩
    have hpy : p ∈ dec.bases.fibre 2 y' := hfib ▸ hi
    have hy' : C.toChain.stageMap 2 p = y' := hpy.2
    have hfy : dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {C.toChain.stageMap 2 p} =
        C.toChain.cuspFront i := by
      rw [hfib, hy']
      rfl
    obtain ⟨F, hF⟩ := C.cuspFront_eq_neighbourSet dec zc i
    exact ⟨F, hfy.trans hF.symm⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
