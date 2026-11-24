module

public import DifferentialGeometry.Geometry.Collapse.BoundaryZeroDomainsOfSelectedCores
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspExit
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryGraphPresentationRows
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLandingExitsOfBufferedDecomposition
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DecompositionRows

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

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

theorem boundary_rows_of_decomposition74b_of_assembler
    {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ
      W g δn n B oM}
    {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
    {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
    (hJ1 : ∀ (E : BoundaryTori W S.boundaryCollar.cusp.count) (Ag : SmoothDecompositionGeometry W E)
      (Dc : CutChoice Ag), CutGeometry Ag Dc →
      ∃ Rw : Rows W E, RowsDecompositionLink Ag Dc Rw)
    (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ) (dec : BoundaryDecompositionSourceBufferedFive C)
    (geom : BoundaryGeometricExportsSourceBufferedFive C dec) (X : BoundaryLandingExitsOfBufferedDecomposition C dec) :
    ∃ Et : BoundaryTori W S.boundaryCollar.cusp.count,
      (∀ i, range (Et.torusMap i) = S.boundaryCollar.cusp.component i) ∧
      ∃ Rw : Rows W Et, BoundaryRowsLinkSourceBufferedFive C dec Et Rw := by
  obtain ⟨Rw, L⟩ := hJ1 X.zc.Et X.stages.stageGeometry X.stages.cut X.geometry
  refine ⟨X.zc.Et, X.zc.labels, Rw, ?_⟩
  have hz : ∃ σ : Fin Rw.zero.count ≃ S.ZeroIdx, ∀ k,
      range (Rw.zero.piece k).map = C.actualZeroDomain (σ k) ∧
        Rw.zero.ratio k = dec.zero.defFn (σ k) := by
    rw [L.zeroSlim.zero_eq]
    exact X.zc.zero_link
  have hc : ∀ i, range (Rw.cusp.piece i).map = C.cuspCore i ∧
      (range fun t => (Rw.cusp.piece i).map (Rw.cusp.product i (t, iccEnd true))) =
        C.cuspFront i ∧
      ∀ x ∈ Rw.cusp.near i,
        Rw.cusp.cuspFn i x = chainBoundaryU C.E i x - 40 * chainBoundaryV C.E i x := by
    rw [L.zeroSlim.cusp_eq]
    exact X.zc.cusp_link
  have hslim := slimLinkSrc_of_stage L.zeroSlim X.stages.slim_ident X.stages.cut_D₃
    X.stages.comp X.stages.comp_eq
  have hedge := edgeLinkSrc_of_stage L.edge X.stages.edge_ident X.stages.edge_height
    X.stages.edge_level X.stages.edge_range dec.bases.parent.edgeParent_cut X.stages.cut_C₂
    X.stages.edgePiece_eq
  have hsat : dec.slim.remainder =
      dec.bases.source 0 ∩ C.stageMap 0 ⁻¹' (C.stageMap 0 '' dec.slim.remainder) :=
    geom.pieces.2.2.2.2.2.2.1
  have hcircle := circleLinkSrc_of_stage L.circle X.stages.circle_ident
    X.stages.circle_range (remB := dec.slim.remainder) X.stages.cut_C₁
    (by rw [X.stages.cut_C₁]; exact hsat)
  have hM1 : zeroCuspComplement X.zc.zero X.zc.cusp = C.zeroDomainCuspCoreInteriorComplement := by
    obtain ⟨σ, hσ⟩ := X.zc.zero_link
    have h1 : (⋃ i, range (X.zc.zero.piece i).map) = ⋃ k, C.actualZeroDomain k := by
      rw [← σ.surjective.iUnion_comp (fun k => C.actualZeroDomain k)]
      exact iUnion_congr fun i => (hσ i).1
    have h2 : (⋃ b, range (X.zc.cusp.piece b).map) = C.cuspCores :=
      iUnion_congr fun b => (X.zc.cusp_link b).1
    unfold zeroCuspComplement BoundaryStageChain.zeroDomainCuspCoreInteriorComplement
    rw [h1, h2]
  have hS : X.stages.cut.slimSet = dec.slim.piece :=
    (stageSetSrc X.stages.slim_ident X.stages.cut.D₃).trans (by rw [X.stages.cut_D₃]; rfl)
  have hE : X.stages.cut.edgeSet = dec.slim.edgePiece :=
    (edgeSetSrc_of_stage X.stages.edge_ident X.stages.edge_height X.stages.edge_level).trans
      X.stages.edgePiece_eq.symm
  have hreg := regionsLinkSrc_of_stage L.regions hM1 hS hE (M₂c := dec.slim.M₂)
    (M₃c := dec.slim.remainder) rfl rfl
  exact ⟨hz, hc, hslim, hedge, hcircle, hreg.1, hreg.2.1, hreg.2.2.1⟩

theorem boundary_rows_of_decomposition74b_of_exits
    {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ
      W g δn n B oM}
    {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
    {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
    (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ) (dec : BoundaryDecompositionSourceBufferedFive C)
    (geom : BoundaryGeometricExportsSourceBufferedFive C dec) (X : BoundaryLandingExitsOfBufferedDecomposition C dec) :
    ∃ Et : BoundaryTori W S.boundaryCollar.cusp.count,
      (∀ i, range (Et.torusMap i) = S.boundaryCollar.cusp.component i) ∧
      ∃ Rw : Rows W Et, BoundaryRowsLinkSourceBufferedFive C dec Et Rw :=
  boundary_rows_of_decomposition74b_of_assembler
    (fun _ Ag Dc H => rows_of_smooth_stage_geometry74 Ag Dc H) C dec geom X

theorem boundary_graphPresentation_of_decomposition74b {S : BoundarySupply K A β
    βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM}
    {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
    {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
    (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ) (dec : BoundaryDecompositionSourceBufferedFive C)
    (geom : BoundaryGeometricExportsSourceBufferedFive C dec) (X : BoundaryLandingExitsOfBufferedDecomposition C dec) :
    ∃ Et : BoundaryTori W S.boundaryCollar.cusp.count,
      Nonempty {D : DecompositionCertificate W Et // D.RimProduct} ∧
        ∀ i, range (Et.torusMap i) = S.boundaryCollar.cusp.component i := by
  obtain ⟨Et, hEt, Rw, L⟩ := boundary_rows_of_decomposition74b_of_exits C dec geom X
  exact boundary_graphPresentation_of_rows S Rw hEt

end DifferentialGeometry.Geometry.Collapse

section RowsCertificateBody

set_option autoImplicit false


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

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

section Certificate

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

theorem boundary_strongCertificate_of_exits74b
    (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ) (dec : BoundaryDecompositionSourceBufferedFive C)
    (geom : BoundaryGeometricExportsSourceBufferedFive C dec) (X : BoundaryLandingExitsOfBufferedDecomposition C dec) :
    ∃ Et : BoundaryTori W S.boundaryCollar.cusp.count,
      (∀ i, range (Et.torusMap i) = S.boundaryCollar.cusp.component i) ∧
      ∃ Rw : Rows W Et, BoundaryRowsLinkSourceBufferedFive C dec Et Rw ∧
        Nonempty (StrongCertificate W Et) := by
  obtain ⟨Et, hEt, Rw, L⟩ := boundary_rows_of_decomposition74b_of_exits C dec geom X
  exact ⟨Et, hEt, Rw, L, exists_strongCertificate_of_rows Rw⟩

end Certificate

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem exists_zeroCuspExit_of_selectedSmoothCores (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (Q : ∀ k : S.ZeroIdx,
      SelectedSmoothCore.{0, 0} {q : W.pieceInterior ⊤ | S.zeroRadial k q ≤ 2 / 5})
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) : Nonempty (BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec) := by
  obtain ⟨zero, σ, hz⟩ := dec.zero.exists_zeroDomains Q
  obtain ⟨Et, cc, hEt, hcc⟩ := C.exists_cuspExit hrd hrd4 hrdc hprem hθ
  exact ⟨⟨Et, hEt, zero, ⟨σ, fun k => ⟨(hz k).1, (hz k).2.1⟩⟩, cc, hcc⟩⟩

theorem boundary_rows_of_smoothDecomposition
    (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (Q : ∀ k : S.ZeroIdx,
      SelectedSmoothCore.{0, 0} {q : W.pieceInterior ⊤ | S.zeroRadial k q ≤ 2 / 5})
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100)
    (hlift : ∀ zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec,
      ∃ X : BoundaryLandingExitsOfBufferedDecomposition C.toChain dec, X.zc = zc) :
    ∃ Et : BoundaryTori W S.boundaryCollar.cusp.count,
      (∀ i, range (Et.torusMap i) = S.boundaryCollar.cusp.component i) ∧
      ∃ Rw : Rows W Et, BoundaryRowsLinkSourceBufferedFive C.toChain dec Et Rw := by
  obtain ⟨zc⟩ := C.exists_zeroCuspExit_of_selectedSmoothCores dec Q hrd hrd4 hrdc hprem hθ
  obtain ⟨X, -⟩ := hlift zc
  exact boundary_rows_of_decomposition74b_of_exits C.toChain dec geom X

theorem boundary_certificate_of_smoothDecomposition
    (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (Q : ∀ k : S.ZeroIdx,
      SelectedSmoothCore.{0, 0} {q : W.pieceInterior ⊤ | S.zeroRadial k q ≤ 2 / 5})
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100)
    (hlift : ∀ zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec,
      ∃ X : BoundaryLandingExitsOfBufferedDecomposition C.toChain dec, X.zc = zc) :
    ∃ Et : BoundaryTori W S.boundaryCollar.cusp.count,
      (∀ i, range (Et.torusMap i) = S.boundaryCollar.cusp.component i) ∧
      ∃ Rw : Rows W Et, BoundaryRowsLinkSourceBufferedFive C.toChain dec Et Rw ∧
        Nonempty (StrongCertificate W Et) := by
  obtain ⟨Et, hEt, Rw, L⟩ :=
    C.boundary_rows_of_smoothDecomposition dec geom Q hrd hrd4 hrdc hprem hθ hlift
  exact ⟨Et, hEt, Rw, L, exists_strongCertificate_of_rows Rw⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

end RowsCertificateBody
