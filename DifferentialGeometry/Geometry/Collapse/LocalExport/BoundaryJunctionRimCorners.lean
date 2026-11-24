module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRimBaseSmooth
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageZero
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.LocalCornerDescent
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryResidualFaceDefiningFunction
public import DifferentialGeometry.Geometry.Collapse.BoundaryRimCore
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimsOfPrimitives
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeLabelFun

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

section NewEnd

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
  {dec : BoundaryDecompositionSourceBufferedFive C.toChain} {zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec}
  (P : BoundaryStageGeometryOfBufferedDecomposition zc) (R : CutRows P.stageGeometry P.cut)

include C in
theorem residual_localConst_newEnd (en : R.slimPieces.NewEnd)
    (a : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ)
    (ha : ∀ x, R.slimPieces.endFn en x = a (C.toChain.stageMap 2 x)) :
    ∃ Ω : Set W.Carrier, IsOpen Ω ∧ R.slimPieces.residualSet (.inr en) ⊆ Ω ∧
      ∀ x y : R.circle.domain,
        (x : W.Carrier) ∈ (R.slimPieces.residualNear (.inr en) : Set W.Carrier) ∩ Ω →
        (y : W.Carrier) ∈ (R.slimPieces.residualNear (.inr en) : Set W.Carrier) ∩ Ω →
        R.circle.proj y = R.circle.proj x →
        R.slimPieces.residualFn (.inr en) x = R.slimPieces.residualFn (.inr en) y := by
  refine ⟨univ, isOpen_univ, subset_univ _, fun x y _ _ hxy => ?_⟩
  have hE := C.circle_fibre_E_eq P R x y hxy
  change R.slimPieces.endFn en x = R.slimPieces.endFn en y
  rw [ha, ha]
  unfold BoundaryStageChain.stageMap
  rw [hE]

include C in
theorem hprim_newEnd (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (cov : CutCoverFacts P.stageGeometry P.cut)
    (hι : ContMDiff (𝓡 1) 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞
      P.ιedge)
    (F : JunctionFaceFacts P.stageGeometry P.cut R) (e : R.edge.EdgeEnd)
    (en : R.slimPieces.NewEnd)
    (a : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ) (ha : ContDiff ℝ ∞ a)
    (haf : ∀ x, R.slimPieces.endFn en x = a (C.toChain.stageMap 2 x))
    (hfn : R.slimPieces.residualFn (F.horizontal e) = R.slimPieces.endFn en) :
    ∃ (b : R.edge.Base → ℝ) (U : TopologicalSpace.Opens R.edge.Base), e.1 ∈ U ∧
      ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ b U ∧ mfderiv (𝓡 1) 𝓘(ℝ, ℝ) b e.1 ≠ 0 ∧
      R.edge.cbase ∩ U = {c | c ∈ U ∧ 0 ≤ b c} ∧
      ∃ N' : Set W.Carrier, IsOpen N' ∧ R.edge.rim e.1 ⊆ N' ∧ ∀ x ∈ N',
        ∃ hx : x ∈ R.edge.source,
          R.slimPieces.residualFn (F.horizontal e) x = b (R.edge.proj ⟨x, hx⟩) := by
  classical
  let ι' : R.edge.Base → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) :=
    fun c => P.ιedge c.1
  have hι' : ContMDiff (𝓡 1) 𝓘(ℝ, BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count)) ∞ ι' :=
    hι.comp (contMDiff_subtype_val (I := 𝓡 1) (U := P.cut.edgeBaseOpen))
  have hf3 : ∀ (x : W.Carrier) (hx : x ∈ R.edge.source),
      C.toChain.stageMap 2 x =
        (actualSlots S).stageProj 2 (ι' (R.edge.proj ⟨x, hx⟩)) := by
    intro x hx
    have hxe : x ∈ P.edge.parent := P.edge.restrictParent_le _ hx
    have h1 : ι' (R.edge.proj ⟨x, hx⟩) = C.toChain.stageMap 1 x :=
      P.edge_ident.proj_eq ⟨x, hxe⟩
    rw [h1]
    exact C.stageMap_two_eq_proj x
  have hb : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun c => a ((actualSlots S).stageProj 2 (ι' c))) :=
    (ha.comp ((actualSlots S).stageProj 2).contDiff).contMDiff.comp hι'
  have hdisk : R.edge.disk e.1 ⊆ (R.edge.source : Set W.Carrier) := by
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  have hNeq : ∀ x ∈ (R.edge.source : Set W.Carrier), ∃ hx : x ∈ R.edge.source,
      R.slimPieces.residualFn (F.horizontal e) x =
        a ((actualSlots S).stageProj 2 (ι' (R.edge.proj ⟨x, hx⟩))) := by
    intro x hx
    refine ⟨hx, ?_⟩
    rw [hfn, haf x, hf3 x hx]
  exact ⟨fun c => a ((actualSlots S).stageProj 2 (ι' c)),
    CutRows.exists_hprim_of_descended F cov (C.neighbourSet_inter_slimSet_subset_relInt geom P)
      (C.edge_M₂_subset_edgeSet P R) e _ ⊤ trivial hb.contMDiffOn _ R.edge.source.isOpen
      hdisk hNeq⟩

include C in
theorem residual_localConst_all
    (hnew : ∀ en : R.slimPieces.NewEnd,
      ∃ a : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ, ContDiff ℝ ∞ a ∧
        ∀ x, R.slimPieces.endFn en x = a (C.toChain.stageMap 2 x))
    (Fl : R.slimPieces.ResidualFace) :
    ∃ Ω : Set W.Carrier, IsOpen Ω ∧ R.slimPieces.residualSet Fl ⊆ Ω ∧
      ∀ x y : R.circle.domain,
        (x : W.Carrier) ∈ (R.slimPieces.residualNear Fl : Set W.Carrier) ∩ Ω →
        (y : W.Carrier) ∈ (R.slimPieces.residualNear Fl : Set W.Carrier) ∩ Ω →
        R.circle.proj y = R.circle.proj x →
        R.slimPieces.residualFn Fl x = R.slimPieces.residualFn Fl y := by
  rcases Fl with ⟨F, hF⟩ | en
  · exact C.residual_localConst_nonNew P R (.inl ⟨F, hF⟩) (fun en h => nomatch h)
  · obtain ⟨a, -, ha⟩ := hnew en
    exact C.residual_localConst_newEnd P R en a ha

include C in
theorem hprim_all (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (cov : CutCoverFacts P.stageGeometry P.cut)
    (hι : ContMDiff (𝓡 1) 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞
      P.ιedge)
    (hnew : ∀ en : R.slimPieces.NewEnd,
      ∃ a : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ, ContDiff ℝ ∞ a ∧
        ∀ x, R.slimPieces.endFn en x = a (C.toChain.stageMap 2 x))
    (F : JunctionFaceFacts P.stageGeometry P.cut R) (e : R.edge.EdgeEnd) :
    ∃ (b : R.edge.Base → ℝ) (U : TopologicalSpace.Opens R.edge.Base), e.1 ∈ U ∧
      ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ b U ∧ mfderiv (𝓡 1) 𝓘(ℝ, ℝ) b e.1 ≠ 0 ∧
      R.edge.cbase ∩ U = {c | c ∈ U ∧ 0 ≤ b c} ∧
      ∃ N' : Set W.Carrier, IsOpen N' ∧ R.edge.rim e.1 ⊆ N' ∧ ∀ x ∈ N',
        ∃ hx : x ∈ R.edge.source,
          R.slimPieces.residualFn (F.horizontal e) x = b (R.edge.proj ⟨x, hx⟩) := by
  have hcases : (∃ i : Fin zc.zero.count,
        R.slimPieces.residualFn (F.horizontal e) = zc.zero.ratio i) ∨
      (∃ bc : Fin S.boundaryCollar.cusp.count,
        R.slimPieces.residualFn (F.horizontal e) = zc.cusp.cuspFn bc ∧
          R.slimPieces.residualNear (F.horizontal e) = zc.cusp.near bc) ∨
      (∃ en : R.slimPieces.NewEnd,
        R.slimPieces.residualFn (F.horizontal e) = R.slimPieces.endFn en) := by
    rcases F.horizontal e with ⟨nbr, hnbr⟩ | en
    · rcases nbr with ⟨i, Fm⟩ | ⟨bc, Fm, hFm⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr (Or.inl ⟨bc, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨en, rfl⟩)
  rcases hcases with ⟨i, hfn⟩ | ⟨bc, hfn, hnear⟩ | ⟨en, hfn⟩
  · exact C.hprim_zero P R geom cov hι F e i hfn
  · exact C.hprim_cusp P R geom cov hι F e bc hfn hnear
  · obtain ⟨a, ha, haf⟩ := hnew en
    exact C.hprim_newEnd P R geom cov hι F e en a ha haf hfn

include C in
theorem exists_rims (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (cov : CutCoverFacts P.stageGeometry P.cut)
    (hι : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count)) ∞ P.ιedge)
    (hιc : IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count)) ∞ P.ιcircle)
    (hnew : ∀ en : R.slimPieces.NewEnd,
      ∃ a : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ, ContDiff ℝ ∞ a ∧
        ∀ x, R.slimPieces.endFn en x = a (C.toChain.stageMap 2 x))
    (F : JunctionFaceFacts P.stageGeometry P.cut R) :
    Nonempty (JunctionRimFacts P.stageGeometry P.cut R) := by
  obtain ⟨rimBase, hsm, hrim, hreg⟩ :=
    C.exists_rimCore P geom R.edgeFacts R.circleFacts hι.contMDiff hιc
  choose Ω hΩ hΩF hconst using fun Fl => C.residual_localConst_all P R hnew Fl
  exact exists_rims_of_primitives_loc F cov (C.neighbourSet_inter_slimSet_subset_relInt geom P) rimBase hsm hrim hreg
    (fun x y hx hy hxy => C.cornerT_fibreConst P R x y hx hy hxy) Ω hΩ hΩF hconst
    (C.hprim_all P R geom cov hι.contMDiff hnew F)

include C in
theorem exists_cornerCutFacts (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (cov : CutCoverFacts P.stageGeometry P.cut)
    (hι : ContMDiff (𝓡 1) 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞
      P.ιedge)
    (hnew : ∀ en : R.slimPieces.NewEnd,
      ∃ a : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ, ContDiff ℝ ∞ a ∧
        ∀ x, R.slimPieces.endFn en x = a (C.toChain.stageMap 2 x))
    (F : JunctionFaceFacts P.stageGeometry P.cut R)
    (G : JunctionRimFacts P.stageGeometry P.cut R) :
    Nonempty (CornerCutFacts F G) := by
  have hdesc : ∀ e : R.edge.EdgeEnd, Nonempty (CornerDescent F G e) := by
    intro e
    obtain ⟨Ω, hΩ, hΩF, hconst⟩ := C.residual_localConst_all P R hnew (F.horizontal e)
    refine exists_cornerDescent_loc F G e Ω hΩ (fun x hx => hΩF ?_)
      (fun x y hx hy hxy => C.cornerT_fibreConst P R x y hx hy hxy) hconst
    obtain ⟨z, ⟨hz1, hz2⟩, hzx⟩ := hx
    exact F.horizontal_disk e ⟨z, ⟨hz1, hz2.le⟩, hzx⟩
  have hrank : ∀ e : R.edge.EdgeEnd, ∃ K : CornerRank F G e, Nonempty (CornerDescended K) := by
    intro e
    obtain ⟨b, U, heU, hb, hbreg, hCU, hNeq⟩ := C.hprim_all P R geom cov hι hnew F e
    exact CutRows.cornerRankDescended_of_primitive (R := R) (F := F) (G := G) cov (C.neighbourSet_inter_slimSet_subset_relInt geom P) e
      (hdesc e).some b U heU hb hbreg hCU hNeq
  exact ⟨{ descent := fun e => (hdesc e).some
           rank := fun e => (hrank e).choose
           descended := fun e => (hrank e).choose_spec.some }⟩

end BoundaryStageChainWithBounds

end NewEnd

end DifferentialGeometry.Geometry.Collapse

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

section RimsCorners

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
  {dec : BoundaryDecompositionSourceBufferedFive C.toChain} {zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec}
  (P : BoundaryStageGeometryOfBufferedDecomposition zc) (R : CutRows P.stageGeometry P.cut)

include C in
theorem exists_rimsCorners (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (cov : CutCoverFacts P.stageGeometry P.cut)
    (hι : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count)) ∞ P.ιedge)
    (hιc : IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count)) ∞ P.ιcircle)
    (hnew : ∀ en : R.slimPieces.NewEnd,
      ∃ a : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ, ContDiff ℝ ∞ a ∧
        ∀ x, R.slimPieces.endFn en x = a (C.toChain.stageMap 2 x))
    (F : JunctionFaceFacts P.stageGeometry P.cut R) :
    ∃ G : JunctionRimFacts P.stageGeometry P.cut R, Nonempty (CornerCutFacts F G) := by
  obtain ⟨G⟩ := C.exists_rims P R geom cov hι hιc hnew F
  exact ⟨G, C.exists_cornerCutFacts P R geom cov hι.contMDiff hnew F G⟩

end BoundaryStageChainWithBounds

end RimsCorners

end DifferentialGeometry.Geometry.Collapse
