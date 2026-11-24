module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspFrontSlimFibre
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeFiberCharts
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimDomainFrontier
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroCoreSaturation
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainDefiningFunctionExistence
public import DifferentialGeometry.Geometry.Collapse.LocalExport.FoundationBoundaryCollarBlock
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsIsPLBallSupersetOfExteriorCompression
public import DifferentialGeometry.Topology.Connected.Frontier
public import DifferentialGeometry.Topology.Fibration.LocalProductChart
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroFaceConnectedness

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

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
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem exists_boundaryZeroDomains {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (hεr : εr < 1 / 2) (he : e ≤ 1 / 1000)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    Nonempty (BoundaryZeroDomains C.toChain Bs) := by
  obtain ⟨Zd⟩ := C.exists_boundaryZeroDefining hεr
  exact ⟨{ toBoundaryZeroDefining := Zd
           domain_subset_ball := C.actualZeroDomain_subset_ball
           zero_cover := fun k q hq => C.actualZeroDomain_cover he k q hq
           isCompact_domain := C.isCompact_actualZeroDomain
           pairwise_disjoint := C.actualZeroDomain_pairwise_disjoint
           face_param := C.face_param hεr
           face_saturated := C.saturated_frontier_fibre_subset WF Zd hrd hrd4 hrdc hprem hθ }⟩

theorem zeroFace_eq_slimFibre_direct {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (hεr : εr < 1 / 2) :
    ∀ k : S.ZeroIdx, (C.toChain.actualZeroFace k ∩ Bs.source 2).Nonempty →
      ∃ y ∈ Bs.base 2, C.toChain.actualZeroFace k = Bs.fibre 2 y := by
  obtain ⟨Zd⟩ := C.exists_boundaryZeroDefining hεr
  rintro k ⟨p, hp, hpX⟩
  have hface := Zd.face_eq k
  have hface_iff (q : W.Carrier) :
      q ∈ C.toChain.actualZeroFace k ↔ Zd.defFn k q = 0 :=
    Set.ext_iff.mp hface q
  have hsat : ∀ {q q' : W.Carrier}, q ∈ C.toChain.actualZeroFace k →
      C.toChain.stageMap 2 q' = C.toChain.stageMap 2 q →
      q' ∈ C.toChain.actualZeroFace k :=
    fun hq hqq' =>
      C.toChain.zeroFace_saturated (zeroTag_mem_stageTags S 2 k) hq hqq'
  have hF0 : Zd.defFn k p = 0 := (hface_iff p).mp hp
  have hSX : C.toChain.actualZeroFace k ∩ Bs.source 2 = Bs.source 2 ∩
      C.toChain.stageMap 2 ⁻¹' (C.toChain.stageMap 2 '' (C.toChain.actualZeroFace k ∩
        Bs.source 2)) :=
    Set.Subset.antisymm
      (fun q hq => ⟨hq.2, q, hq, rfl⟩)
      (fun _ hq => by
        obtain ⟨hqX, p', ⟨hp', _⟩, hpq⟩ := hq
        exact ⟨hsat hp' hpq.symm, hqX⟩)
  have hfibsub : Bs.fibre 2 (C.toChain.stageMap 2 p) ⊆ C.toChain.actualZeroFace k :=
    fun _ hq => hsat hp hq.2
  obtain ⟨O, hO, hOD⟩ := C.exists_isOpen_inter_image_eq_singleton WF (Zd.defFn_smooth k) hpX (cc := 0)
    (fun q hq hqp => (hface_iff q).mp (hfibsub ⟨hq, hqp⟩))
    (fun q _ q' _ hqq' hq0 =>
      (hface_iff q').mp (hsat ((hface_iff q).mpr hq0) hqq'.symm))
    (Zd.defFn_regular k p hF0)
  have hbase : C.toChain.stageMap 2 p ∈ Bs.base 2 :=
    Bs.image_eq 2 ▸ mem_image_of_mem _ hpX
  refine ⟨C.toChain.stageMap 2 p, hbase, ?_⟩
  exact DifferentialGeometry.Topology.eq_fiber_of_isPreconnected_of_isolated
    (C.toChain.stageMap 2) (Bs.source 2) (C.toChain.actualZeroFace k)
    (C.toChain.stageMap 2 '' (C.toChain.actualZeroFace k ∩ Bs.source 2))
    (Bs.isOpen_source 2 (by decide)) (Bs.continuousOn_stageMap 2)
    (C.actualZeroFace_isConnected hεr k).isPreconnected hSX
    ⟨O, hO, hface.symm ▸ hOD⟩
    (Bs.proper 2 {C.toChain.stageMap 2 p}
      (singleton_subset_iff.mpr hbase) isCompact_singleton)
    ⟨p, hpX, rfl⟩

theorem frontier_M₁_image_finite_of_sourceBufferedFive {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (hεr : εr < 1 / 2) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    (C.toChain.stageMap 2 '' (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ Bs.source 2)).Finite := by
  have hF := C.frontier_M₁_eq_zeroFaces_union_cuspFronts hεr hrd hrd4 hrdc hprem hθ
  have hpiece : ∀ T : Set W.Carrier, (T ∩ Bs.source 2).Nonempty →
      (∃ y ∈ Bs.base 2, T = Bs.fibre 2 y) → (C.toChain.stageMap 2 '' (T ∩ Bs.source 2)).Finite :=
    fun T _ ⟨y, _, hy⟩ => by
      refine (Set.finite_singleton y).subset ?_
      rintro _ ⟨q, ⟨hqT, hqX⟩, rfl⟩
      rw [hy] at hqT
      exact hqT.2
  have hz : ∀ k : S.ZeroIdx,
      (C.toChain.stageMap 2 '' (C.toChain.actualZeroFace k ∩ Bs.source 2)).Finite :=
    fun k => by
    by_cases hne : (C.toChain.actualZeroFace k ∩ Bs.source 2).Nonempty
    · exact hpiece _ hne (C.zeroFace_eq_slimFibre_direct WF hεr k hne)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, image_empty]
      exact Set.finite_empty
  have hc : ∀ i : Fin S.boundaryCollar.cusp.count,
      (C.toChain.stageMap 2 '' (C.toChain.cuspFront i ∩ Bs.source 2)).Finite := fun i => by
    by_cases hne : (C.toChain.cuspFront i ∩ Bs.source 2).Nonempty
    · exact hpiece _ hne (C.cuspFront_eq_fibre_of_nonempty_inter_source WF hrd hrd4 hrdc hprem hθ i hne)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, image_empty]
      exact Set.finite_empty
  rw [hF, Set.union_inter_distrib_right, Set.iUnion_inter, Set.iUnion_inter, image_union,
    image_iUnion, image_iUnion]
  exact (Set.finite_iUnion hz).union (Set.finite_iUnion hc)

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
