module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainsExistence
public import DifferentialGeometry.Topology.Fibration.LocalProductChart
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimBaseAtlas
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimChartIntervals
public import DifferentialGeometry.Topology.Connected.NoCompactClopen

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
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

section Generic

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}

namespace BoundarySmoothWholeFiberSpec

variable {Bs : Bases C}

theorem slimBase_graphAtlas (WF : BoundarySmoothWholeFiberSpec C Bs) :
    Nonempty (GraphAtlas1 (Bs.base 2) (Bs.base 2)) := by
  refine exists_graphAtlas_of_immersions fun y hy => ?_
  rcases WF.slim_chart y hy with h | h
  · exact SmoothProductChartAt.exists_base_immersion h
  · exact SmoothProductChartAt.exists_base_immersion h

theorem slimStage_relOpen (WF : BoundarySmoothWholeFiberSpec C Bs) :
    ∀ U ⊆ Bs.source 2, IsOpen U → ∃ O : Set (BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count)), IsOpen O ∧ O ∩ Bs.base 2 = C.stageMap 2 '' U := by
  intro U hUX hU
  have hloc : ∀ y ∈ C.stageMap 2 '' U, ∃ O : Set (BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count)), IsOpen O ∧ y ∈ O ∧ O ∩ Bs.base 2 ⊆ C.stageMap 2 '' U := by
    rintro y ⟨p, hpU, rfl⟩
    have hyB : C.stageMap 2 p ∈ Bs.base 2 := Bs.image_eq 2 ▸ mem_image_of_mem _ (hUX hpU)
    rcases WF.slim_chart _ hyB with h | h
    · exact SmoothProductChartAt.exists_relOpen_subset_image h hUX hU hpU rfl
    · exact SmoothProductChartAt.exists_relOpen_subset_image h hUX hU hpU rfl
  choose O hO hyO hOU using hloc
  refine ⟨⋃ y, ⋃ hy : y ∈ C.stageMap 2 '' U, O y hy,
    isOpen_iUnion fun y => isOpen_iUnion fun hy => hO y hy, ?_⟩
  ext w
  constructor
  · rintro ⟨hw, hwB⟩
    obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.mp hw
    exact hOU y hy ⟨hwy, hwB⟩
  · intro hw
    obtain ⟨p, hpU, rfl⟩ := hw
    exact ⟨mem_iUnion₂.mpr ⟨_, ⟨p, hpU, rfl⟩, hyO _ ⟨p, hpU, rfl⟩⟩,
      Bs.image_eq 2 ▸ mem_image_of_mem _ (hUX hpU)⟩

end BoundarySmoothWholeFiberSpec

namespace Bases

variable (Bs : Bases C)

theorem source_ne_univ_of_sourceBufferedFive (WF : BoundarySmoothWholeFiberSpec C Bs) (st : Fin 3) :
    Bs.source st ≠ univ := by
  intro h
  obtain ⟨x, hx⟩ := (B.connected ⟨0, B.count_pos⟩).nonempty
  have hxb : x ∈ W.model.boundary W.Carrier := B.covers ▸ mem_iUnion.mpr ⟨_, hx⟩
  have hlt := WF.source_buffered st (h ▸ mem_univ x)
  have hle : distanceToBoundary W g x ≤ 0 := by
    unfold distanceToBoundary
    calc (⨅ q : W.model.boundary W.Carrier, riemannianEDistOf g x q) ≤
          riemannianEDistOf g x (⟨x, hxb⟩ : W.model.boundary W.Carrier) := iInf_le _ _
      _ = 0 := riemannianEDistOf_self _ _
  exact absurd (hlt.trans_le hle) (by simp)

theorem no_closed_base_component_of_sourceBufferedFive (WF : BoundarySmoothWholeFiberSpec C Bs) {st : Fin 3}
    (hst : st ≠ 1)
    {Γ : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))} (hΓB : Γ ⊆ Bs.base st)
    (hΓc : IsCompact Γ) (hΓo : ∃ O, IsOpen O ∧ O ∩ Bs.base st = Γ) : Γ = ∅ := by
  have hmaps : MapsTo (C.stageMap st) (Bs.source st) (Bs.base st) :=
    fun p hp => Bs.image_eq st ▸ mem_image_of_mem _ hp
  have h0 := eq_empty_inter_preimage_of_isCompact_relativelyOpen (C.stageMap st) (Bs.source st) (Bs.base st)
    (Bs.isOpen_source st hst) (Bs.source_ne_univ_of_sourceBufferedFive WF st) (Bs.continuousOn_stageMap st)
    hmaps (Bs.proper st) hΓB hΓc hΓo
  refine eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨p, hp, rfl⟩ : y ∈ C.stageMap st '' Bs.source st := (Bs.image_eq st).symm ▸ hΓB hy
  exact (eq_empty_iff_forall_notMem.mp h0) p ⟨hp, hy⟩

theorem no_closed_slimBase_component_of_sourceBufferedFive (WF : BoundarySmoothWholeFiberSpec C Bs)
    {Y : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))} (hYB : Y ⊆ Bs.base 2)
    (hYc : IsCompact Y) (hYne : Y.Nonempty) :
    ¬ ∃ O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
      IsOpen O ∧ O ∩ Bs.base 2 = Y := fun hYo =>
  hYne.ne_empty (Bs.no_closed_base_component_of_sourceBufferedFive WF (st := 2) (by decide) hYB hYc hYo)

end Bases

namespace BoundarySlimChartIntervals

variable {Bs : Bases C} {ι : Type*} {At : GraphAtlas1 ι (Bs.base 2)}
  (Ki : BoundarySlimChartIntervals Bs At)

theorem exists_arcs_of_sourceBufferedFive (WF : BoundarySmoothWholeFiberSpec C Bs) :
    ∃ Dm : SmoothCompactOneDomain (Bs.base 2), Dm.carrier = Ki.K₃ ∧ Dm.l = 0 ∧
      (⋃ k, Dm.arc k '' Icc 0 1) = Ki.K₃ := by
  have hch : ∀ y : Ki.K₃, ∃ d : HalfChart (Bs.base 2) Ki.K₃, y.1 ∈ d.O := fun y =>
    At.exists_halfChart_of_cover (fun r => ⟨Ki.lo_lt_hi r, Ki.Icc_subset r⟩)
      Ki.genericEndpoints y.2
  choose ch hch using hch
  obtain ⟨Dm, hDm⟩ := exists_smoothCompactOneDomain ⟨ch, hch⟩ Ki.slimCut.isCompact
  have hl : Dm.l = 0 := by
    by_contra hl
    obtain ⟨j⟩ : Nonempty (Fin Dm.l) := ⟨⟨0, Nat.pos_of_ne_zero hl⟩⟩
    have hsub : range (Dm.loop j) ⊆ Bs.base 2 := fun y hy =>
      Dm.subset_base (Dm.carrier_eq ▸ Or.inr (mem_iUnion.mpr ⟨j, hy⟩))
    exact Bs.no_closed_slimBase_component_of_sourceBufferedFive WF hsub (Dm.loop_range_isCompact j)
      (Dm.loop_range_nonempty j) (Dm.loop_relOpen j)
  refine ⟨Dm, hDm, hl, ?_⟩
  have hloops : (⋃ j, range (Dm.loop j)) = ∅ := by
    refine iUnion_eq_empty.mpr fun j => ?_
    exact (Fin.elim0 (hl ▸ j))
  rw [← hDm, Dm.carrier_eq, hloops, union_empty]

end BoundarySlimChartIntervals

theorem exists_compactSlimChoice_of_intervals_of_sourceBufferedFive {Bs : Bases C}
    (WF : BoundarySmoothWholeFiberSpec C Bs) {ι : Type*} {At : GraphAtlas1 ι (Bs.base 2)}
    (Ki : BoundarySlimChartIntervals Bs At) :
    ∃ Kc : CompactSlimChoice Bs, Kc.K₃ = Ki.K₃ ∧
      Kc.piece = Bs.slimPieceOf Ki.K₃ := by
  obtain ⟨Dm, hDm, -, hU⟩ := Ki.exists_arcs_of_sourceBufferedFive WF
  refine ⟨{
    arcCount := Dm.m
    arc := Dm.arc
    arc_smooth := Dm.arc_smooth
    arc_injOn := Dm.arc_injOn
    arc_deriv := Dm.arc_deriv
    arc_disjoint := Dm.arc_disjoint
    arc_subset_base := fun k y hy =>
      Dm.subset_base (Dm.carrier_eq ▸ Or.inl (mem_iUnion.mpr ⟨k, hy⟩))
    slabs_subset := hU ▸ Ki.slabs_subset
    faces_subset := hU ▸ Ki.faces_subset
    piece_regular := hU ▸ Ki.piece_regular }, hU, ?_⟩
  change Bs.source 2 ∩ C.stageMap 2 ⁻¹' ((⋃ k, Dm.arc k '' Icc 0 1) ∩ Bs.slimBaseDomain) =
    Bs.slimPieceOf Ki.K₃
  rw [hU]
  rfl

theorem BoundaryZeroDomains.slimPiece_regular_of_sourceBufferedFive {Bs : Bases C}
    (WF : BoundarySmoothWholeFiberSpec C Bs) (Z : BoundaryZeroDomains C Bs)
    {Kset : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))}
    (hK : IsCompact Kset)
    (hKB : Kset ⊆ Bs.base 2)
    (hreg : Kset ∩ Bs.slimBaseDomain ⊆
      closure (relInterior (Bs.base 2) (Kset ∩ Bs.slimBaseDomain))) :
    closure (interior (Bs.slimPieceOf Kset)) = Bs.slimPieceOf Kset := by
  have hmaps : MapsTo (C.stageMap 2) (Bs.source 2) (Bs.base 2) :=
    fun p hp => Bs.image_eq 2 ▸ mem_image_of_mem _ hp
  have hclosed : IsClosed (Bs.slimPieceOf Kset) := by
    have heq : Bs.slimPieceOf Kset = (Bs.source 2 ∩ C.stageMap 2 ⁻¹' Kset) ∩ C.zeroDomainCuspCoreInteriorComplement := by
      ext q
      constructor
      · intro hq
        exact ⟨⟨hq.1, hq.2.1⟩, Z.slimPieceOf_subset_M₁ Kset hq⟩
      · rintro ⟨⟨hqX, hqK⟩, hqM⟩
        exact ⟨hqX, hqK, q, ⟨hqM, hqX⟩, rfl⟩
    rw [heq]
    exact ((Bs.proper 2 Kset hKB hK).inter_right C.isClosed_M₁).isClosed
  refine Subset.antisymm ((closure_mono interior_subset).trans hclosed.closure_subset) ?_
  exact subset_closure_interior_inter_preimage (Bs.isOpen_source 2 (by decide))
    (Bs.continuousOn_stageMap 2) hmaps WF.slimStage_relOpen hreg

end Generic

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem slimBaseDomain_regular_of_sourceBufferedFive {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    Bs.slimBaseDomain ⊆ closure (relInterior (Bs.base 2) Bs.slimBaseDomain) :=
  image_subset_closure_relInterior (Bs.isOpen_source 2 (by decide))
    (Bs.continuousOn_stageMap 2) WF.slimStage_relOpen
    (C.M₁_subset_closure_interior hrd hrd4 hrdc hprem hθ)

theorem nonempty_slimChartIntervals_of_sourceBufferedFive {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    (hεr : εr < 1 / 2) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) {ι : Type*} (At : GraphAtlas1 ι (Bs.base 2)) :
    Nonempty (BoundarySlimChartIntervals Bs At) := by
  have hfin := C.frontier_M₁_image_finite_of_sourceBufferedFive WF hεr hrd hrd4 hrdc hprem hθ
  have hslab := C.isCompact_slabImage Bs
  have hKc := hslab.union hfin.isCompact
  have hmaps : MapsTo (C.toChain.stageMap 2) (Bs.source 2) (Bs.base 2) :=
    fun p hp => Bs.image_eq 2 ▸ mem_image_of_mem _ hp
  have hKB : C.toChain.stageMap 2 '' (Subtype.val '' S.slimSlabs) ∪
      C.toChain.stageMap 2 '' (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ Bs.source 2) ⊆ Bs.base 2 := by
    refine union_subset ?_ ?_
    · rintro _ ⟨_, ⟨q, ⟨j, hj, h1, h2⟩, rfl⟩, rfl⟩
      exact hmaps (Bs.slim_original_subset q j hj h1 h2)
    · rintro _ ⟨p, hp, rfl⟩
      exact hmaps hp.2
  have hKfront : Bs.slimBaseDomain \ relInterior (Bs.base 2) Bs.slimBaseDomain ⊆
      C.toChain.stageMap 2 '' (Subtype.val '' S.slimSlabs) ∪
        C.toChain.stageMap 2 '' (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ Bs.source 2) :=
    Z.relFrontier_slimBaseDomain_subset.trans subset_union_right
  obtain ⟨m, ch, lo, hi, hab, hdist, hdisj, hcpt, hsub, hKint, hreg⟩ :=
    At.exists_cover_union_generic_inline hKc hKB finite_empty
      (C.slimBaseDomain_regular_of_sourceBufferedFive WF hrd hrd4 hrdc hprem hθ) hKfront
  refine ⟨{
    count := m
    chart := ch
    lo := lo
    hi := hi
    lo_lt_hi := fun r => (hab r).1
    Icc_subset := fun r => (hab r).2.1
    ends_distinct := ?_
    slabs_subset := fun y hy => hKint (subset_union_left hy)
    faces_subset := fun y hy => hKint (subset_union_right hy)
    piece_regular := Z.slimPiece_regular_of_sourceBufferedFive WF hcpt hsub hreg }⟩
  rintro ⟨r, x⟩ ⟨r', x'⟩ hxx
  by_cases hrr : r = r'
  · subst hrr
    have hx : x = x' := by
      by_contra hne
      refine hdist r ?_
      cases x <;> cases x'
      · exact (hne rfl).elim
      · exact hxx
      · exact hxx.symm
      · exact (hne rfl).elim
    rw [hx]
  · exfalso
    have hmem : At.param (ch r) (if x then hi r else lo r) ∈
        ({At.param (ch r) (lo r), At.param (ch r) (hi r)} : Set _) := by
      cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hmem' : At.param (ch r') (if x' then hi r' else lo r') ∈
        ({At.param (ch r') (lo r'), At.param (ch r') (hi r')} : Set _) := by
      cases x'
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hxx' : At.param (ch r) (if x then hi r else lo r) =
        At.param (ch r') (if x' then hi r' else lo r') := hxx
    exact hdisj r r' hrr _ hmem (by rw [hxx']; exact hmem')

theorem nonempty_compactSlimChoice {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    (hεr : εr < 1 / 2) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    Nonempty (CompactSlimChoice Bs) := by
  obtain ⟨At⟩ := WF.slimBase_graphAtlas
  obtain ⟨Ki⟩ := C.nonempty_slimChartIntervals_of_sourceBufferedFive WF Z hεr hrd hrd4 hrdc hprem hθ At
  obtain ⟨Kc, -, -⟩ := exists_compactSlimChoice_of_intervals_of_sourceBufferedFive WF Ki
  exact ⟨Kc⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
