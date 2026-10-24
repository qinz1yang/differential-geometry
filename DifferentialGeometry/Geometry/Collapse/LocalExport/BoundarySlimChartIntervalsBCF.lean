import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimDomainFrontierBCF
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimFibreEqualityApplicationsBGR
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimSlabsCompactBCF
import DifferentialGeometry.Topology.Manifold.OneManifold.GenericEndpointsInline

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

theorem compl_interior_subset_closure_interior {X : Type*} [TopologicalSpace X] {P : Set X}
    (hP : IsClosed P) : (interior P)ᶜ ⊆ closure (interior (interior P)ᶜ) := by
  intro p hp
  rw [_root_.mem_closure_iff]
  intro N hN hpN
  by_contra hne
  have hN0 : N ∩ interior (interior P)ᶜ = ∅ := not_nonempty_iff_eq_empty.mp hne
  have hNP : N ⊆ P := by
    intro q hq
    by_contra hqP
    have hq' : q ∈ interior (interior P)ᶜ :=
      mem_interior.mpr ⟨Pᶜ, fun y hy hyi => hy (interior_subset hyi), hP.isOpen_compl, hqP⟩
    exact (eq_empty_iff_forall_notMem.mp hN0) q ⟨hq, hq'⟩
  exact hp (mem_interior.mpr ⟨N, hNP, hN, hpN⟩)

theorem image_subset_closure_relInterior {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    {f : X → H} {U : Set X} {Bs : Set H} (hU : IsOpen U) (hcont : ContinuousOn f U)
    (hopen : ∀ V ⊆ U, IsOpen V → ∃ O : Set H, IsOpen O ∧ O ∩ Bs = f '' V) {M : Set X}
    (hM : M ⊆ closure (interior M)) :
    f '' (M ∩ U) ⊆ closure (relInterior Bs (f '' (M ∩ U))) := by
  rintro _ ⟨p, ⟨hpM, hpU⟩, rfl⟩
  rw [_root_.mem_closure_iff]
  intro O' hO' hyO'
  have hV : IsOpen (U ∩ f ⁻¹' O') := hcont.isOpen_inter_preimage hU hO'
  obtain ⟨q, hqV, hqM⟩ := _root_.mem_closure_iff.mp (hM hpM) _ hV ⟨hpU, hyO'⟩
  have hW : IsOpen (U ∩ f ⁻¹' O' ∩ interior M) := hV.inter isOpen_interior
  obtain ⟨O'', hO'', hOW⟩ := hopen _ (fun x hx => hx.1.1) hW
  have hqW : q ∈ U ∩ f ⁻¹' O' ∩ interior M := ⟨hqV, hqM⟩
  have hfq : f q ∈ O'' ∩ Bs := hOW ▸ mem_image_of_mem f hqW
  refine ⟨f q, hqV.2, ?_⟩
  refine mem_relInterior_iff.mpr ⟨hfq.2, O'', hO'', hfq.1, ?_⟩
  rw [hOW]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, ⟨interior_subset hx.2, hx.1.1⟩, rfl⟩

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
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryGaf02ChainE

variable (C : BoundaryGaf02ChainE DP Kj Ξ c cw bcut bder κ cadj)

theorem isClosed_zeroCuspUnion {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    IsClosed ((⋃ k, C.toChain.actualZeroDomain k) ∪ C.toChain.cuspCores) := by
  have hcomp := (C.cuspCore_on_boundary_chain_component hrd hrd4 hrdc hprem hθ).1
  refine (isClosed_iUnion_of_finite fun k => (C.isCompact_actualZeroDomain k).isClosed).union ?_
  exact isClosed_iUnion_of_finite fun i => (hcomp i).compact_core.isClosed

theorem M₁_subset_closure_interior {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    C.toChain.M₁_BIFc ⊆ closure (interior C.toChain.M₁_BIFc) :=
  compl_interior_subset_closure_interior (C.isClosed_zeroCuspUnion hrd hrd4 hrdc hprem hθ)

theorem slimBaseDomain_regular {Bs : Bases C.toChain}
    (WF : WholeFiberSpec C.toChain Bs) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    Bs.slimBaseDomain ⊆ closure (relInterior (Bs.base 2) Bs.slimBaseDomain) :=
  image_subset_closure_relInterior (Bs.isOpen_source 2 (by decide))
    (Bs.continuousOn_stageMap 2) WF.slimStage_relOpen
    (C.M₁_subset_closure_interior hrd hrd4 hrdc hprem hθ)

theorem isCompact_slabImage (Bs : Bases C.toChain) :
    IsCompact (C.toChain.stageMap 2 '' (Subtype.val '' S.slimSlabs)) := by
  have hΔ : 0 < Δ := C.std.2.1
  refine (S.toBoundarySupplyCore.isCompact_val_slimSlabs hΔ).image_of_continuousOn
    ((Bs.continuousOn_stageMap 2).mono ?_)
  rintro _ ⟨q, ⟨j, hj, h1, h2⟩, rfl⟩
  exact Bs.slim_original_subset q j hj h1 h2

theorem exists_slimChartIntervals {Bs : Bases C.toChain}
    (WF : WholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) {ι : Type*} (At : GraphAtlas1 ι (Bs.base 2)) :
    Nonempty (BoundarySlimChartIntervals Bs At) := by
  have hfin := C.frontier_M₁_image_finite WF Z hrd hrd4 hrdc hprem hθ
  have hslab := C.isCompact_slabImage Bs
  have hKc := hslab.union hfin.isCompact
  have hmaps : MapsTo (C.toChain.stageMap 2) (Bs.source 2) (Bs.base 2) :=
    fun p hp => Bs.image_eq 2 ▸ mem_image_of_mem _ hp
  have hKB : C.toChain.stageMap 2 '' (Subtype.val '' S.slimSlabs) ∪
      C.toChain.stageMap 2 '' (frontier C.toChain.M₁_BIFc ∩ Bs.source 2) ⊆ Bs.base 2 := by
    refine union_subset ?_ ?_
    · rintro _ ⟨_, ⟨q, ⟨j, hj, h1, h2⟩, rfl⟩, rfl⟩
      exact hmaps (Bs.slim_original_subset q j hj h1 h2)
    · rintro _ ⟨p, hp, rfl⟩
      exact hmaps hp.2
  have hKfront : Bs.slimBaseDomain \ relInterior (Bs.base 2) Bs.slimBaseDomain ⊆
      C.toChain.stageMap 2 '' (Subtype.val '' S.slimSlabs) ∪
        C.toChain.stageMap 2 '' (frontier C.toChain.M₁_BIFc ∩ Bs.source 2) :=
    Z.relFrontier_slimBaseDomain_subset.trans subset_union_right
  obtain ⟨m, ch, lo, hi, hab, hdist, hdisj, hcpt, hsub, hKint, hreg⟩ :=
    At.exists_cover_union_generic_inline hKc hKB finite_empty
      (C.slimBaseDomain_regular WF hrd hrd4 hrdc hprem hθ) hKfront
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
    piece_regular := Z.slimPiece_regular WF hcpt hsub hreg }⟩
  rintro ⟨r, x⟩ ⟨r', x'⟩ hxx
  by_cases hrr : r = r'
  · subst hrr
    have hx : x = x' := by
      by_contra hne
      refine hdist r ?_
      cases x <;> cases x' <;> first | exact absurd rfl hne | simpa using hxx | simpa using hxx.symm
    rw [hx]
  · exfalso
    have hmem : At.param (ch r) (if x then hi r else lo r) ∈
        ({At.param (ch r) (lo r), At.param (ch r) (hi r)} : Set _) := by
      cases x <;> simp
    have hmem' : At.param (ch r') (if x' then hi r' else lo r') ∈
        ({At.param (ch r') (lo r'), At.param (ch r') (hi r')} : Set _) := by
      cases x' <;> simp
    have hxx' : At.param (ch r) (if x then hi r else lo r) =
        At.param (ch r') (if x' then hi r' else lo r') := hxx
    exact hdisj r r' hrr _ hmem (by rw [hxx']; exact hmem')

end BoundaryGaf02ChainE

end DifferentialGeometry.Geometry.Collapse
