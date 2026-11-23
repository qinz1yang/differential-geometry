module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimDomainFrontier
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceDecomposition
public import DifferentialGeometry.Geometry.Fibration.OriginalSlabs
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimLevelInputs
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimFibreEquality
public import DifferentialGeometry.Topology.Manifold.OneManifold.GenericEndpointsInline
public import DifferentialGeometry.Topology.Sets.Basic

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
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

theorem BoundarySupplyCore.isCompact_slimSlabs (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ
    b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz W g δn n B oM) (hΔ : 0 < Δ) :
    IsCompact S.slimSlabs := by
  let := inducedMetricSpace S.completion.metric
  let := S.completion.complete
  have hfin := S.family.slim.finite_centres
  have heq : S.slimSlabs = ⋃ j ∈ S.family.slim.centres,
      {x | x ∈ ball j (1000000 * Δ * S.rho j) ∧ |S.slimEta j x| ≤ 350000 * Δ} := by
    ext q
    constructor
    · rintro ⟨j, hj, h1, h2⟩
      exact mem_iUnion₂.mpr ⟨j, hj, mem_ball.mpr h1, h2⟩
    · intro hq
      obtain ⟨j, hj, h1, h2⟩ := mem_iUnion₂.mp hq
      exact ⟨j, hj, mem_ball.mp h1, h2⟩
  rw [heq]
  refine hfin.isCompact_biUnion fun j hj => ?_
  have hη : (fun x => |S.slimEta j x|) =
      fun x => |(S.family.slim.centre j hj).coord x| := by
    funext x
    unfold Collapse.BoundarySupplyCore.slimEta
    rw [dite_eq_left hj]
  have hset : {x | x ∈ ball j (1000000 * Δ * S.rho j) ∧ |S.slimEta j x| ≤ 350000 * Δ} =
      {x | x ∈ ball j (10 ^ 6 * Δ * S.rho j) ∧ |(S.family.slim.centre j hj).coord x| ≤
        350000 * Δ} := by
    ext x
    simp only [mem_ofPred_eq]
    have h1 : (1000000 : ℝ) = 10 ^ 6 := by norm_num
    rw [h1, congrFun hη x]
  rw [hset]
  exact (S.family.slim.centre j hj).isCompact_slab (by nlinarith)

theorem BoundarySupplyCore.isCompact_val_slimSlabs (S : BoundarySupplyCore K A β βd εN Λ w Δ
    σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz W g δn n B oM) (hΔ : 0 < Δ) :
    IsCompact (Subtype.val '' S.slimSlabs) :=
  (S.isCompact_slimSlabs hΔ).image continuous_subtype_val

end DifferentialGeometry.Geometry.Collapse

end

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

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

theorem frontier_M₁_image_finite {Bs : Bases C.toChain}
    (WF : WholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    (C.toChain.stageMap 2 '' (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ Bs.source 2)).Finite := by
  have hF := C.frontier_M₁ Z hrd hrd4 hrdc hprem hθ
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
    · exact hpiece _ hne (C.zeroFace_eq_slimFibre WF Z hrd hrd4 hrdc hprem hθ k hne)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, image_empty]
      exact Set.finite_empty
  have hc : ∀ i : Fin S.boundaryCollar.cusp.count,
      (C.toChain.stageMap 2 '' (C.toChain.cuspFront i ∩ Bs.source 2)).Finite := fun i => by
    by_cases hne : (C.toChain.cuspFront i ∩ Bs.source 2).Nonempty
    · exact hpiece _ hne (C.cuspFront_eq_slimFibre WF Z hrd hrd4 hrdc hprem hθ i hne)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, image_empty]
      exact Set.finite_empty
  rw [hF, Set.union_inter_distrib_right, Set.iUnion_inter, Set.iUnion_inter, image_union,
    image_iUnion, image_iUnion]
  exact (Set.finite_iUnion hz).union (Set.finite_iUnion hc)

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

end

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

theorem image_subset_closure_relInterior {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    {f : X → H} {U : Set X} {Bs : Set H} (hU : IsOpen U) (hcont : ContinuousOn f U)
    (hopen : ∀ V ⊆ U, IsOpen V → ∃ O : Set H, IsOpen O ∧ O ∩ Bs = f '' V) {M : Set X}
    (hM : M ⊆ closure (interior M)) :
    f '' (M ∩ U) ⊆ closure (relInterior Bs (f '' (M ∩ U))) := by
  simpa [relInterior] using _root_.DifferentialGeometry.Topology.image_subset_closure_relInterior hU hcont hopen hM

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
    C.toChain.zeroDomainCuspCoreInteriorComplement ⊆ closure (interior C.toChain.zeroDomainCuspCoreInteriorComplement) :=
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

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
