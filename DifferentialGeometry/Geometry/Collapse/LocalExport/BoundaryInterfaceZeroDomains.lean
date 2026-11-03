module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceBaseSplitting
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceCoresSat
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.MixedBoundary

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
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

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
    δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

namespace BoundarySupplyCore

def zeroRadial (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz W g δn n B oM) (k : S.ZeroIdx) : W.pieceInterior ⊤ → ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  letI := S.family.instMetricN
  letI := S.family.instChartedN
  letI := S.family.instMetricC
  (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial

end BoundarySupplyCore

namespace BoundaryStageChain

def zeroMarker (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ) (k : S.ZeroIdx)
    (p : W.Carrier) : ℝ :=
  (C.E p (Sum.inl (S.zeroTag k))).snd

def zeroCoord (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ) (k : S.ZeroIdx)
    (p : W.Carrier) : ℝ :=
  ((C.E p (Sum.inl (S.zeroTag k))).fst : ℝ²) 0

def actualZeroDomain (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
    (k : S.ZeroIdx) : Set W.Carrier :=
  (letI := inducedMetricSpace S.completion.metric
   Subtype.val '' ball k.1 (35 / 100 * S.zeroRadius k)) ∪
  {p | 9 / 10 * S.zeroRadius k ≤ C.zeroMarker k p ∧
    C.zeroCoord k p ≤ 2 / 5 * C.zeroMarker k p}

def actualZeroFace (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
    (k : S.ZeroIdx) : Set W.Carrier :=
  {p | 9 / 10 * S.zeroRadius k ≤ C.zeroMarker k p ∧
    C.zeroCoord k p = 2 / 5 * C.zeroMarker k p}

end BoundaryStageChain

structure BoundaryZeroDefining (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ) :
    Type where
  defFn : S.ZeroIdx → W.Carrier → ℝ
  defFn_smooth : ∀ k, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (defFn k)
  defFn_regular : ∀ k p, defFn k p = 0 → mfderiv W.model 𝓘(ℝ, ℝ) (defFn k) p ≠ 0
  domain_eq : ∀ k, C.actualZeroDomain k = {p | defFn k p ≤ 0}
  face_eq : ∀ k, C.actualZeroFace k = {p | defFn k p = 0}
  frontier_eq : ∀ k, frontier (C.actualZeroDomain k) = C.actualZeroFace k
  ratio_near : ∀ k, ∃ O : Set W.Carrier, IsOpen O ∧ C.actualZeroFace k ⊆ O ∧
    ∀ p ∈ O, 99 / 100 * S.zeroRadius k < C.zeroMarker k p ∧
      defFn k p = C.zeroCoord k p / C.zeroMarker k p - 2 / 5
  transport : ∀ k, ∃ Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier,
    Ψ '' (Subtype.val '' {q | S.zeroRadial k q ≤ 2 / 5}) = C.actualZeroDomain k ∧
      Ψ '' (Subtype.val '' {q | S.zeroRadial k q = 2 / 5}) = C.actualZeroFace k

structure BoundaryZeroDomains (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
    (Bs : Bases C) : Type extends BoundaryZeroDefining C where
  domain_subset_ball : ∀ k, C.actualZeroDomain k ⊆
    riemannianBallOf g k.1.val (S.zeroRadius k)
  zero_cover : ∀ k (q : W.pieceInterior ⊤),
    (letI := inducedMetricSpace S.completion.metric; dist q k.1) < 38 / 100 * S.zeroRadius k →
      q.val ∈ interior (C.actualZeroDomain k)
  isCompact_domain : ∀ k, IsCompact (C.actualZeroDomain k)
  pairwise_disjoint : Pairwise (Disjoint on C.actualZeroDomain)
  face_param : ∀ k,
    (∃ e : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ClosureSphere.{0} → W.Carrier, IsSmoothEmbedding (𝓡 2) W.model ∞ e ∧
        range e = C.actualZeroFace k) ∨
      ∃ e : Circle × Circle → W.Carrier, IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) W.model ∞ e ∧
        range e = C.actualZeroFace k
  face_saturated : ∀ st : Fin 3, st ≠ 1 → ∀ p ∈ Bs.source st, ∀ q ∈ Bs.source st,
    C.stageMap st q = C.stageMap st p →
    p ∉ interior ((⋃ k, C.actualZeroDomain k) ∪ C.cuspCores) →
    q ∉ interior ((⋃ k, C.actualZeroDomain k) ∪ C.cuspCores)

namespace BoundaryZeroDomains

variable {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
  (Z : Collapse.BoundaryZeroDomains C Bs)

include Z in
theorem nonempty_frontier_homeomorph (k : S.ZeroIdx) :
    Nonempty (frontier (C.actualZeroDomain k) ≃ₜ Metric.sphere (0 : E3) 1) ∨
      Nonempty (frontier (C.actualZeroDomain k) ≃ₜ Circle × Circle) := by
  rcases Z.face_param k with ⟨e, he, hr⟩ | ⟨e, he, hr⟩
  · exact Or.inl ⟨(Homeomorph.setCongr (Z.frontier_eq k)).trans
      (((he.isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hr)).symm.trans
        Homeomorph.ulift)⟩
  · exact Or.inr ⟨(Homeomorph.setCongr (Z.frontier_eq k)).trans
      ((he.isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hr)).symm⟩

def toInitialCoresSpec : BoundaryInitialCoresSpec C where
  count := Fintype.card S.ZeroIdx
  core i := C.actualZeroDomain ((Fintype.equivFin S.ZeroIdx).symm i)
  centre i := ((Fintype.equivFin S.ZeroIdx).symm i).1
  centre_mem i := (Set.Finite.mem_toFinset _).mp ((Fintype.equivFin S.ZeroIdx).symm i).2
  core_subset_ball i :=
    ⟨(Set.Finite.mem_toFinset _).mp ((Fintype.equivFin S.ZeroIdx).symm i).2,
      Z.domain_subset_ball _⟩
  zero_cover z hz := ⟨Fintype.equivFin S.ZeroIdx ⟨z, (Set.Finite.mem_toFinset _).mpr hz⟩,
    by rw [Equiv.symm_apply_apply], fun q hq => by
      rw [Equiv.symm_apply_apply]
      exact Z.zero_cover _ q hq⟩
  isCompact_core i := Z.isCompact_domain _
  pairwise_disjoint i j hij :=
    Z.pairwise_disjoint ((Fintype.equivFin S.ZeroIdx).symm.injective.ne hij)
  face_type i := Z.nonempty_frontier_homeomorph _

theorem toInitialCoresSpec_union :
    (⋃ i, Z.toInitialCoresSpec.core i) = ⋃ k, C.actualZeroDomain k :=
  (Fintype.equivFin S.ZeroIdx).symm.surjective.iUnion_comp C.actualZeroDomain

def toSat (Bs₁ : BoundaryStageBases C) (hs : ∀ st, st ≠ 1 → Bs₁.source st = Bs.source st) :
    BoundaryInitialCoresSpecSat C Bs₁ where
  toBoundaryInitialCoresSpec := Z.toInitialCoresSpec
  face_saturated := fun st hst p hp q hq hpq hpM => by
    rw [Z.toInitialCoresSpec_union] at hpM ⊢
    exact Z.face_saturated st hst p (hs st hst ▸ hp) q (hs st hst ▸ hq) hpq hpM

end BoundaryZeroDomains

namespace BoundaryStageChain

variable {D : BoundaryAugmentedData S S.emptySlots}
  (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)

theorem isEmpty_zeroIdx (hz0 : letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    S.family.zero.centres = ∅) : IsEmpty S.ZeroIdx :=
  ⟨fun k => by
    exact Set.eq_empty_iff_forall_notMem.mp hz0 k.1 ((Set.Finite.mem_toFinset _).mp k.2)⟩

def emptyZeroDomains (hc : ∀ st, S.stageCentres st = ∅)
    (hF : Continuous S.boundaryOriginalMap)
    (hz0 : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      S.family.zero.centres = ∅) :
    BoundaryZeroDomains C (C.emptyBases hc hF) :=
  haveI := isEmpty_zeroIdx (S := S) hz0
  { defFn := fun _ _ => 0
    defFn_smooth := fun k => isEmptyElim k
    defFn_regular := fun k => isEmptyElim k
    domain_eq := fun k => isEmptyElim k
    face_eq := fun k => isEmptyElim k
    frontier_eq := fun k => isEmptyElim k
    ratio_near := fun k => isEmptyElim k
    transport := fun k => isEmptyElim k
    domain_subset_ball := fun k => isEmptyElim k
    zero_cover := fun k => isEmptyElim k
    isCompact_domain := fun k => isEmptyElim k
    pairwise_disjoint := fun k => isEmptyElim k
    face_param := fun k => isEmptyElim k
    face_saturated := fun _ _ p hp => (notMem_empty p hp).elim }

end BoundaryStageChain

end DifferentialGeometry.Geometry.Collapse
