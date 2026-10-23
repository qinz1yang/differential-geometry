import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceBasesV2
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceCoresSat
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.MixedBoundary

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

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  connectedSpace_interior_BDRY2

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Φ : BoundaryInteriorSlots_BIF S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

namespace BoundarySupplyCore

def zeroRadial_BIFc (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz W g δn n B oM) (k : S.ZeroIdx_BAUGC) : W.pieceInterior ⊤ → ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  letI := S.family.instMetricN
  letI := S.family.instChartedN
  letI := S.family.instMetricC
  (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial

end BoundarySupplyCore

namespace BoundaryGaf02Chain

def zeroMarker_BIFc (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ) (k : S.ZeroIdx_BAUGC)
    (p : W.Carrier) : ℝ :=
  (C.E p (Sum.inl (S.zeroTag_BAUGC k))).snd

def zeroCoord_BIFc (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ) (k : S.ZeroIdx_BAUGC)
    (p : W.Carrier) : ℝ :=
  ((C.E p (Sum.inl (S.zeroTag_BAUGC k))).fst : ℝ²) 0

def actualZeroDomain_BIFc (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (k : S.ZeroIdx_BAUGC) : Set W.Carrier :=
  (letI := inducedMetricSpace S.completion.metric
   Subtype.val '' ball k.1 (35 / 100 * S.zeroRadius_BAUGC k)) ∪
  {p | 9 / 10 * S.zeroRadius_BAUGC k ≤ C.zeroMarker_BIFc k p ∧
    C.zeroCoord_BIFc k p ≤ 2 / 5 * C.zeroMarker_BIFc k p}

def actualZeroFace_BIFc (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (k : S.ZeroIdx_BAUGC) : Set W.Carrier :=
  {p | 9 / 10 * S.zeroRadius_BAUGC k ≤ C.zeroMarker_BIFc k p ∧
    C.zeroCoord_BIFc k p = 2 / 5 * C.zeroMarker_BIFc k p}

end BoundaryGaf02Chain

structure BoundaryZeroDefining_BIFc (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ) :
    Type where
  defFn : S.ZeroIdx_BAUGC → W.Carrier → ℝ
  defFn_smooth : ∀ k, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (defFn k)
  defFn_regular : ∀ k p, defFn k p = 0 → mfderiv W.model 𝓘(ℝ, ℝ) (defFn k) p ≠ 0
  domain_eq : ∀ k, C.actualZeroDomain_BIFc k = {p | defFn k p ≤ 0}
  face_eq : ∀ k, C.actualZeroFace_BIFc k = {p | defFn k p = 0}
  frontier_eq : ∀ k, frontier (C.actualZeroDomain_BIFc k) = C.actualZeroFace_BIFc k
  ratio_near : ∀ k, ∃ O : Set W.Carrier, IsOpen O ∧ C.actualZeroFace_BIFc k ⊆ O ∧
    ∀ p ∈ O, 99 / 100 * S.zeroRadius_BAUGC k < C.zeroMarker_BIFc k p ∧
      defFn k p = C.zeroCoord_BIFc k p / C.zeroMarker_BIFc k p - 2 / 5
  transport : ∀ k, ∃ Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier,
    Ψ '' (Subtype.val '' {q | S.zeroRadial_BIFc k q ≤ 2 / 5}) = C.actualZeroDomain_BIFc k ∧
      Ψ '' (Subtype.val '' {q | S.zeroRadial_BIFc k q = 2 / 5}) = C.actualZeroFace_BIFc k

structure BoundaryActualZeroDomains_BIFc (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (Bs : BoundaryGaf02BasesV2 C) : Type extends BoundaryZeroDefining_BIFc C where
  domain_subset_ball : ∀ k, C.actualZeroDomain_BIFc k ⊆
    riemannianBallOf g k.1.val (S.zeroRadius_BAUGC k)
  zero_cover : ∀ k (q : W.pieceInterior ⊤),
    (letI := inducedMetricSpace S.completion.metric; dist q k.1) < 38 / 100 * S.zeroRadius_BAUGC k →
      q.val ∈ interior (C.actualZeroDomain_BIFc k)
  isCompact_domain : ∀ k, IsCompact (C.actualZeroDomain_BIFc k)
  pairwise_disjoint : Pairwise (Disjoint on C.actualZeroDomain_BIFc)
  face_param : ∀ k,
    (∃ e : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ClosureSphere.{0} → W.Carrier, IsSmoothEmbedding (𝓡 2) W.model ∞ e ∧
        range e = C.actualZeroFace_BIFc k) ∨
      ∃ e : Circle × Circle → W.Carrier, IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) W.model ∞ e ∧
        range e = C.actualZeroFace_BIFc k
  face_saturated : ∀ st : Fin 3, st ≠ 1 → ∀ p ∈ Bs.source st, ∀ q ∈ Bs.source st,
    C.stageMap st q = C.stageMap st p →
    p ∉ interior ((⋃ k, C.actualZeroDomain_BIFc k) ∪ C.cuspCores_BIF) →
    q ∉ interior ((⋃ k, C.actualZeroDomain_BIFc k) ∪ C.cuspCores_BIF)

namespace BoundaryActualZeroDomains_BIFc

variable {C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : BoundaryGaf02BasesV2 C}
  (Z : BoundaryActualZeroDomains_BIFc C Bs)

include Z in
theorem nonempty_frontier_homeomorph_BIFc (k : S.ZeroIdx_BAUGC) :
    Nonempty (frontier (C.actualZeroDomain_BIFc k) ≃ₜ Metric.sphere (0 : E3) 1) ∨
      Nonempty (frontier (C.actualZeroDomain_BIFc k) ≃ₜ Circle × Circle) := by
  rcases Z.face_param k with ⟨e, he, hr⟩ | ⟨e, he, hr⟩
  · exact Or.inl ⟨(Homeomorph.setCongr (Z.frontier_eq k)).trans
      (((he.isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hr)).symm.trans
        Homeomorph.ulift)⟩
  · exact Or.inr ⟨(Homeomorph.setCongr (Z.frontier_eq k)).trans
      ((he.isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hr)).symm⟩

def toInitialCoresSpec_BIFc : BoundaryInitialCoresSpec C where
  count := Fintype.card S.ZeroIdx_BAUGC
  core i := C.actualZeroDomain_BIFc ((Fintype.equivFin S.ZeroIdx_BAUGC).symm i)
  centre i := ((Fintype.equivFin S.ZeroIdx_BAUGC).symm i).1
  centre_mem i := (Set.Finite.mem_toFinset _).mp ((Fintype.equivFin S.ZeroIdx_BAUGC).symm i).2
  core_subset_ball i :=
    ⟨(Set.Finite.mem_toFinset _).mp ((Fintype.equivFin S.ZeroIdx_BAUGC).symm i).2,
      Z.domain_subset_ball _⟩
  zero_cover z hz := ⟨Fintype.equivFin S.ZeroIdx_BAUGC ⟨z, (Set.Finite.mem_toFinset _).mpr hz⟩,
    by rw [Equiv.symm_apply_apply], fun q hq => by
      rw [Equiv.symm_apply_apply]
      exact Z.zero_cover _ q hq⟩
  isCompact_core i := Z.isCompact_domain _
  pairwise_disjoint i j hij :=
    Z.pairwise_disjoint ((Fintype.equivFin S.ZeroIdx_BAUGC).symm.injective.ne hij)
  face_type i := Z.nonempty_frontier_homeomorph_BIFc _

theorem toInitialCoresSpec_union_BIFc :
    (⋃ i, Z.toInitialCoresSpec_BIFc.core i) = ⋃ k, C.actualZeroDomain_BIFc k :=
  (Fintype.equivFin S.ZeroIdx_BAUGC).symm.surjective.iUnion_comp C.actualZeroDomain_BIFc

def toSat_BIFc (Bs₁ : BoundaryGaf02Bases C) (hs : ∀ st, st ≠ 1 → Bs₁.source st = Bs.source st) :
    BoundaryInitialCoresSpecSat C Bs₁ where
  toBoundaryInitialCoresSpec := Z.toInitialCoresSpec_BIFc
  face_saturated := fun st hst p hp q hq hpq hpM => by
    rw [Z.toInitialCoresSpec_union_BIFc] at hpM ⊢
    exact Z.face_saturated st hst p (hs st hst ▸ hp) q (hs st hst ▸ hq) hpq hpM

end BoundaryActualZeroDomains_BIFc

namespace BoundaryGaf02Chain

variable {D : BoundaryAugmentedData S S.emptySlots_BIF}
  (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ)

theorem isEmpty_zeroIdx_BIFc (hz0 : letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    S.family.zero.centres = ∅) : IsEmpty S.ZeroIdx_BAUGC :=
  ⟨fun k => by
    exact Set.eq_empty_iff_forall_notMem.mp hz0 k.1 ((Set.Finite.mem_toFinset _).mp k.2)⟩

def emptyActualZeroDomains_BIFc (hc : ∀ st, S.stageCentres_BIF st = ∅)
    (hF : Continuous S.boundaryOriginalMap)
    (hz0 : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      S.family.zero.centres = ∅) :
    BoundaryActualZeroDomains_BIFc C (C.emptyBasesV2_BIFc hc hF) :=
  haveI := isEmpty_zeroIdx_BIFc (S := S) hz0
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

end BoundaryGaf02Chain

end DifferentialGeometry.Geometry.Collapse
