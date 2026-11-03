module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.ZeroLocalModel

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
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

theorem edgeFaceSet_iff_of_E_eq {C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj}
    {Bs : Bases C.toChain}
    {Kc : CompactSlimChoice Bs} {ℓ : Kc.EdgeFaceLabel} {p q : W.Carrier}
    (hE : C.toChain.E q = C.toChain.E p) :
    q ∈ Kc.edgeFaceSet ℓ ↔ p ∈ Kc.edgeFaceSet ℓ := by
  have hst : ∀ st, C.toChain.stageMap st q = C.toChain.stageMap st p := fun st => by
    change (actualSlots S).stageProj st (C.toChain.E q) =
      (actualSlots S).stageProj st (C.toChain.E p)
    rw [hE]
  rcases ℓ with k | i | ⟨j, e⟩
  · change (9 / 10 * S.zeroRadius k ≤ (C.toChain.E q (Sum.inl (S.zeroTag k))).snd ∧
        ((C.toChain.E q (Sum.inl (S.zeroTag k))).fst : ℝ²) 0 =
          2 / 5 * (C.toChain.E q (Sum.inl (S.zeroTag k))).snd) ↔
      (9 / 10 * S.zeroRadius k ≤ (C.toChain.E p (Sum.inl (S.zeroTag k))).snd ∧
        ((C.toChain.E p (Sum.inl (S.zeroTag k))).fst : ℝ²) 0 =
          2 / 5 * (C.toChain.E p (Sum.inl (S.zeroTag k))).snd)
    rw [hE]
  · change (9 / 10 ≤ (augmentedBoundaryCoord i (C.toChain.E q)).2 ∧
        (augmentedBoundaryCoord i (C.toChain.E q)).1 =
          40 * (augmentedBoundaryCoord i (C.toChain.E q)).2) ↔
      (9 / 10 ≤ (augmentedBoundaryCoord i (C.toChain.E p)).2 ∧
        (augmentedBoundaryCoord i (C.toChain.E p)).1 =
          40 * (augmentedBoundaryCoord i (C.toChain.E p)).2)
    rw [hE]
  · change q ∈ Bs.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {_} ↔
      p ∈ Bs.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {_}
    rw [Bs.slim_source_eq]
    simp only [mem_inter_iff, mem_preimage, hst 2]

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem fibre_subset_circleFace_of_mem {Bs : Bases C.toChain}
    {Kc : CompactSlimChoice Bs}
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hM : Bs.fibre 0 y ⊆ Kc.M₂) (f : CircleFaceLabel Kc) {p : W.Carrier}
    (hp : p ∈ Bs.fibre 0 y) (hpf : p ∈ circleFaceSet Kc f) :
    Bs.fibre 0 y ⊆ circleFaceSet Kc f := by
  rcases f with ℓ | u
  · intro q hq
    have hE : C.toChain.E q = C.toChain.E p := by
      rw [← C.toChain.stageMap_zero_eq_E, ← C.toChain.stageMap_zero_eq_E]
      exact (hq.2 : C.toChain.stageMap 0 q = y).trans (hp.2 : C.toChain.stageMap 0 p = y).symm
    exact (edgeFaceSet_iff_of_E_eq hE).mpr hpf
  · exact C.fibre_subset_verticalFace hM hp hpf

theorem fibre_disjoint_faces_of_labels_empty {Bs : Bases C.toChain}
    {Kc : CompactSlimChoice Bs}
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hM : Bs.fibre 0 y ⊆ Kc.M₂) (hL : circleLabelsAt Kc y = ∅) (f : CircleFaceLabel Kc) :
    Disjoint (Bs.fibre 0 y) (circleFaceSet Kc f) := by
  refine Set.disjoint_left.mpr fun p hp hpf => ?_
  have hf : f ∈ circleLabelsAt Kc y :=
    mem_circleLabelsAt.mpr (C.fibre_subset_circleFace_of_mem hM f hp hpf)
  rw [hL] at hf
  exact Finset.notMem_empty f hf

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
