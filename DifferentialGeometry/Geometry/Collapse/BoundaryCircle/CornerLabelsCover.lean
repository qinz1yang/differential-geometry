module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.CornerLabels
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryDecompositionSourceBufferedFive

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

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem circleLabels_cover_fibre (dec : BoundaryDecompositionSourceBufferedFive C.toChain) {rd : ℝ}
    (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (hrem : dec.slim.remainder ⊆ dec.bases.source 0)
    (hsat : dec.slim.remainder = dec.bases.source 0 ∩
      C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' dec.slim.remainder)) :
    ∀ y ∈ C.toChain.stageMap 0 '' dec.slim.remainder, (dec.bases.fibre 0 y).Nonempty ∧
      dec.bases.fibre 0 y ⊆ dec.slim.remainder ∧ (circleLabelsAt dec.slim y).card ≤ 2 ∧
      ∀ f : CircleFaceLabel dec.slim, dec.bases.fibre 0 y ⊆ circleFaceSet dec.slim f →
        f ∈ circleLabelsAt dec.slim y := by
  intro y hy
  exact ⟨circleFibre_nonempty hrem hy, circleFibre_subset_remainder hsat hy,
    (C.card_circleLabelsAt_le_two dec.zero hrd hrd4 hrdc hprem hθ dec.slim hrem hsat hy).2.2,
    fun f hf => mem_circleLabelsAt.mpr hf⟩

theorem circleLabels_surjective_mvfderiv (dec : BoundaryDecompositionSourceBufferedFive C.toChain) {rd : ℝ}
    (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (hrem : dec.slim.remainder ⊆ dec.bases.source 0)
    (hsat : dec.slim.remainder = dec.bases.source 0 ∩
      C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' dec.slim.remainder))
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hy : y ∈ C.toChain.stageMap 0 '' dec.slim.remainder) {ℓ : dec.slim.EdgeFaceLabel}
    (hℓ : dec.bases.fibre 0 y ⊆ dec.slim.edgeFaceSet ℓ) {p : W.Carrier}
    (hp : p ∈ dec.bases.source 1) (hz : dec.edge.faceFun ℓ (C.toChain.stageMap 1 p) = 0)
    (hT : C.toChain.heightRatio p = 4 * Δ) :
    Surjective fun v : TangentSpace W.model p => fun f : circleLabelsAt dec.slim y =>
      mvfderiv W.model (fun q => C.circleFaceFun dec.edge f (C.toChain.stageMap 0 q)) p v := by
  refine C.circleFaceFuns_surjective dec.edge (fun f hf => ?_) hp hz hT
  rw [mem_circleLabelsAt] at hf
  rcases f with ℓ' | u
  · exact Or.inl (congrArg Sum.inl (C.horizontalLabel_unique_of_mem_image dec.zero hrd hrd4
      hrdc hprem hθ dec.slim hrem hsat hy hf hℓ))
  · exact Or.inr rfl

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
