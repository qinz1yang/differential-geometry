module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceFibres
public import DifferentialGeometry.Topology.Manifold.OneManifold.GraphAtlasOfImmersion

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
    δn n B oM} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

section ProductChart

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [TopologicalSpace M] [ChartedSpace HM M] {IM : ModelWithCorners ℝ EM HM}
  {EF HF F : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [TopologicalSpace HF]
  [TopologicalSpace F] [ChartedSpace HF F] {IF : ModelWithCorners ℝ EF HF}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem SmoothProductChartAt.exists_base_immersion {f : M → H} {X : Set M} {Bs : Set H}
    {y : H} (h : SmoothProductChartAt IM IF (F := F) 1 f X Bs y) :
    ∃ (σ : EuclideanSpace ℝ (Fin 1) → H) (O : Set H), σ 0 = y ∧ ContDiff ℝ ∞ σ ∧ IsEmbedding σ ∧
      (∀ x, Injective (fderiv ℝ σ x)) ∧ IsOpen O ∧ range σ = Bs ∩ O := by
  obtain ⟨σ, -, O, h0, hs, he, hi, hO, hr, -⟩ := h
  exact ⟨σ, O, h0, hs, he, hi, hO, hr⟩

end ProductChart

theorem WholeFiberSpec.slimBase_graphAtlas {Φ : BoundaryInteriorSlots S}
    {D : BoundaryAugmentedData S Φ} {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
    {Bs : Bases C} (WF : WholeFiberSpec C Bs) :
    Nonempty (GraphAtlas1 (Bs.base 2) (Bs.base 2)) := by
  refine exists_graphAtlas_of_immersions fun y hy => ?_
  rcases WF.slim_chart y hy with h | h
  · exact h.exists_base_immersion
  · exact h.exists_base_immersion

theorem exists_graphAtlas_euclidLine :
    Nonempty (GraphAtlas1 (univ : Set (EuclideanSpace ℝ (Fin 1)))
      (univ : Set (EuclideanSpace ℝ (Fin 1)))) := by
  refine exists_graphAtlas_of_immersions fun y _ => ⟨fun x => x + y, univ, by simp, ?_, ?_, ?_,
    isOpen_univ, ?_⟩
  · exact contDiff_id.add contDiff_const
  · exact (Homeomorph.addRight y).isEmbedding
  · intro x
    rw [fderiv_add_const, fderiv_fun_id]
    exact injective_id
  · rw [univ_inter]
    exact (Equiv.addRight y).surjective.range_eq

namespace BoundaryStageChain

variable {D : BoundaryAugmentedData S S.emptySlots}
  (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
  (hc : ∀ st, S.stageCentres st = ∅) (hF : Continuous S.boundaryOriginalMap)

theorem emptySlimBase_graphAtlas :
    Nonempty (GraphAtlas1 ((C.emptyBases hc hF).base 2)
      ((C.emptyBases hc hF).base 2)) :=
  (C.emptyWholeFiberSpec hc hF).slimBase_graphAtlas

end BoundaryStageChain

end DifferentialGeometry.Geometry.Collapse
