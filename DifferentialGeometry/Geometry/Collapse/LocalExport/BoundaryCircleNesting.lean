module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryDiskRimFibre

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
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
    Λz θ W g δn n B oM} {D : BoundaryAugmentedData S (actualSlots S)} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

namespace BoundaryStageChain

variable (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)

theorem stageMap_eq_proj_E (st : Fin 3) (p : W.Carrier) :
    C.stageMap st p = (actualSlots S).stageProj st (C.E p) :=
  rfl

theorem circle_stage_eq_E (p : W.Carrier) : C.stageMap 0 p = C.E p :=
  C.stageMap_zero_eq_E p

theorem data_eq_of_circle_eq {p q : W.Carrier}
    (h : C.stageMap 0 p = C.stageMap 0 q) :
    (∀ st : Fin 3, C.stageMap st p = C.stageMap st q) ∧
      C.heightRatio p = C.heightRatio q := by
  have hE : C.E p = C.E q := by
    rw [← C.circle_stage_eq_E, ← C.circle_stage_eq_E]
    exact h
  refine ⟨fun st => ?_, ?_⟩
  · rw [C.stageMap_eq_proj_E, C.stageMap_eq_proj_E, hE]
  · exact (C.edgeData_eq_of_stageMap_zero_eq h.symm).2.symm

end BoundaryStageChain

end DifferentialGeometry.Geometry.Collapse
