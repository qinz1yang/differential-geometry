module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceFibres
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceZeroDomains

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
    δn n B oM} {D : BoundaryAugmentedData S S.emptySlots} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

theorem emptyInterface (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
    (hc : ∀ st, S.stageCentres st = ∅) (hF : Continuous S.boundaryOriginalMap)
    (hz0 : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      S.family.zero.centres = ∅) :
    ∃ Bs : Bases C, WholeFiberSpec C Bs ∧
      Nonempty (BoundaryZeroDomains C Bs) :=
  ⟨C.emptyBases hc hF, C.emptyWholeFiberSpec hc hF,
    ⟨C.emptyZeroDomains hc hF hz0⟩⟩

theorem exists_wholeFiberSpec_initialCoresSpec_of_empty (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
    (hc : ∀ st, S.stageCentres st = ∅) (hF : Continuous S.boundaryOriginalMap)
    (hz0 : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      S.family.zero.centres = ∅) :
    ∃ Bs₁ : BoundaryStageBases C, BoundaryWholeFiberSpec C Bs₁ ∧
      Nonempty (BoundaryInitialCoresSpecSat C Bs₁) := by
  let Bs := C.emptyBases hc hF
  let Bs₁ : BoundaryStageBases C :=
    Bs.toBoundaryBases (Bs.base_subset_zeroSet_of_later_id fun _ => rfl)
  refine ⟨Bs₁, (C.emptyWholeFiberSpec hc hF).toBoundaryWholeFiberSpec Bs₁ rfl rfl
    fun y hy => (notMem_empty y hy).elim, ⟨?_⟩⟩
  exact (C.emptyZeroDomains hc hF hz0).toSat Bs₁ fun _ _ => rfl

end DifferentialGeometry.Geometry.Collapse
