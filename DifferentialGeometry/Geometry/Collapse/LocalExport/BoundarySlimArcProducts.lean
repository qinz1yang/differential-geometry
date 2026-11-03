module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimArcProductEmbedding
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimArcCover

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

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

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem exists_slimD3Products (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (hεr : εr < 1 / 2) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∃ (N : ℕ) (γ : Fin N → SmoothEmbeddedBaseArc (dec.bases.base 2)),
      (Pairwise fun i j => Disjoint ((γ i).toFun '' Icc 0 1) ((γ j).toFun '' Icc 0 1)) ∧
      (⋃ i, (γ i).toFun '' Icc 0 1 = dec.slim.K₃ ∩ dec.bases.slimBaseDomain) ∧
      ∀ i, (∃ m : ClosureSphere.{0} × Icc (0 : ℝ) 1 → W.Carrier,
        ContMDiff ((𝓡 2).prod (𝓡∂ 1)) W.model ∞ m ∧ Injective m ∧
        (∀ z, Injective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) W.model m z)) ∧
        (∀ z, C.toChain.stageMap 2 (m z) = (γ i).toFun z.2) ∧
        range m = dec.bases.source 2 ∩
          C.toChain.stageMap 2 ⁻¹' ((γ i).toFun '' Icc 0 1) ∧
        ∀ b, range (fun z => m (z, iccEnd b)) =
          dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {(γ i).toFun (iccEnd b)}) ∨
      (∃ m : Torus × Icc (0 : ℝ) 1 → W.Carrier,
        ContMDiff (torusModel.prod (𝓡∂ 1)) W.model ∞ m ∧ Injective m ∧
        (∀ z, Injective (mfderiv (torusModel.prod (𝓡∂ 1)) W.model m z)) ∧
        (∀ z, C.toChain.stageMap 2 (m z) = (γ i).toFun z.2) ∧
        range m = dec.bases.source 2 ∩
          C.toChain.stageMap 2 ⁻¹' ((γ i).toFun '' Icc 0 1) ∧
        ∀ b, range (fun z => m (z, iccEnd b)) =
          dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {(γ i).toFun (iccEnd b)}) := by
  have harcs := C.exists_slimD3Arcs dec hεr hrd hrd4 hrdc hprem hθ
  obtain ⟨N, γ, hdisj, hunion, -, -⟩ := harcs
  have hsub := C.exists_slimSubmersion dec
  obtain ⟨P, hP⟩ := hsub
  refine ⟨N, γ, hdisj, hunion, ?_⟩
  intro i
  exact C.exists_arcProduct dec P hP (γ i)

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
