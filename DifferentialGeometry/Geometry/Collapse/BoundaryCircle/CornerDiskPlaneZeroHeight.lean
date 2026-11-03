module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.CornerDiskPlane
public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.CornerIndependenceFaceHeight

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

theorem surjective_zeroDefFn_height_of_disk {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    (k : S.ZeroIdx) {p : W.Carrier} (hp : p ∈ Bs.source 1)
    (hT : C.toChain.heightRatio p = 4 * Δ)
    (hdisk : Bs.fibre 1 (C.toChain.stageMap 1 p) ⊆ C.toChain.actualZeroFace k) :
    Surjective fun v : TangentSpace W.model p =>
      (mvfderiv W.model (Z.defFn k) p v, mvfderiv W.model C.toChain.heightRatio p v) := by
  obtain ⟨P, hP, hfP, hGP⟩ := C.exists_edgeDiskPlane WF hp
  have hzero : ∀ q ∈ Bs.fibre 1 (C.toChain.stageMap 1 p), Z.defFn k q = 0 := fun q hq => by
    have h := hdisk hq
    rw [Z.face_eq k] at h
    exact h
  have hpk : p ∈ C.toChain.actualZeroFace k := hdisk ⟨hp, rfl⟩
  have hFP := hGP (Z.defFn k) ((Z.defFn_smooth k p).mdifferentiableAt (by simp))
    fun q hq => by rw [hzero q hq, hzero p ⟨hp, rfl⟩]
  exact C.surjective_zeroDefFn_height_of_plane Z k (Bs.source_one_subset_edgeParent hp)
    hT hpk P hP hFP hfP

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
