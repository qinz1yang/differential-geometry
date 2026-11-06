module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCornerConstancy
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryResidualFaceDefiningFunction
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimsOfPrimitives

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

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

section CornerFacts

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
  {dec : BoundaryDecompositionSourceBufferedFive C.toChain} {zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec}
  (P : BoundaryStageGeometryOfBufferedDecomposition zc) (R : CutRows P.stageGeometry P.cut)

include C in
theorem exists_cornerFacts_nonNew (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (cov : CutCoverFacts P.stageGeometry P.cut)
    (hι : ContMDiff (𝓡 1) 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞
      P.ιedge)
    (F : JunctionFaceFacts P.stageGeometry P.cut R)
    (G : JunctionRimFacts P.stageGeometry P.cut R) (e : R.edge.EdgeEnd)
    (hlab : ∀ en : R.slimPieces.NewEnd, F.horizontal e ≠ .inr en) :
    Nonempty (CornerDescent F G e) ∧
      ∃ K : CornerRank F G e, Nonempty (CornerDescended K) := by
  obtain ⟨d⟩ := C.exists_cornerDescent_nonNew P R F G e hlab
  refine ⟨⟨d⟩, ?_⟩
  rcases hF : F.horizontal e with ⟨nbr, hnbr⟩ | en
  · rcases nbr with ⟨i, Fm⟩ | ⟨bc, Fm, hFm⟩
    · obtain ⟨b, U, heU, hb, hbreg, hCU, N', hN'o, hrim, hNeq⟩ :=
        C.hprim_zero P R geom cov hι F e i (by rw [hF]; rfl)
      exact CutRows.cornerRankDescended_of_primitive (R := R) (F := F) (G := G) cov (C.neighbourSet_inter_slimSet_subset_relInt geom P) e d b U
        heU hb hbreg hCU ⟨N', hN'o, hrim, hNeq⟩
    · obtain ⟨b, U, heU, hb, hbreg, hCU, N', hN'o, hrim, hNeq⟩ :=
        C.hprim_cusp P R geom cov hι F e bc (by rw [hF]; rfl) (by rw [hF]; rfl)
      exact CutRows.cornerRankDescended_of_primitive (R := R) (F := F) (G := G) cov (C.neighbourSet_inter_slimSet_subset_relInt geom P) e d b U
        heU hb hbreg hCU ⟨N', hN'o, hrim, hNeq⟩
  · exact absurd hF (hlab en)

end BoundaryStageChainWithBounds

end CornerFacts

end DifferentialGeometry.Geometry.Collapse
