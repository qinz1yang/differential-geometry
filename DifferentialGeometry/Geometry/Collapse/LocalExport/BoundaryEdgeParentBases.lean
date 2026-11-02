import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeChart
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeBasesCore
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeFiberCharts
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimChart
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesCoreSourceDistance

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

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

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem edgeParentSet_subset_interior (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000) :
    C.edgeParentSet_near_four_delta ⊆ (W.interior : Set W.Carrier) := by
  intro p hp
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp.1
  obtain ⟨q, hq, -⟩ := C.edge_localization_near_four_delta hc hC j hj hp.2
  rw [← hq]
  exact q.property.2

include C in
theorem exists_edgeParent_of_core_eq (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000)
    (Bc : BoundaryStageBasesCore C.toChain) (U : Set W.Carrier) (hU : IsOpen U)
    (hcut : Bc.source 1 = U ∩ {p | C.toChain.heightRatio p ≤ 4 * Δ})
    (hsub : U ⊆ C.toChain.stageMap 1 ⁻¹' Bc.base 1)
    (hrk : ∀ p ∈ U, C.toChain.stageRank 1 p = 1) :
    ∃ P : BoundaryEdgeParent C.toChain Bc.source Bc.base, P.edgeParent = U := by
  refine ⟨C.edgeParentOfRim Bc.source Bc.base U hU hcut hsub hrk fun p hp hT => ?_, rfl⟩
  have hpX : p ∈ Bc.source 1 := by
    rw [hcut]
    exact ⟨hp, le_of_eq hT⟩
  obtain ⟨q, rfl, j, hj, hd, hη, ht⟩ := Bc.edge_localization p hpX
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj' : j ∈ S.family.edgeB.centres := hj
  exact C.rim_surjective hc hC hε0 hε hγc hγc1 hβc1
    ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩ hd hη ht hT

include C in
theorem exists_bases_wholeFiberSpec_and_edgeParent_eq_of_core (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000)
    (Bc : BoundaryStageBasesCore C.toChain)
    (hplat : ∀ st, ∀ p ∈ Bc.source st,
      (actualSlots S).cutoff st (C.toChain.stage st.castSucc p) = 1)
    (hbase : ∀ st, Bc.base st =
      C.toChain.later st '' (C.toChain.nativeStageMap st '' Bc.source st))
    (hemb : ∀ st, Topology.IsEmbedding
      (fun x : C.toChain.nativeStageMap st '' Bc.source st => C.toChain.later st x))
    (U : Set W.Carrier) (hU : IsOpen U)
    (hcut : Bc.source 1 = U ∩ {p | C.toChain.heightRatio p ≤ 4 * Δ})
    (hsub : U ⊆ C.toChain.stageMap 1 ⁻¹' Bc.base 1)
    (hrk : ∀ p ∈ U, C.toChain.stageRank 1 p = 1)
    (hcirc : ∀ y ∈ Bc.base 0, SmoothProductChartAt W.model (𝓡 1) (F := Circle) 2
      (C.toChain.stageMap 0) (Bc.source 0) (Bc.base 0) y)
    (hslim : ∀ y ∈ Bc.base 2,
      SmoothProductChartAt W.model (𝓡 2) (F := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ClosureSphere.{0}) 1
          (C.toChain.stageMap 2) (Bc.source 2) (Bc.base 2) y ∨
        SmoothProductChartAt W.model ((𝓡 1).prod (𝓡 1)) (F := Circle × Circle) 1
          (C.toChain.stageMap 2) (Bc.source 2) (Bc.base 2) y)
    (hedge : ∀ y ∈ Bc.base 1, SmoothDiskChartAt W.model 1 (C.toChain.stageMap 1)
      C.toChain.heightRatio (4 * Δ) (Bc.source 1) (Bc.base 1) y)
    (hbuf : ∀ st, Bc.source st ⊆ {p | ENNReal.ofReal 5 < distanceToBoundary W g p}) :
    ∃ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs ∧
      Bs.edgeParent = U := by
  obtain ⟨P, hP⟩ := C.exists_edgeParent_of_core_eq hc hC hε0 hε hγc hγc1 hβc1 Bc U hU hcut
    hsub hrk
  exact ⟨{ toBoundaryStageBasesCore := Bc
           split := C.toChain.laterSplit Bc.source Bc.base hplat hbase hemb
           parent := P }, ⟨hcirc, hslim, hedge, hbuf⟩, hP⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
