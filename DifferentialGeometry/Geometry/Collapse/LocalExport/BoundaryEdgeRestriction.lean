import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRimFacePartition
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeLabelJoint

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

namespace BoundaryStageChainWithBounds

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem exists_boundaryRelativeEdgeRestriction {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs) :
    ∃ er : RelativeEdgeRestriction Kc, ∀ ℓ, ∀ y ∈ Bs.base 1, er.faceFun ℓ y = 0 →
      ∃ O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)), IsOpen O ∧
        y ∈ O ∧ ContDiffOn ℝ ∞ (er.faceFun ℓ) O := by
  classical
  choose h hcont hsgn hG hsm using
    fun ℓ : Kc.EdgeFaceLabel => C.exists_labelFun WF Z hrd hrd4 hrdc hprem hθ Kc ℓ
  have hf₂ : Continuous (C.toChain.stageMap 1) := (C.stageMap_contMDiff 1).continuous
  have himg : ∀ p ∈ Bs.source 1, C.toChain.stageMap 1 p ∈ Bs.base 1 := fun p hp =>
    Bs.image_eq 1 ▸ mem_image_of_mem _ hp
  have hnonneg : ∀ p ∈ Kc.M₂ ∩ Bs.source 1, ∀ ℓ, 0 ≤ h ℓ (C.toChain.stageMap 1 p) :=
    fun p hp ℓ => not_lt.mp fun hneg =>
      C.not_mem_labelRemoved_of_mem_M₂ WF Kc hp.1 ℓ ((hsgn ℓ p hp.2).1.mp hneg)
  have hlabel : ∀ ℓ, ∀ p ∈ Kc.M₂ ∩ Bs.source 1, h ℓ (C.toChain.stageMap 1 p) = 0 →
      p ∈ Kc.edgeFaceSet ℓ := fun ℓ p hp h0 =>
    C.mem_edgeFaceSet_of_mem_labelZero WF Kc hp.1 ℓ ((hsgn ℓ p hp.2).2.1.mp h0)
  have hbase : C.toChain.stageMap 1 '' (Kc.M₂ ∩ Bs.source 1) =
      {y ∈ Bs.base 1 | ∀ ℓ, 0 ≤ h ℓ y} := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨himg p hp.2, hnonneg p hp⟩
    · rintro ⟨hy, hnn⟩
      obtain ⟨p, hpX, rfl⟩ : y ∈ C.toChain.stageMap 1 '' Bs.source 1 := (Bs.image_eq 1).symm ▸ hy
      refine ⟨p, ⟨?_, hpX⟩, rfl⟩
      by_contra hpM
      obtain ⟨ℓ, hℓ⟩ := C.exists_labelRemoved_of_not_mem_M₂ WF hrd hrd4 hrdc hprem hθ Kc hpM
      exact absurd ((hsgn ℓ p hpX).1.mpr hℓ) (not_lt.mpr (hnn ℓ))
  have hM₂c : IsClosed Kc.M₂ := isClosed_sdiff_relInterior C.toChain.isClosed_M₁ Kc.piece
  refine ⟨{ faceFun := h
            saturated := C.edgePiece_saturated WF Z hrd hrd4 hrdc hprem hθ Kc
            base_eq := hbase
            face_continuousOn := fun ℓ => (hcont ℓ).comp hf₂.continuousOn himg
            face_smooth := fun ℓ p hp h0 => (hsm ℓ p hp h0).1
            regular := fun ℓ p hp h0 => (hsm ℓ p hp h0).2.1
            transverse := fun ℓ p hp h0 hT => (hsm ℓ p hp h0).2.2 hT
            face_label := hlabel
            face_complete := ?_
            local_single := ?_ }, hG⟩
  · intro p hp
    have hpM : p ∈ Kc.M₂ := hM₂c.frontier_subset hp.1
    obtain ⟨ℓ, hℓ⟩ := C.exists_label_of_mem_frontier_M₂ WF Z hrd hrd4 hrdc hprem hθ Kc hp.1 hpM
    exact ⟨ℓ, (hsgn ℓ p hp.2).2.1.mpr (C.mem_labelZero_of_mem_edgeFaceSet Kc ℓ hℓ)⟩
  · rintro y ⟨p, hp, rfl⟩ ℓ hyℓ
    have hpℓ : p ∈ Kc.edgeFaceSet ℓ := hlabel ℓ p hp hyℓ
    have hpos : ∀ ℓ', ℓ' ≠ ℓ → 0 < h ℓ' (C.toChain.stageMap 1 p) := by
      intro ℓ' hne
      rcases (hnonneg p hp ℓ').lt_or_eq with hlt | h0
      · exact hlt
      · exact (Set.disjoint_left.mp
          (C.edgeFaceSet_disjoint_inter_M₂ Z hrd hrd4 hrdc hprem hθ Kc ℓ ℓ' (Ne.symm hne))
          ⟨hpℓ, hp.1⟩ ⟨hlabel ℓ' p hp h0.symm, hp.1⟩).elim
    have hev : ∀ᶠ y' in 𝓝[Bs.base 1] (C.toChain.stageMap 1 p),
        ∀ ℓ', ℓ' ≠ ℓ → 0 < h ℓ' y' := by
      rw [Filter.eventually_all]
      intro ℓ'
      by_cases hne : ℓ' = ℓ
      · exact Filter.Eventually.of_forall fun _ hne' => absurd hne hne'
      · have hcw : ContinuousWithinAt (h ℓ') (Bs.base 1) (C.toChain.stageMap 1 p) :=
          (hcont ℓ') _ (himg p hp.2)
        exact (hcw.eventually (lt_mem_nhds (hpos ℓ' hne))).mono fun y' hy' _ => hy'
    obtain ⟨O, hO, hyO, hsub⟩ := mem_nhdsWithin.mp hev
    exact ⟨O, hO, hyO, fun ℓ' hne y' hy' => hsub hy' ℓ' hne⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
