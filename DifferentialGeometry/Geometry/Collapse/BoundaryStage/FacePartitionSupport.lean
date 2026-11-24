module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.LocalRowsLayer
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryDiskRimFibreWholeFiber
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgePieceCompact
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryHorizontalFace
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreSupply
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceStratification
public import DifferentialGeometry.Topology.Surface.Recognition.EmbeddedFacePartition
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions
public import DifferentialGeometry.Topology.Ehresmann.CircleBaseCurveHalfChart
public import DifferentialGeometry.Topology.Surface.Recognition.PartitionOfHalfCharts

@[expose] public section


noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold
attribute [local instance] DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc
  DifferentialGeometry.Topology.Handle.closedCellIsManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g}
  {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : Slots P M F} {D : AugmentedData P M Bscale F Φ}
  {Γ Sg eg : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

local notation "BI" => BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)
local notation "BA" => BoundaryAmbient BI (Fin P.cusp.count)

namespace BaseFaces

theorem edgeFaceSet_disjoint_inter_M₂
    (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : Bases C.toChain} (Z : BoundaryZeroDomains C.toChain Bs) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs)
    (ℓ ℓ' : Kc.EdgeFaceLabel) (hne : ℓ ≠ ℓ') :
    Disjoint (Kc.edgeFaceSet ℓ ∩ Kc.M₂) (Kc.edgeFaceSet ℓ' ∩ Kc.M₂) := by
  have hF4c := C.frontier_M₁ hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ
  obtain ⟨-, hdo⟩ := C.faceFront_closed_disjoint hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm
    Z.toBoundaryZeroDefining hrd hrd4 hrdc hprem hθ
  obtain ⟨hG1', -, -⟩ := slimCut_faces (C := C.toChain) Z Kc.slimCut
  have hG1 : Kc.piece ∩ Kc.M₂ = frontier Kc.piece \ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := hG1'
  have hend : ∀ e : Bool, CompactSlimChoice.arcEnd e ∈ Icc (0 : ℝ) 1 := by
    intro e
    cases e <;> simp [CompactSlimChoice.arcEnd]
  have hOld : ∀ {p : W.Carrier}, p ∈ Kc.M₂ → ∀ ℓ₁ : Kc.EdgeFaceLabel,
      (∀ j e, ℓ₁ ≠ Sum.inr (Sum.inr (j, e))) → p ∈ Kc.edgeFaceSet ℓ₁ →
        p ∈ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := by
    intro p _ ℓ₁ hℓ₁ hpℓ
    rcases ℓ₁ with k | i | ⟨j, e⟩
    · exact hF4c ▸ Or.inl (mem_iUnion.mpr ⟨k, hpℓ⟩)
    · exact hF4c ▸ Or.inr (mem_iUnion.mpr ⟨i, hpℓ⟩)
    · exact absurd rfl (hℓ₁ j e)
  have hNew : ∀ {p : W.Carrier}, p ∈ Kc.M₂ → ∀ (j : Fin Kc.arcCount) (e : Bool),
      p ∈ Kc.edgeFaceSet (Sum.inr (Sum.inr (j, e))) → p ∉ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := by
    intro p hpM j e hpℓ
    have hpX : p ∈ Bs.source 2 := hpℓ.1
    have hpy : C.toChain.stageMap 2 p = Kc.arc j (CompactSlimChoice.arcEnd e) :=
      hpℓ.2
    have hyK : C.toChain.stageMap 2 p ∈ Kc.K₃ :=
      hpy ▸ mem_iUnion.mpr ⟨j, _, hend e, rfl⟩
    have hpS : p ∈ Kc.piece := ⟨hpX, hyK, p, ⟨hpM.1, hpX⟩, rfl⟩
    exact (hG1.subset ⟨hpS, hpM⟩).2
  rw [Set.disjoint_left]
  rintro p ⟨hp1, hpM⟩ ⟨hp2, -⟩
  rcases ℓ with k | i | ⟨j, e⟩ <;> rcases ℓ' with k' | i' | ⟨j', e'⟩
  · exact Set.disjoint_left.mp (hdo (Sum.inl_injective.ne fun h => hne (by rw [h]))) hp1 hp2
  · exact Set.disjoint_left.mp (hdo (Sum.inl_ne_inr)) hp1 hp2
  · exact hNew hpM j' e' hp2 (hOld hpM _ (fun _ _ h => by cases h) hp1)
  · exact Set.disjoint_left.mp (hdo (Sum.inr_ne_inl)) hp1 hp2
  · exact Set.disjoint_left.mp (hdo (Sum.inr_injective.ne fun h => hne (by rw [h]))) hp1 hp2
  · exact hNew hpM j' e' hp2 (hOld hpM _ (fun _ _ h => by cases h) hp1)
  · exact hNew hpM j e hp1 (hOld hpM _ (fun _ _ h => by cases h) hp2)
  · exact hNew hpM j e hp1 (hOld hpM _ (fun _ _ h => by cases h) hp2)
  · have h1 : C.toChain.stageMap 2 p = Kc.arc j (CompactSlimChoice.arcEnd e) :=
      hp1.2
    have h2 : C.toChain.stageMap 2 p = Kc.arc j' (CompactSlimChoice.arcEnd e') :=
      hp2.2
    have heq : Kc.arc j (CompactSlimChoice.arcEnd e) =
        Kc.arc j' (CompactSlimChoice.arcEnd e') := h1.symm.trans h2
    by_cases hjj : j = j'
    · subst hjj
      have hee : e ≠ e' := fun h => hne (by rw [h])
      have := Kc.arc_injOn j (hend e) (hend e') heq
      apply hee
      cases e <;> cases e' <;> simp [CompactSlimChoice.arcEnd] at this ⊢
    · exact Set.disjoint_left.mp (Kc.arc_disjoint hjj) ⟨_, hend e, rfl⟩ ⟨_, hend e', heq.symm⟩


end BaseFaces

namespace CornerLabels

theorem horizontalLabel_unique
    (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : Bases C.toChain}
    (Z : BoundaryZeroDomains C.toChain Bs) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs)
    {y : BA}
    (hne : (Bs.fibre 0 y).Nonempty) (hM : Bs.fibre 0 y ⊆ Kc.M₂) {ℓ₁ ℓ₂ : Kc.EdgeFaceLabel}
    (h₁ : Bs.fibre 0 y ⊆ Kc.edgeFaceSet ℓ₁) (h₂ : Bs.fibre 0 y ⊆ Kc.edgeFaceSet ℓ₂) :
    ℓ₁ = ℓ₂ := by
  by_contra hne'
  obtain ⟨p, hp⟩ := hne
  exact Set.disjoint_left.mp (BaseFaces.edgeFaceSet_disjoint_inter_M₂ C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ Kc ℓ₁ ℓ₂
    hne') ⟨h₁ hp, hM hp⟩ ⟨h₂ hp, hM hp⟩

theorem horizontalLabel_unique_of_mem_image
    (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : Bases C.toChain}
    (Z : BoundaryZeroDomains C.toChain Bs) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs) (hrem : Kc.remainder ⊆ Bs.source 0)
    (hsat : Kc.remainder =
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder))
    {y : BA}
    (hy : y ∈ C.toChain.stageMap 0 '' Kc.remainder) {ℓ₁ ℓ₂ : Kc.EdgeFaceLabel}
    (h₁ : Bs.fibre 0 y ⊆ Kc.edgeFaceSet ℓ₁) (h₂ : Bs.fibre 0 y ⊆ Kc.edgeFaceSet ℓ₂) :
    ℓ₁ = ℓ₂ :=
  horizontalLabel_unique C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ Kc (circleFibre_nonempty hrem hy)
    (circleFibre_subset_M₂ hsat hy) h₁ h₂

theorem card_circleLabelsAt_le_two
    (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : Bases C.toChain}
    (Z : BoundaryZeroDomains C.toChain Bs) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs) (hrem : Kc.remainder ⊆ Bs.source 0)
    (hsat : Kc.remainder =
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder))
    {y : BA}
    (hy : y ∈ C.toChain.stageMap 0 '' Kc.remainder) :
    ((circleLabelsAt Kc y).filter fun f => f.isLeft).card ≤ 1 ∧
      ((circleLabelsAt Kc y).filter fun f => f.isRight).card ≤ 1 ∧
      (circleLabelsAt Kc y).card ≤ 2 := by
  obtain ⟨hH, h2⟩ := card_le_two_of_horizontal_unique (C := C.toChain) Kc fun _ _ h₁ h₂ =>
    horizontalLabel_unique_of_mem_image C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ Kc hrem hsat hy h₁ h₂
  exact ⟨hH, vertical_card_le_one Kc y, h2⟩

end CornerLabels

namespace FacePartitionSupport

theorem circleCornerRecord_unfold {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
    (Kc : CompactSlimChoice Bs) :
    circleFaceSet Kc = Sum.elim Kc.edgeFaceSet (fun _ => Kc.verticalFace) := by
  funext s
  rcases s with ℓ | u <;> rfl

theorem face_partition_part1
    (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (h0 : Φ.stageTags 0 = Finset.univ)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (h1 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 1)
    (h2 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 2)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs)
    (er : RelativeEdgeRestriction Kc) (h3βc : 3 * βc ≤ β 2) (hβ2 : β 2 < 1 / 1000000)
    (hγ : 0 ≤ γ) (hγ34 : γ ≤ 3 / 4)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hG6 : Kc.remainder ⊆ Bs.source 0 ∧ Kc.edgePiece ∩ Kc.remainder = Kc.verticalFace ∧
      Kc.remainder ∩ frontier Kc.M₂ =
        frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
      Kc.remainder = Bs.source 0 ∩
        C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ∧
      ∀ p ∈ Kc.verticalFace ∩ Kc.horizontalFace, ∃! ℓ, er.faceFun ℓ (C.toChain.stageMap 1 p) = 0)
    (hG6c : ∀ y ∈ C.toChain.stageMap 0 '' Kc.remainder,
      y ∉ relInterior (Bs.base 0) (C.toChain.stageMap 0 '' Kc.remainder) →
      ∃ (O : Set BA)
        (L : Finset (CircleFaceLabel Kc))
        (φ : CircleFaceLabel Kc →
          BA → ℝ),
        IsOpen O ∧ y ∈ O ∧ 1 ≤ L.card ∧ L.card ≤ 2 ∧
        (∀ f ∈ L, ContDiffOn ℝ ∞ (φ f) O ∧ φ f y = 0 ∧
          {y' | y' ∈ O ∧ y' ∈ C.toChain.stageMap 0 '' Kc.remainder ∧ φ f y' = 0} =
            {y' | y' ∈ O ∧ y' ∈ C.toChain.stageMap 0 '' Kc.remainder ∧
              Bs.fibre 0 y' ⊆ circleFaceSet Kc f}) ∧
        (∀ p ∈ Bs.fibre 0 y, Surjective fun v : TangentSpace W.model p =>
          fun f : L => mvfderiv W.model (fun q => φ f (C.toChain.stageMap 0 q)) p v) ∧
        (C.toChain.stageMap 0 '' Kc.remainder) ∩ O =
          {y' | y' ∈ O ∩ Bs.base 0 ∧ ∀ f ∈ L, φ f y' ≤ 0} ∧
        (∀ f, Bs.fibre 0 y ⊆ circleFaceSet Kc f → f ∈ L)) :
    ∀ x ∈ frontier Kc.M₂, ∃ P : Surface.EmbeddedFacePartition
        ↥(connectedComponentIn (frontier Kc.M₂) x),
      (∀ i, ∃ y ∈ C.toChain.stageMap 1 '' Kc.horizontalFace,
        Subtype.val '' P.disk i = connectedComponentIn (frontier Kc.M₂) x ∩ Bs.fibre 1 y) ∧
      Subtype.val '' (⋃ j, P.piece j) =
        connectedComponentIn (frontier Kc.M₂) x ∩ Kc.remainder := by
  classical
  obtain ⟨hRX, hVe, -, hRsat, -⟩ := hG6
  have hβ2' : β 2 < 1 := by linarith
  have hF1 := BoundaryStageChainWithBounds.wholeDiskBoundary_eq_wholeCircleFiber C hmap h0 hcore h1 h2 htr hztm h3βc hβ2' hγ hγ34
    C.validity.c_two_lt_one_hundred_thousandth hC WF
  have hM₂c : IsClosed Kc.M₂ := isClosed_M₂ Kc
  have hRcc : IsClosed Kc.remainder := isClosed_sdiff_relInterior hM₂c Kc.edgePiece
  have hBdM : frontier Kc.M₂ ⊆ Kc.M₂ := hM₂c.frontier_subset
  have hRM : Kc.remainder ⊆ Kc.M₂ := fun p hp => hp.1
  have hcf := circleCornerRecord_unfold Kc
  have hB : ∀ q ∈ Bs.source 0, C.toChain.stageMap 0 q ∈ Bs.base 0 := fun q hq =>
    Bs.image_eq 0 ▸ mem_image_of_mem _ hq
  have hRsat' : ∀ q ∈ Bs.source 0,
      C.toChain.stageMap 0 q ∈ C.toChain.stageMap 0 '' Kc.remainder → q ∈ Kc.remainder :=
    fun q hq h => hRsat ▸ ⟨hq, h⟩
  have hFBd : ∀ ℓ, Kc.edgeFaceSet ℓ ∩ Kc.M₂ ⊆ frontier Kc.M₂ := fun ℓ p hp =>
    BoundaryStageChainWithBounds.edgeFaceSet_inter_M₂_subset_frontier C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ Kc ℓ hp.2 hp.1
  have hdisj : ∀ ℓ ℓ', ℓ ≠ ℓ' → Disjoint (Kc.edgeFaceSet ℓ ∩ Kc.M₂)
      (Kc.edgeFaceSet ℓ' ∩ Kc.M₂) := fun ℓ ℓ' hne =>
    BaseFaces.edgeFaceSet_disjoint_inter_M₂ C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ Kc ℓ ℓ' hne
  have hKcl : ∀ ℓ, ∃ G : Set (BA),
      IsClosed G ∧ ∀ y ∈ Bs.base 0, (Bs.fibre 0 y ⊆ Kc.edgeFaceSet ℓ ↔ y ∈ G) := fun ℓ =>
    BoundaryStageChainWithBounds.exists_closed_fibreIn C WF (BoundaryStageChainWithBounds.isClosed_edgeFaceSet C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ Kc ℓ)
  have hF1' : ∀ y ∈ Bs.base 1, ∀ p ∈ Bs.fibre 1 y, C.toChain.heightRatio p = 4 * Δ →
      Bs.fibre 1 y ∩ {q | C.toChain.heightRatio q = 4 * Δ} =
        Bs.fibre 0 (C.toChain.stageMap 0 p) := fun y hy p hp hT => (hF1 y hy p hp hT).2
  have hsat1 : ∀ p ∈ frontier Kc.M₂ ∩ Kc.remainder, ∃ ℓ,
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' {C.toChain.stageMap 0 p} ⊆
        Kc.edgeFaceSet ℓ := by
    rintro p ⟨hpBd, hpR⟩
    obtain ⟨O, L, φ, hO, hyO, hL1, -, hφ, -, -, -⟩ := hG6c _ ⟨p, hpR, rfl⟩
      (BoundaryStageChainWithBounds.not_mem_relInterior_circleBase (C := C.toChain) Kc hRsat hpBd hpR)
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hL1
    have hmem : C.toChain.stageMap 0 p ∈ {y' | y' ∈ O ∧
        y' ∈ C.toChain.stageMap 0 '' Kc.remainder ∧ φ s y' = 0} :=
      ⟨hyO, ⟨p, hpR, rfl⟩, (hφ s hs).2.1⟩
    rw [(hφ s hs).2.2] at hmem
    have hfib : Bs.fibre 0 (C.toChain.stageMap 0 p) ⊆ circleFaceSet Kc s := hmem.2.2
    rcases s with ℓ | u
    · exact ⟨ℓ, hfib⟩
    · exact BoundaryStage.exists_label_of_vertical_fibre (C := C.toChain) Kc er hF1' hpBd (hRX hpR) hfib
  have hsat : ∀ p ∈ frontier Kc.M₂ ∩ Kc.remainder, ∀ q ∈ Bs.source 0,
      C.toChain.stageMap 0 q = C.toChain.stageMap 0 p → q ∈ frontier Kc.M₂ ∩ Kc.remainder := by
    intro p hp q hq hqp
    obtain ⟨ℓ, hℓ⟩ := hsat1 p hp
    have hqR : q ∈ Kc.remainder := hRsat' q hq (by rw [hqp]; exact ⟨p, hp.2, rfl⟩)
    exact ⟨BoundaryStageChainWithBounds.edgeFaceSet_inter_M₂_subset_frontier C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ Kc ℓ hqR.1
      (hℓ ⟨hq, hqp⟩), hqR⟩
  have hsatHe := BoundaryStageChainWithBounds.horizontalFace_saturated C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ Kc er
  have hHe : ∀ p ∈ frontier Kc.M₂ ∩ Bs.source 1, ∀ q ∈ Bs.source 1,
      C.toChain.stageMap 1 q = C.toChain.stageMap 1 p → q ∈ frontier Kc.M₂ ∩ Bs.source 1 :=
    fun p hp q hq hqp => hsatHe p hp q ⟨hq, hqp⟩
  have hdisk : ∀ p ∈ frontier Kc.M₂ ∩ Bs.source 1, ∃ ed : Bs.fibre 1 (C.toChain.stageMap 1 p) ≃ₜ
      ClosedCell 2, Subtype.val '' (ed ⁻¹' {x : ClosedCell 2 | ‖x.1‖ = 1}) =
        Surface.rim (Bs.fibre 1) C.toChain.heightRatio (4 * Δ) (C.toChain.stageMap 1 p) :=
    fun p hp => WF.edge_fibre _ (Bs.image_eq 1 ▸ mem_image_of_mem _ hp.2)
  have hF1'' : ∀ p ∈ frontier Kc.M₂ ∩ Bs.source 1, C.toChain.heightRatio p = 4 * Δ →
      Surface.rim (Bs.fibre 1) C.toChain.heightRatio (4 * Δ) (C.toChain.stageMap 1 p) =
        Bs.fibre 0 (C.toChain.stageMap 0 p) := fun p hp hT =>
    hF1' _ (Bs.image_eq 1 ▸ mem_image_of_mem _ hp.2) p ⟨hp.2, rfl⟩ hT
  have hcover : frontier Kc.M₂ ⊆ (frontier Kc.M₂ ∩ Bs.source 1) ∪
      (frontier Kc.M₂ ∩ Kc.remainder) := by
    intro p hp
    by_cases hpX : p ∈ Bs.source 1
    · exact Or.inl ⟨hp, hpX⟩
    · exact Or.inr ⟨hp, hBdM hp, fun hr => hpX (DifferentialGeometry.Geometry.Collapse.relInterior_subset_right Kc.M₂ Kc.edgePiece hr).2⟩
  have hrim : ∀ p ∈ frontier Kc.M₂ ∩ Bs.source 1, p ∈ Kc.remainder ↔
      C.toChain.heightRatio p = 4 * Δ := by
    intro p hp
    have hpPe : p ∈ Kc.edgePiece := ⟨hBdM hp.1, hp.2⟩
    constructor
    · intro hpR
      have : p ∈ Kc.verticalFace := hVe ▸ ⟨hpPe, hpR⟩
      exact this.2
    · intro hT
      have : p ∈ Kc.edgePiece ∩ Kc.remainder := hVe ▸ ⟨hpPe, hT⟩
      exact this.2
  have hRb1 : ∀ y ∈ C.toChain.stageMap 0 '' (frontier Kc.M₂ ∩ Kc.remainder),
      (∃ p ∈ frontier Kc.M₂ ∩ Bs.source 1, C.toChain.heightRatio p = 4 * Δ ∧
        C.toChain.stageMap 0 p = y) →
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' {y} ⊆ Kc.verticalFace := by
    rintro y - ⟨p, hp, hT, rfl⟩ q hq
    have hrimeq := hF1'' p hp hT
    have hq' : q ∈ Surface.rim (Bs.fibre 1) C.toChain.heightRatio (4 * Δ)
        (C.toChain.stageMap 1 p) := hrimeq ▸ hq
    have hq1 : q ∈ Bs.source 1 := hq'.1.1
    have hqHe : q ∈ frontier Kc.M₂ ∩ Bs.source 1 := hHe p hp q hq1 hq'.1.2
    exact ⟨⟨hBdM hqHe.1, hq1⟩, hq'.2⟩
  have hRb2 : ∀ y ∈ C.toChain.stageMap 0 '' (frontier Kc.M₂ ∩ Kc.remainder),
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' {y} ⊆ Kc.verticalFace →
      ∃ p ∈ frontier Kc.M₂ ∩ Bs.source 1, C.toChain.heightRatio p = 4 * Δ ∧
        C.toChain.stageMap 0 p = y := by
    rintro y ⟨p, hp, rfl⟩ hsub
    have hpV : p ∈ Kc.verticalFace := hsub ⟨hRX hp.2, rfl⟩
    exact ⟨p, ⟨hp.1, hpV.1.2⟩, hpV.2, rfl⟩
  have hhalf : ∀ y ∈ C.toChain.stageMap 0 '' (frontier Kc.M₂ ∩ Kc.remainder),
      ∃ (B : Set (BA))
        (d : HalfChart B (C.toChain.stageMap 0 '' (frontier Kc.M₂ ∩ Kc.remainder))),
        y ∈ d.O ∧ (d.L y + d.κ = 0 ↔ ∃ p ∈ frontier Kc.M₂ ∩ Bs.source 1,
          C.toChain.heightRatio p = 4 * Δ ∧ C.toChain.stageMap 0 p = y) := by
    intro y hyΓ
    obtain ⟨p, hp, rfl⟩ := hyΓ
    obtain ⟨σ, φc, Oσ, hσ0, hσ, hσe, hσd, hOσ, hrange, hφ, hφr, hf⟩ :=
      BoundaryStageChainWithBounds.circleChart_raw C WF (hB p (hRX hp.2))
    obtain ⟨O, L, ψ, hO, hyO, -, -, hψ, hsurj, hC₁, hcl⟩ := hG6c _ ⟨p, hp.2, rfl⟩
      (BoundaryStageChainWithBounds.not_mem_relInterior_circleBase (C := C.toChain) Kc hRsat hp.1 hp.2)
    rw [hcf] at hψ hcl
    exact exists_halfChart_at (I := W.model) (by simp) (X := Bs.source 0) (Rc := Kc.remainder)
      (Bd := frontier Kc.M₂) (M₂ := Kc.M₂) (B₀ := Bs.base 0) (F := Kc.edgeFaceSet)
      (V := Kc.verticalFace) hRM hRsat' hRX hB hdisj hFBd hKcl hsat1 hRb1 hRb2 ⟨p, hp, rfl⟩ hσ0 hσ
      hσe hσd hOσ hrange hφ hf hφr hO hyO L ψ hψ hsurj hC₁ hcl
  have hΓB : ∀ y ∈ C.toChain.stageMap 0 '' (frontier Kc.M₂ ∩ Kc.remainder), y ∈ Bs.base 0 := by
    rintro _ ⟨q, hq, rfl⟩
    exact hB q (hRX hq.2)
  choose Bsf d hdO hE using fun y : ↥(C.toChain.stageMap 0 '' (frontier Kc.M₂ ∩ Kc.remainder)) =>
    hhalf y.1 y.2
  have hch : ∀ y ∈ C.toChain.stageMap 0 '' (frontier Kc.M₂ ∩ Kc.remainder),
      ∃ (σ : EuclideanSpace ℝ (Fin 2) → BoundaryAmbient BI
        (Fin P.cusp.count)) (φ : EuclideanSpace ℝ (Fin 2) × Circle → W.Carrier)
        (O : Set (BA))
        (x₀ : EuclideanSpace ℝ (Fin 2)), σ x₀ = y ∧ IsEmbedding σ ∧ IsOpen O ∧
        range σ = Bs.base 0 ∩ O ∧ Continuous φ ∧ Injective φ ∧
        range φ = Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' range σ ∧
        ∀ x z, C.toChain.stageMap 0 (φ (x, z)) = σ x := by
    intro y hy
    obtain ⟨σ, φ, O, h0, -, hσ, -, hO, hrange, hφ, hr, hf⟩ := BoundaryStageChainWithBounds.circleChart_raw C WF (hΓB y hy)
    exact ⟨σ, φ, O, 0, h0, hσ, hO, hrange, hφ.isEmbedding.continuous, hφ.isEmbedding.injective,
      hr, hf⟩
  exact Surface.exists_partition_of_halfCharts (fib₀ := Bs.fibre 0) (fib₁ := Bs.fibre 1)
    (f₁ := C.toChain.stageMap 0) (f₂ := C.toChain.stageMap 1) (T := C.toChain.heightRatio)
    (c := 4 * Δ) (X₁ := Bs.source 0) (X₂ := Bs.source 1) (Bd := frontier Kc.M₂)
    (Rc := Kc.remainder) (B₀ := Bs.base 0) (fun _ => rfl) (fun _ => rfl) isClosed_frontier
    hRcc.isCompact hRX (BoundaryStageChain.continuousOn_stageMap C.toChain (Bs := Bs) 0) hsat (fun y hy => hΓB y hy) hch hHe hdisk
    hF1'' hcover hrim Bsf d hdO hE

end FacePartitionSupport

end DifferentialGeometry.Geometry.Collapse.BoundaryStage
