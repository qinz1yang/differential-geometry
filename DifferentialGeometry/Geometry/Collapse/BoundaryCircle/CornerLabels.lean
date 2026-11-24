module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.BaseFaces
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryDiskRimFibre
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreSupply
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceStratification
public import DifferentialGeometry.Topology.Surface.Recognition.EmbeddedFacePartition
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions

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

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

section Labels

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}

def circleLabelsAt (Kc : CompactSlimChoice Bs)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    Finset (CircleFaceLabel Kc) := by
  classical
  exact Finset.univ.filter fun f => Bs.fibre 0 y ⊆ circleFaceSet Kc f

theorem mem_circleLabelsAt {Kc : CompactSlimChoice Bs}
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    {f : CircleFaceLabel Kc} :
    f ∈ circleLabelsAt Kc y ↔ Bs.fibre 0 y ⊆ circleFaceSet Kc f := by
  classical
  unfold circleLabelsAt
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ f, h⟩⟩

theorem circleFibre_nonempty {Kc : CompactSlimChoice Bs}
    (hrem : Kc.remainder ⊆ Bs.source 0)
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hy : y ∈ C.stageMap 0 '' Kc.remainder) : (Bs.fibre 0 y).Nonempty := by
  obtain ⟨p, hp, rfl⟩ := hy
  exact ⟨p, hrem hp, rfl⟩

theorem circleFibre_subset_remainder {Kc : CompactSlimChoice Bs}
    (hsat : Kc.remainder = Bs.source 0 ∩ C.stageMap 0 ⁻¹' (C.stageMap 0 '' Kc.remainder))
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hy : y ∈ C.stageMap 0 '' Kc.remainder) : Bs.fibre 0 y ⊆ Kc.remainder := by
  intro q hq
  rw [hsat]
  refine ⟨hq.1, ?_⟩
  have hqy : C.stageMap 0 q = y := hq.2
  change C.stageMap 0 q ∈ C.stageMap 0 '' Kc.remainder
  rw [hqy]
  exact hy

theorem circleFibre_subset_M₂ {Kc : CompactSlimChoice Bs}
    (hsat : Kc.remainder = Bs.source 0 ∩ C.stageMap 0 ⁻¹' (C.stageMap 0 '' Kc.remainder))
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hy : y ∈ C.stageMap 0 '' Kc.remainder) : Bs.fibre 0 y ⊆ Kc.M₂ :=
  (circleFibre_subset_remainder hsat hy).trans sdiff_subset

theorem vertical_card_le_one (Kc : CompactSlimChoice Bs)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    ((circleLabelsAt Kc y).filter fun f => f.isRight).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  rcases a with a | a <;> rcases b with b | b
  · simp at ha
  · simp at ha
  · simp at hb
  · rfl

theorem card_le_two_of_horizontal_unique (Kc : CompactSlimChoice Bs)
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (huniq : ∀ ℓ₁ ℓ₂ : Kc.EdgeFaceLabel, Bs.fibre 0 y ⊆ Kc.edgeFaceSet ℓ₁ →
      Bs.fibre 0 y ⊆ Kc.edgeFaceSet ℓ₂ → ℓ₁ = ℓ₂) :
    ((circleLabelsAt Kc y).filter fun f => f.isLeft).card ≤ 1 ∧
      (circleLabelsAt Kc y).card ≤ 2 := by
  have hH : ((circleLabelsAt Kc y).filter fun f => f.isLeft).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    rw [Finset.mem_filter, mem_circleLabelsAt] at ha hb
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (huniq a b ha.1 hb.1)
    · simp at hb
    · simp at ha
    · simp at ha
  refine ⟨hH, ?_⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := circleLabelsAt Kc y)
    (fun f : CircleFaceLabel Kc => f.isLeft = true)
  have hV : ((circleLabelsAt Kc y).filter fun f => ¬ f.isLeft = true).card ≤ 1 := by
    refine (Finset.card_le_card fun f hf => ?_).trans (vertical_card_le_one Kc y)
    rw [Finset.mem_filter] at hf ⊢
    refine ⟨hf.1, ?_⟩
    rcases f with f | f
    · exact absurd rfl hf.2
    · rfl
  omega

end Labels

section ChainE

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem horizontalLabel_unique {Bs : Bases C.toChain}
    (Z : BoundaryZeroDomains C.toChain Bs) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs)
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hne : (Bs.fibre 0 y).Nonempty) (hM : Bs.fibre 0 y ⊆ Kc.M₂) {ℓ₁ ℓ₂ : Kc.EdgeFaceLabel}
    (h₁ : Bs.fibre 0 y ⊆ Kc.edgeFaceSet ℓ₁) (h₂ : Bs.fibre 0 y ⊆ Kc.edgeFaceSet ℓ₂) :
    ℓ₁ = ℓ₂ := by
  by_contra hne'
  obtain ⟨p, hp⟩ := hne
  exact Set.disjoint_left.mp (C.edgeFaceSet_disjoint_inter_M₂ Z hrd hrd4 hrdc hprem hθ Kc ℓ₁ ℓ₂
    hne') ⟨h₁ hp, hM hp⟩ ⟨h₂ hp, hM hp⟩

theorem horizontalLabel_unique_of_mem_image {Bs : Bases C.toChain}
    (Z : BoundaryZeroDomains C.toChain Bs) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs) (hrem : Kc.remainder ⊆ Bs.source 0)
    (hsat : Kc.remainder =
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder))
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hy : y ∈ C.toChain.stageMap 0 '' Kc.remainder) {ℓ₁ ℓ₂ : Kc.EdgeFaceLabel}
    (h₁ : Bs.fibre 0 y ⊆ Kc.edgeFaceSet ℓ₁) (h₂ : Bs.fibre 0 y ⊆ Kc.edgeFaceSet ℓ₂) :
    ℓ₁ = ℓ₂ :=
  C.horizontalLabel_unique Z hrd hrd4 hrdc hprem hθ Kc (circleFibre_nonempty hrem hy)
    (circleFibre_subset_M₂ hsat hy) h₁ h₂

theorem card_circleLabelsAt_le_two {Bs : Bases C.toChain}
    (Z : BoundaryZeroDomains C.toChain Bs) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs) (hrem : Kc.remainder ⊆ Bs.source 0)
    (hsat : Kc.remainder =
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder))
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hy : y ∈ C.toChain.stageMap 0 '' Kc.remainder) :
    ((circleLabelsAt Kc y).filter fun f => f.isLeft).card ≤ 1 ∧
      ((circleLabelsAt Kc y).filter fun f => f.isRight).card ≤ 1 ∧
      (circleLabelsAt Kc y).card ≤ 2 := by
  obtain ⟨hH, h2⟩ := card_le_two_of_horizontal_unique Kc fun _ _ h₁ h₂ =>
    C.horizontalLabel_unique_of_mem_image Z hrd hrd4 hrdc hprem hθ Kc hrem hsat hy h₁ h₂
  exact ⟨hH, vertical_card_le_one Kc y, h2⟩

def circleFaceFun {Bs : Bases C.toChain} {Kc : CompactSlimChoice Bs}
    (er : RelativeEdgeRestriction Kc) :
    CircleFaceLabel Kc → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ
  | .inl ℓ => fun x => er.faceFun ℓ ((actualSlots S).stageProj 1 x)
  | .inr _ => fun x => S.heightCoord x / S.scaleMarker x - 4 * Δ

theorem circleFaceFun_inl_comp {Bs : Bases C.toChain}
    {Kc : CompactSlimChoice Bs} (er : RelativeEdgeRestriction Kc)
    (ℓ : Kc.EdgeFaceLabel) :
    (fun q => C.circleFaceFun er (Sum.inl ℓ) (C.toChain.stageMap 0 q)) =
      fun q => er.faceFun ℓ (C.toChain.stageMap 1 q) := by
  funext q
  rw [C.toChain.stageMap_zero_eq_E]
  rfl

theorem circleFaceFun_inr_comp {Bs : Bases C.toChain}
    {Kc : CompactSlimChoice Bs} (er : RelativeEdgeRestriction Kc) (u : Unit) :
    (fun q => C.circleFaceFun er (Sum.inr u) (C.toChain.stageMap 0 q)) =
      fun q => C.toChain.heightRatio q - 4 * Δ := by
  funext q
  rw [C.toChain.stageMap_zero_eq_E]
  rfl

theorem circleFaceFuns_surjective {Bs : Bases C.toChain}
    {Kc : CompactSlimChoice Bs} (er : RelativeEdgeRestriction Kc)
    {ℓ : Kc.EdgeFaceLabel} {L : Finset (CircleFaceLabel Kc)}
    (hL : ∀ f ∈ L, f = Sum.inl ℓ ∨ f = Sum.inr ()) {p : W.Carrier} (hp : p ∈ Bs.source 1)
    (hz : er.faceFun ℓ (C.toChain.stageMap 1 p) = 0) (hT : C.toChain.heightRatio p = 4 * Δ) :
    Surjective fun v : TangentSpace W.model p => fun f : L =>
      mvfderiv W.model (fun q => C.circleFaceFun er f (C.toChain.stageMap 0 q)) p v := by
  classical
  intro wv
  obtain ⟨v, hv⟩ := er.transverse ℓ p hp hz hT
    ((if h : (Sum.inl ℓ : CircleFaceLabel Kc) ∈ L then wv ⟨_, h⟩ else 0),
      (if h : (Sum.inr () : CircleFaceLabel Kc) ∈ L then wv ⟨_, h⟩ else 0))
  have hTd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) C.toChain.heightRatio p :=
    (Bs.parent.edgeParent_smooth p (Bs.source_one_subset_edgeParent hp)).2.mdifferentiableAt
      (by simp)
  refine ⟨v, funext fun f => ?_⟩
  obtain ⟨f, hf⟩ := f
  rcases hL f hf with rfl | rfl
  · change mvfderiv W.model (fun q => C.circleFaceFun er (Sum.inl ℓ)
      (C.toChain.stageMap 0 q)) p v = _
    rw [C.circleFaceFun_inl_comp er ℓ]
    have h1 := congrArg Prod.fst hv
    simp only [hf, ↓reduceDIte] at h1
    exact h1
  · change mvfderiv W.model (fun q => C.circleFaceFun er (Sum.inr ())
      (C.toChain.stageMap 0 q)) p v = _
    rw [C.circleFaceFun_inr_comp er (),
      show (fun q => C.toChain.heightRatio q - 4 * Δ) =
        C.toChain.heightRatio - fun _ => 4 * Δ from rfl,
      mvfderiv_sub hTd mdifferentiableAt_const, mvfderiv_const, sub_zero]
    have h2 := congrArg Prod.snd hv
    simp only [hf, ↓reduceDIte] at h2
    exact h2

end BoundaryStageChainWithBounds

end ChainE

end DifferentialGeometry.Geometry.Collapse
