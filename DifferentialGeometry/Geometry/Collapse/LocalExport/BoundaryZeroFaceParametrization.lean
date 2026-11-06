module

public import DifferentialGeometry.Geometry.Collapse.BoundaryZeroSublevelFaceStandard
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainDerivativeBounds
public import DifferentialGeometry.Topology.Embedding.CrossModelPartial
import all Mathlib.Geometry.Manifold.Immersion

@[expose] public section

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

universe u

theorem isImmersion_carrier_partialDiffeomorph_comp {W : CompactCarrier.{u}}
    {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    {IQ : ModelWithCorners ℝ EQ HQ} {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q]
    [IsManifold IQ ∞ Q] (s₀ : EQ) (hs₀ : s₀ ≠ 0) (hs₀I : ∀ v, v + s₀ ∈ range IQ ↔ v ∈ range IQ)
    {N₀ : Type*} [TopologicalSpace N₀] [ChartedSpace E3 N₀]
    (Θ : PartialDiffeomorph (𝓡 3) W.model N₀ W.Carrier ∞) {f : Q → N₀}
    (hf : IsImmersion IQ (𝓡 3) ∞ f) (hsrc : ∀ y, f y ∈ Θ.source) :
    IsImmersion IQ W.model ∞ (Θ ∘ f) := by
  cases W with
  | mk k M o =>
    cases k
    · exact hf.partialDiffeomorph_comp Θ hsrc
    · exact hf.partialDiffeomorph_comp_toHalfSpace s₀ hs₀ hs₀I Θ hsrc

theorem not_compactSpace_pieceInterior_top {W : CompactCarrier.{u}}
    [ConnectedSpace W.Carrier] (x₀ : W.pieceInterior ⊤) {y : W.Carrier}
    (hy : W.model.IsBoundaryPoint y) : ¬ CompactSpace (W.pieceInterior ⊤) := by
  have hx : x₀.1 ∈ W.model.interior W.Carrier := by
    rw [← DifferentialGeometry.Geometry.Boundary.coe_pieceInterior_top]
    exact x₀.2
  have h := not_compactSpace_interior_of_isBoundaryPoint (I := W.model) (M := W.Carrier)
    ⟨x₀.1, hx⟩ hy
  change ¬ CompactSpace ↥((W.pieceInterior ⊤ : TopologicalSpace.Opens W.Carrier) : Set W.Carrier)
  rw [DifferentialGeometry.Geometry.Boundary.coe_pieceInterior_top]
  exact h

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

theorem isSmoothEmbedding_val_comp {EQ HQ : Type*} [NormedAddCommGroup EQ]
    [NormedSpace ℝ EQ] [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ} {Q : Type*}
    [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q] (s₀ : EQ) (hs₀ : s₀ ≠ 0)
    (hs₀I : ∀ v, v + s₀ ∈ range IQ ↔ v ∈ range IQ) {f : Q → W.pieceInterior ⊤}
    (hf : IsSmoothEmbedding IQ (𝓡 3) ∞ f) :
    IsSmoothEmbedding IQ W.model ∞ (Subtype.val ∘ f) :=
  ⟨isImmersion_carrier_partialDiffeomorph_comp s₀ hs₀ hs₀I (interiorInclusion W)
      hf.isImmersion (fun _ => trivial),
    Topology.IsEmbedding.subtypeVal.comp hf.isEmbedding⟩

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem face_param (hεr : εr < 1 / 2) (k : S.ZeroIdx) :
    (∃ e : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ClosureSphere.{0} → W.Carrier,
        IsSmoothEmbedding (𝓡 2) W.model ∞ e ∧ range e = C.toChain.actualZeroFace k) ∨
      ∃ e : Circle × Circle → W.Carrier, IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) W.model ∞ e ∧
        range e = C.toChain.actualZeroFace k := by
  obtain ⟨Ψ, -, hΨ⟩ := C.exists_transport_to_actualZeroDomain hεr k
  rw [← hΨ]
  have hstd : CompactSpace (W.pieceInterior ⊤) ∨
      (∃ e₀ : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ClosureSphere.{0} → W.pieceInterior ⊤,
        IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e₀ ∧ range e₀ = {q | S.zeroRadial k q = 2 / 5}) ∨
      (∃ e₀ : Topology.Torus → W.pieceInterior ⊤, IsSmoothEmbedding torusModel (𝓡 3) ∞ e₀ ∧
        range e₀ = {q | S.zeroRadial k q = 2 / 5}) := by
    let _ := inducedMetricSpace S.completion.metric
    let _ := S.completion.complete
    let _ := S.family.instMetricN
    let _ := S.family.instChartedN
    let _ := S.family.instMetricC
    exact S.family.zero_face_standard_param ((Set.Finite.mem_toFinset _).mp k.2)
      ⟨by norm_num, by norm_num⟩
  obtain ⟨-, -, -, hbd⟩ := (S.boundaryCollar.cusp.collar ⟨0, S.boundaryCollar.cusp.count_pos⟩).boundary_param
  rcases hstd with hc | ⟨e₀, he₀, hr₀⟩ | ⟨e₀, he₀, hr₀⟩
  · exact absurd hc (not_compactSpace_pieceInterior_top k.1 (hbd (1, 1)))
  · have hs : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
      intro h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
      simp at h1
    refine Or.inl ⟨Ψ ∘ (Subtype.val ∘ e₀), ?_, ?_⟩
    · exact (isSmoothEmbedding_val_comp _ hs
        (fun _ => modelWithCornersSelf_shift_range _) he₀).diffeomorph_comp Ψ
    · rw [range_comp, range_comp, hr₀]
  · have hs : ((EuclideanSpace.single 0 1, 0) :
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
      intro h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
        v.1 0) h
      simp at h1
    have hsI : ∀ v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        v + (EuclideanSpace.single 0 1, 0) ∈ range torusModel ↔ v ∈ range torusModel := by
      intro v
      rw [ModelWithCorners.range_prod]
      simp
    refine Or.inr ⟨Ψ ∘ (Subtype.val ∘ e₀), ?_, ?_⟩
    · exact (isSmoothEmbedding_val_comp _ hs hsI he₀).diffeomorph_comp Ψ
    · rw [range_comp, range_comp, hr₀]

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
