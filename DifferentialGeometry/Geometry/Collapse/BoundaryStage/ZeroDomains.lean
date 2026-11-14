module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.Bases

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Collapse.connectedSpace_pieceInterior_top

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
  {Φ : Slots P M F}
  {D : AugmentedData P M Bscale F Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : Chain D Kj Ξ Sg eg c cw bcut bder κ}

structure BoundaryZeroDefining (C : Chain D Kj Ξ Sg eg c cw bcut bder κ) : Type where
  defFn : ZeroIdx (M := M) (Bscale := Bscale) (F := F) → W.Carrier → ℝ
  defFn_smooth : ∀ k, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (defFn k)
  defFn_regular : ∀ k p, defFn k p = 0 → mfderiv W.model 𝓘(ℝ, ℝ) (defFn k) p ≠ 0
  domain_eq : ∀ k, C.actualZeroDomain k = {p | defFn k p ≤ 0}
  face_eq : ∀ k, C.actualZeroFace k = {p | defFn k p = 0}
  frontier_eq : ∀ k, frontier (C.actualZeroDomain k) = C.actualZeroFace k
  ratio_near : ∀ k, ∃ O : Set W.Carrier, IsOpen O ∧ C.actualZeroFace k ⊆ O ∧
    ∀ p ∈ O, 99 / 100 * zeroRadius M Bscale F k < C.zeroMarker k p ∧
      defFn k p = C.zeroCoord k p / C.zeroMarker k p - 2 / 5
  transport : ∀ k, ∃ Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier,
    Ψ '' (Subtype.val '' {q | zeroRadial M Bscale F k q ≤ 2 / 5}) = C.actualZeroDomain k ∧
      Ψ '' (Subtype.val '' {q | zeroRadial M Bscale F k q = 2 / 5}) = C.actualZeroFace k

structure BoundaryZeroDomains (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (Bs : Bases C) : Type extends BoundaryZeroDefining C where
  domain_subset_ball : ∀ k, C.actualZeroDomain k ⊆
    riemannianBallOf g k.1.val (zeroRadius M Bscale F k)
  zero_cover : ∀ k (q : W.pieceInterior ⊤),
    (letI := inducedMetricSpace M.metric; dist q k.1) < 38 / 100 * zeroRadius M Bscale F k →
      q.val ∈ interior (C.actualZeroDomain k)
  isCompact_domain : ∀ k, IsCompact (C.actualZeroDomain k)
  pairwise_disjoint : Pairwise (Disjoint on C.actualZeroDomain)
  face_param : ∀ k,
    (∃ e : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ClosureSphere.{0} → W.Carrier,
        IsSmoothEmbedding (𝓡 2) W.model ∞ e ∧ range e = C.actualZeroFace k) ∨
      ∃ e : Circle × Circle → W.Carrier, IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) W.model ∞ e ∧
        range e = C.actualZeroFace k
  face_saturated : ∀ st : Fin 3, st ≠ 1 → ∀ p ∈ Bs.source st, ∀ q ∈ Bs.source st,
    C.stageMap st q = C.stageMap st p →
    p ∉ interior ((⋃ k, C.actualZeroDomain k) ∪ C.cuspCores) →
    q ∉ interior ((⋃ k, C.actualZeroDomain k) ∪ C.cuspCores)

namespace BoundaryZeroDomains

variable {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
  (Z : Collapse.BoundaryStage.BoundaryZeroDomains C Bs)

include Z in
theorem nonempty_frontier_homeomorph (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) :
    Nonempty (frontier (C.actualZeroDomain k) ≃ₜ Metric.sphere (0 : E3) 1) ∨
      Nonempty (frontier (C.actualZeroDomain k) ≃ₜ Circle × Circle) := by
  rcases Collapse.BoundaryStage.BoundaryZeroDomains.face_param Z k with ⟨e, he, hr⟩ | ⟨e, he, hr⟩
  · exact Or.inl ⟨(Homeomorph.setCongr (Z.frontier_eq k)).trans
      (((he.isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hr)).symm.trans
        Homeomorph.ulift)⟩
  · exact Or.inr ⟨(Homeomorph.setCongr (Z.frontier_eq k)).trans
      ((he.isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hr)).symm⟩

end BoundaryZeroDomains

end DifferentialGeometry.Geometry.Collapse.BoundaryStage
