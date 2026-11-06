module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceZeroDomains
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SelectedSmoothCoreTransport
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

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

attribute [local instance] interiorCharted interiorManifold

section Inclusion

variable (W : CompactCarrier.{0})

theorem contMDiff_pieceInteriorVal :
    ContMDiff (𝓡 3) W.model ∞ (Subtype.val : W.pieceInterior ⊤ → W.Carrier) :=
  (isLocalDiffeomorph_pieceInterior_val W ⊤).contMDiff

theorem bijective_mfderiv_pieceInteriorVal (x : W.pieceInterior ⊤) :
    Bijective (mfderiv (𝓡 3) W.model (Subtype.val : W.pieceInterior ⊤ → W.Carrier) x) := by
  have h := ((isLocalDiffeomorph_pieceInterior_val W ⊤).mfderivToContinuousLinearEquiv
    (by simp) x).bijective
  rwa [← ContinuousLinearEquiv.coe_coe,
    IsLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe] at h

theorem isOpenEmbedding_pieceInteriorVal :
    Topology.IsOpenEmbedding (Subtype.val : W.pieceInterior ⊤ → W.Carrier) :=
  (W.pieceInterior ⊤).isOpen.isOpenEmbedding_subtypeVal

variable {W}

theorem diffeo_val_mem_interior (Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier)
    (q : W.pieceInterior ⊤) : Ψ q.val ∈ W.interior := by
  have hq : q.val ∈ W.model.interior W.Carrier := by
    rw [← DifferentialGeometry.Geometry.Boundary.coe_pieceInterior_top W]
    exact q.property
  have hΨ : Ψ q.val ∈ W.model.interior W.Carrier :=
    ((Ψ.isLocalDiffeomorph q.val).isInteriorPoint_iff (by simp)).mp hq
  rw [← DifferentialGeometry.Geometry.Boundary.coe_pieceInterior_top W] at hΨ
  exact hΨ.2

end Inclusion

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

namespace BoundaryZeroDomains

theorem exists_zeroDomains {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
    {Bs : Bases C} (Z : BoundaryZeroDomains C Bs)
    (Q : ∀ k : S.ZeroIdx,
      SelectedSmoothCore.{0, 0} {q : W.pieceInterior ⊤ | S.zeroRadial k q ≤ 2 / 5}) :
    ∃ (zero : ZeroDomains W) (σ : Fin zero.count ≃ S.ZeroIdx), ∀ j,
      range (zero.piece j).map = C.actualZeroDomain (σ j) ∧
        zero.ratio j = Z.defFn (σ j) ∧
        pieceBoundary (zero.piece j) = C.actualZeroFace (σ j) ∧
        ((zero.model j).isRight = true ↔ (Q (σ j)).IsClosed) := by
  classical
  choose Ψ hΨ using Z.transport
  choose O hO hfO _ using Z.ratio_near
  have hι := contMDiff_pieceInteriorVal W
  have hιb := bijective_mfderiv_pieceInteriorVal W
  have hιo := isOpenEmbedding_pieceInteriorVal W
  have hιi : Injective (Subtype.val : W.pieceInterior ⊤ → W.Carrier) := Subtype.val_injective
  let σ : Fin (Fintype.card S.ZeroIdx) ≃ S.ZeroIdx := (Fintype.equivFin _).symm
  have hrange : ∀ k, range ((Q k).pieceVia Subtype.val hι hιb hιi (Ψ k)).map =
      C.actualZeroDomain k := fun k =>
    ((Q k).range_pieceVia Subtype.val hι hιb hιi (Ψ k)).trans (hΨ k).1
  have hbdry : ∀ k, pieceBoundary ((Q k).pieceVia Subtype.val hι hιb hιi (Ψ k)) =
      C.actualZeroFace k := fun k => by
    rw [(Q k).pieceBoundary_pieceVia Subtype.val hι hιb hιi (Ψ k) hιo, (hΨ k).1,
      Z.frontier_eq k]
  have hint : ∀ k, C.actualZeroFace k ⊆ W.interior := fun k y hy => by
    have hyZ : y ∈ C.actualZeroDomain k := by
      rw [Z.domain_eq k]
      rw [Z.face_eq k] at hy
      exact le_of_eq hy
    rw [← (hΨ k).1] at hyZ
    obtain ⟨x, ⟨q, -, rfl⟩, rfl⟩ := hyZ
    exact diffeo_val_mem_interior (Ψ k) q
  refine ⟨{
    count := Fintype.card S.ZeroIdx
    piece := fun j => (Q (σ j)).pieceVia Subtype.val hι hιb hιi (Ψ (σ j))
    disjoint := fun j j' hjj' => by
      beta_reduce
      rw [hrange, hrange]
      exact Z.pairwise_disjoint (σ.injective.ne hjj')
    ratio := fun j => Z.defFn (σ j)
    near := fun j => ⟨O (σ j), hO (σ j)⟩ ⊓ W.interior
    near_interior := fun j x hx => hx.2
    ratio_smooth := fun j => Z.defFn_smooth (σ j)
    ratio_regular := fun j => Z.defFn_regular (σ j)
    zero_subset_near := fun j y hy => by
      have hf : y ∈ C.actualZeroFace (σ j) := by
        rw [Z.face_eq]
        exact hy
      exact ⟨hfO (σ j) hf, hint (σ j) hf⟩
    boundary_eq := fun j => (hbdry (σ j)).trans (Z.face_eq (σ j))
    range_eq := fun j => (hrange (σ j)).trans (Z.domain_eq (σ j))
    model := fun j => (Q (σ j)).modelVia Subtype.val hι hιb hιi (Ψ (σ j)) }, σ,
    fun j => ⟨hrange (σ j), rfl, hbdry (σ j), ?_⟩⟩
  exact SelectedSmoothCore.modelVia_isRight_iff_isClosed Subtype.val hι hιb hιi (Ψ (σ j))

end BoundaryZeroDomains

end DifferentialGeometry.Geometry.Collapse
