module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorTargetEmbedding
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimSurfaceSubmersion
public import DifferentialGeometry.Geometry.Fibration.ProductChart
public import DifferentialGeometry.Topology.Fibration.LocalProductChart
public import DifferentialGeometry.Topology.Fibration.Slice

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
local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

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
theorem standardFibre_of_chart (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (P : ProperSmoothSurfaceSubmersion (𝓡 3) (W.pieceInterior ⊤)
      (dec.bases.base 2) (dec.bases.base 2))
    (hP : ∀ x, P.toFun x = C.slimF x) {EF HF : Type} [NormedAddCommGroup EF]
    [NormedSpace ℝ EF] [FiniteDimensional ℝ EF] [TopologicalSpace HF]
    {IF : ModelWithCorners ℝ EF HF} [IF.Boundaryless] {F : Type}
    [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hchart : SmoothProductChartAt W.model IF (F := F) 1 (C.toChain.stageMap 2)
      (dec.bases.source 2) (dec.bases.base 2) y) :
    Nonempty (StandardWholeSurfaceFibre P IF F y) := by
  obtain ⟨σ, φ, O, h0, hs, he, hi, hO, hr, hφ, hrφ, hf⟩ := hchart
  have hint : ∀ p : ℝ¹ × F, φ p ∈ (W.pieceInterior ⊤ : Set W.Carrier) := fun p => by
    have h : φ p ∈ range φ := mem_range_self p
    rw [hrφ] at h
    exact C.source_two_subset_pieceInterior dec h.1
  have hφ' := isSmoothEmbedding_toInterior W φ hφ hint
  have hemb : IsSmoothEmbedding IF (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) ∞
      (fun z : F => (⟨φ (0, z), hint (0, z)⟩ : W.pieceInterior ⊤)) :=
    DifferentialGeometry.Geometry.Fibration.isSmoothEmbedding_slice_of_productChart
      (IF := IF) (IM := modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) hφ'
  refine ⟨{ emb := fun z => (⟨φ (0, z), hint (0, z)⟩ : W.pieceInterior ⊤)
            isSmoothEmbedding := hemb
            range_eq := ?_ }⟩
  have hrange : range (fun z : F => φ (0, z)) =
      dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {y} :=
    range_slice_eq_fibre h0 he.injective hrφ hf
  have hyB : y ∈ dec.bases.base 2 := by
    have h : y ∈ range σ := ⟨0, h0⟩
    rw [hr] at h
    exact h.1
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    have h1 : φ (0, z) ∈ range (fun z : F => φ (0, z)) := mem_range_self z
    rw [hrange] at h1
    change P.toFun ⟨φ (0, z), hint (0, z)⟩ = y
    rw [hP]
    exact h1.2
  · intro hx
    have hx' : C.toChain.stageMap 2 x.1 = y := by
      have h2 : P.toFun x = y := hx
      rw [hP] at h2
      exact h2
    have hxs : x.1 ∈ dec.bases.source 2 :=
      C.mem_source_of_stageMap_mem_base dec (hx' ▸ hyB)
    have hmem : x.1 ∈ range (fun z : F => φ (0, z)) := by
      rw [hrange]
      exact ⟨hxs, hx'⟩
    obtain ⟨z, hz⟩ := hmem
    exact ⟨z, Subtype.ext hz⟩

include C in
theorem exists_standardFibre (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (P : ProperSmoothSurfaceSubmersion (𝓡 3) (W.pieceInterior ⊤)
      (dec.bases.base 2) (dec.bases.base 2))
    (hP : ∀ x, P.toFun x = C.slimF x)
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hy : y ∈ dec.bases.base 2) :
    Nonempty (StandardWholeSurfaceFibre P (𝓡 2) ClosureSphere.{0} y) ∨
      Nonempty (StandardWholeSurfaceFibre P torusModel Torus y) := by
  rcases dec.fibres.slim_chart y hy with h | h
  · exact Or.inl (C.standardFibre_of_chart dec P hP h)
  · exact Or.inr (C.standardFibre_of_chart dec P hP h)

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
