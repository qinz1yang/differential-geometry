module

public import DifferentialGeometry.Geometry.Fibration.StageChainCircleBundleBase
public import DifferentialGeometry.Geometry.Fibration.EdgeFibreDisk
public import DifferentialGeometry.Topology.Manifold.OneManifold.Embedding
import all DifferentialGeometry.Topology.Surface.Recognition.JordanDomainDisk

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold cellBoundaryChartedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}

theorem cellBoundaryInclusion_isEmbedding (n : ℕ) :
    Topology.IsEmbedding (cellBoundaryInclusion n) :=
  (continuous_cellBoundaryInclusion n).isClosedEmbedding
    (injective_cellBoundaryInclusion n) |>.isEmbedding

theorem circle_range_eq_boundary {Y : Type*} [TopologicalSpace Y] {f : Circle → Y}
    {d : CellBoundary 2 → Y} (hf : Topology.IsEmbedding f) (hd : Topology.IsEmbedding d)
    (hsub : range f ⊆ range d) : range f = range d := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (CellBoundary 2) :=
    DifferentialGeometry.Topology.Handle.cellBoundaryChartedSpace 2
  have hconn : ConnectedSpace (CellBoundary 2) := by
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [← Module.finrank_eq_rank', finrank_euclideanSpace_fin]
      norm_num
    have h : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isConnected_sphere hrank 0 zero_le_one
    have h' : IsConnected {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = 1} := by
      convert h using 1
      ext x
      simp
    exact isConnected_iff_connectedSpace.mp h'
  let _ := hconn
  exact DifferentialGeometry.Topology.Manifold.OneManifold.range_eq_of_range_subset_of_isEmbedding
    (F := EuclideanSpace ℝ (Fin 1)) (P := Circle) (Q := CellBoundary 2)
    hf.continuous hf.injective hd hsub

namespace StageChain

theorem edgeRim_data_eq_of_E_eq {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b'
    s' ε γc βc Lmax τ γ δ εr e T V} (C : StageChain P Kj Ξ Γ S eg c cw) {x y : X}
    (h : C.E x = C.E y) :
    (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.E x) =
        (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.E y) ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E x)) /
          C.scale x =
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E y)) /
          C.scale y := by
  refine ⟨by rw [h], ?_⟩
  have hs : C.scale x = C.scale y := by
    change gafScaleMarker P.toLocalChartFamily P.zero (C.E x) =
      gafScaleMarker P.toLocalChartFamily P.zero (C.E y)
    rw [h]
  rw [h, hs]

end StageChain

namespace StageChainWithAdjustmentBound

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz}

theorem circleFibre_circle (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10)
    {w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw : w ∈ C.toChain.circleBase) :
    ∃ f : Circle → X, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E3) ∞ f ∧
      range f = (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
        (C.toChain.E p)) ⁻¹' {w} := by
  have hW : w ∈ C.toChain.finalBase 0 := ((C.circle_row hβ hd).1.1 ▸ hw).1
  have hmem : (⟨w, hW⟩ : C.toChain.finalBase 0) ∈ C.circleBaseOpens :=
    (Set.ext_iff.mp (C.circleBaseOpens_eq hβ hd) ⟨w, hW⟩).mpr hw
  obtain ⟨f, hf, hrf⟩ := C.circleProj_circle hβ hd ⟨⟨w, hW⟩, hmem⟩
  exact ⟨f, hf, hrf.trans (C.circleProj_fibre _)⟩

theorem rim_at_height_eq_whole_circle_fibre (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) (hΔ2 : 2 ≤ Δ) (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) {q₀ : X}
    (hwit : ∃ k : P.edge.finite_centres.toFinset,
      9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl k))) ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
          (C.toChain.E q₀)) ∧
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl k))) ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
          (C.toChain.E q₀))‖ <
        4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl k))) ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
            (C.toChain.E q₀)))
    (hT : EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero
      (C.toChain.E q₀)) / C.toChain.scale q₀ = 4 * Δ)
    (hX₁ : (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E q₀) ∈
      C.toChain.circleBase) :
    {x | (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.toChain.E x) =
        (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.toChain.E q₀) ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero
          (C.toChain.E x)) / C.toChain.scale x = 4 * Δ} =
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p)) ⁻¹'
        {(gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E q₀)} := by
  have hπ0 : ∀ y, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection y = y :=
    gafStageQ_zero_starProjection P.toLocalChartAtlas
  obtain ⟨f, hf, hrf⟩ := C.circleFibre_circle hβ hd hX₁
  obtain ⟨φ, hφ, -, hbd⟩ := C.toStageChainWithPlanes.fibre_disk_of_mem hΔ2 hc hϑ hε0 hε hμ hτ
    hσc hb hγc hγc1 hβc1 hwit hT.le
  have hfibE : ∀ y : X, y ∈ range f →
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.toChain.E y) =
        (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.toChain.E q₀) ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero
        (C.toChain.E y)) / C.toChain.scale y = 4 * Δ := by
    intro y hy
    have hy' : C.toChain.E y = C.toChain.E q₀ := by
      have h : (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E y) =
        (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E q₀) :=
          (Set.ext_iff.mp hrf y).mp hy
      exact (hπ0 _).symm.trans (h.trans (hπ0 _))
    obtain ⟨hp, ht⟩ := C.toChain.edgeRim_data_eq_of_E_eq hy'
    exact ⟨hp, ht.trans hT⟩
  have hdemb : Topology.IsEmbedding (φ ∘ cellBoundaryInclusion 2) :=
    hφ.isEmbedding.comp (cellBoundaryInclusion_isEmbedding 2)
  have hkern := circle_range_eq_boundary hf.isEmbedding hdemb (by
    intro y hy
    exact hbd.symm ▸ hfibE y hy)
  exact hbd.symm.trans (hkern.symm.trans hrf)

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
