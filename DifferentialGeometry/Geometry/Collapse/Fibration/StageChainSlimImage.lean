module

public import DifferentialGeometry.Analysis.Normed.LinearPerturbation
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamilyEdge
public import DifferentialGeometry.Geometry.Collapse.LocalExport.ZeroModelBall
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCircleCore
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimFibreSmoothTypeApplications
public import DifferentialGeometry.Geometry.Collapse.Fibration.CircleSlimRatioSets
public import DifferentialGeometry.Geometry.Collapse.Fibration.GlobalBlockMap
public import DifferentialGeometry.Geometry.Collapse.Fibration.SlimSlabs
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChain
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageTargets
public import DifferentialGeometry.Geometry.Metric.BlockMap

@[expose] public section

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

section

def slimSlabCover (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V) : Set X :=
  ⋃ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
    {p | p ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1) ∧
      |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤ 35 / 10 * 10 ^ 5 * Δ}

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

def slimSlabImage (C : StageChain P Kj Ξ Γ S eg c cw) :
    Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p)) ''
    slimSlabCover P

end StageChain

end

theorem isOpen_slimRatio (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b'
    s' ε γc βc Lmax τ γ δ εr e T V) : IsOpen (slimRatio P) := by
  refine isOpen_iUnion fun i => ?_
  rw [ofPred_and]
  exact (isOpen_lt continuous_const
    (blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) _).continuous).inter
    (isOpen_lt (continuous_norm.comp
      (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) _).continuous)
      (continuous_const.mul
        (blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) _).continuous))

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem slim_slab_image_subset_ratio (C : StageChain P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1))
    (hη : |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤
      35 / 10 * 10 ^ 5 * Δ) :
    (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p) ∈ slimRatio P := by
  have hΔ : 1 ≤ Δ := C.conditions.std.2.1
  have hc2 : c 2 ≤ 1 / 512 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hc2, -⟩ := C.conditions.numbers
    exact hc2
  have hℓ : (1 : ℝ) ≤ 10 ^ 5 * Δ := by nlinarith
  have hpi' : p ∈ ball i.1 (1000000 * Δ * ρ i.1) := by
    convert hpi using 2
    norm_num
  obtain ⟨-, hu, hv, hsc⟩ := C.slim_full_block i hpi' (by nlinarith)
  have key := _root_.DifferentialGeometry.Analysis.marker_ratio_bounds_of_perturbation
    (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i)))
    (blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i)))
    (norm_blockVectorCLM_le _) (norm_blockMarkerCLM_le _) (hρ i.1) hℓ (by linarith) hu hv
    (by rw [norm_planeAxis]; linarith) (C.stage_error_lt.2.2 p) (hρ p) hsc
  refine mem_iUnion.mpr ⟨i, ?_⟩
  have hm := marker_stageQ P.toLocalChartFamily P.zero (st := 2) (t := .inr (.inl i))
    (slim_marker_mem_cgpSlimProjectionTags P.toLocalChartFamily P.zero i) (C.E p)
  have hw := vector_stageQ P.toLocalChartFamily P.zero (st := 2) (t := .inr (.inl i))
    (slim_marker_mem_cgpSlimProjectionTags P.toLocalChartFamily P.zero i) (C.E p)
  rw [mem_ofPred_eq, hm, hw]
  exact key

theorem slab_image (C : StageChain P Kj Ξ Γ S eg c cw) :
    IsCompact (slimSlabCover P) ∧ IsCompact C.slimSlabImage ∧
    C.slimSlabImage ⊆ slimRatio P ∧
    (∃ Kb : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsCompact Kb ∧
      C.slimSlabImage ⊆ interior Kb ∧ Kb ⊆ slimRatio P ∧
      IsCompact ((fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p)) ⁻¹'
        Kb)) ∧
    IsCompact ((fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p)) ⁻¹'
      C.slimSlabImage) ∧
    (P.slim.centres = ∅ → slimSlabCover P = ∅ ∧ C.slimSlabImage = ∅) := by
  have hΔ1 : 1 ≤ Δ := C.conditions.std.2.1
  have hΔ : 0 < Δ := by linarith only [hΔ1]
  have hS : IsCompact (slimSlabCover P) :=
    isCompact_iUnion_slimSlab P.toLocalChartFamily hΔ (by nlinarith only [hΔ, hΔ1])
  have hcont : Continuous
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p)) :=
    (gafStageQ P.toLocalChartFamily P.zero 2).starProjection.continuous.comp
      C.stage_smooth.2.2.continuous
  have hI : IsCompact C.slimSlabImage := hS.image hcont
  have hsub : C.slimSlabImage ⊆ slimRatio P := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact C.slim_slab_image_subset_ratio i hi.1 hi.2
  obtain ⟨δ', hδ', hth⟩ := hI.exists_cthickening_subset_open (isOpen_slimRatio P) hsub
  have hK : IsCompact (cthickening δ' C.slimSlabImage) := hI.cthickening
  refine ⟨hS, hI, hsub, ⟨cthickening δ' C.slimSlabImage, hK, ?_, hth,
    (C.proper 2 univ).2 _ hK⟩, (C.proper 2 univ).2 _ hI, fun h0 => ?_⟩
  · exact (self_subset_thickening hδ' _).trans
      (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening)
  · have hS0 : slimSlabCover P = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      obtain ⟨i, -⟩ := mem_iUnion.mp hp
      have hi := (Set.Finite.mem_toFinset _).mp i.2
      have h0' : P.toLocalChartFamily.slim.centres = ∅ := h0
      exact (Set.eq_empty_iff_forall_notMem.mp h0') _ hi
    refine ⟨hS0, ?_⟩
    rw [slimSlabImage, hS0, image_empty]

end StageChain

section Final

local notation "𝓘S" => 𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ) → ℝ)

variable {vs ζ Λz : ℝ} {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem slab_image
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM} (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) :
    IsCompact C.slimSlabImage ∧
    C.slimSlabImage ⊆ slimRatio P.toLocalChartAtlas ∧
    (P.slim.centres = ∅ → C.slimSlabImage = ∅) ∧
    ∀ j (hj : j ∈ P.slim.centres),
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (Fin (Module.finrank ℝ E3 -
        Module.finrank ℝ ℝ) → ℝ) F),
      IsManifold 𝓘S ∞ F ∧ CompactSpace F ∧ ConnectedSpace F ∧
      (Nonempty (F ≃ₜ Metric.sphere (0 : E3) 1) ∨
        Nonempty (F ≃ₜ (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))) ∧
      ∀ a : ℝ, |a| ≤ 35 / 10 * 10 ^ 5 * Δ → ∃ ι : F → X, ContMDiff 𝓘S 𝓘(ℝ, E3) ∞ ι ∧
        Topology.IsEmbedding ι ∧ (∀ y, Injective (mfderiv 𝓘S 𝓘(ℝ, E3) ι y)) ∧
        range ι = {x | x ∈ ball j (10 ^ 6 * Δ * ρ j) ∧ (P.slim.centre j hj).coord x = a} := by
  have hΔ1 : 1 ≤ Δ := C.conditions.std.2.1
  have hΔ : 0 < Δ := by linarith only [hΔ1]
  obtain ⟨-, hI, hsub, -, -, h0⟩ := C.slab_image
  refine ⟨hI, hsub, fun h => (h0 h).2, fun j hj => ?_⟩
  obtain ⟨F, tF, cF, hF, hc, hcon, htype, hemb⟩ := P.slim_fibre_smooth_type hΔ hj
  exact ⟨F, tF, cF, hF, hc, hcon, htype, fun a ha => hemb a (by nlinarith only [ha, hΔ])⟩

end Final

end DifferentialGeometry.Geometry.Collapse
