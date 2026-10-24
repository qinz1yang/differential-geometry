import DifferentialGeometry.Topology.Ehresmann.BandMargin
import DifferentialGeometry.Topology.Ehresmann.FaceTransportField
import DifferentialGeometry.Topology.Ehresmann.FaceTransportInvariance
import DifferentialGeometry.Topology.Embedding.Diffeomorph
import DifferentialGeometry.Topology.Handle.Manifold
import DifferentialGeometry.Topology.Manifold.OpenSubtype
import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingFromOpen
import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingOpenTarget
import DifferentialGeometry.Topology.FiberBundle.DiskFibre

set_option autoImplicit false

noncomputable section

open Set Filter Function Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Ehresmann

variable {E F H Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

variable [I.Boundaryless] [T2Space Y] [SigmaCompactSpace Y]

theorem exists_diffeomorph_face_of_compact_trace
    (h : Y × ℝ → F) (T : Y × ℝ → ℝ)
    (hh : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ h)
    (hT : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ T) (a : F) (c : ℝ)
    (hreg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → T (y, τ) ≤ c →
      Surjective (mfderiv I 𝓘(ℝ, F) (fun z => h (z, τ)) y))
    (hface : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → T (y, τ) = c →
      Surjective (mfderiv I 𝓘(ℝ, F × ℝ) (fun z => (h (z, τ), T (z, τ))) y))
    {Q : Set Y} (hQ : IsCompact Q)
    (hloc : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → T (y, τ) ≤ c → y ∈ Q) :
    ∃ Ψ : Y ≃ₘ⟮I, I⟯ Y,
      (∃ K : Set Y, IsCompact K ∧ ∀ y ∉ K, Ψ y = y) ∧
      Ψ '' {y | h (y, 0) = a ∧ T (y, 0) ≤ c} = {y | h (y, 1) = a ∧ T (y, 1) ≤ c} ∧
      Ψ '' {y | h (y, 0) = a ∧ T (y, 0) = c} = {y | h (y, 1) = a ∧ T (y, 1) = c} := by
  obtain ⟨Ψ, hK, himage, hboundary, -⟩ :=
    DifferentialGeometry.Topology.exists_ambient_diffeomorph_image_diskFibre h T hh hT
      a c hreg hface hQ hloc
  exact ⟨Ψ, hK, himage, hboundary⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ Y] [I.Boundaryless]
  [T2Space Y] [SigmaCompactSpace Y] in
theorem mfderiv_restrict_opens (O : TopologicalSpace.Opens Y) (f : Y → F) (y : O)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f y) :
    mfderiv I 𝓘(ℝ, F) (fun z : O => f z) y = mfderiv I 𝓘(ℝ, F) f y := by
  have hd : HasMFDerivAt I 𝓘(ℝ, F) (fun z : O => f z) y
      ((mfderiv I 𝓘(ℝ, F) f y).comp (ContinuousLinearMap.id ℝ E)) :=
    hf.hasMFDerivAt.comp y (DifferentialGeometry.hasMFDerivAt_subtype_val (I := I) O y)
  rw [hd.mfderiv]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ Y] [I.Boundaryless]
  [T2Space Y] [SigmaCompactSpace Y] in
theorem mdifferentiableAt_slice_opens (O : TopologicalSpace.Opens Y) {f : Y × ℝ → F}
    (hf : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ f ((O : Set Y) ×ˢ univ)) (τ : ℝ) {y : Y}
    (hy : y ∈ O) : MDifferentiableAt I 𝓘(ℝ, F) (fun z => f (z, τ)) y := by
  have hι : ContMDiff I (I.prod 𝓘(ℝ)) ∞ (fun z : Y => (z, τ)) :=
    contMDiff_id.prodMk contMDiff_const
  have hs : ContMDiffOn I 𝓘(ℝ, F) ∞ (fun z => f (z, τ)) O :=
    hf.comp hι.contMDiffOn (fun z hz => ⟨hz, mem_univ _⟩)
  exact ((hs y hy).contMDiffAt (O.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ Y] [I.Boundaryless]
  [T2Space Y] [SigmaCompactSpace Y] in
theorem contMDiff_restrict_opens_family (O : TopologicalSpace.Opens Y) {f : Y × ℝ → F}
    (hf : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ f ((O : Set Y) ×ˢ univ)) :
    ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ (fun x : O × ℝ => f (x.1, x.2)) := by
  have hι : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (fun x : O × ℝ => ((x.1 : Y), x.2)) :=
    (contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd
  exact hf.comp_contMDiff hι (fun x => ⟨x.1.2, mem_univ _⟩)

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

theorem wholeDisk_of_compact_transverse_trace74
    (h T : Y × ℝ → ℝ) (hh : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ h)
    (hT : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ T) (a c : ℝ)
    (hreg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → T (y, τ) ≤ c →
      Surjective (mfderiv I 𝓘(ℝ) (fun z => h (z, τ)) y))
    (hface : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → T (y, τ) = c →
      Surjective (mfderiv I 𝓘(ℝ, ℝ × ℝ) (fun z => (h (z, τ), T (z, τ))) y))
    {Q : Set Y} (hQ : IsCompact Q)
    (hloc : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → T (y, τ) ≤ c → y ∈ Q)
    {φ₀ : ClosedCell 2 → Y} (hφ₀ : IsSmoothEmbedding (𝓡∂ 2) I ∞ φ₀)
    (hφ₀r : range φ₀ = {y | h (y, 0) = a ∧ T (y, 0) ≤ c})
    (hφ₀b : range (φ₀ ∘ cellBoundaryInclusion 2) = {y | h (y, 0) = a ∧ T (y, 0) = c}) :
    ∃ Ψ : Y ≃ₘ⟮I, I⟯ Y, (∃ K : Set Y, IsCompact K ∧ ∀ y ∉ K, Ψ y = y) ∧
      IsSmoothEmbedding (𝓡∂ 2) I ∞ (Ψ ∘ φ₀) ∧
      range (Ψ ∘ φ₀) = {y | h (y, 1) = a ∧ T (y, 1) ≤ c} ∧
      range ((Ψ ∘ φ₀) ∘ cellBoundaryInclusion 2) = {y | h (y, 1) = a ∧ T (y, 1) = c} := by
  obtain ⟨Ψ, hK, -, -, huniv⟩ :=
    DifferentialGeometry.Topology.exists_ambient_diffeomorph_image_diskFibre h T hh hT
      a c hreg hface hQ hloc
  obtain ⟨hemb, hrange, hbound⟩ := huniv hφ₀ hφ₀r
  exact ⟨Ψ, hK, hemb, hrange, hbound hφ₀b⟩

theorem wholeDisk_range_of_compact_transverse_trace
    (h T : Y × ℝ → ℝ) (hh : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ h)
    (hT : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ T) (a c : ℝ)
    (hreg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → T (y, τ) ≤ c →
      Surjective (mfderiv I 𝓘(ℝ) (fun z => h (z, τ)) y))
    (hface : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → T (y, τ) = c →
      Surjective (mfderiv I 𝓘(ℝ, ℝ × ℝ) (fun z => (h (z, τ), T (z, τ))) y))
    {Q : Set Y} (hQ : IsCompact Q)
    (hloc : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → T (y, τ) ≤ c → y ∈ Q)
    {φ₀ : ClosedCell 2 → Y} (hφ₀ : IsSmoothEmbedding (𝓡∂ 2) I ∞ φ₀)
    (hφ₀r : range φ₀ = {y | h (y, 0) = a ∧ T (y, 0) ≤ c}) :
    ∃ Ψ : Y ≃ₘ⟮I, I⟯ Y, (∃ K : Set Y, IsCompact K ∧ ∀ y ∉ K, Ψ y = y) ∧
      IsSmoothEmbedding (𝓡∂ 2) I ∞ (Ψ ∘ φ₀) ∧
      range (Ψ ∘ φ₀) = {y | h (y, 1) = a ∧ T (y, 1) ≤ c} := by
  obtain ⟨Ψ, hK, -, -, huniv⟩ :=
    DifferentialGeometry.Topology.exists_ambient_diffeomorph_image_diskFibre h T hh hT
      a c hreg hface hQ hloc
  obtain ⟨hemb, hrange, -⟩ := huniv hφ₀ hφ₀r
  exact ⟨Ψ, hK, hemb, hrange⟩

theorem wholeDisk_of_compact_transverse_trace_opens {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    (O : TopologicalSpace.Opens M) (h T : M × ℝ → ℝ)
    (hh : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ h ((O : Set M) ×ˢ univ))
    (hT : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ T ((O : Set M) ×ˢ univ)) (a c : ℝ)
    (hreg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ O, h (y, τ) = a → T (y, τ) ≤ c →
      Surjective (mfderiv I 𝓘(ℝ) (fun z => h (z, τ)) y))
    (hface : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ O, h (y, τ) = a → T (y, τ) = c →
      Surjective (mfderiv I 𝓘(ℝ, ℝ × ℝ) (fun z => (h (z, τ), T (z, τ))) y))
    {Q : Set M} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (hloc : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ O, h (y, τ) = a → T (y, τ) ≤ c → y ∈ Q)
    {φ₀ : ClosedCell 2 → M} (hφ₀ : IsSmoothEmbedding (𝓡∂ 2) I ∞ φ₀)
    (hφ₀r : range φ₀ = {y | y ∈ O ∧ h (y, 0) = a ∧ T (y, 0) ≤ c})
    (hφ₀b : range (φ₀ ∘ cellBoundaryInclusion 2) =
      {y | y ∈ O ∧ h (y, 0) = a ∧ T (y, 0) = c}) :
    ∃ φ : ClosedCell 2 → M, IsSmoothEmbedding (𝓡∂ 2) I ∞ φ ∧
      range φ = {y | y ∈ O ∧ h (y, 1) = a ∧ T (y, 1) ≤ c} ∧
      range (φ ∘ cellBoundaryInclusion 2) = {y | y ∈ O ∧ h (y, 1) = a ∧ T (y, 1) = c} ∧
      ∃ Ψ : O ≃ₘ⟮I, I⟯ O, (∃ K : Set O, IsCompact K ∧ ∀ y ∉ K, Ψ y = y) ∧
        ∀ x (hx : φ₀ x ∈ O), φ x = (Ψ ⟨φ₀ x, hx⟩ : M) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : LocallyCompactSpace O := O.isOpen.locallyCompactSpace
  let h' : O × ℝ → ℝ := fun x => h (x.1, x.2)
  let T' : O × ℝ → ℝ := fun x => T (x.1, x.2)
  have hh' : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ h' := contMDiff_restrict_opens_family O hh
  have hT' : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ T' := contMDiff_restrict_opens_family O hT
  have hreg' : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y : O, h' (y, τ) = a → T' (y, τ) ≤ c →
      Surjective (mfderiv I 𝓘(ℝ) (fun z => h' (z, τ)) y) := by
    intro τ hτ y hy hyc
    have e := mfderiv_restrict_opens O (fun z => h (z, τ)) y
      (mdifferentiableAt_slice_opens O hh τ y.2)
    change Surjective (mfderiv I 𝓘(ℝ) (fun z : O => h ((z : M), τ)) y)
    rw [e]
    exact hreg τ hτ y y.2 hy hyc
  have hface' : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y : O, h' (y, τ) = a → T' (y, τ) = c →
      Surjective (mfderiv I 𝓘(ℝ, ℝ × ℝ) (fun z => (h' (z, τ), T' (z, τ))) y) := by
    intro τ hτ y hy hyc
    have hpair : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun x => (h x, T x))
        ((O : Set M) ×ˢ univ) := hh.prodMk_space hT
    have e := mfderiv_restrict_opens O (fun z => (h (z, τ), T (z, τ))) y
      (mdifferentiableAt_slice_opens O hpair τ y.2)
    change Surjective (mfderiv I 𝓘(ℝ, ℝ × ℝ) (fun z : O => (h ((z : M), τ), T ((z : M), τ))) y)
    rw [e]
    exact hface τ hτ y y.2 hy hyc
  have hQ' : IsCompact (Subtype.val ⁻¹' Q : Set O) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      (by rw [Subtype.range_coe_subtype]; exact hQO)).mpr hQ
  have hloc' : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y : O, h' (y, τ) = a → T' (y, τ) ≤ c →
      y ∈ (Subtype.val ⁻¹' Q : Set O) :=
    fun τ hτ y hy hyc => hloc τ hτ y y.2 hy hyc
  have hmem : ∀ x, φ₀ x ∈ O := fun x => by
    have hx : φ₀ x ∈ range φ₀ := mem_range_self x
    rw [hφ₀r] at hx
    exact hx.1
  let φ₀' : ClosedCell 2 → O := fun x => ⟨φ₀ x, hmem x⟩
  have hφ₀' : IsSmoothEmbedding (𝓡∂ 2) I ∞ φ₀' :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen (𝓡∂ 2) I O φ₀' hφ₀
  have hr' : range φ₀' = {y : O | h' (y, 0) = a ∧ T' (y, 0) ≤ c} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hx : φ₀ x ∈ range φ₀ := mem_range_self x
      rw [hφ₀r] at hx
      exact hx.2
    · intro hy
      have hy' : (y : M) ∈ range φ₀ := by rw [hφ₀r]; exact ⟨y.2, hy⟩
      obtain ⟨x, hx⟩ := hy'
      exact ⟨x, Subtype.ext hx⟩
  have hb' : range (φ₀' ∘ cellBoundaryInclusion 2) =
      {y : O | h' (y, 0) = a ∧ T' (y, 0) = c} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hx : φ₀ (cellBoundaryInclusion 2 x) ∈ range (φ₀ ∘ cellBoundaryInclusion 2) :=
        mem_range_self x
      rw [hφ₀b] at hx
      exact hx.2
    · intro hy
      have hy' : (y : M) ∈ range (φ₀ ∘ cellBoundaryInclusion 2) := by
        rw [hφ₀b]; exact ⟨y.2, hy⟩
      obtain ⟨x, hx⟩ := hy'
      exact ⟨x, Subtype.ext hx⟩
  obtain ⟨Ψ, hK, -, -, huniv⟩ :=
    DifferentialGeometry.Topology.exists_ambient_diffeomorph_image_diskFibre h' T' hh' hT'
      a c hreg' hface' hQ' hloc'
  obtain ⟨hemb, hrange, hbound⟩ := huniv hφ₀' hr'
  refine ⟨Subtype.val ∘ (Ψ ∘ φ₀'),
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_fromOpen (𝓡∂ 2) I O _ hemb,
    ?_, ?_, Ψ, hK, fun x hx => rfl⟩
  · rw [range_comp, hrange]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.2, hz⟩
    · rintro ⟨hy, hz⟩
      exact ⟨⟨y, hy⟩, hz, rfl⟩
  · rw [comp_assoc, range_comp, hbound hb']
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.2, hz⟩
    · rintro ⟨hy, hz⟩
      exact ⟨⟨y, hy⟩, hz, rfl⟩

end DifferentialGeometry.Topology.Ehresmann
