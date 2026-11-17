module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceFibres
public import DifferentialGeometry.Topology.Maps.SaturatedFaces
public import DifferentialGeometry.Analysis.Calculus.Manifold.ChainRule
public import DifferentialGeometry.Topology.Manifold.Embedding
public import DifferentialGeometry.Geometry.Boundary.Transversal

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Generic

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  {EF HF F : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [TopologicalSpace F] [ChartedSpace HF F]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem exists_isOpen_inter_image_zero_eq_singleton
    {f : M → H} {X : Set M} {B : Set H} {w : H}
    (hchart : SmoothProductChartAt IM IF (F := F) 1 f X B w) (hB : f '' X ⊆ B)
    (hdim : Module.finrank ℝ EM = 1 + Module.finrank ℝ EF)
    {Fd : M → ℝ} (hFd : ContMDiff IM 𝓘(ℝ, ℝ) ∞ Fd) {c : ℝ}
    (hfib : ∀ q ∈ X, f q = w → Fd q = c)
    (hsat : ∀ q ∈ X, ∀ q' ∈ X, f q = f q' → Fd q = c → Fd q' = c)
    {p : M} (hpX : p ∈ X) (hpw : f p = w) (hreg : mfderiv IM 𝓘(ℝ, ℝ) Fd p ≠ 0) :
    ∃ O : Set H, IsOpen O ∧ O ∩ f '' ({q | Fd q = c} ∩ X) = {w} := by
  obtain ⟨σ, φ, O', h0, hσs, hσe, hσi, hO', hrσ, hφ, hr, hf⟩ := hchart
  have hp_mem : p ∈ X ∩ f ⁻¹' range σ := ⟨hpX, ⟨0, by rw [h0, hpw]⟩⟩
  rw [← hr] at hp_mem
  obtain ⟨⟨t₁, z₀⟩, hp⟩ := hp_mem
  have ht₁ : t₁ = 0 := hσe.injective (by rw [← hf t₁ z₀, hp, hpw, h0])
  subst ht₁
  have hzero : ∀ z, Fd (φ (0, z)) = c := fun z => by
    have hmem : φ (0, z) ∈ range φ := mem_range_self _
    rw [hr] at hmem
    exact hfib _ hmem.1 (by rw [hf, h0])
  have hreg' : mfderiv IM 𝓘(ℝ, ℝ) Fd (φ (0, z₀)) ≠ 0 := by
    rw [show φ ((0 : EuclideanSpace ℝ (Fin 1)), z₀) = p from hp]
    exact hreg
  obtain ⟨Os, hOs, h0Os, hOsE⟩ := DifferentialGeometry.Geometry.Boundary.exists_isOpen_slice_isolated hφ hdim hFd hzero hreg'
  set O₁ : Set (EuclideanSpace ℝ (Fin 1)) := (fun t => t 0) ⁻¹' Os with hO₁def
  have hO₁ : IsOpen O₁ := hOs.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
  have h0O₁ : (0 : EuclideanSpace ℝ (Fin 1)) ∈ O₁ := h0Os
  have hkey : ∀ t ∈ O₁, Fd (φ (t, z₀)) = c → t = 0 := fun t ht h => by
    have htt : t = t 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simp
    have h' := hOsE (t 0) ht (by rw [← htt]; exact h)
    rw [htt, h', zero_smul]
  obtain ⟨V, hV, hVO⟩ := hσe.isInducing.isOpen_iff.mp hO₁
  have hφX : ∀ t z, φ (t, z) ∈ X := fun t z => by
    have hmem : φ (t, z) ∈ range φ := mem_range_self _
    rw [hr] at hmem
    exact hmem.1
  refine ⟨V ∩ O', hV.inter hO', ?_⟩
  ext y
  constructor
  · rintro ⟨⟨hyV, hyO'⟩, q, ⟨hqF, hqX⟩, rfl⟩
    have hyσ : f q ∈ range σ := by
      rw [hrσ]
      exact ⟨hB ⟨q, hqX, rfl⟩, hyO'⟩
    obtain ⟨t, ht⟩ := hyσ
    have htO₁ : t ∈ O₁ := by
      rw [← hVO]
      change σ t ∈ V
      rw [ht]
      exact hyV
    have hqφ : q ∈ range φ := by
      rw [hr]
      exact ⟨hqX, ⟨t, ht⟩⟩
    obtain ⟨⟨t', z⟩, hq⟩ := hqφ
    have htt' : t' = t := hσe.injective (by rw [← hf t' z, hq, ht])
    have hfeq : f q = f (φ (t, z₀)) := by rw [hf, ht]
    have hz : Fd (φ (t, z₀)) = c := hsat q hqX _ (hφX t z₀) hfeq hqF
    have ht0 := hkey t htO₁ hz
    subst ht0
    rw [mem_singleton_iff, ← ht, h0]
  · intro hy
    rw [mem_singleton_iff] at hy
    subst hy
    have hFp : Fd p = c := hfib p hpX hpw
    refine ⟨⟨?_, ?_⟩, p, ⟨hFp, hpX⟩, hpw⟩
    · have : (0 : EuclideanSpace ℝ (Fin 1)) ∈ σ ⁻¹' V := by rw [hVO]; exact h0O₁
      rw [mem_preimage, h0] at this
      exact this
    · have : σ 0 ∈ range σ := mem_range_self _
      rw [hrσ] at this
      rw [h0] at this
      exact this.2

end Generic

end DifferentialGeometry.Geometry.Collapse
