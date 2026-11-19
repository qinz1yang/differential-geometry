module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Topology.Defs.Induced
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Topology.Homeomorph.Lemmas
public import DifferentialGeometry.Topology.Attachment.Defs
public import DifferentialGeometry.Topology.Handle.Manifold
public import DifferentialGeometry.Topology.Fibration.Slice
public import DifferentialGeometry.Geometry.Boundary.Transversal

@[expose] public section

noncomputable section

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology ENNReal

attribute [local instance] DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc

namespace DifferentialGeometry.Topology

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [TopologicalSpace M] [ChartedSpace HM M] (IM : ModelWithCorners ℝ EM HM)
  {EF HF F : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [TopologicalSpace HF]
  [TopologicalSpace F] [ChartedSpace HF F] (IF : ModelWithCorners ℝ EF HF)
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def SmoothProductChartAt (k : ℕ) (f : M → H) (X : Set M) (B : Set H) (y : H) : Prop :=
  ∃ (σ : EuclideanSpace ℝ (Fin k) → H) (φ : EuclideanSpace ℝ (Fin k) × F → M) (O : Set H),
    σ 0 = y ∧ ContDiff ℝ ∞ σ ∧ IsEmbedding σ ∧ (∀ x, Injective (fderiv ℝ σ x)) ∧
    IsOpen O ∧ range σ = B ∩ O ∧ IsSmoothEmbedding ((𝓡 k).prod IF) IM ∞ φ ∧
    range φ = X ∩ f ⁻¹' range σ ∧ ∀ x z, f (φ (x, z)) = σ x

def SmoothDiskChartAt (k : ℕ) (f : M → H) (T : M → ℝ) (a : ℝ) (X : Set M) (B : Set H)
    (y : H) : Prop :=
  ∃ (σ : EuclideanSpace ℝ (Fin k) → H) (φ : EuclideanSpace ℝ (Fin k) × ClosedCell 2 → M)
    (O : Set H),
    σ 0 = y ∧ ContDiff ℝ ∞ σ ∧ IsEmbedding σ ∧ (∀ x, Injective (fderiv ℝ σ x)) ∧
    IsOpen O ∧ range σ = B ∩ O ∧ IsSmoothEmbedding ((𝓡 k).prod (𝓡∂ 2)) IM ∞ φ ∧
    range φ = X ∩ f ⁻¹' range σ ∧ (∀ x w, f (φ (x, w)) = σ x) ∧
    ∀ x w, T (φ (x, w)) = a ↔ ‖(w : EuclideanSpace ℝ (Fin 2))‖ = 1

variable {IM IF}

theorem SmoothProductChartAt.exists_relOpen_subset_image {k : ℕ} {f : M → H} {X : Set M}
    {B : Set H} {y : H} (h : SmoothProductChartAt IM IF (F := F) k f X B y) {U : Set M}
    (hUX : U ⊆ X) (hU : IsOpen U) {p : M} (hpU : p ∈ U) (hpy : f p = y) :
    ∃ O : Set H, IsOpen O ∧ y ∈ O ∧ O ∩ B ⊆ f '' U := by
  obtain ⟨σ, φ, O, h0, -, hσ, -, hO, hrσ, hφ, hrφ, hf⟩ := h
  have hpφ : p ∈ range φ := hrφ ▸ ⟨hUX hpU, 0, by rw [h0, hpy]⟩
  obtain ⟨⟨x₀, z₀⟩, hx₀⟩ := hpφ
  have hx0 : x₀ = 0 := hσ.injective (by rw [← hf x₀ z₀, hx₀, hpy, h0])
  subst hx0
  have hpre : IsOpen (φ ⁻¹' U) := hU.preimage hφ.isEmbedding.continuous
  obtain ⟨N, Mz, hN, -, hN0, hz₀, hNM⟩ := isOpen_prod_iff.mp hpre 0 z₀ (by
    change φ (0, z₀) ∈ U
    rw [hx₀]
    exact hpU)
  obtain ⟨G, hG, hGN⟩ := hσ.isInducing.isOpen_iff.mp hN
  refine ⟨G ∩ O, hG.inter hO, ⟨?_, ?_⟩, ?_⟩
  · have : (0 : EuclideanSpace ℝ (Fin k)) ∈ σ ⁻¹' G := hGN ▸ hN0
    rw [← h0]
    exact this
  · have : y ∈ B ∩ O := hrσ ▸ ⟨0, h0⟩
    exact this.2
  · rintro w ⟨⟨hwG, hwO⟩, hwB⟩
    obtain ⟨x, hx⟩ : w ∈ range σ := hrσ ▸ ⟨hwB, hwO⟩
    have hxN : x ∈ N := hGN ▸ (show σ x ∈ G by rw [hx]; exact hwG)
    exact ⟨φ (x, z₀), hNM ⟨hxN, hz₀⟩, by rw [hf, hx]⟩

theorem SmoothProductChartAt.exists_base_immersion {f : M → H} {X : Set M} {Bs : Set H}
    {y : H} (h : SmoothProductChartAt IM IF (F := F) 1 f X Bs y) :
    ∃ (σ : EuclideanSpace ℝ (Fin 1) → H) (O : Set H), σ 0 = y ∧ ContDiff ℝ ∞ σ ∧ IsEmbedding σ ∧
      (∀ x, Injective (fderiv ℝ σ x)) ∧ IsOpen O ∧ range σ = Bs ∩ O := by
  obtain ⟨σ, -, O, h0, hs, he, hi, hO, hr, -⟩ := h
  exact ⟨σ, O, h0, hs, he, hi, hO, hr⟩


theorem SmoothProductChartAt.fibre_eq_range {k : ℕ} {f : M → H} {X : Set M} {B : Set H}
    {y : H} (h : SmoothProductChartAt IM IF (F := F) k f X B y) :
    ∃ φ₀ : F → M, IsEmbedding φ₀ ∧ range φ₀ = X ∩ f ⁻¹' {y} := by
  obtain ⟨σ, φ, -, h0, -, hσ, -, -, -, hφ, hr, hf⟩ := h
  exact ⟨fun z => φ (0, z), hφ.isEmbedding.comp (isEmbedding_prodMkRight _),
    range_slice_eq_fibre h0 hσ.injective hr hf⟩

theorem SmoothProductChartAt.nonempty_fibre_homeomorph {k : ℕ} {f : M → H} {X : Set M}
    {B : Set H} {y : H} (h : SmoothProductChartAt IM IF (F := F) k f X B y) :
    Nonempty ((X ∩ f ⁻¹' {y} : Set M) ≃ₜ F) := by
  obtain ⟨φ₀, hφ₀, hr⟩ := h.fibre_eq_range
  exact ⟨((hφ₀.toHomeomorph).trans (Homeomorph.setCongr hr)).symm⟩

theorem SmoothDiskChartAt.fibre_disk_rim {k : ℕ} {f : M → H} {T : M → ℝ} {a : ℝ}
    {X : Set M} {B : Set H} {y : H} (h : SmoothDiskChartAt IM k f T a X B y) :
    ∃ ed : (X ∩ f ⁻¹' {y} : Set M) ≃ₜ ClosedCell 2,
      Subtype.val '' (ed ⁻¹' {x : ClosedCell 2 | ‖x.1‖ = 1}) = X ∩ f ⁻¹' {y} ∩ {p | T p = a} := by
  obtain ⟨σ, φ, O, h0, -, hσ, -, -, -, hφ, hr, hf, hT⟩ := h
  have hφ₀ : IsEmbedding fun w : ClosedCell 2 => φ (0, w) :=
    hφ.isEmbedding.comp (isEmbedding_prodMkRight _)
  have hrange : range (fun w : ClosedCell 2 => φ (0, w)) = X ∩ f ⁻¹' {y} :=
    range_slice_eq_fibre h0 hσ.injective hr hf
  refine ⟨((hφ₀.toHomeomorph).trans (Homeomorph.setCongr hrange)).symm, ?_⟩
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q.2, ?_⟩
    set w := ((hφ₀.toHomeomorph).trans (Homeomorph.setCongr hrange)).symm q with hw
    have hq' : (q : M) = φ (0, w) := by
      have := congrArg Subtype.val
        (((hφ₀.toHomeomorph).trans (Homeomorph.setCongr hrange)).apply_symm_apply q)
      rw [← this]
      rfl
    change T q = a
    rw [hq', hT]
    exact hq
  · rintro ⟨hp, hTa⟩
    refine ⟨⟨p, hp⟩, ?_, rfl⟩
    obtain ⟨w, hw⟩ : (p : M) ∈ range (fun w : ClosedCell 2 => φ (0, w)) := by rw [hrange]; exact hp
    have hsymm : ((hφ₀.toHomeomorph).trans (Homeomorph.setCongr hrange)).symm ⟨p, hp⟩ = w := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext hw.symm
    change ‖(((hφ₀.toHomeomorph).trans (Homeomorph.setCongr hrange)).symm ⟨p, hp⟩).1‖ = 1
    rw [hsymm, ← hT 0 w]
    rw [show φ (0, w) = p from hw]
    exact hTa

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  {EF HF F : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [TopologicalSpace F] [ChartedSpace HF F]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem SmoothProductChartAt.exists_isOpen_inter_image_eq_singleton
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

end DifferentialGeometry.Topology
