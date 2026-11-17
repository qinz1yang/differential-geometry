module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Topology.Defs.Induced
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Topology.Homeomorph.Lemmas
public import DifferentialGeometry.Topology.Attachment.Defs
public import DifferentialGeometry.Topology.Handle.Manifold
public import DifferentialGeometry.Topology.Fibration.Slice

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
