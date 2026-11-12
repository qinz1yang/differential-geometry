module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Topology.Defs.Induced
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Topology.Homeomorph.Lemmas
public import DifferentialGeometry.Topology.Fibration.Slice

@[expose] public section

noncomputable section

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology ENNReal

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

variable {IM IF}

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

end DifferentialGeometry.Topology
