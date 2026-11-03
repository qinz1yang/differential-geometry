module

public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import DifferentialGeometry.Geometry.Bundle.Frame

@[expose] public section

noncomputable section

open Bundle Filter Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem exists_smooth_germ
    {f : M → ℝ} {U : Set M} {x : M} (hU : IsOpen U) (hx : x ∈ U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧ F =ᶠ[𝓝 x] f := by
  classical
  have hfsec : ContMDiffOn I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun y => TotalSpace.mk' ℝ y (f y)) U :=
    ((trivializationAt ℝ (Bundle.Trivial M ℝ) x).contMDiffOn_section_iff
      (s := f) hU (fun _ _ => Set.mem_univ _)).mpr hf
  obtain ⟨s', hs'⟩ :=
    _root_.exists_contMDiffSection_eqOn_nhd (I := I) (F := ℝ)
      (V := Bundle.Trivial M ℝ) (n := (⊤ : ℕ∞)) (ι := Unit)
      (s := fun _ => f) (fun _ => hfsec) hU hx
  refine ⟨fun y => s' Unit.unit y, ?_, ?_⟩
  · intro y
    have h := ((trivializationAt ℝ (Bundle.Trivial M ℝ) y).contMDiffAt_section_iff
      (s := fun z => s' Unit.unit z)
      (x₀ := y) (Set.mem_univ y)).mp ((s' Unit.unit).contMDiff y)
    simpa [Bundle.Trivial] using h
  · filter_upwards [hs'] with y hy
    exact hy Unit.unit

end DifferentialGeometry
