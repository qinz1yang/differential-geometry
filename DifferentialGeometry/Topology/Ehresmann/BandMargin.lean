module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import DifferentialGeometry.Topology.MetricSpace.CompactMargin
public import DifferentialGeometry.Geometry.Submersion.Open

@[expose] public section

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

omit [FiniteDimensional ℝ E] in
theorem isOpen_spatial_surjective_mfderiv
    (h : Y × ℝ → F) (hh : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ h) :
    IsOpen {x : Y × ℝ | Surjective (mfderiv I 𝓘(ℝ, F) (fun y => h (y, x.2)) x.1)} :=
  DifferentialGeometry.Geometry.isOpen_setOf_surjective_mfderiv_slice h hh

theorem exists_norm_margin_of_compact_level
    {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    {K : Set X} (hK : IsCompact K) {f : X → V} (hf : Continuous f)
    (a : V) {U : Set X} (hU : IsOpen U) (hlevel : ∀ x ∈ K, f x = a → x ∈ U) :
    ∃ ε > 0, ∀ x ∈ K, ‖f x - a‖ < ε → x ∈ U :=
  IsCompact.exists_pos_forall_norm_sub_lt_imp_mem (a := a) (U := U) hK hf hU hlevel

omit [FiniteDimensional ℝ E] in
theorem exists_band_margin_of_level_surjective
    (h : Y × ℝ → F) (hh : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ h) (a : F)
    (hreg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a →
      Surjective (mfderiv I 𝓘(ℝ, F) (fun z => h (z, τ)) y))
    {Q : Set Y} (hQ : IsCompact Q) :
    ∃ ε > 0, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Q, ‖h (y, τ) - a‖ < ε →
      Surjective (mfderiv I 𝓘(ℝ, F) (fun z => h (z, τ)) y) := by
  obtain ⟨ε, hε, hm⟩ := exists_norm_margin_of_compact_level
    (hQ.prod isCompact_Icc) hh.continuous a (isOpen_spatial_surjective_mfderiv h hh)
    (fun x hx heq => hreg x.2 hx.2 x.1 heq)
  exact ⟨ε, hε, fun τ hτ y hy => hm (y, τ) ⟨hy, hτ⟩⟩

end DifferentialGeometry.Topology.Ehresmann
