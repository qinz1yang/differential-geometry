module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

noncomputable section

open Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

theorem contDiff_smul_add_const_of_contDiffOn_of_tsupport_subset
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {T : E → F} (hT : ContDiffOn ℝ ∞ T U)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηs : tsupport η ⊆ U) (c : F) :
    ContDiff ℝ ∞ (fun y => η y • T y + (1 - η y) • c) ∧
      (∀ y, y ∉ tsupport η → η y • T y + (1 - η y) • c = c) ∧
      (∀ y, η y = 1 → η y • T y + (1 - η y) • c = T y) := by
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport η
    · have hTy : ContDiffAt ℝ ∞ T y := hT.contDiffAt (hU.mem_nhds (hηs hy))
      have hηy : ContDiffAt ℝ ∞ η y := contDiff_iff_contDiffAt.mp hη y
      exact ContDiffAt.add (ContDiffAt.smul hηy hTy)
        (ContDiffAt.smul (ContDiffAt.sub contDiffAt_const hηy) contDiffAt_const)
    · have hnh : ∀ᶠ z in 𝓝 y, z ∉ tsupport η :=
        (isClosed_tsupport η).isOpen_compl.mem_nhds hy
      refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := c) (x := y)) ?_
      filter_upwards [hnh] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz]
      simp
  · constructor
    · intro y hy
      rw [image_eq_zero_of_notMem_tsupport hy]
      simp
    · intro y hy
      rw [hy]
      simp

theorem smul_add_const_eq_const_of_notMem_tsupport
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E → F} {η : E → ℝ} {c : F} {y : E}
    (hy : y ∉ tsupport η) :
    η y • T y + (1 - η y) • c = c := by
  rw [image_eq_zero_of_notMem_tsupport hy]
  simp

end DifferentialGeometry.Analysis
