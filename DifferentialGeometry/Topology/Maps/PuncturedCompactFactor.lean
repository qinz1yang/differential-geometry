/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import DifferentialGeometry.Topology.PuncturedConnected
public import DifferentialGeometry.Topology.Covering.PuncturedLifting

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_local_extension_of_punctured_compact_locallyInjective_factor
    {Y Z : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [TopologicalSpace Z] [T2Space Z]
    {g : Y → Z} (hg : Continuous g) (hloc : IsLocallyInjective g)
    {a : ℂ → Z} {z : ℂ} {r : ℝ}
    (hr : 0 < r) (ha : ContinuousAt a z)
    (τ : C(↥(Metric.ball z r \ {z}), Y))
    (hvalue : ∀ w : ↥(Metric.ball z r \ {z}), g (τ w) = a w) :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (hρr : ρ ≤ r) (T : C(Metric.ball z ρ, Y)),
      (∀ w : Metric.ball z ρ, g (T w) = a w) ∧
      ∀ (w : Metric.ball z ρ) (hw : (w : ℂ) ≠ z),
        T w = τ ⟨(w : ℂ), Metric.ball_subset_ball hρr w.property, hw⟩ := by
  classical
  have hbase : ∀ O : Set ℂ, O ∈ 𝓝 z →
      ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ⊆ O ∧ IsConnected (V \ {z}) := by
    intro O hO
    obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.mp hO
    refine ⟨Metric.ball z (min ε r), Metric.isOpen_ball,
      Metric.mem_ball_self (lt_min hε hr), ?_, ?_⟩
    · intro w hw
      exact hεO (Metric.ball_subset_ball (min_le_left _ _) hw)
    · exact (Metric.isPathConnected_ball_sdiff_singleton
        (by simp [Complex.rank_real_complex]) z (lt_min hε hr)).isConnected
  obtain ⟨V, hVopen, hzV, hVU, T, hTvalue, hagree⟩ :=
    _root_.DifferentialGeometry.Topology.exists_local_extension_of_punctured_compact_locally_injective_factor
      hg hloc Metric.isOpen_ball (Metric.mem_ball_self hr) isClosed_singleton hbase ha τ hvalue
  obtain ⟨ρ, hρ, hρr, hρV⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧ Metric.ball z ρ ⊆ V := by
    obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp (hVopen.mem_nhds hzV)
    refine ⟨min δ r, lt_min hδ hr, min_le_right _ _, ?_⟩
    exact (Metric.ball_subset_ball (min_le_left _ _)).trans hδV
  let incl : C(Metric.ball z ρ, V) :=
    ⟨fun w => ⟨w, hρV w.property⟩,
      continuous_subtype_val.subtype_mk fun w => hρV w.property⟩
  let T' : C(Metric.ball z ρ, Y) := T.comp incl
  refine ⟨ρ, hρ, hρr, T', ?_, ?_⟩
  · intro w
    exact hTvalue ⟨w, hρV w.property⟩
  · intro w hw
    have h := hagree ⟨w, hρV w.property⟩ hw
    exact h.trans (congrArg τ (Subtype.ext rfl))

end DifferentialGeometry.Topology
