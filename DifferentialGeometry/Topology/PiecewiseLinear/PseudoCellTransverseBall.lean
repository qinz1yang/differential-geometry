/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.PiecewiseLinear.CrossingTraceCircles
import DifferentialGeometry.Topology.PiecewiseLinear.Transversality

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPseudoCell.exists_small_transverse_ball
    {Ec Eint Ebd : Set E3} {P : E3}
    (hE : IsPseudoCell Ec Eint Ebd P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Bl : Set E3, IsPLBall 3 Bl ∧ Bl ⊆ Metric.ball P δ ∧
      P ∈ interior Bl ∧ CrossesPseudoCell (frontier Bl) Ec Eint P := by
  classical
  have hPbd : P ∉ Ebd := Set.disjoint_left.mp hE.disjointRim hE.centerMem
  have hbdc : IsClosed Ebd := by
    obtain ⟨φ⟩ := hE.isSphere
    exact (isCompact_iff_compactSpace.mpr φ.symm.compactSpace).isClosed
  obtain ⟨r, hr, hrE⟩ := Metric.isOpen_iff.mp hbdc.isOpen_compl P hPbd
  let δ' := min δ r
  have hδ' : 0 < δ' := lt_min hδ hr
  have hδ'δ : δ' ≤ δ := min_le_left δ r
  have hδ'r : δ' ≤ r := min_le_right δ r
  have hAflat : ∀ x ∈ Eint \ {P}, ∃ W : Set E3, IsOpen W ∧ x ∈ W ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin 2)), IsOpen V ∧
        Nonempty (↥(W ∩ (Eint \ {P})) ≃ₜ V) := by
    intro x hx
    obtain ⟨V, hV, ⟨θ⟩⟩ := IsOpenTopologicalCell.exists_local_chart hE.isOpenCell
      (A := Eint) (W := {P}ᶜ) isOpen_compl_singleton
    refine ⟨{P}ᶜ, isOpen_compl_singleton, hx.2, V, hV, ?_⟩
    have heq : {P}ᶜ ∩ (Eint \ {P}) = {P}ᶜ ∩ Eint := by
      ext y
      constructor
      · rintro ⟨hyP, hyI, -⟩
        exact ⟨hyP, hyI⟩
      · rintro ⟨hyP, hyI⟩
        exact ⟨hyP, hyI, hyP⟩
    exact ⟨(Homeomorph.setCongr heq).trans θ⟩
  have hAR : (Eint \ {P}) ∩ Metric.ball P δ' ⊆ Ec := by
    rintro x ⟨hxI, -⟩
    rw [hE.carrierEq]
    exact Or.inl hxI.1
  have hUR : Ebdᶜ ∩ Ec ⊆ (Eint \ {P}) ∪ {P} := by
    rintro x ⟨hxU, hxE⟩
    rw [hE.carrierEq] at hxE
    rcases hxE with hxI | hxB
    · by_cases hxP : x = P
      · exact Or.inr (by simp [hxP])
      · exact Or.inl ⟨hxI, hxP⟩
    · exact (hxU hxB).elim
  obtain ⟨Bl, hBl, hBlδ', hPBl, hcross⟩ :=
    exists_small_transverse_ball_of_local_surface (by simp : Module.finrank ℝ E3 = 3)
      hAflat hE.regular hE.isClosed hAR hbdc.isOpen_compl hPbd hUR hδ'
  have hFsub : frontier Bl ⊆ Ebdᶜ := fun x hx =>
    hrE (Metric.ball_subset_ball hδ'r (hBlδ' (hBl.isPolyhedron.isClosed.frontier_subset hx)))
  have hFnotP : P ∉ frontier Bl := fun hx => hx.2 hPBl
  have htraceA : frontier Bl ∩ Ec = frontier Bl ∩ (Eint \ {P}) := by
    ext x
    constructor
    · rintro ⟨hxF, hxE⟩
      have hxU := hFsub hxF
      rw [hE.carrierEq] at hxE
      rcases hxE with hxI | hxB
      · have hxP : x ≠ P := by
          intro hxP
          exact hFnotP (hxP ▸ hxF)
        exact ⟨hxF, hxI, hxP⟩
      · exact (hxU hxB).elim
    · rintro ⟨hxF, hxI, -⟩
      rw [hE.carrierEq]
      exact ⟨hxF, Or.inl hxI⟩
  obtain ⟨n, G, hG, hGdisj, hFG, hGsub, hcrossA⟩ := hcross
  have hGsub' : (⋃ i, G i) ⊆ Eint \ {P} := fun x hx => (hGsub hx).1
  refine ⟨Bl, hBl, fun x hx => Metric.ball_subset_ball hδ'δ (hBlδ' hx), hPBl,
    n, G, hG, hGdisj, ?_, hGsub', ?_⟩
  · rw [htraceA, hFG]
  · intro x hx
    have hxA : x ∈ frontier Bl ∩ (Eint \ {P}) := by
      rw [← htraceA]
      exact hx
    refine (hcrossA x hxA).congr (Filter.Eventually.of_forall fun _ => Iff.rfl) ?_
    have hxnotP : x ≠ P := fun hxP => hFnotP (hxP ▸ hx.1)
    filter_upwards [hbdc.isOpen_compl.mem_nhds (hFsub hx.1),
      isOpen_compl_singleton.mem_nhds (by simpa using hxnotP)] with y hyU hyP
    rw [hE.carrierEq]
    constructor
    · rintro ⟨hyI, -⟩
      exact Or.inl hyI
    · rintro (hyI | hyB)
      · exact ⟨hyI, hyP⟩
      · exact (hyU hyB).elim

end DifferentialGeometry.Topology.PiecewiseLinear
