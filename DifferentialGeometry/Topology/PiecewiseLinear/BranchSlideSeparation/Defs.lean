/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.ChartSlideLong

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

structure BranchSlideChartData (M : Type*) [NormedAddCommGroup M] [NormedSpace ℝ M] where
  chart : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)

namespace BranchSlideChartData

def IsSlideChart (d : BranchSlideChartData M) (R c a b : ℝ) (P Q : Set M) : Prop :=
  IsPiecewiseAffineOn d.chart d.chart.source ∧
    IsPiecewiseAffineOn d.chart.symm d.chart.target ∧
      slideSupportLong R ⊆ d.chart.target ∧
        slideBandA c ⊆ d.chart.target ∧
          slideBandQ a b ⊆ d.chart.target ∧
            P = d.chart.symm '' slideBandA c ∧
              Q = d.chart.symm '' slideBandQ a b

variable {R c a b : ℝ} {P Q : Set M} {d : BranchSlideChartData M}

theorem IsSlideChart.isPiecewiseAffineOn_chart (h : d.IsSlideChart R c a b P Q) :
    IsPiecewiseAffineOn d.chart d.chart.source := h.1

theorem IsSlideChart.isPiecewiseAffineOn_symm (h : d.IsSlideChart R c a b P Q) :
    IsPiecewiseAffineOn d.chart.symm d.chart.target := h.2.1

theorem IsSlideChart.slideSupportLong_subset (h : d.IsSlideChart R c a b P Q) :
    slideSupportLong R ⊆ d.chart.target := h.2.2.1

theorem IsSlideChart.slideBandA_subset (h : d.IsSlideChart R c a b P Q) :
    slideBandA c ⊆ d.chart.target := h.2.2.2.1

theorem IsSlideChart.slideBandQ_subset (h : d.IsSlideChart R c a b P Q) :
    slideBandQ a b ⊆ d.chart.target := h.2.2.2.2.1

theorem IsSlideChart.sheet_eq (h : d.IsSlideChart R c a b P Q) :
    P = d.chart.symm '' slideBandA c := h.2.2.2.2.2.1

theorem IsSlideChart.crossing_eq (h : d.IsSlideChart R c a b P Q) :
    Q = d.chart.symm '' slideBandQ a b := h.2.2.2.2.2.2

end BranchSlideChartData

omit [NormedSpace ℝ M] in
theorem isCompact_symm_image_slideSupportLong {R : ℝ}
    {e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)} (hsub : slideSupportLong R ⊆ e.target) :
    IsCompact (e.symm '' slideSupportLong R) :=
  (isCompact_slideSupportLong R).image_of_continuousOn (e.continuousOn_symm.mono hsub)

omit [NormedSpace ℝ M] in
theorem symm_image_subset_source {T : Set (ℝ × ℝ × ℝ)}
    {e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)} (hsub : T ⊆ e.target) :
    e.symm '' T ⊆ e.source := by
  rintro x ⟨p, hp, rfl⟩
  exact e.map_target (hsub hp)

omit [NormedSpace ℝ M] in
theorem sheet_subset_source {c : ℝ} {P : Set M} {e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)}
    (hsheet : P = e.symm '' slideBandA c) (hsub : slideBandA c ⊆ e.target) : P ⊆ e.source := by
  rw [hsheet]
  exact symm_image_subset_source hsub

omit [NormedSpace ℝ M] in
theorem crossing_subset_source {a b : ℝ} {Q : Set M} {e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)}
    (hcrossing : Q = e.symm '' slideBandQ a b) (hsub : slideBandQ a b ⊆ e.target) :
    Q ⊆ e.source := by
  rw [hcrossing]
  exact symm_image_subset_source hsub

omit [NormedSpace ℝ M] in
theorem sheet_image {c : ℝ} {P : Set M} {e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)}
    (hsheet : P = e.symm '' slideBandA c) (hsub : slideBandA c ⊆ e.target) :
    e '' P = slideBandA c := by
  rw [hsheet]
  simpa using e.image_symm_image_of_subset_target hsub

omit [NormedSpace ℝ M] in
theorem crossing_image {a b : ℝ} {Q : Set M} {e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)}
    (hcrossing : Q = e.symm '' slideBandQ a b) (hsub : slideBandQ a b ⊆ e.target) :
    e '' Q = slideBandQ a b := by
  rw [hcrossing]
  simpa using e.image_symm_image_of_subset_target hsub

omit [NormedSpace ℝ M] in
theorem mem_sheet_iff {c : ℝ} {P : Set M} {e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)}
    (hsheet : P = e.symm '' slideBandA c) (hsub : slideBandA c ⊆ e.target) {x : M}
    (hx : x ∈ e.source) : x ∈ P ↔ e x ∈ slideBandA c := by
  rw [hsheet]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rwa [e.right_inv (hsub hp)]
  · intro hxT
    exact ⟨e x, hxT, e.left_inv hx⟩

omit [NormedSpace ℝ M] in
theorem mem_crossing_iff {a b : ℝ} {Q : Set M} {e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)}
    (hcrossing : Q = e.symm '' slideBandQ a b) (hsub : slideBandQ a b ⊆ e.target) {x : M}
    (hx : x ∈ e.source) : x ∈ Q ↔ e x ∈ slideBandQ a b := by
  rw [hcrossing]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rwa [e.right_inv (hsub hp)]
  · intro hxT
    exact ⟨e x, hxT, e.left_inv hx⟩

end DifferentialGeometry.Topology.PiecewiseLinear
