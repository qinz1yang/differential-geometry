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
