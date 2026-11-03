module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.MetricSpace.Thickening
public import DifferentialGeometry.Topology.MetricSpace.ApproximateMidpoint
public import DifferentialGeometry.Topology.MetricSpace.CurveMidpoint
public import DifferentialGeometry.Topology.MetricSpace.GeodesicMidpoint

@[expose] public section

set_option autoImplicit false

open Set

namespace Metric

variable {X : Type*} [MetricSpace X]

theorem exists_radial_trimming_of_arbitrarily_short_curves
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (p y : X) {r δ η : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hy : dist y p ≤ r + δ) :
    ∃ z : X, dist z p ≤ r ∧ dist y z < δ + η := by
  by_cases hyr : dist y p ≤ r
  · exact ⟨y, hyr, by simpa using add_pos_of_nonneg_of_pos hδ hη⟩
  obtain ⟨c, hc, hc0, hc1, hlen⟩ := hcurves p y η hη
  have hrange : r ∈ Icc (dist p (c 0)) (dist p (c 1)) := by
    rw [hc0, hc1, dist_self]
    exact ⟨hr, by rw [dist_comm]; exact (lt_of_not_ge hyr).le⟩
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1
    (continuous_const.dist hc : Continuous fun t => dist p (c t)) hrange
  change dist p (c t) = r at ht
  have hbound := (edist_add_edist_le_eVariationOn c t).trans_lt hlen
  rw [hc0, hc1, edist_dist, edist_dist,
    ← ENNReal.ofReal_add dist_nonneg dist_nonneg] at hbound
  have hreal := (ENNReal.ofReal_lt_ofReal_iff
    (add_pos_of_nonneg_of_pos dist_nonneg hη)).mp hbound
  refine ⟨c t, by rw [dist_comm, ht], ?_⟩
  rw [dist_comm y (c t), dist_comm y p] at *
  linarith

theorem exists_larger_isCompact_closedBall_of_arbitrarily_short_curves
    [LocallyCompactSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (p : X) {r : ℝ} (hr : 0 ≤ r) (hcompact : IsCompact (closedBall p r)) :
    ∃ δ : ℝ, 0 < δ ∧ IsCompact (closedBall p (r + δ)) := by
  obtain ⟨δ, hδ, hthick⟩ := hcompact.exists_isCompact_cthickening
  refine ⟨δ / 3, by positivity, hthick.of_isClosed_subset isClosed_closedBall ?_⟩
  intro y hy
  obtain ⟨z, hz, hyz⟩ := exists_radial_trimming_of_arbitrarily_short_curves
    hcurves p y hr (by positivity : 0 ≤ δ / 3) (by positivity : 0 < δ / 3) hy
  apply thickening_subset_cthickening δ (closedBall p r)
  exact mem_thickening_iff.mpr ⟨z, hz, by linarith⟩

private theorem properSpace_of_short_curves_core [CompleteSpace X] [LocallyCompactSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε)) : ProperSpace X := by
  refine ⟨fun p R => ?_⟩
  let S : Set ℝ := {r | 0 < r ∧ IsCompact (closedBall p r)}
  obtain ⟨r₀, hr₀, hcompact₀⟩ := exists_isCompact_closedBall p
  have hS : S.Nonempty := ⟨r₀, hr₀, hcompact₀⟩
  by_cases hbounded : BddAbove S
  · have hsup : 0 < sSup S := hr₀.trans_le (le_csSup hbounded ⟨hr₀, hcompact₀⟩)
    have hcompact : IsCompact (closedBall p (sSup S)) := by
      apply isCompact_iff_totallyBounded_isComplete.mpr
      refine ⟨?_, isClosed_closedBall.isComplete⟩
      rw [totallyBounded_iff]
      intro ε hε
      obtain ⟨r, hr, hnear⟩ := exists_lt_of_lt_csSup hS
        (by linarith : sSup S - ε / 4 < sSup S)
      have hrsup : r ≤ sSup S := le_csSup hbounded hr
      obtain ⟨T, hTfinite, hTcover⟩ := totallyBounded_iff.mp hr.2.totallyBounded
        (ε / 2) (half_pos hε)
      refine ⟨T, hTfinite, fun y hy => ?_⟩
      obtain ⟨z, hz, hyz⟩ := exists_radial_trimming_of_arbitrarily_short_curves
        hcurves p y hr.1.le (sub_nonneg.mpr hrsup) (by positivity : 0 < ε / 4)
        (by simpa only [add_sub_cancel] using (show dist y p ≤ sSup S from hy))
      obtain ⟨w, hwT, hzw⟩ := mem_iUnion₂.mp (hTcover hz)
      refine mem_iUnion₂.mpr ⟨w, hwT, ?_⟩
      change dist y w < ε
      change dist z w < ε / 2 at hzw
      linarith [dist_triangle y z w]
    obtain ⟨δ, hδ, hlarge⟩ :=
      exists_larger_isCompact_closedBall_of_arbitrarily_short_curves hcurves p hsup.le hcompact
    have hle := le_csSup hbounded (show sSup S + δ ∈ S from ⟨by linarith, hlarge⟩)
    exact False.elim (by linarith)
  · obtain ⟨r, hr, hRr⟩ := not_bddAbove_iff.mp hbounded R
    exact hr.2.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hRr.le)

private theorem exists_isometricSegment_of_unitInterval
    {X : Type*} [MetricSpace X] {a b : X} {d : ℝ} (hd : d = dist a b)
    (hdnonneg : 0 ≤ d) {f : Icc (0 : ℝ) 1 → X}
    (hf0 : f ⟨0, by norm_num⟩ = a) (hf1 : f ⟨1, by norm_num⟩ = b)
    (hdist : ∀ s t, dist (f s) (f t) = d * dist s t) :
    ∃ γ : Icc (0 : ℝ) d → X, Isometry γ ∧ γ ⟨0, by exact ⟨le_rfl, hdnonneg⟩⟩ = a ∧
      γ ⟨d, by exact ⟨hdnonneg, le_rfl⟩⟩ = b := by
  by_cases hd0 : d = 0
  · have hzero : dist a b = 0 := by rw [← hd, hd0]
    have hab : a = b := dist_eq_zero.mp hzero
    refine ⟨fun _ => a, ?_, rfl, ?_⟩
    · apply Isometry.of_dist_eq
      intro s t
      have hs : (s : ℝ) = 0 := le_antisymm (by simpa [hd0] using s.2.2) s.2.1
      have ht : (t : ℝ) = 0 := le_antisymm (by simpa [hd0] using t.2.2) t.2.1
      rw [show s = t from Subtype.ext (by rw [hs, ht])]
      simp
    · exact hab
  · have hdpos : 0 < d := lt_of_le_of_ne hdnonneg (Ne.symm hd0)
    let φ : Icc (0 : ℝ) d → Icc (0 : ℝ) 1 := fun t =>
      ⟨t.1 / d, by
        constructor
        · exact div_nonneg t.2.1 hdpos.le
        · exact (div_le_one hdpos).mpr t.2.2⟩
    refine ⟨fun t => f (φ t), ?_, ?_, ?_⟩
    · apply Isometry.of_dist_eq
      intro s t
      rw [hdist]
      have hφ : dist (φ s) (φ t) = |(s : ℝ) / d - (t : ℝ) / d| := by
        simp only [φ]
        exact Real.dist_eq _ _
      rw [hφ]
      have hsub : (s : ℝ) / d - (t : ℝ) / d = ((s : ℝ) - (t : ℝ)) / d := by
        field_simp
      rw [hsub, abs_div, abs_of_pos hdpos]
      have hst : dist s t = |(s : ℝ) - (t : ℝ)| := Real.dist_eq _ _
      rw [hst]
      field_simp [hdpos.ne']
    · change f (φ ⟨0, by exact ⟨le_rfl, hdnonneg⟩⟩) = a
      have hφ0 : φ ⟨0, by exact ⟨le_rfl, hdnonneg⟩⟩ = ⟨0, by norm_num⟩ := by ext; simp [φ]
      rw [hφ0, hf0]
    · change f (φ ⟨d, by exact ⟨hdnonneg, le_rfl⟩⟩) = b
      have hφd : φ ⟨d, by exact ⟨hdnonneg, le_rfl⟩⟩ = ⟨1, by norm_num⟩ := by
        ext
        simp [φ, hdpos.ne']
      rw [hφd, hf1]

private theorem exists_unitInterval_of_isometricSegment
    {X : Type*} [MetricSpace X] {a b : X} {d : ℝ} (hd : d = dist a b)
    (hdnonneg : 0 ≤ d) {γ : Icc (0 : ℝ) d → X} (hγ : Isometry γ)
    (hγ0 : γ ⟨0, by exact ⟨le_rfl, hdnonneg⟩⟩ = a)
    (hγd : γ ⟨d, by exact ⟨hdnonneg, le_rfl⟩⟩ = b) :
    ∃ f : Icc (0 : ℝ) 1 → X, Continuous f ∧ f ⟨0, by norm_num⟩ = a ∧
      f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t := by
  let φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) d := fun t =>
    ⟨d * t, by
      constructor
      · exact mul_nonneg hdnonneg t.2.1
      · nlinarith [t.2.2, hdnonneg]⟩
  have hφ : Continuous φ := by
    apply Continuous.subtype_mk
    exact continuous_const.mul continuous_subtype_val
  refine ⟨fun t => γ (φ t), hγ.continuous.comp hφ, ?_, ?_, ?_⟩
  · change γ (φ ⟨0, by norm_num⟩) = a
    have hφ0 : φ ⟨0, by norm_num⟩ = ⟨0, by exact ⟨le_rfl, hdnonneg⟩⟩ := by ext; simp [φ]
    rw [hφ0, hγ0]
  · change γ (φ ⟨1, by norm_num⟩) = b
    have hφ1 : φ ⟨1, by norm_num⟩ = ⟨d, by exact ⟨hdnonneg, le_rfl⟩⟩ := by ext; simp [φ]
    rw [hφ1, hγd]
  · intro s t
    change dist (γ (φ s)) (γ (φ t)) = dist a b * dist s t
    rw [hγ.dist_eq]
    change dist (d * (s : ℝ)) (d * (t : ℝ)) = dist a b * dist s t
    have hleft : dist (d * (s : ℝ)) (d * (t : ℝ)) = d * |(s : ℝ) - (t : ℝ)| := by
      rw [Real.dist_eq, show d * (s : ℝ) - d * (t : ℝ) = d * ((s : ℝ) - (t : ℝ)) by ring,
        abs_mul, abs_of_nonneg hdnonneg]
    have hright : dist s t = |(s : ℝ) - (t : ℝ)| := Real.dist_eq _ _
    rw [hleft, hright, ← hd]

theorem properSpace_and_exists_isometricSegment_of_isLengthSpace
    [CompleteSpace X] [LocallyCompactSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε)) :
    ProperSpace X ∧ ∀ a b : X, ∃ γ : Icc 0 (dist a b) → X,
      Isometry γ ∧ γ ⟨0, by exact ⟨le_rfl, dist_nonneg⟩⟩ = a ∧
        γ ⟨dist a b, by exact ⟨dist_nonneg, le_rfl⟩⟩ = b := by
  have hproper : ProperSpace X := properSpace_of_short_curves_core hcurves
  refine ⟨hproper, ?_⟩
  intro a b
  let : ProperSpace X := hproper
  obtain ⟨f, _, hf0, hf1, hdist⟩ :=
    exists_metric_segment_of_approximate_midpoints
      (approximate_midpoints_of_arbitrarily_short_curves hcurves) a b
  exact exists_isometricSegment_of_unitInterval (d := dist a b) rfl dist_nonneg hf0 hf1 hdist

theorem properSpace_of_arbitrarily_short_curves [CompleteSpace X] [LocallyCompactSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε)) : ProperSpace X :=
  (properSpace_and_exists_isometricSegment_of_isLengthSpace hcurves).1

theorem properSpace_of_approximate_midpoints [CompleteSpace X] [LocallyCompactSpace X]
    (hmid : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ z : X, dist a z ≤ dist a b / 2 + ε ∧ dist b z ≤ dist a b / 2 + ε) :
    ProperSpace X := by
  have hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε) := by
    intro a b ε hε
    obtain ⟨c, hc, hc0, hc1, _, hlen⟩ :=
      exists_curve_eVariationOn_lt_of_approximate_midpoints hmid a b hε
    exact ⟨c, hc, hc0, hc1, hlen⟩
  exact (properSpace_and_exists_isometricSegment_of_isLengthSpace hcurves).1

theorem exists_metric_segment_of_locallyCompact_of_arbitrarily_short_curves
    [CompleteSpace X] [LocallyCompactSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε)) (a b : X) :
    ∃ f : Icc (0 : ℝ) 1 → X, Continuous f ∧
      f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t := by
  obtain ⟨γ, hγ, hγ0, hγd⟩ :=
    (properSpace_and_exists_isometricSegment_of_isLengthSpace hcurves).2 a b
  exact exists_unitInterval_of_isometricSegment (d := dist a b) rfl dist_nonneg hγ hγ0 hγd

end Metric
