module

public import DifferentialGeometry.Geometry.Comparison.DiameterSegment
public import DifferentialGeometry.Topology.MetricSpace.OppositeSegment
public import DifferentialGeometry.Topology.MetricSpace.SegmentThroughPoint
public import DifferentialGeometry.Topology.MetricSpace.CircleDistance
public import DifferentialGeometry.Geometry.Comparison.OneDimensionalSegments
public import DifferentialGeometry.Topology.MetricSpace.DiameterSegmentExistence
public import DifferentialGeometry.Topology.MetricSpace.SegmentCurves

@[expose] public section

section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X]

noncomputable def diameterCircleCoordinate {D : ℝ} (hD : 0 < D)
    (σ : Icc (0 : ℝ) D → X) (x : X) : AddCircle (2 * D) := by
  classical
  exact if x ∈ range σ then ((dist x (σ ⟨0, le_rfl, hD.le⟩) : ℝ) : AddCircle (2 * D))
    else ((-dist x (σ ⟨0, le_rfl, hD.le⟩) : ℝ) : AddCircle (2 * D))

theorem diameterCircleCoordinate_apply_isometry {D : ℝ} (hD : 0 < D)
    {σ : Icc (0 : ℝ) D → X} (hσ : Isometry σ) (t : Icc (0 : ℝ) D) :
    diameterCircleCoordinate hD σ (σ t) = ((t : ℝ) : AddCircle (2 * D)) := by
  rw [diameterCircleCoordinate, ite_eq_left (mem_range_self t)]
  have hd : dist (σ t) (σ ⟨0, le_rfl, hD.le⟩) = (t : ℝ) := by
    rw [hσ.dist_eq]
    simp only [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
  rw [hd]

theorem isometry_diameterCircleCoordinate
    {κ : ℝ} (hκ : 0 ≤ κ) (hcomp : fourPointComparison κ (univ : Set X))
    (hsegments : ∀ x y : X, ∃ f : Icc (0 : ℝ) 1 → X,
      Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
      ∀ s t, dist (f s) (f t) = dist x y * dist s t)
    {D : ℝ} (hD : 0 < D) {σ : Icc (0 : ℝ) D → X} (hσ : Isometry σ)
    (ho : IsOpen (σ '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < D}))
    (hdiam : ∀ x y : X, dist x y ≤ D) : Isometry (diameterCircleCoordinate hD σ) := by
  classical
  let p := σ ⟨0, le_rfl, hD.le⟩
  let q := σ ⟨D, hD.le, le_rfl⟩
  have h2D : 0 < 2 * D := by linarith
  have hmixed (x : X) (hx : x ∉ range σ) (t : Icc (0 : ℝ) D) :
      dist (diameterCircleCoordinate hD σ (σ t)) (diameterCircleCoordinate hD σ x) =
        dist (σ t) x := by
    have hsum := dist_add_dist_eq_of_outside_diameter_segment hsegments hD.le hσ ho hdiam hx
    change dist x p + dist x q = D at hsum
    have harg : (t : ℝ) + dist x p ∈ Icc (0 : ℝ) (2 * D) := by
      constructor
      · exact add_nonneg t.property.1 dist_nonneg
      · linarith [t.property.2, hdiam x p]
    rw [diameterCircleCoordinate_apply_isometry hD hσ, diameterCircleCoordinate,
      ite_eq_right hx, dist_eq_norm, ← AddCircle.coe_sub, sub_neg_eq_add,
      AddCircle.norm_coe_eq_min_of_mem_Icc h2D harg,
      dist_comm (σ t) x, dist_to_segment_of_not_mem_range hsegments hD.le hσ ho hx t]
    change min ((t : ℝ) + dist x p) (2 * D - ((t : ℝ) + dist x p)) =
      min (dist x p + (t : ℝ)) (dist x q + (D - (t : ℝ)))
    congr 1 <;> linarith
  apply Isometry.of_dist_eq
  intro x y
  by_cases hx : x ∈ range σ
  · obtain ⟨s, rfl⟩ := hx
    by_cases hy : y ∈ range σ
    · obtain ⟨t, rfl⟩ := hy
      rw [diameterCircleCoordinate_apply_isometry hD hσ,
        diameterCircleCoordinate_apply_isometry hD hσ, hσ.dist_eq]
      apply AddCircle.dist_coe_eq_abs_of_le_half_period h2D
      rw [show 2 * D / 2 = D by ring]
      exact abs_le.mpr ⟨by linarith [s.property.1, t.property.2],
        by linarith [s.property.2, t.property.1]⟩
    · exact hmixed y hy s
  · by_cases hy : y ∈ range σ
    · obtain ⟨t, rfl⟩ := hy
      simpa only [dist_comm] using hmixed x hx t
    · have hbound : |(-dist x p) - (-dist y p)| ≤ (2 * D) / 2 := by
        rw [show 2 * D / 2 = D by ring]
        apply abs_le.mpr
        constructor <;> linarith [hdiam x p, hdiam y p,
          dist_nonneg (x := x) (y := p), dist_nonneg (x := y) (y := p)]
      rw [diameterCircleCoordinate, ite_eq_right hx, diameterCircleCoordinate, ite_eq_right hy,
        AddCircle.dist_coe_eq_abs_of_le_half_period h2D hbound, neg_sub_neg, abs_sub_comm]
      exact (dist_eq_abs_sub_of_outside_diameter_segment hκ hcomp hsegments hD.le hσ ho hdiam hx hy).symm

end DifferentialGeometry.Geometry.Comparison.Toponogov

end

section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X]

theorem mem_range_or_mem_range_of_opposite_diameter_arcs
    {κ : ℝ} (hκ : 0 ≤ κ) (hcomp : fourPointComparison κ (univ : Set X))
    (hsegments : ∀ x y : X, ∃ f : Icc (0 : ℝ) 1 → X,
      Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
      ∀ s t, dist (f s) (f t) = dist x y * dist s t)
    {D : ℝ} (hD : 0 ≤ D) {σ τ : Icc (0 : ℝ) D → X} (hσ : Isometry σ) (hτ : Isometry τ)
    (ho : IsOpen (σ '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < D}))
    (hdiam : ∀ x y : X, dist x y ≤ D)
    (hzero : τ ⟨0, le_rfl, hD⟩ = σ ⟨0, le_rfl, hD⟩)
    (hout : ∀ t : Icc (0 : ℝ) D, 0 < (t : ℝ) → (t : ℝ) < D → τ t ∉ range σ)
    (x : X) : x ∈ range σ ∨ x ∈ range τ := by
  by_cases hx : x ∈ range σ
  · exact Or.inl hx
  let p := σ ⟨0, le_rfl, hD⟩
  let q := σ ⟨D, hD, le_rfl⟩
  have hxp : x ≠ p := fun h => hx ⟨⟨0, le_rfl, hD⟩, h.symm⟩
  have hxq : x ≠ q := fun h => hx ⟨⟨D, hD, le_rfl⟩, h.symm⟩
  have hsum := dist_add_dist_eq_of_outside_diameter_segment hsegments hD hσ ho hdiam hx
  change dist x p + dist x q = D at hsum
  have hA : 0 < dist x p := dist_pos.mpr hxp
  have hAD : dist x p < D := by linarith [dist_pos.mpr hxq]
  let t : Icc (0 : ℝ) D := ⟨dist x p, hA.le, hAD.le⟩
  have htp : dist (τ t) p = dist x p := by
    calc
      dist (τ t) p = dist (τ t) (τ ⟨0, le_rfl, hD⟩) :=
        congrArg (dist (τ t)) hzero.symm
      _ = dist t ⟨0, le_rfl, hD⟩ := hτ.dist_eq _ _
      _ = dist x p := by
        change |dist x p - 0| = dist x p
        rw [sub_zero, abs_of_pos hA]
  have hd := dist_eq_abs_sub_of_outside_diameter_segment hκ hcomp hsegments hD hσ ho hdiam
    hx (hout t hA hAD)
  change dist x (τ t) = |dist x p - dist (τ t) p| at hd
  rw [htp, sub_self, abs_zero] at hd
  exact Or.inr ⟨t, (dist_eq_zero.mp hd).symm⟩

theorem exists_opposite_diameter_arc_of_point_outside
    {κ : ℝ} (hκ : 0 ≤ κ) (hcomp : fourPointComparison κ (univ : Set X))
    (hsegments : ∀ x y : X, ∃ f : Icc (0 : ℝ) 1 → X,
      Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
      ∀ s t, dist (f s) (f t) = dist x y * dist s t)
    {D : ℝ} (hD : 0 ≤ D) {σ : Icc (0 : ℝ) D → X} (hσ : Isometry σ)
    (ho : IsOpen (σ '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < D}))
    (hdiam : ∀ x y : X, dist x y ≤ D) {x : X} (hx : x ∉ range σ) :
    ∃ τ : Icc (0 : ℝ) D → X, Isometry τ ∧
      τ ⟨0, le_rfl, hD⟩ = σ ⟨0, le_rfl, hD⟩ ∧
      τ ⟨D, hD, le_rfl⟩ = σ ⟨D, hD, le_rfl⟩ ∧ x ∈ range τ ∧
      (∀ t : Icc (0 : ℝ) D, 0 < (t : ℝ) → (t : ℝ) < D → τ t ∉ range σ) ∧
      ∀ y : X, y ∈ range σ ∨ y ∈ range τ := by
  let p := σ ⟨0, le_rfl, hD⟩
  let q := σ ⟨D, hD, le_rfl⟩
  have hpq : dist p q = D := by
    rw [hσ.dist_eq]
    simp only [Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hD]
  have hsum : dist p x + dist x q = dist p q := by
    rw [hpq, dist_comm p x]
    exact dist_add_dist_eq_of_outside_diameter_segment hsegments hD hσ ho hdiam hx
  obtain ⟨β, hβ, hβ0, hβD, hβx⟩ := exists_isometric_segment_through_of_dist_add_eq hsegments hsum
  let τ : Icc (0 : ℝ) D → X := fun t => β ⟨t, t.property.1, by rw [hpq]; exact t.property.2⟩
  have hτ : Isometry τ := Isometry.of_dist_eq (fun s t => hβ.dist_eq _ _)
  have hτ0 : τ ⟨0, le_rfl, hD⟩ = p := hβ0
  have hτD : τ ⟨D, hD, le_rfl⟩ = q := by
    change β ⟨D, hD, hpq.ge⟩ = q
    exact (congrArg β (Subtype.ext hpq.symm)).trans hβD
  have hAD : dist p x ≤ D := hdiam p x
  let w : Icc (0 : ℝ) D := ⟨dist p x, dist_nonneg, hAD⟩
  have hτx : τ w = x := hβx
  have hout := segment_interior_outside_of_point_outside hD hσ hτ ho hτ0 hτD
    (show τ w ∉ range σ from hτx ▸ hx)
  exact ⟨τ, hτ, hτ0, hτD, ⟨w, hτx⟩, hout,
    mem_range_or_mem_range_of_opposite_diameter_arcs hκ hcomp hsegments hD hσ hτ ho hdiam hτ0 hout⟩

end DifferentialGeometry.Geometry.Comparison.Toponogov

end

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X]

theorem diameterCircleCoordinate_on_opposite_arc
    {D : ℝ} (hD : 0 < D) {σ τ : Icc (0 : ℝ) D → X} (hσ : Isometry σ) (hτ : Isometry τ)
    (hzero : τ ⟨0, le_rfl, hD.le⟩ = σ ⟨0, le_rfl, hD.le⟩)
    (hend : τ ⟨D, hD.le, le_rfl⟩ = σ ⟨D, hD.le, le_rfl⟩)
    (hout : ∀ t : Icc (0 : ℝ) D, 0 < (t : ℝ) → (t : ℝ) < D → τ t ∉ range σ)
    (t : Icc (0 : ℝ) D) :
    diameterCircleCoordinate hD σ (τ t) = ((-(t : ℝ) : ℝ) : AddCircle (2 * D)) := by
  classical
  by_cases ht0 : (t : ℝ) = 0
  · have ht : t = ⟨0, le_rfl, hD.le⟩ := Subtype.ext ht0
    rw [ht, hzero, diameterCircleCoordinate_apply_isometry hD hσ]
    simp only [neg_zero]
  by_cases htD : (t : ℝ) = D
  · have ht : t = ⟨D, hD.le, le_rfl⟩ := Subtype.ext htD
    rw [ht, hend, diameterCircleCoordinate_apply_isometry hD hσ]
    change (D : AddCircle (2 * D)) = ((-D : ℝ) : AddCircle (2 * D))
    rw [show (-D : ℝ) = D - 2 * D by ring, AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
  have htin : 0 < (t : ℝ) ∧ (t : ℝ) < D :=
    ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0), lt_of_le_of_ne t.property.2 htD⟩
  rw [diameterCircleCoordinate, ite_eq_right (hout t htin.1 htin.2)]
  have hd : dist (τ t) (σ ⟨0, le_rfl, hD.le⟩) = (t : ℝ) := by
    rw [← hzero, hτ.dist_eq]
    simp only [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
  rw [hd]

theorem exists_circle_isometry_of_opposite_diameter_arcs
    {κ : ℝ} (hκ : 0 ≤ κ) (hcomp : fourPointComparison κ (univ : Set X))
    (hsegments : ∀ x y : X, ∃ f : Icc (0 : ℝ) 1 → X,
      Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
      ∀ s t, dist (f s) (f t) = dist x y * dist s t)
    {D : ℝ} (hD : 0 < D) {σ τ : Icc (0 : ℝ) D → X} (hσ : Isometry σ) (hτ : Isometry τ)
    (ho : IsOpen (σ '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < D}))
    (hdiam : ∀ x y : X, dist x y ≤ D)
    (hzero : τ ⟨0, le_rfl, hD.le⟩ = σ ⟨0, le_rfl, hD.le⟩)
    (hend : τ ⟨D, hD.le, le_rfl⟩ = σ ⟨D, hD.le, le_rfl⟩)
    (hout : ∀ t : Icc (0 : ℝ) D, 0 < (t : ℝ) → (t : ℝ) < D → τ t ∉ range σ) :
    ∃ e : X ≃ᵢ AddCircle (2 * D),
      (∀ t, e (σ t) = ((t : ℝ) : AddCircle (2 * D))) ∧
      (∀ t, e (τ t) = ((-(t : ℝ) : ℝ) : AddCircle (2 * D))) := by
  have hiso := isometry_diameterCircleCoordinate hκ hcomp hsegments hD hσ ho hdiam
  let : Fact (0 < 2 * D) := ⟨by linarith⟩
  have hsurj : Function.Surjective (diameterCircleCoordinate hD σ) := by
    intro y
    have hy : y ∈ ((↑) : ℝ → AddCircle (2 * D)) '' Icc (-D) (-D + 2 * D) := by
      rw [AddCircle.coe_image_Icc_eq]
      exact mem_univ y
    obtain ⟨a, ha, hay⟩ := hy
    have haD : a ≤ D := by linarith [ha.2]
    by_cases ha0 : 0 ≤ a
    · exact ⟨σ ⟨a, ha0, haD⟩, (diameterCircleCoordinate_apply_isometry hD hσ _).trans hay⟩
    · let t : Icc (0 : ℝ) D := ⟨-a, by linarith, by linarith [ha.1]⟩
      refine ⟨τ t, ?_⟩
      rw [diameterCircleCoordinate_on_opposite_arc hD hσ hτ hzero hend hout]
      change ((- -a : ℝ) : AddCircle (2 * D)) = y
      rw [neg_neg]
      exact hay
  let e : X ≃ᵢ AddCircle (2 * D) :=
    ⟨Equiv.ofBijective (diameterCircleCoordinate hD σ) ⟨hiso.injective, hsurj⟩, hiso⟩
  exact ⟨e, diameterCircleCoordinate_apply_isometry hD hσ,
    diameterCircleCoordinate_on_opposite_arc hD hσ hτ hzero hend hout⟩

theorem exists_circle_isometry_of_outside_diameter_segment
    {κ : ℝ} (hκ : 0 ≤ κ) (hcomp : fourPointComparison κ (univ : Set X))
    (hsegments : ∀ x y : X, ∃ f : Icc (0 : ℝ) 1 → X,
      Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
      ∀ s t, dist (f s) (f t) = dist x y * dist s t)
    {D : ℝ} (hD : 0 < D) {σ : Icc (0 : ℝ) D → X} (hσ : Isometry σ)
    (ho : IsOpen (σ '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < D}))
    (hdiam : ∀ x y : X, dist x y ≤ D) {x : X} (hx : x ∉ range σ) :
    ∃ e : X ≃ᵢ AddCircle (2 * D), ∀ t, e (σ t) = ((t : ℝ) : AddCircle (2 * D)) := by
  obtain ⟨τ, hτ, hzero, hend, _, hout, _⟩ :=
    exists_opposite_diameter_arc_of_point_outside hκ hcomp hsegments hD.le hσ ho hdiam hx
  obtain ⟨e, hσe, _⟩ := exists_circle_isometry_of_opposite_diameter_arcs
    hκ hcomp hsegments hD hσ hτ ho hdiam hzero hend hout
  exact ⟨e, hσe⟩

end DifferentialGeometry.Geometry.Comparison.Toponogov


section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nontrivial X]

theorem exists_interval_or_circle_isometry_of_compact_dimH_le_one
    (hsegments : ∀ x y : X, ∃ f : Icc (0 : ℝ) 1 → X,
      Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
      ∀ s t, dist (f s) (f t) = dist x y * dist s t)
    (hcomp : fourPointComparison 0 (univ : Set X))
    (hdim : dimH (univ : Set X) ≤ 1) (p : X) :
    (∃ L : ℝ, 0 < L ∧ ∃ a ∈ Icc (0 : ℝ) L, ∃ e : X ≃ᵢ Icc (0 : ℝ) L,
      (e p : ℝ) = a) ∨
    (∃ L : ℝ, 0 < L ∧ ∃ e : X ≃ᵢ AddCircle L, e p = 0) := by
  classical
  have hcurves := arbitrarily_short_curves_of_metric_segments hsegments
  have hopen := isOpen_segment_image_of_dimH_le_one hcurves hcomp
    (fun z => ⟨1, zero_lt_one, isClosed_closedBall.isComplete⟩) hdim
  obtain ⟨D, hD, σ, hσ, hdiam⟩ := exists_diameter_isometric_segment hsegments
  by_cases hsurj : Function.Surjective σ
  · let f : Icc (0 : ℝ) D ≃ᵢ X := ⟨Equiv.ofBijective σ ⟨hσ.injective, hsurj⟩, hσ⟩
    exact Or.inl ⟨D, hD, (f.symm p : ℝ), (f.symm p).property, f.symm, rfl⟩
  · have hout : ∃ x : X, x ∉ range σ := by
      by_contra hn
      apply hsurj
      intro x
      by_contra hx
      exact hn ⟨x, hx⟩
    obtain ⟨x, hx⟩ := hout
    obtain ⟨e, _⟩ := exists_circle_isometry_of_outside_diameter_segment
      (le_refl (0 : ℝ)) hcomp hsegments hD hσ (hopen 0 D σ hσ) hdiam hx
    let f := e.trans (IsometryEquiv.subRight (e p))
    refine Or.inr ⟨2 * D, by linarith, f, ?_⟩
    change e p - e p = 0
    exact sub_self _

end DifferentialGeometry.Geometry.Comparison.Toponogov

end
