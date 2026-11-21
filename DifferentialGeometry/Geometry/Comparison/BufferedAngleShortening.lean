module

public import DifferentialGeometry.Geometry.Comparison.RadialAngleShortening
public import DifferentialGeometry.Geometry.Comparison.VaryingLocalGeometry

@[expose] public section

section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem comparisonAngleNegCurvature_le_of_radial_isometries_in_local_buffer
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (p : X) {κ L r A B : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (hbuffer : 256 * r < L)
    {n : ℕ} (hdim : dimH (ball p L) ≤ n)
    (hlocal : ∀ z ∈ ball p L,
      ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ Ω ∧ z ∈ Ω)
    (hrA : r ≤ A) (hrB : r ≤ B)
    (γ : Icc (0 : ℝ) A → X) (β : Icc (0 : ℝ) B → X)
    (hγ : Isometry γ) (hβ : Isometry β)
    (hγ0 : γ ⟨0, ⟨le_rfl, hr.le.trans hrA⟩⟩ = p)
    (hβ0 : β ⟨0, ⟨le_rfl, hr.le.trans hrB⟩⟩ = p)
    {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) r) (ht : t ∈ Ioc (0 : ℝ) r) :
    comparisonAngleNegCurvature κ r r
        (dist (γ ⟨r, ⟨hr.le, hrA⟩⟩) (β ⟨r, ⟨hr.le, hrB⟩⟩)) ≤
      comparisonAngleNegCurvature κ s t
        (dist (γ ⟨s, ⟨hs.1.le, hs.2.trans hrA⟩⟩)
          (β ⟨t, ⟨ht.1.le, ht.2.trans hrB⟩⟩)) := by
  have hsub : ball p (256 * r) ⊆ ball p L := ball_subset_ball hbuffer.le
  have hcomp := fourPointComparison_two_ball_of_local_comparison_and_dimH
    hcurves p hκ hr ((dimH_mono hsub).trans hdim) (fun z hz => hlocal z (hsub hz))
  let γ' := IccExtend (hr.le.trans hrA) γ
  let β' := IccExtend (hr.le.trans hrB) β
  have hγrad (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) r) : dist p (γ' u) = u := by
    simpa only [γ', zero_add, sub_zero, hγ0] using
      hγ.IccExtend_forward_radial (h := 0) ⟨le_rfl, hr.le.trans hrA⟩
        (show u ∈ Icc (0 : ℝ) (A - 0) from ⟨hu.1.le, by simpa using hu.2.trans hrA⟩)
  have hβrad (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) r) : dist p (β' u) = u := by
    simpa only [β', zero_add, sub_zero, hβ0] using
      hβ.IccExtend_forward_radial (h := 0) ⟨le_rfl, hr.le.trans hrB⟩
        (show u ∈ Icc (0 : ℝ) (B - 0) from ⟨hu.1.le, by simpa using hu.2.trans hrB⟩)
  have hγmin (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) r)
      (v : ℝ) (hv : v ∈ Ioc (0 : ℝ) r) : dist (γ' u) (γ' v) = |u - v| :=
    hγ.dist_IccExtend _ ⟨hu.1.le, hu.2.trans hrA⟩ ⟨hv.1.le, hv.2.trans hrA⟩
  have hβmin (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) r)
      (v : ℝ) (hv : v ∈ Ioc (0 : ℝ) r) : dist (β' u) (β' v) = |u - v| :=
    hβ.dist_IccExtend _ ⟨hu.1.le, hu.2.trans hrB⟩ ⟨hv.1.le, hv.2.trans hrB⟩
  have hγmem (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) r) : γ' u ∈ ball p (2 * r) := by
    rw [mem_ball, dist_comm, hγrad u hu]
    linarith [hu.2]
  have hβmem (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) r) : β' u ∈ ball p (2 * r) := by
    rw [mem_ball, dist_comm, hβrad u hu]
    linarith [hu.2]
  have hmono := comparisonAngleNegCurvature_antitone_on_segments hκ hcomp
    (mem_ball_self (by linarith : 0 < 2 * r)) hγrad hβrad hγmin hβmin hγmem hβmem
  have hrr : r ∈ Ioc (0 : ℝ) r := ⟨hr, le_rfl⟩
  have hangle := (hmono.1 hs hrr hrr hs.2).trans (hmono.2 hs ht hrr ht.2)
  simpa only [γ', β', IccExtend_of_mem (hr.le.trans hrA) γ ⟨hr.le, hrA⟩,
    IccExtend_of_mem (hr.le.trans hrB) β ⟨hr.le, hrB⟩,
    IccExtend_of_mem (hr.le.trans hrA) γ ⟨hs.1.le, hs.2.trans hrA⟩,
    IccExtend_of_mem (hr.le.trans hrB) β ⟨ht.1.le, ht.2.trans hrB⟩] using hangle

end DifferentialGeometry.Geometry.Comparison.Toponogov

end

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

open Set _root_.Metric

theorem comparison_angle_lower_bound_at_fixed_time_of_long_radial_isometries
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (p : X) {κ L r T θ : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hbuffer : 256 * r < L)
    {n : ℕ} (hdim : dimH (ball p L) ≤ n)
    (hlocal : ∀ z ∈ ball p L,
      ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ Ω ∧ z ∈ Ω)
    (γ β : Icc (0 : ℝ) L → X) (hγ : Isometry γ) (hβ : Isometry β)
    (hγ0 : γ ⟨0, ⟨le_rfl, by linarith⟩⟩ = p)
    (hβ0 : β ⟨0, ⟨le_rfl, by linarith⟩⟩ = p)
    (hT : T ∈ Ioc (0 : ℝ) r) (hθ : 0 < θ)
    (hangle : θ ≤ comparisonAngleNegCurvature κ L L
      (dist (γ ⟨L, ⟨by linarith, le_rfl⟩⟩) (β ⟨L, ⟨by linarith, le_rfl⟩⟩))) :
    2 * Real.arcsin (max 0 (Real.sin (θ / 2) -
      ((Real.sin (θ / 2))⁻¹ - Real.sin (θ / 2)) / (Real.exp (2 * (Real.sqrt κ * r)) - 1))) ≤
      comparisonAngleNegCurvature κ T T
        (dist (γ ⟨T, ⟨hT.1.le, by linarith [hT.2]⟩⟩)
          (β ⟨T, ⟨hT.1.le, by linarith [hT.2]⟩⟩)) := by
  have hrL : r ≤ L := by linarith
  have hL : 0 ≤ L := by linarith
  have hγrad (t : Icc (0 : ℝ) L) : dist p (γ t) = t.val := by
    rw [← hγ0, hγ.dist_eq, Subtype.dist_eq, Real.dist_eq, zero_sub,
      abs_neg, abs_of_nonneg t.property.1]
  have hβrad (t : Icc (0 : ℝ) L) : dist p (β t) = t.val := by
    rw [← hβ0, hβ.dist_eq, Subtype.dist_eq, Real.dist_eq, zero_sub,
      abs_neg, abs_of_nonneg t.property.1]
  have hγtail : dist (γ ⟨L, ⟨hL, le_rfl⟩⟩) (γ ⟨r, ⟨hr.le, hrL⟩⟩) = L - r := by
    rw [hγ.dist_eq, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrL)]
  have hβtail : dist (β ⟨L, ⟨hL, le_rfl⟩⟩) (β ⟨r, ⟨hr.le, hrL⟩⟩) = L - r := by
    rw [hβ.dist_eq, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrL)]
  have hs := comparison_angle_lower_bound_of_radial_shortening hκ hr hrL
    (hγrad ⟨L, ⟨hL, le_rfl⟩⟩) (hβrad ⟨L, ⟨hL, le_rfl⟩⟩)
    (hγrad ⟨r, ⟨hr.le, hrL⟩⟩) (hβrad ⟨r, ⟨hr.le, hrL⟩⟩)
    hγtail hβtail hθ (by simpa only [hγrad, hβrad] using hangle)
  rw [hγrad, hβrad] at hs
  exact hs.trans (comparisonAngleNegCurvature_le_of_radial_isometries_in_local_buffer
    hcurves p hκ.le hr hbuffer hdim hlocal hrL hrL γ β hγ hβ hγ0 hβ0 hT hT)

end DifferentialGeometry.Geometry.Comparison.Toponogov
