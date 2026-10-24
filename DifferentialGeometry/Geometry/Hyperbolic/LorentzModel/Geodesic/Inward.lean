import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Geodesic.RadialFlow
import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Orbifolds.ThinRegions

noncomputable section

namespace DifferentialGeometry.AxisGeometry

open Matrix
open ProjectiveOrthogonalGroup (PO)
open Hyperbolic
open HyperbolicBoundary (BoundaryH poBoundaryMulAction)
open HyperbolicAction
open HyperbolicConvexity ElementaryGroups

variable {n : ℕ}

theorem cosh_displacement_axisRadialFlow (hn : 1 ≤ n) (g : PO n 1)
    (ξ η : BoundaryH n) (hne : ξ ≠ η)
    (hpair : (poBoundaryMulAction hn).smul g ξ ∈ ({ξ, η} : Set (BoundaryH n)) ∧
      (poBoundaryMulAction hn).smul g η ∈ ({ξ, η} : Set (BoundaryH n))) (t : ℝ) (y : HUpper n) :
    Real.cosh (dist ((poMulAction hn).smul g (axisRadialFlow ξ η hne t y))
      (axisRadialFlow ξ η hne t y)) =
      Real.cosh (dist ((poMulAction hn).smul g (axisFoot ξ η hne y)) (axisFoot ξ η hne y)) +
        Real.exp t ^ 2 * (Real.cosh (dist ((poMulAction hn).smul g y) y) -
          Real.cosh (dist ((poMulAction hn).smul g (axisFoot ξ η hne y)) (axisFoot ξ η hne y))) := by
  by_cases hy : axisFoot ξ η hne y = y
  · have hym : y ∈ axis ξ η := hy ▸ axisFoot_mem ξ η hne y
    rw [axisRadialFlow_eq_self_of_mem_axis ξ η hne t hym, hy, sub_self, mul_zero, add_zero]
  · have he := cosh_displacement_normal_geod hn g ξ η hne hpair y hy
      (dist (axisRadialFlow ξ η hne t y) (axisFoot ξ η hne y))
    rw [← axisRadialFlow_eq_normal_geod ξ η hne t y hy] at he
    have hs := sinh_dist_axisFoot_axisRadialFlow ξ η hne t y
    rw [axisFoot_axisRadialFlow, dist_comm y (axisFoot ξ η hne y)] at hs
    have hd : Real.sinh (dist (axisFoot ξ η hne y) y) ≠ 0 :=
      (Real.sinh_pos_iff.mpr (dist_pos.mpr hy)).ne'
    rw [hs, mul_div_cancel_right₀ _ hd] at he
    exact he

theorem monotoneOn_displacement_normal_geod (hn : 1 ≤ n) (g : PO n 1)
    (ξ η : BoundaryH n) (hne : ξ ≠ η)
    (hpair : (poBoundaryMulAction hn).smul g ξ ∈ ({ξ, η} : Set (BoundaryH n)) ∧
      (poBoundaryMulAction hn).smul g η ∈ ({ξ, η} : Set (BoundaryH n)))
    (y : HUpper n) (hy : axisFoot ξ η hne y ≠ y) :
    MonotoneOn (fun t : ℝ => dist ((poMulAction hn).smul g
      (geodFromTo (axisFoot ξ η hne y) y hy t)) (geodFromTo (axisFoot ξ η hne y) y hy t))
        (Set.Ici 0) :=
  monotoneOn_dist_geodFromTo_axis hn g ξ η hne hpair y hy

theorem monotone_displacement_axisRadialFlow (hn : 1 ≤ n) (g : PO n 1)
    (ξ η : BoundaryH n) (hne : ξ ≠ η)
    (hpair : (poBoundaryMulAction hn).smul g ξ ∈ ({ξ, η} : Set (BoundaryH n)) ∧
      (poBoundaryMulAction hn).smul g η ∈ ({ξ, η} : Set (BoundaryH n))) (y : HUpper n) :
    Monotone (fun t : ℝ => dist ((poMulAction hn).smul g (axisRadialFlow ξ η hne t y))
      (axisRadialFlow ξ η hne t y)) := by
  let p : HUpper n := axisFoot ξ η hne y
  let φ : ℝ → ℝ := fun t => dist (axisRadialFlow ξ η hne t y) p
  have hsinh (t : ℝ) : Real.sinh (φ t) = Real.exp t * Real.sinh (dist y p) := by
    have h := sinh_dist_axisFoot_axisRadialFlow ξ η hne t y
    rw [axisFoot_axisRadialFlow] at h
    simpa [φ, p] using h
  have hphi : Monotone φ := by
    intro s t hst
    have h : Real.sinh (φ s) ≤ Real.sinh (φ t) := by
      rw [hsinh s, hsinh t]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hst)
        (Real.sinh_nonneg_iff.mpr dist_nonneg)
    exact Real.sinh_le_sinh.mp h
  intro s t hst
  by_cases hy : p = y
  · have hyp : y ∈ axis ξ η := by
      rw [← hy]
      exact axisFoot_mem ξ η hne y
    have hs : axisRadialFlow ξ η hne s y = y :=
      axisRadialFlow_eq_self_of_mem_axis ξ η hne s hyp
    have ht : axisRadialFlow ξ η hne t y = y :=
      axisRadialFlow_eq_self_of_mem_axis ξ η hne t hyp
    change dist ((poMulAction hn).smul g (axisRadialFlow ξ η hne s y))
        (axisRadialFlow ξ η hne s y) ≤
      dist ((poMulAction hn).smul g (axisRadialFlow ξ η hne t y))
        (axisRadialFlow ξ η hne t y)
    rw [hs, ht]
  · have hmono := monotoneOn_displacement_normal_geod hn g ξ η hne hpair y hy
    have hs : φ s ∈ Set.Ici 0 := dist_nonneg
    have ht : φ t ∈ Set.Ici 0 := dist_nonneg
    have h := hmono hs ht (hphi hst)
    change dist ((poMulAction hn).smul g
        (geodFromTo p y hy (dist (axisRadialFlow ξ η hne s y) p)))
        (geodFromTo p y hy (dist (axisRadialFlow ξ η hne s y) p)) ≤
      dist ((poMulAction hn).smul g
        (geodFromTo p y hy (dist (axisRadialFlow ξ η hne t y) p)))
        (geodFromTo p y hy (dist (axisRadialFlow ξ η hne t y) p)) at h
    rw [← axisRadialFlow_eq_normal_geod ξ η hne s y hy,
      ← axisRadialFlow_eq_normal_geod ξ η hne t y hy] at h
    exact h

theorem displacement_axisRadialFlow_le_of_nonpos (hn : 1 ≤ n) (g : PO n 1)
    (ξ η : BoundaryH n) (hne : ξ ≠ η)
    (hpair : (poBoundaryMulAction hn).smul g ξ ∈ ({ξ, η} : Set (BoundaryH n)) ∧
      (poBoundaryMulAction hn).smul g η ∈ ({ξ, η} : Set (BoundaryH n)))
    {t : ℝ} (ht : t ≤ 0) (y : HUpper n) :
    dist ((poMulAction hn).smul g (axisRadialFlow ξ η hne t y)) (axisRadialFlow ξ η hne t y) ≤
      dist ((poMulAction hn).smul g y) y := by
  simpa only [axisRadialFlow_zero] using (monotone_displacement_axisRadialFlow hn g ξ η hne hpair y) ht

end DifferentialGeometry.AxisGeometry

namespace DifferentialGeometry.OrbifoldThinRegions

open ProjectiveOrthogonalGroup (PO)
open Hyperbolic
open HyperbolicBoundary (BoundaryH)
open AxisGeometry (axisFoot axisRadialFlow)
open OrbifoldStrata (closedSmallSubgroup closedSmallSubgroup_le)
open ElementaryEnds (HasEnds)

variable {n : ℕ}

theorem closedSmallSubgroup_le_axisRadialFlow (hn : 1 ≤ n) (Γ : Subgroup (PO n 1))
    (r : ℝ) (ξ η : BoundaryH n) (hne : ξ ≠ η) (y : HUpper n)
    (hends : HasEnds hn (closedSmallSubgroup hn Γ r y) {ξ, η}) {t : ℝ} (ht : t ≤ 0) :
    closedSmallSubgroup hn Γ r y ≤ closedSmallSubgroup hn Γ r (axisRadialFlow ξ η hne t y) := by
  apply Subgroup.closure_mono
  intro g hg
  have hm : g ∈ closedSmallSubgroup hn Γ r y := Subgroup.subset_closure hg
  exact ⟨hg.1, (AxisGeometry.displacement_axisRadialFlow_le_of_nonpos hn g ξ η hne
    ⟨hends.invariant ⟨g, hm⟩ (by simp), hends.invariant ⟨g, hm⟩ (by simp)⟩ ht y).trans hg.2⟩

theorem closedSmallSubgroup_le_axisFoot (hn : 1 ≤ n) (Γ : Subgroup (PO n 1))
    (r : ℝ) (ξ η : BoundaryH n) (hne : ξ ≠ η) (y : HUpper n)
    (hends : HasEnds hn (closedSmallSubgroup hn Γ r y) {ξ, η}) :
    closedSmallSubgroup hn Γ r y ≤ closedSmallSubgroup hn Γ r (axisFoot ξ η hne y) := by
  apply Subgroup.closure_mono
  intro g hg
  have hm : g ∈ closedSmallSubgroup hn Γ r y := Subgroup.subset_closure hg
  exact ⟨hg.1, (AxisGeometry.displacement_axisFoot_le hn g ξ η hne
    ⟨hends.invariant ⟨g, hm⟩ (by simp), hends.invariant ⟨g, hm⟩ (by simp)⟩ y).trans hg.2⟩

theorem axisRadialFlow_mem_thinRegion_of_nonpos (hn : 1 ≤ n) (Γ : Subgroup (PO n 1))
    (hΓ : IsDiscrete (SetLike.coe Γ)) (r : ℝ) (ξ η : BoundaryH n) (hne : ξ ≠ η)
    {y : HUpper n} (hy : y ∈ thinRegion hn Γ r {ξ, η}) {t : ℝ} (ht : t ≤ 0)
    (hgeom : BoundaryStabilizer.ElementaryGeometry hn
      (closedSmallSubgroup hn Γ r (axisRadialFlow ξ η hne t y))) :
    axisRadialFlow ξ η hne t y ∈ thinRegion hn Γ r {ξ, η} := by
  let _ := hy.1
  have hle := closedSmallSubgroup_le_axisRadialFlow hn Γ r ξ η hne y hy.2 ht
  refine ⟨Infinite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle), ?_⟩
  exact hy.2.of_le (hΓ.mono (closedSmallSubgroup_le hn Γ r _)) hle hgeom

theorem axisFoot_mem_thinRegion (hn : 1 ≤ n) (Γ : Subgroup (PO n 1))
    (hΓ : IsDiscrete (SetLike.coe Γ)) (r : ℝ) (ξ η : BoundaryH n) (hne : ξ ≠ η)
    {y : HUpper n} (hy : y ∈ thinRegion hn Γ r {ξ, η})
    (hgeom : BoundaryStabilizer.ElementaryGeometry hn (closedSmallSubgroup hn Γ r (axisFoot ξ η hne y))) :
    axisFoot ξ η hne y ∈ thinRegion hn Γ r {ξ, η} := by
  let _ := hy.1
  have hle := closedSmallSubgroup_le_axisFoot hn Γ r ξ η hne y hy.2
  refine ⟨Infinite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle), ?_⟩
  exact hy.2.of_le (hΓ.mono (closedSmallSubgroup_le hn Γ r _)) hle hgeom

end DifferentialGeometry.OrbifoldThinRegions
