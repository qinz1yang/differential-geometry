module

public import DifferentialGeometry.Topology.Order.FirstExitFrontier
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Connected

public section

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_exit {F : ℝ → ℝ × ℝ} (hF : Continuous F) {I D : Set (ℝ × ℝ)} (hI : IsOpen I)
    (hD : IsClosed D) (hID : I ⊆ D) (hDb : Bornology.IsBounded D) {t₀ : ℝ}
    (hunb : ∀ R : ℝ, ∃ u, t₀ ≤ u ∧ R < ‖F u‖) (h₀ : F t₀ ∈ I) :
    ∃ t', t₀ < t' ∧ F t' ∈ D ∧ F t' ∉ I ∧ ∀ u ∈ Ico t₀ t', F u ∈ I := by
  obtain ⟨R, hR⟩ := hDb.subset_closedBall 0
  obtain ⟨u, hu, huR⟩ := hunb R
  let b : ℝ := u - t₀
  have hbu : t₀ + b = u := by
    dsimp only [b]
    ring
  have hnotI : F u ∉ I := by
    intro huI
    have hbound := hR (hID huI)
    rw [mem_closedBall, dist_zero_right] at hbound
    linarith
  have hbpos : 0 < b := by
    have htu : t₀ < u := by
      by_contra h
      have hueq : u = t₀ := le_antisymm (le_of_not_gt h) hu
      have huI : F u ∈ I := by simpa only [hueq] using h₀
      exact hnotI huI
    dsimp only [b]
    linarith
  have hcont : ContinuousOn (fun s : ℝ => F (t₀ + s)) (Icc 0 b) :=
    (hF.comp (continuous_const.add continuous_id)).continuousOn
  have hzero : (fun s : ℝ => F (t₀ + s)) 0 ∈ interior I := by
    rw [hI.interior_eq]
    simpa only [add_zero] using h₀
  have hbK : (fun s : ℝ => F (t₀ + s)) b ∉ interior I := by
    intro hmem
    exact hnotI (interior_subset (by simpa only [hbu] using hmem))
  obtain ⟨s, hs, hbefore, hfront⟩ :=
    DifferentialGeometry.exists_first_exit_frontier_of_not_mem_interior
      (K := I) hbpos hcont hzero hbK
  refine ⟨t₀ + s, by linarith [hs.1], ?_, ?_, ?_⟩
  · exact (hD.closure_subset_iff.mpr hID) (frontier_subset_closure hfront)
  · rw [← hI.interior_eq]
    exact hfront.2
  · intro v hv
    have hv' : v - t₀ ∈ Ico 0 s := by
      constructor <;> linarith [hv.1, hv.2]
    have hsat := interior_subset (hbefore (v - t₀) hv')
    have hsum : t₀ + (v - t₀) = v := by ring
    simpa only [hsum] using hsat

theorem exists_exit_left {F : ℝ → ℝ × ℝ} (hF : Continuous F) {I D : Set (ℝ × ℝ)}
    (hI : IsOpen I) (hD : IsClosed D) (hID : I ⊆ D) (hDb : Bornology.IsBounded D) {t₀ : ℝ}
    (hunb : ∀ R : ℝ, ∃ u, u ≤ t₀ ∧ R < ‖F u‖) (h₀ : F t₀ ∈ I) :
    ∃ t', t' < t₀ ∧ F t' ∈ D ∧ F t' ∉ I ∧ ∀ u ∈ Ioc t' t₀, F u ∈ I := by
  obtain ⟨t', ht', hD', hI', hIco⟩ := exists_exit (F := fun u => F (-u))
    (hF.comp continuous_neg) hI hD hID hDb (t₀ := -t₀)
    (fun R => by
      obtain ⟨u, hu, huR⟩ := hunb R
      exact ⟨-u, by linarith, by simpa only [neg_neg] using huR⟩)
    (by simpa only [neg_neg] using h₀)
  refine ⟨-t', by linarith, hD', hI', fun u hu => ?_⟩
  have := hIco (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  simpa only [neg_neg] using this

end DifferentialGeometry.Topology

end
