module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import DifferentialGeometry.Analysis.Calculus.Cutoff.Ball

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Module
open scoped BigOperators

namespace DifferentialGeometry.MetricGeometry

open DifferentialGeometry.Analysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem orthogonal_le_spectralCluster {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∑ i ∈ s, w i = 1) (L : ι → Submodule ℝ H) (V : Submodule ℝ H)
    (hLV : ∀ i ∈ s, w i ≠ 0 → L i ≤ V) :
    Vᗮ ≤ ⨆ μ ∈ ball (1 : ℝ) (1 / 2),
      End.eigenspace (∑ i ∈ s, w i • (L i)ᗮ.starProjection).toLinearMap μ := by
  intro y hy
  have hfix : (∑ i ∈ s, w i • (L i)ᗮ.starProjection) y = y := by
    rw [sum_apply]
    calc ∑ i ∈ s, (w i • (L i)ᗮ.starProjection) y = ∑ i ∈ s, w i • y := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [smul_apply]
          by_cases hwi : w i = 0
          · rw [hwi, zero_smul, zero_smul]
          · congr 1
            exact Submodule.starProjection_eq_self_iff.mpr
              (Submodule.orthogonal_le (hLV i hi hwi) hy)
      _ = y := by rw [← Finset.sum_smul, hw, one_smul]
  have hmem : y ∈ End.eigenspace (∑ i ∈ s, w i • (L i)ᗮ.starProjection).toLinearMap 1 := by
    rw [End.mem_eigenspace_iff, one_smul]
    exact hfix
  exact Submodule.mem_iSup_of_mem (1 : ℝ) (Submodule.mem_iSup_of_mem (mem_ball_self (by norm_num))
    hmem)

theorem starProjection_orthogonal_comp_of_le {V Q : Submodule ℝ H} (hVQ : Vᗮ ≤ Q) (u : H) :
    Vᗮ.starProjection (Q.starProjection u) = Vᗮ.starProjection u := by
  have h := congrArg (fun A : H →L[ℝ] H => A u) (Submodule.starProjection_comp_starProjection_of_le
    hVQ)
  simpa using h

theorem orthogonal_span_clause (I : Finset H) (r : H → ℝ) (hr : ∀ i ∈ I, 0 < r i)
    (P : H → Submodule ℝ H) {ℓ : ℝ} (hℓ : 0 < ℓ) {x₀ : H} (hx₀ : x₀ ∈ I) {v : H}
    (hv : v ∈ ball x₀ (5 * ℓ * r x₀)) :
    let V : Submodule ℝ H := ⨆ (i ∈ I) (_ : (closedBall i (20 * ℓ * r i) ∩
      ball v (ℓ * r x₀)).Nonempty), (ℝ ∙ (i - x₀)) ⊔ P i
    let w : H → H → ℝ := fun i y => ballCutoff i (10 * ℓ * r i) (2 * (10 * ℓ * r i)) y /
      ∑ a ∈ I, ballCutoff a (10 * ℓ * r a) (2 * (10 * ℓ * r a)) y
    let Q : H → Submodule ℝ H := fun y => ⨆ μ ∈ ball (1 : ℝ) (1 / 2),
      End.eigenspace (∑ i ∈ I, w i y • (P i)ᗮ.starProjection).toLinearMap μ
    ∀ z ∈ ball v (ℓ * r x₀), (∀ y ∈ Vᗮ, (Q z).starProjection y = y) ∧
      Vᗮ.starProjection ((Q z).starProjection (z - ∑ i ∈ I, w i z • i)) =
        Vᗮ.starProjection (z - x₀) := by
  intro V w Q z hz
  have hr₀ := hr x₀ hx₀
  have hzx₀ : dist z x₀ ≤ 10 * ℓ * r x₀ := by
    have h1 := mem_ball.mp hz
    have h2 := mem_ball.mp hv
    have := dist_triangle z v x₀
    nlinarith
  have hone : ballCutoff x₀ (10 * ℓ * r x₀) (2 * (10 * ℓ * r x₀)) z = 1 :=
    ballCutoff_eq_one_of_mem_closedBall (by positivity) (by nlinarith)
      (mem_closedBall.mpr hzx₀)
  have hden : 0 < ∑ a ∈ I, ballCutoff a (10 * ℓ * r a) (2 * (10 * ℓ * r a)) z := by
    have hle := Finset.single_le_sum (f := fun a => ballCutoff a (10 * ℓ * r a)
      (2 * (10 * ℓ * r a)) z) (fun a _ => (ballCutoff_mem_Icc _ _ _ _).1) hx₀
    simp only [hone] at hle
    linarith
  have hw : ∑ i ∈ I, w i z = 1 := by
    simp only [w]
    rw [← Finset.sum_div, div_self hden.ne']
  have hactive : ∀ i ∈ I, w i z ≠ 0 →
      (closedBall i (20 * ℓ * r i) ∩ ball v (ℓ * r x₀)).Nonempty := by
    intro i hi hwi
    have hcut : ballCutoff i (10 * ℓ * r i) (2 * (10 * ℓ * r i)) z ≠ 0 := by
      intro h0
      exact hwi (by simp only [w, h0, zero_div])
    have hri := hr i hi
    have hzi : z ∈ ball i (2 * (10 * ℓ * r i)) := by
      by_contra hn
      exact hcut (ballCutoff_eq_zero_of_not_mem_ball (by positivity) (by nlinarith) hn)
    refine ⟨z, mem_closedBall.mpr ?_, hz⟩
    have := mem_ball.mp hzi
    linarith
  have hJV : ∀ i ∈ I, (closedBall i (20 * ℓ * r i) ∩ ball v (ℓ * r x₀)).Nonempty →
      (ℝ ∙ (i - x₀)) ⊔ P i ≤ V := fun i hi hJ =>
    le_iSup₂_of_le (f := fun (j : H) (_ : j ∈ I) => ⨆ (_ : (closedBall j (20 * ℓ * r j) ∩
      ball v (ℓ * r x₀)).Nonempty), (ℝ ∙ (j - x₀)) ⊔ P j) i hi (le_iSup_of_le hJ le_rfl)
  have hVQ : Vᗮ ≤ Q z :=
    orthogonal_le_spectralCluster I (fun i => w i z) hw P V fun i hi hwi =>
      le_sup_right.trans (hJV i hi (hactive i hi hwi))
  refine ⟨fun y hy => Submodule.starProjection_eq_self_iff.mpr (hVQ hy), ?_⟩
  rw [starProjection_orthogonal_comp_of_le hVQ]
  have hmean : z - ∑ i ∈ I, w i z • i = (z - x₀) - ∑ i ∈ I, w i z • (i - x₀) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
    abel
  have hmemV : ∑ i ∈ I, w i z • (i - x₀) ∈ V := by
    refine Submodule.sum_mem _ fun i hi => ?_
    by_cases hwi : w i z = 0
    · rw [hwi, zero_smul]
      exact V.zero_mem
    · exact Submodule.smul_mem _ _ (le_sup_left.trans (hJV i hi (hactive i hi hwi))
        (Submodule.mem_span_singleton_self _))
  rw [hmean, map_sub, Submodule.starProjection_orthogonal_apply_eq_zero hmemV, sub_zero]

theorem single_centre_span_clause (x₀ : H) (r : H → ℝ) (hr : 0 < r x₀)
    (P : H → Submodule ℝ H) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    let V : Submodule ℝ H := ⨆ (i ∈ ({x₀} : Finset H)) (_ : (closedBall i (20 * ℓ * r i) ∩
      ball x₀ (ℓ * r x₀)).Nonempty), (ℝ ∙ (i - x₀)) ⊔ P i
    let w : H → H → ℝ := fun i y => ballCutoff i (10 * ℓ * r i) (2 * (10 * ℓ * r i)) y /
      ∑ a ∈ ({x₀} : Finset H), ballCutoff a (10 * ℓ * r a) (2 * (10 * ℓ * r a)) y
    let Q : H → Submodule ℝ H := fun y => ⨆ μ ∈ ball (1 : ℝ) (1 / 2),
      End.eigenspace (∑ i ∈ ({x₀} : Finset H), w i y • (P i)ᗮ.starProjection).toLinearMap μ
    ∀ z ∈ ball x₀ (ℓ * r x₀), (∀ y ∈ Vᗮ, (Q z).starProjection y = y) ∧
      Vᗮ.starProjection ((Q z).starProjection (z - ∑ i ∈ ({x₀} : Finset H), w i z • i)) =
        Vᗮ.starProjection (z - x₀) :=
  orthogonal_span_clause (I := {x₀}) (ℓ := ℓ) (x₀ := x₀) (v := x₀)
    r (fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hr)
    P hℓ (Finset.mem_singleton_self x₀) (mem_ball_self (by positivity))

theorem span_clause_euclidean_plane (z : EuclideanSpace ℝ (Fin 2))
    (hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 100)) :
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ⨆ (i ∈ ({0} : Finset (EuclideanSpace ℝ (Fin 2))))
        (_ : (closedBall i (20 * 1 * 1) ∩ ball 0 (1 * 1)).Nonempty), (ℝ ∙ (i - 0)) ⊔ ⊥
    ∀ y ∈ Vᗮ, (⨆ μ ∈ ball (1 : ℝ) (1 / 2), End.eigenspace
      (∑ i ∈ ({0} : Finset (EuclideanSpace ℝ (Fin 2))),
        (ballCutoff i (10 * 1 * 1) (2 * (10 * 1 * 1)) z /
          ∑ a ∈ ({0} : Finset (EuclideanSpace ℝ (Fin 2))),
            ballCutoff a (10 * 1 * 1) (2 * (10 * 1 * 1)) z) •
          (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))ᗮ.starProjection).toLinearMap
        μ).starProjection y = y := by
  intro V y hy
  exact (single_centre_span_clause (ℓ := 1) (0 : EuclideanSpace ℝ (Fin 2)) (fun _ => 1) one_pos
    (fun _ => ⊥) one_pos z (mem_ball.mpr
      (lt_trans (mem_ball.mp hz) (by norm_num : (1 : ℝ) / 100 < 1 * 1)))).1 y hy

end DifferentialGeometry.MetricGeometry
