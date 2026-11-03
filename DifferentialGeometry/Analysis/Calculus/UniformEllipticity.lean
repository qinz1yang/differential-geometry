module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

theorem exists_uniform_ellipticity_lipschitz_on_convex
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Set F} (hK : IsCompact K) (hKconv : Convex ℝ K)
    (B : F → F →L[ℝ] F →L[ℝ] ℝ) (hB : ContDiffOn ℝ 1 B K)
    (hpos : ∀ y ∈ K, ∀ ξ, ξ ≠ 0 → 0 < B y ξ ξ) :
    ∃ lam : ℝ, ∃ C : NNReal, 0 < lam ∧
      (∀ y ∈ K, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ B y ξ ξ) ∧
      LipschitzOnWith C B K := by
  classical
  obtain ⟨C, hC⟩ := hB.exists_lipschitzOnWith (by simp) hKconv hK
  rcases subsingleton_or_nontrivial F with hsub | hnontr
  · let _ := hsub
    refine ⟨1, C, one_pos, ?_, hC⟩
    intro y hy ξ
    have hξ : ξ = 0 := Subsingleton.elim ξ 0
    simp [hξ]
  · let _ := hnontr
    by_cases hKne : K.Nonempty
    · let q : F × F → ℝ := fun p => B p.1 p.2 p.2
      have hqcont : ContinuousOn q (K ×ˢ Metric.sphere (0 : F) 1) := by
        have hBK : ContinuousOn (fun p : F × F => B p.1) (K ×ˢ Metric.sphere (0 : F) 1) :=
          ContinuousOn.comp hB.continuousOn (f := fun p : F × F => p.1)
            continuousOn_fst (fun p hp => hp.1)
        have hsnd : ContinuousOn (fun p : F × F => p.2) (K ×ˢ Metric.sphere (0 : F) 1) :=
          continuousOn_snd
        exact (hBK.clm_apply hsnd).clm_apply hsnd
      have hcomp : IsCompact (K ×ˢ Metric.sphere (0 : F) 1) :=
        hK.prod (isCompact_sphere (0 : F) 1)
      have hne : (K ×ˢ Metric.sphere (0 : F) 1).Nonempty :=
        hKne.prod (NormedSpace.sphere_nonempty.mpr zero_le_one)
      obtain ⟨p, hp, hmin⟩ := hcomp.exists_isMinOn hne hqcont
      have hposp : 0 < q p := by
        have hp2 : ‖p.2‖ = 1 := by simpa [dist_eq_norm] using hp.2
        exact hpos p.1 hp.1 p.2 (norm_ne_zero_iff.mp (by rw [hp2]; norm_num))
      refine ⟨q p, C, hposp, ?_, hC⟩
      intro y hy ξ
      by_cases hξ : ξ = 0
      · simp [hξ]
      · have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        let w : F := ‖ξ‖⁻¹ • ξ
        have hw : w ∈ Metric.sphere (0 : F) 1 := by
          simp [w, norm_smul, hn.ne']
        have hwn : ‖w‖ = 1 := by simpa [dist_eq_norm] using hw
        have hle : q p ≤ q (y, w) := (isMinOn_iff.mp hmin) (y, w) ⟨hy, hw⟩
        have hnorm : ξ = ‖ξ‖ • w := by
          simp [w, smul_smul, hn.ne']
        calc
          q p * ‖ξ‖ ^ 2 ≤ q (y, w) * ‖ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hle (sq_nonneg _)
          _ = B y ξ ξ := by
            rw [hnorm]
            have hBsmul : B y (‖ξ‖ • w) (‖ξ‖ • w) = ‖ξ‖ ^ 2 * B y w w := by
              simp [pow_two, mul_assoc]
            have hξnorm : ‖‖ξ‖ • w‖ = ‖ξ‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hn, hwn, mul_one]
            rw [hBsmul, hξnorm]
            change q (y, w) * ‖ξ‖ ^ 2 = ‖ξ‖ ^ 2 * q (y, w)
            rw [mul_comm]
    · refine ⟨1, C, one_pos, ?_, hC⟩
      rw [Set.not_nonempty_iff_eq_empty.mp hKne]
      simp

end DifferentialGeometry.Analysis
