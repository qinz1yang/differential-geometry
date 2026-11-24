module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic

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

end

section UniformEllipticity

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped BigOperators

attribute [local instance] Fintype.ofFinite

namespace DifferentialGeometry.Analysis

theorem exists_pos_mul_norm_sq_le_of_periodic {ι V : Type*} [Finite ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (b : V → V →L[ℝ] V →L[ℝ] ℝ) (e : Module.Basis ι ℝ V)
    (hb : Continuous (fun p : V × V => b p.1 p.2 p.2))
    (hpos : ∀ y v, v ≠ 0 → 0 < b y v v)
    (hper : ∀ i y, b (y + e i) = b y) :
    ∃ m : ℝ, 0 < m ∧ ∀ y v, m * ‖v‖ ^ 2 ≤ b y v v := by
  classical
  by_cases hι : Nonempty ι
  · have hsingle : ∀ (i : ι) (z : ℤ) (y : V), b (y + z • e i) = b y := by
      intro i z
      exact (show Function.Periodic b (e i) from hper i).zsmul z
    have hsum : ∀ (s : Finset ι) (n : ι → ℤ) (y : V),
        b (y + ∑ i ∈ s, n i • e i) = b y := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro n y
          simp
      | insert i s hi ih =>
          intro n y
          rw [Finset.sum_insert hi, ← add_assoc, ih n (y + n i • e i), hsingle i (n i) y]
    set R : ℝ := ∑ i, ‖e i‖ with hRdef
    have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => norm_nonneg _
    have hred : ∀ y : V, ∃ w : V, ‖w‖ ≤ R ∧ b w = b y := by
      intro y
      let n : ι → ℤ := fun i => ⌊e.repr y i⌋
      let w : V := y - ∑ i, n i • e i
      refine ⟨w, ?_, ?_⟩
      · have hw_eq : w = ∑ i, (e.repr y i - (n i : ℝ)) • e i := by
          calc
            w = y - ∑ i, n i • e i := rfl
            _ = (∑ i, e.repr y i • e i) - ∑ i, n i • e i := by rw [e.sum_repr]
            _ = ∑ i, (e.repr y i • e i - n i • e i) := by
                rw [Finset.sum_sub_distrib]
            _ = ∑ i, (e.repr y i - (n i : ℝ)) • e i := by
                simp only [sub_smul, Int.cast_smul_eq_zsmul]
        rw [hw_eq]
        calc
          ‖∑ i, (e.repr y i - (n i : ℝ)) • e i‖
              ≤ ∑ i, ‖(e.repr y i - (n i : ℝ)) • e i‖ := norm_sum_le _ _
          _ = ∑ i, |e.repr y i - (n i : ℝ)| * ‖e i‖ := by
              simp [norm_smul, Real.norm_eq_abs]
          _ ≤ ∑ i, 1 * ‖e i‖ := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hfract : e.repr y i - (n i : ℝ) = Int.fract (e.repr y i) := by
                change e.repr y i - (⌊e.repr y i⌋ : ℝ) = Int.fract (e.repr y i)
                rfl
              rw [hfract, abs_of_nonneg (Int.fract_nonneg _)]
              exact mul_le_mul_of_nonneg_right (Int.fract_lt_one _).le (norm_nonneg _)
          _ = R := by simp [R]
      · have hw : w + ∑ i, n i • e i = y := by
          simp [w]
        calc
          b w = b (w + ∑ i, n i • e i) := (hsum Finset.univ n w).symm
          _ = b y := by rw [hw]
    obtain ⟨i₀⟩ := hι
    have hS : IsCompact (closedBall (0 : V) R ×ˢ sphere (0 : V) 1) :=
      (isCompact_closedBall 0 R).prod (isCompact_sphere 0 1)
    have hne : (closedBall (0 : V) R ×ˢ sphere (0 : V) 1).Nonempty := by
      refine ⟨(0, ‖e i₀‖⁻¹ • e i₀), ?_, ?_⟩
      · simp [hR]
      · simp [norm_smul, norm_ne_zero_iff.mpr (e.ne_zero i₀)]
    have hg : Continuous fun p : V × V => b p.1 p.2 p.2 := hb
    obtain ⟨p₀, hp₀, hmin⟩ := hS.exists_isMinOn hne hg.continuousOn
    have hp₀ne : p₀.2 ≠ 0 := by
      intro h
      have := hp₀.2
      rw [h, mem_sphere_zero_iff_norm, norm_zero] at this
      exact zero_ne_one this
    refine ⟨b p₀.1 p₀.2 p₀.2, hpos _ _ hp₀ne, fun y v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    obtain ⟨w, hwR, hbw⟩ := hred y
    have hbwy : b y = b w := hbw.symm
    have hu0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hmem : (w, ‖v‖⁻¹ • v) ∈ closedBall (0 : V) R ×ˢ sphere (0 : V) 1 :=
      ⟨by simpa using hwR, by simp [norm_smul, hu0]⟩
    have hle : b p₀.1 p₀.2 p₀.2 ≤ b w (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) :=
      hmin hmem
    have hscale : b y v v = ‖v‖ ^ 2 * b w (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := by
      rw [hbwy]
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [hscale]
    nlinarith [sq_nonneg ‖v‖]
  · have hEmpty : IsEmpty ι := not_nonempty_iff.mp hι
    have hcard : Fintype.card ι = 0 := Fintype.card_eq_zero_iff.mpr hEmpty
    have hfin : Module.finrank ℝ V = 0 := by
      rw [Module.finrank_eq_card_basis e, hcard]
    have hSub : Subsingleton V := Module.finrank_zero_iff.mp hfin
    refine ⟨1, one_pos, fun y v => ?_⟩
    rw [@Subsingleton.elim V hSub v 0]
    simp

end DifferentialGeometry.Analysis
end

end UniformEllipticity
