module

public import DifferentialGeometry.Geometry.Metric.ConeHausdorffDimension
public import DifferentialGeometry.Geometry.Comparison.CommonTangentDimension
public import DifferentialGeometry.Geometry.Comparison.DirectionDimension
public import DifferentialGeometry.Geometry.Comparison.LocalTangentDimension
import all DifferentialGeometry.Geometry.Comparison.LocalTangentDimension

@[expose] public section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_global_exact_tangent_direction_dimH_of_local_comparison_and_dimH
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    {n : ℕ} (hdim : dimH (univ : Set X) ≤ n)
    (hlocal : ∀ p : X, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison 1 Ω ∧ p ∈ Ω) :
    ∃ m : ℕ, m ≤ n ∧ dimH (univ : Set X) = m ∧
      (∀ V : Set X, IsOpen V → V.Nonempty → dimH V = m) ∧
      ∀ q : X,
        letI : HasAnglesAt q := by
          obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q
          exact hasAnglesAt_of_local_fourPointComparison
            (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
        dimH (univ : Set (TangentCone q)) = m ∧
          dimH (univ : Set (SpaceOfDirections q)) = (m - 1 : ℕ) ∧
          (1 < m → ∀ a b : SpaceOfDirections q,
            ∃ f : Icc (0 : ℝ) 1 → SpaceOfDirections q,
              Continuous f ∧ f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
              ∀ s t, dist (f s) (f t) = dist a b * dist s t) := by
  classical
  rcases isEmpty_or_nonempty X with hempty | hnonempty
  · have hz (V : Set X) : dimH V = 0 :=
      Set.Subsingleton.dimH_zero (fun x _ => isEmptyElim x)
    refine ⟨0, Nat.zero_le n, by simpa only [Nat.cast_zero] using hz univ, ?_⟩
    constructor
    · intro V _ _
      simpa only [Nat.cast_zero] using hz V
    · intro q
      exact isEmptyElim q
  · let p : X := Classical.choice hnonempty
    have hlocalized (R : ℝ) (hR : 0 < R) :
        ∃ m : ℕ, m ≤ n ∧ dimH (closedBall p R) = m ∧
          ∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ ball p (R / 2) → dimH V = m := by
      apply exists_local_integer_dimH_of_intrinsic_eight_comparison_and_dimH
        hcurves p hR ((dimH_mono (subset_univ _)).trans hdim)
      intro z
      exact (exists_local_fourPointComparison_intrinsicBall_iff hcurves p
        (by positivity : 0 < 8 * R) z).mpr (hlocal z.val)
    obtain ⟨m, hmn, hclosed, hopen⟩ := hlocalized 1 zero_lt_one
    have hlarge (R : ℝ) (hR : 1 ≤ R) :
        dimH (closedBall p R) = m ∧
          ∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ ball p (R / 2) → dimH V = m := by
      obtain ⟨k, _, hclosedR, hopenR⟩ := hlocalized R (by linarith)
      have hballne : (ball p (1 / 4 : ℝ)).Nonempty := ⟨p, mem_ball_self (by norm_num)⟩
      have heqone := hopen (ball p (1 / 4)) isOpen_ball hballne (ball_subset_ball (by norm_num))
      have heqR := hopenR (ball p (1 / 4)) isOpen_ball hballne (ball_subset_ball (by linarith))
      have heq : (k : ENNReal) = m := heqR.symm.trans heqone
      refine ⟨hclosedR.trans heq, ?_⟩
      intro V hV hVne hsub
      exact (hopenR V hV hVne hsub).trans heq
    have hglobal : dimH (univ : Set X) = m := by
      apply le_antisymm
      · rw [← iUnion_closedBall_nat p, dimH_iUnion]
        apply iSup_le
        intro k
        by_cases hk : k = 0
        · subst k
          simpa only [Nat.cast_zero] using
            (dimH_mono (closedBall_subset_closedBall (by norm_num : (0 : ℝ) ≤ 1))).trans_eq hclosed
        · exact (hlarge k (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)).1.le
      · rw [← hclosed]
        exact dimH_mono (subset_univ _)
    have hopen' : ∀ V : Set X, IsOpen V → V.Nonempty → dimH V = m := by
      intro V hV hVne
      obtain ⟨q, hq⟩ := hVne
      let R : ℝ := 2 * dist q p + 2
      have hR : 1 ≤ R := by dsimp [R]; linarith [dist_nonneg (x := q) (y := p)]
      have hqR : q ∈ ball p (R / 2) := by
        change dist q p < R / 2
        dsimp [R]
        linarith
      have hsmall := (hlarge R hR).2 (V ∩ ball p (R / 2)) (hV.inter isOpen_ball)
        ⟨q, hq, hqR⟩ inter_subset_right
      apply le_antisymm
      · exact (dimH_mono (subset_univ V)).trans_eq hglobal
      · rw [← hsmall]
        exact dimH_mono inter_subset_left
    refine ⟨m, hmn, hglobal, hopen', ?_⟩
    intro q
    let : HasAnglesAt q := by
      obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q
      exact hasAnglesAt_of_local_fourPointComparison
        (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
    have hdim8 : dimH (ball q (8 * (1 : ℝ))) ≤ m :=
      (dimH_mono (subset_univ _)).trans_eq hglobal
    have hlocal8 : ∀ z : ball q (8 * (1 : ℝ)), ∃ Ω : Set (ball q (8 * (1 : ℝ))),
        @IsOpen (ball q (8 * (1 : ℝ)))
          (intrinsicBallMetricSpace hcurves q (by norm_num : (0 : ℝ) < 8 * 1)).toUniformSpace.toTopologicalSpace Ω ∧
        @fourPointComparison (ball q (8 * (1 : ℝ)))
          (intrinsicBallMetricSpace hcurves q (by norm_num : (0 : ℝ) < 8 * 1)) 1 Ω ∧ z ∈ Ω := by
      intro z
      exact (exists_local_fourPointComparison_intrinsicBall_iff hcurves q
        (by norm_num : (0 : ℝ) < 8 * 1) z).mpr (hlocal z.val)
    obtain ⟨k, _, hclosed1, hopenk, hT⟩ :=
      exists_common_tangent_dimH_of_intrinsic_eight_comparison_and_dimH
        hcurves q zero_lt_one hdim8 hlocal8
    have hhalfne : (ball q (1 / 2 : ℝ)).Nonempty :=
      ⟨q, mem_ball_self (by norm_num)⟩
    have hk : (k : ENNReal) = m :=
      (hopenk _ isOpen_ball hhalfne (Subset.refl _)).symm.trans
        (hopen' _ isOpen_ball hhalfne)
    have hTq : dimH (univ : Set (TangentCone q)) = m :=
      (hT q (mem_ball_self (by norm_num))).trans hk
    have hdir : dimH (univ : Set (SpaceOfDirections q)) ≤ (m - 1 : ℕ) :=
      (direction_covering_and_dimH_of_local_comparison_and_dimH
        hcurves isOpen_univ hglobal.le (fun z _ => hlocal z) (mem_univ q)).2
    have hgeo : 1 < m → ∀ a b : SpaceOfDirections q,
        ∃ f : Icc (0 : ℝ) 1 → SpaceOfDirections q,
          Continuous f ∧ f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
          ∀ s t, dist (f s) (f t) = dist a b * dist s t := by
      intro hm
      have hlower : (1 : ENNReal) < dimH (closedBall q (1 : ℝ)) := by
        rw [hclosed1, hk]
        exact_mod_cast hm
      exact directions_geodesic_of_intrinsic_eight_comparison_and_dimH_gt_one
        hcurves q zero_lt_one hdim8 hlocal8 (by omega) hlower
        (mem_ball_self (by norm_num))
    refine ⟨hTq, le_antisymm hdir ?_, hgeo⟩
    cases m with
    | zero => simp only [Nat.zero_sub, Nat.cast_zero]; exact zero_le
    | succ k =>
        have hcone := EuclideanCone.dimH_univ_le_dimH_base_add_one
          (Y := SpaceOfDirections q)
        change dimH (univ : Set (TangentCone q)) ≤
          dimH (univ : Set (SpaceOfDirections q)) + 1 at hcone
        rw [hTq] at hcone
        have hsum : (k : ENNReal) + 1 ≤ dimH (univ : Set (SpaceOfDirections q)) + 1 := by
          simpa only [Nat.cast_succ] using hcone
        have hlow : (k : ENNReal) ≤ dimH (univ : Set (SpaceOfDirections q)) :=
          (ENNReal.add_le_add_iff_right (by simp : (1 : ENNReal) ≠ ⊤)).mp hsum
        simpa only [Nat.succ_sub_one] using hlow

theorem exists_global_integer_dimH_of_local_comparison_and_dimH
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    {n : ℕ} (hdim : dimH (univ : Set X) ≤ n)
    (hlocal : ∀ p : X, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison 1 Ω ∧ p ∈ Ω) :
    ∃ m : ℕ, m ≤ n ∧ dimH (univ : Set X) = m ∧
      ∀ V : Set X, IsOpen V → V.Nonempty → dimH V = m := by
  obtain ⟨m, hmn, hglobal, hopen, _⟩ :=
    exists_global_exact_tangent_direction_dimH_of_local_comparison_and_dimH hcurves hdim hlocal
  exact ⟨m, hmn, hglobal, hopen⟩

end DifferentialGeometry.Geometry.Comparison.Toponogov
