module

public import DifferentialGeometry.Geometry.Metric.Approximation.OriginalRadialSplitting
public import DifferentialGeometry.Geometry.Metric.Approximation.ZeroStratumSmallCoreCover
public import DifferentialGeometry.Geometry.Metric.Scaling.RescaleComposition

public section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Metric.Approximation

universe u v

theorem exists_original_radial_zero_stratum_core_cover {β : ℕ → ℝ}
    (hβ : 0 < β 1) (hβone : β 1 < 1) :
    ∃ δ' Λ' : ℝ, 0 < δ' ∧ 0 < Λ' ∧
      ∀ (X : Type u) [m : MetricSpace X] [CompactSpace X],
      (∀ x y : X, ∃ f : Icc (0 : ℝ) 1 → X,
        Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
          ∀ s t, dist (f s) (f t) = dist x y * dist s t) →
      dimH (univ : Set X) ≤ 3 →
      ∀ (r ρ : X → ℝ), Continuous ρ → ∀ (hρpos : ∀ p, 0 < ρ p) {T U : ℝ} (hT : 0 < T),
      20 * Λ' ≤ T → T ≤ U → ∀ (hlower : ∀ p, T * ρ p ≤ r p), (∀ p, r p ≤ U * ρ p) →
      ∃ I : Set X, I.Finite ∧
        (∀ i ∈ I, (ball i (r i) ∩
            {q | @SplittingRank.splittingRank.{u, 0} X (m.rescale (ρ q)⁻¹ (inv_pos.mpr (hρpos q))) q β 3 = 0}
          ).Nonempty ∧
          ∀ q, (ball q (r q) ∩ {q | @SplittingRank.splittingRank.{u, 0} X
              (m.rescale (ρ q)⁻¹ (inv_pos.mpr (hρpos q))) q β 3 = 0}).Nonempty →
            ball i (r i) ⊆ ball q (r q) → r q ≤ 2 * r i) ∧
        I.PairwiseDisjoint (fun i => ball i (r i)) ∧
        (∀ i ∈ I, ∀ q, dist i q ≤ 10 * r i → r q ≤ 20 * r i ∧ T / 20 ≤ r i / ρ q) ∧
        {q | @SplittingRank.splittingRank.{u, 0} X (m.rescale (ρ q)⁻¹ (inv_pos.mpr (hρpos q))) q β 3 = 0} ⊆
          ⋃ i ∈ I, ball i (5 * r i) ∧
        ((∀ i ∈ I, Comparison.fourPointComparison ((1 / 60) ^ 2 * (r i)⁻¹ ^ 2) (ball i (21 * r i)) ∧
            ∃ (C : Type v) (mC : MetricSpace C) (o : C), Nonempty (RadialConeData o) ∧ ∃ δ : ℝ,
              δ < δ' ∧ Nonempty (@KleinerLottApproximation.KleinerLottApprox X C
                (m.rescale (r i)⁻¹ (inv_pos.mpr ((mul_pos hT (hρpos i)).trans_le (hlower i))))
                mC i o δ)) →
          (∀ i ∈ I, ∀ q, r i / 10 ≤ dist i q → dist i q ≤ 10 * r i →
            (∃ (Z : Type) (mZ : MetricSpace Z), letI := mZ
              ∃ (z : Z) (F : @KleinerLottApproximation.KleinerLottApprox X
                (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Z))
                (m.rescale (ρ q)⁻¹ (inv_pos.mpr (hρpos q))) inferInstance
                q (WithLp.toLp 2 (0, z)) (β 1)),
                ∀ x : X, (@KleinerLottApproximation.KleinerLottApprox.toFun X
                  (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Z))
                  (m.rescale (ρ q)⁻¹ (inv_pos.mpr (hρpos q))) inferInstance
                  q (WithLp.toLp 2 (0, z)) (β 1) F x).fst = WithLp.toLp 2
                    (Function.const (Fin 1) ((ρ q)⁻¹ * (dist i x - dist i q)))) ∧
            @SplittingRank.splittingRank.{u, 0} X (m.rescale (ρ q)⁻¹ (inv_pos.mpr (hρpos q))) q β 3 ≠ 0) ∧
          {q | @SplittingRank.splittingRank.{u, 0} X (m.rescale (ρ q)⁻¹ (inv_pos.mpr (hρpos q))) q β 3 = 0} ⊆
            ⋃ i ∈ I, ball i (r i / 10)) := by
  obtain ⟨δstar, Λstar, hδstar, hΛstar, hproduce⟩ :=
    exists_original_radial_splitting_parameter.{u, v} (n := 3) (by decide) hβ hβone
  refine ⟨δstar, Λstar, hδstar, hΛstar, ?_⟩
  intro X m hcompact hsegments hdim r ρ hρ hρpos T U hT hTΛ hTU hlower hupper
  let Z0 : Set X := {q | @SplittingRank.splittingRank.{u, 0} X
    (m.rescale (ρ q)⁻¹ (inv_pos.mpr (hρpos q))) q β 3 = 0}
  have hr (p : X) : 0 < r p := (mul_pos hT (hρpos p)).trans_le (hlower p)
  obtain ⟨I, hfin, hmax, hdisj, hlocal, hcover, hsmall⟩ :=
    Metric.exists_zero_set_small_core_cover Z0 r ρ hρ hρpos hT hTU hlower hupper
  refine ⟨I, hfin, hmax, hdisj, hlocal, hcover, ?_⟩
  intro hdata
  have hshell := fun (i : X) (hi : i ∈ I) (q : X) (hqlo : r i / 10 ≤ dist i q)
      (hqhi : dist i q ≤ 10 * r i) => (show ∃ Z mZ, _ from by
    obtain ⟨hcomparison, C, mC, o, ⟨H⟩, δ, hδ, ⟨F⟩⟩ := hdata i hi
    have hri := inv_pos.mpr (hr i)
    have hlam := div_pos (hr i) (hρpos q)
    have hcomplete' : @CompleteSpace X (m.rescale (r i)⁻¹ hri).toUniformSpace :=
      (MetricSpace.rescale_completeSpace_iff m (r i)⁻¹ hri).mpr inferInstance
    have hdim' : @dimH X (m.rescale (r i)⁻¹ hri).toEMetricSpace univ ≤ 3 := by
      rw [MetricSpace.rescale_dimH]; exact hdim
    have hcomp : @Comparison.fourPointComparison X (m.rescale (r i)⁻¹ hri) ((1 / 60) ^ 2)
        (@ball X (m.rescale (r i)⁻¹ hri).toPseudoMetricSpace i 21) := by
      have hb := MetricSpace.rescale_ball m (r i)⁻¹ hri i (21 * r i)
      have hc : (r i)⁻¹ * (21 * r i) = 21 := by
        rw [mul_comm 21 (r i), inv_mul_cancel_left₀ (hr i).ne']
      rw [hc] at hb
      rw [hb, fourPointComparison_rescale_iff (m := m) hri (by positivity)]
      exact hcomparison
    have hlo : 1 / 10 ≤ @dist X (m.rescale (r i)⁻¹ hri).toDist i q := by
      rw [MetricSpace.rescale_dist, le_inv_mul_iff₀ (hr i), mul_one_div]
      exact hqlo
    have hhi : @dist X (m.rescale (r i)⁻¹ hri).toDist i q ≤ 10 := by
      rw [MetricSpace.rescale_dist, inv_mul_le_iff₀ (hr i), mul_comm (r i)]
      exact hqhi
    have hΛ : Λstar ≤ r i / ρ q := by
      linarith only [(hlocal i hi q hqhi).2, hTΛ]
    have hpack := @hproduce X (m.rescale (r i)⁻¹ hri) hcomplete'
      (rescale_segments m hri hsegments) hdim' C mC i o H δ F hδ hcomp q hlo hhi
      (r i / ρ q) hlam hΛ
    have heq : (m.rescale (r i)⁻¹ hri).rescale (r i / ρ q) hlam =
        m.rescale (ρ q)⁻¹ (inv_pos.mpr (hρpos q)) := by
      rw [MetricSpace.rescale_mul]
      congr 1
      rw [div_mul_eq_mul_div, mul_inv_cancel₀ (hr i).ne', one_div]
    have hcoord (x : X) : (r i / ρ q) *
        (@dist X (m.rescale (r i)⁻¹ hri).toDist i x -
          @dist X (m.rescale (r i)⁻¹ hri).toDist i q) =
        (ρ q)⁻¹ * (dist i x - dist i q) := by
      simp only [MetricSpace.rescale_dist]
      rw [← mul_sub, ← mul_assoc, div_mul_eq_mul_div, mul_inv_cancel₀ (hr i).ne', one_div]
    simp only [hcoord] at hpack
    rw [heq] at hpack
    exact hpack)
  have hrank : ∀ i ∈ I, ∀ q, r i / 10 ≤ dist i q → dist i q ≤ 10 * r i →
      @SplittingRank.splittingRank.{u, 0} X (m.rescale (ρ q)⁻¹ (inv_pos.mpr (hρpos q))) q β 3 ≠ 0 := by
    intro i hi q hlo hhi
    obtain ⟨Z, mZ, z, F, hF⟩ := hshell i hi q hlo hhi
    have hsplit : @SplittingRank.HasEuclideanSplitting.{u, 0} X
        (m.rescale (ρ q)⁻¹ (inv_pos.mpr (hρpos q))) q 1 (β 1) := ⟨Z, mZ, z, ⟨F⟩⟩
    have h := @le_splittingRank.{u, 0} X (m.rescale (ρ q)⁻¹ (inv_pos.mpr (hρpos q)))
      q β 3 1 (by decide) hsplit
    exact Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le Nat.zero_lt_one h)
  refine ⟨fun i hi q hlo hhi => ⟨hshell i hi q hlo hhi, hrank i hi q hlo hhi⟩, ?_⟩
  apply hsmall
  intro i hi z hz hshellz
  exact hrank i hi z hshellz.1 hshellz.2 hz

end DifferentialGeometry.Geometry.Metric.Approximation
