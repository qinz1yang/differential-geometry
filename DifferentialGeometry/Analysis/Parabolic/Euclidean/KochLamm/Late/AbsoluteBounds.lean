import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Late.Shell
import DifferentialGeometry.Analysis.Integration.FiniteCover

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem kochLammLateCover_abs {T R k : ℝ} {A₁ A_q : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceZero T A₁ A_q f) (x : V)
    (hR : 0 < R) (hk : 0 ≤ k) (hRT : R ^ 2 ≤ T)
    (s : Finset V) {S : Set V} (hSm : MeasurableSet S)
    (hcover : S ⊆ ⋃ c ∈ s, Metric.ball c R)
    (hfar : ∀ y ∈ S, k * R ≤ ‖x - y‖) :
    (∫ z : ℝ × V, ‖kochLammTermKernel (R ^ 2) x z • f z‖
      ∂kochLammTailMeasure (V := V) R S) ≤
      (s.card : ℝ) *
        (Real.exp (-(k ^ 2) / 4) * (kochLammLateTailC V * (A_q : ℝ))) := by
  classical
  let H : ℝ × V → ℝ := fun z =>
    ‖kochLammTermKernel (R ^ 2) x z • f z‖
  let D : ℝ :=
    Real.exp (-(k ^ 2) / 4) * (kochLammLateTailC V * (A_q : ℝ))
  have hc : 0 < kochLammLateTailC V := by
    unfold kochLammLateTailC kochLammTailRoot
    exact Real.rpow_pos_of_pos (kochLammTailCore_pos (V := V) one_pos) _
  have hD : 0 ≤ D := by
    dsimp only [D]
    exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg hc.le (NNReal.coe_nonneg A_q))
  by_cases hInt : Integrable H (kochLammTailMeasure (V := V) R S)
  · let g : V → ℝ := fun y =>
      ∫ t in Ioc (R ^ 2 / 2) (R ^ 2), H (t, y) ∂volume
    have hg_nonneg : ∀ y, 0 ≤ g y :=
      fun y => integral_nonneg fun t => norm_nonneg _
    have hnormg : ∀ y, ‖(1 : ℝ) • g y‖ = g y := by
      intro y
      rw [one_smul, Real.norm_eq_abs, abs_of_nonneg (hg_nonneg y)]
    have hpiece : ∀ c ∈ s,
        ∫ y in S ∩ Metric.ball c R, ‖(1 : ℝ) • g y‖ ∂volume ≤ D := by
      intro c hcMem
      let S₀ : Set V := S ∩ Metric.ball c R
      have hS₀m : MeasurableSet S₀ :=
        hSm.inter Metric.isOpen_ball.measurableSet
      have hS₀ball : S₀ ⊆ Metric.ball c R := Set.inter_subset_right
      have hfar₀ : ∀ y ∈ S₀, k * R ≤ ‖x - y‖ :=
        fun y hy ↦ hfar y hy.1
      have hint₀ := kochLammLatePiece_int (V := V) h x c hR hRT hS₀ball
      have habs : (∫ z : ℝ × V, H z
          ∂kochLammTailMeasure (V := V) R S₀) ≤ D := by
        simpa only [D, H] using
          (kochLammLatePiece_abs (V := V) h x c hR hk hRT
            hS₀m hS₀ball hfar₀)
      have hfub := kochLammTail_integral_eq_integral (V := V)
        (R := R) (S := S₀) hint₀.norm
      calc
        ∫ y in S₀, ‖(1 : ℝ) • g y‖ ∂volume =
            ∫ y in S₀, g y ∂volume := by
          apply integral_congr_ae
          filter_upwards with y
          exact hnormg y
        _ = ∫ z : ℝ × V, H z ∂kochLammTailMeasure (V := V) R S₀ :=
          hfub.symm
        _ ≤ D := habs
    have hbound :=
      DifferentialGeometry.Analysis.Integration.integral_norm_le_card_mul_of_finite_ball_cover
        (μ := (volume : Measure V)) (K := fun _ => (1 : ℝ)) (f := g)
        hSm hcover hD hpiece
    have hbound' : ∫ y in S, g y ∂volume ≤ s.card * D := by
      simpa only [hnormg] using hbound
    rw [kochLammTail_integral_eq_integral (V := V) (R := R) (S := S) hInt]
    simpa only [D, g, H] using hbound'
  · rw [integral_undef hInt]
    exact mul_nonneg (Nat.cast_nonneg _) hD

omit [CompleteSpace F] in
theorem kochLammLateShell_abs {T R : ℝ} {A₁ A_q : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceZero T A₁ A_q f) (x : V)
    (hR : 0 < R) (hRT : R ^ 2 ≤ T) (k : ℕ) (s : Finset V)
    (hcard : s.card ≤ (5 * (k + 1)) ^ Module.finrank ℝ V)
    (hcover : Metric.closedBall x (((k + 1 : ℕ) : ℝ) * R) ⊆
      ⋃ c ∈ s, Metric.ball c R) :
    (∫ z : ℝ × V, ‖kochLammTermKernel (R ^ 2) x z • f z‖
      ∂kochLammTailMeasure (V := V) R (kochLammLateShell x R k)) ≤
      (((5 * (k + 1)) ^ Module.finrank ℝ V : ℕ) : ℝ) *
        (Real.exp (-((k : ℝ) ^ 2) / 4) *
          (kochLammLateTailC V * (A_q : ℝ))) := by
  have habs := kochLammLateCover_abs (V := V) h x hR
    (Nat.cast_nonneg k) hRT s (kochLammLateShell_mble (V := V) x R k)
    (fun _ hy ↦ hcover (kochLammLateShell_sub (V := V) x R k hy))
    (kochLammLateShell_far (V := V) x R k)
  have hc : 0 < kochLammLateTailC V := by
    unfold kochLammLateTailC kochLammTailRoot
    exact Real.rpow_pos_of_pos (kochLammTailCore_pos (V := V) one_pos) _
  have hD : 0 ≤ Real.exp (-((k : ℝ) ^ 2) / 4) *
      (kochLammLateTailC V * (A_q : ℝ)) :=
    mul_nonneg (Real.exp_pos _).le
      (mul_nonneg hc.le (NNReal.coe_nonneg A_q))
  have hcardR : (s.card : ℝ) ≤
      (((5 * (k + 1)) ^ Module.finrank ℝ V : ℕ) : ℝ) := by
    exact_mod_cast hcard
  exact habs.trans (mul_le_mul_of_nonneg_right hcardR hD)

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end
