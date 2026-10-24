import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Late.Cover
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

def kochLammLateShell (x : V) (R : ℝ) (k : ℕ) : Set V :=
  Metric.ball x (((k + 1 : ℕ) : ℝ) * R) \
    Metric.ball x ((k : ℝ) * R)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] in
theorem kochLammLateShell_mble (x : V) (R : ℝ) (k : ℕ) :
    MeasurableSet (kochLammLateShell x R k) := by
  unfold kochLammLateShell
  exact Metric.isOpen_ball.measurableSet.diff
    Metric.isOpen_ball.measurableSet

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem kochLammLateShell_sub (x : V) (R : ℝ) (k : ℕ) :
    kochLammLateShell x R k ⊆
      Metric.closedBall x (((k + 1 : ℕ) : ℝ) * R) := by
  exact sdiff_subset.trans Metric.ball_subset_closedBall

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem kochLammLateShell_far (x : V) (R : ℝ) (k : ℕ) :
    ∀ y ∈ kochLammLateShell x R k, (k : ℝ) * R ≤ ‖x - y‖ := by
  intro y hy
  have hnot : y ∉ Metric.ball x ((k : ℝ) * R) := hy.2
  rw [Metric.mem_ball] at hnot
  have hdist : (k : ℝ) * R ≤ dist y x := le_of_not_gt hnot
  simpa only [dist_comm, dist_eq_norm] using hdist

omit [CompleteSpace F] in
theorem kochLammLateShell_norm {T R : ℝ} {A₁ A_q : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceZero T A₁ A_q f) (x : V)
    (hR : 0 < R) (hRT : R ^ 2 ≤ T) (k : ℕ) (s : Finset V)
    (hcard : s.card ≤ (5 * (k + 1)) ^ Module.finrank ℝ V)
    (hcover : Metric.closedBall x (((k + 1 : ℕ) : ℝ) * R) ⊆
      ⋃ c ∈ s, Metric.ball c R) :
    ‖kochLammLatePiece0 R f x (kochLammLateShell x R k)‖ ≤
      (((5 * (k + 1)) ^ Module.finrank ℝ V : ℕ) : ℝ) *
        (Real.exp (-((k : ℝ) ^ 2) / 4) *
          (kochLammLateTailC V * (A_q : ℝ))) := by
  classical
  let H : ℝ × V → ℝ := fun z =>
    ‖kochLammTermKernel (R ^ 2) x z • f z‖
  let D : ℝ :=
    Real.exp (-((k : ℝ) ^ 2) / 4) * (kochLammLateTailC V * (A_q : ℝ))
  have hc : 0 < kochLammLateTailC V := by
    unfold kochLammLateTailC kochLammTailRoot
    exact Real.rpow_pos_of_pos (kochLammTailCore_pos (V := V) one_pos) _
  have hD : 0 ≤ D := by
    dsimp only [D]
    exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg hc.le (NNReal.coe_nonneg A_q))
  have hshellM : MeasurableSet (kochLammLateShell x R k) :=
    kochLammLateShell_mble (V := V) x R k
  have hshellCover : kochLammLateShell x R k ⊆ ⋃ c ∈ s, Metric.ball c R :=
    fun _ hy ↦ hcover (kochLammLateShell_sub (V := V) x R k hy)
  have hshellFar : ∀ y ∈ kochLammLateShell x R k,
      (k : ℝ) * R ≤ ‖x - y‖ :=
    kochLammLateShell_far (V := V) x R k
  have hInt : Integrable
      (fun z : ℝ × V ↦ kochLammTermKernel (R ^ 2) x z • f z)
      (kochLammTailMeasure (V := V) R (kochLammLateShell x R k)) :=
    (kochLammLateCover_est (V := V) h x hR (Nat.cast_nonneg k) hRT s
      hshellM hshellCover hshellFar).1
  let g : V → ℝ := fun y =>
    ∫ t in Ioc (R ^ 2 / 2) (R ^ 2), H (t, y) ∂volume
  have hg_nonneg : ∀ y, 0 ≤ g y :=
    fun y => integral_nonneg fun t => norm_nonneg _
  have hnormg : ∀ y, ‖(1 : ℝ) • g y‖ = g y := by
    intro y
    rw [one_smul, Real.norm_eq_abs, abs_of_nonneg (hg_nonneg y)]
  have hpiece : ∀ c ∈ s,
      ∫ y in kochLammLateShell x R k ∩ Metric.ball c R,
        ‖(1 : ℝ) • g y‖ ∂volume ≤ D := by
    intro c hcMem
    let S₀ : Set V := kochLammLateShell x R k ∩ Metric.ball c R
    have hS₀m : MeasurableSet S₀ :=
      hshellM.inter Metric.isOpen_ball.measurableSet
    have hS₀ball : S₀ ⊆ Metric.ball c R := Set.inter_subset_right
    have hfar₀ : ∀ y ∈ S₀, (k : ℝ) * R ≤ ‖x - y‖ :=
      fun y hy ↦ hshellFar y hy.1
    have hint₀ := kochLammLatePiece_int (V := V) h x c hR hRT hS₀ball
    have habs : (∫ z : ℝ × V, H z
        ∂kochLammTailMeasure (V := V) R S₀) ≤ D := by
      simpa only [D, H] using
        (kochLammLatePiece_abs (V := V) h x c hR (Nat.cast_nonneg k) hRT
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
      hshellM hshellCover hD hpiece
  have hbound' : ∫ y in kochLammLateShell x R k, g y ∂volume ≤ s.card * D := by
    simpa only [hnormg] using hbound
  have hnorm_le : ‖kochLammLatePiece0 R f x (kochLammLateShell x R k)‖ ≤
      ∫ y in kochLammLateShell x R k, g y ∂volume := by
    calc
      ‖kochLammLatePiece0 R f x (kochLammLateShell x R k)‖ ≤
          ∫ z : ℝ × V, H z
            ∂kochLammTailMeasure (V := V) R (kochLammLateShell x R k) := by
        simpa only [kochLammLatePiece0, H] using
          norm_integral_le_integral_norm
            (fun z : ℝ × V ↦ kochLammTermKernel (R ^ 2) x z • f z)
      _ = ∫ y in kochLammLateShell x R k, g y ∂volume :=
        kochLammTail_integral_eq_integral (V := V) (R := R)
          (S := kochLammLateShell x R k) hInt.norm
  have hmain : ‖kochLammLatePiece0 R f x (kochLammLateShell x R k)‖ ≤
      s.card * D := hnorm_le.trans hbound'
  have hcardR : (s.card : ℝ) ≤
      (((5 * (k + 1)) ^ Module.finrank ℝ V : ℕ) : ℝ) := by
    exact_mod_cast hcard
  exact hmain.trans (by
    simpa only [D, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_right hcardR hD)

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end
