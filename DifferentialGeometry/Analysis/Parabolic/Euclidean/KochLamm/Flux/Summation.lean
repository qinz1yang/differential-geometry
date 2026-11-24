module

public import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Flux.AbsoluteBounds
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Flux.Series
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Late.Summation

@[expose] public section

section ShellBody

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
theorem kochLammFluxShell_norm {T R : ℝ} {A₂ Aₚ : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceOne T A₂ Aₚ f) (w x : V)
    (hR : 0 < R) (hRT : R ^ 2 ≤ T) (k : ℕ) (s : Finset V)
    (hcard : s.card ≤ (5 * (k + 1)) ^ Module.finrank ℝ V)
    (hcover : Metric.closedBall x (((k + 1 : ℕ) : ℝ) * R) ⊆
      ⋃ c ∈ s, Metric.ball c R) :
    ‖kochLammFluxPiece1 R w f x (kochLammLateShell x R k)‖ ≤
      (((5 * (k + 1)) ^ Module.finrank ℝ V : ℕ) : ℝ) *
        (‖w‖ * Real.exp (-(8 : ℝ)⁻¹ * (k : ℝ) ^ 2) *
          (kochLammFluxTailC V * (Aₚ : ℝ))) := by
  classical
  let H : ℝ × V → ℝ := fun z =>
    ‖kochLammFluxKernel (R ^ 2) w x z • f z‖
  let D : ℝ :=
    ‖w‖ * Real.exp (-(8 : ℝ)⁻¹ * (k : ℝ) ^ 2) *
      (kochLammFluxTailC V * (Aₚ : ℝ))
  have hc : 0 ≤ kochLammFluxTailC V := by
    unfold kochLammFluxTailC kochLammFluxHalfRoot
    exact Real.rpow_nonneg (kochLammFluxHalf_nonneg (V := V) one_pos) _
  have hD : 0 ≤ D := by
    dsimp only [D]
    exact mul_nonneg
      (mul_nonneg (norm_nonneg w) (Real.exp_pos _).le)
      (mul_nonneg hc (NNReal.coe_nonneg Aₚ))
  have hshellM : MeasurableSet (kochLammLateShell x R k) :=
    kochLammLateShell_mble (V := V) x R k
  have hshellCover : kochLammLateShell x R k ⊆ ⋃ c ∈ s, Metric.ball c R :=
    fun _ hy ↦ hcover (kochLammLateShell_sub (V := V) x R k hy)
  have hshellFar : ∀ y ∈ kochLammLateShell x R k,
      (k : ℝ) * R ≤ ‖x - y‖ :=
    kochLammLateShell_far (V := V) x R k
  have hInt : Integrable
      (fun z : ℝ × V ↦ kochLammFluxKernel (R ^ 2) w x z • f z)
      (kochLammTailMeasure (V := V) R (kochLammLateShell x R k)) :=
    (kochLammFluxCover_est (V := V) h w x hR (Nat.cast_nonneg k) hRT s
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
    have hint₀ := kochLammFluxPiece_int (V := V) h w x c hR hRT hS₀ball
    have habs : (∫ z : ℝ × V, H z
        ∂kochLammTailMeasure (V := V) R S₀) ≤ D := by
      simpa only [D, H] using
        (kochLammFluxPiece_abs (V := V) h w x c hR (Nat.cast_nonneg k) hRT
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
  have hnorm_le : ‖kochLammFluxPiece1 R w f x (kochLammLateShell x R k)‖ ≤
      ∫ y in kochLammLateShell x R k, g y ∂volume := by
    calc
      ‖kochLammFluxPiece1 R w f x (kochLammLateShell x R k)‖ ≤
          ∫ z : ℝ × V, H z
            ∂kochLammTailMeasure (V := V) R (kochLammLateShell x R k) := by
        simpa only [kochLammFluxPiece1, H] using
          norm_integral_le_integral_norm
            (fun z : ℝ × V ↦ kochLammFluxKernel (R ^ 2) w x z • f z)
      _ = ∫ y in kochLammLateShell x R k, g y ∂volume :=
        kochLammTail_integral_eq_integral (V := V) (R := R)
          (S := kochLammLateShell x R k) hInt.norm
  have hmain : ‖kochLammFluxPiece1 R w f x (kochLammLateShell x R k)‖ ≤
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
end ShellBody


noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

def kochLammFluxPotential {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : ℝ) (w : V) (f : ℝ × V → F) (x : V) : F :=
  ∫ z : ℝ × V, kochLammFluxKernel (R ^ 2) w x z • f z
    ∂kochLammTermMeasure (V := V) (R ^ 2)

variable {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem kochLammFluxSt_int {T R : ℝ} {A₂ Aₚ : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceOne T A₂ Aₚ f) (w x : V)
    (hR : 0 < R) (hRT : R ^ 2 ≤ T) (k : ℕ) (s : Finset V)
    (hcover : Metric.closedBall x (((k + 1 : ℕ) : ℝ) * R) ⊆
      ⋃ c ∈ s, Metric.ball c R) :
    IntegrableOn (fun z : ℝ × V ↦ kochLammFluxKernel (R ^ 2) w x z • f z)
      (kochLammLateStShell x R k) (kochLammTailMeasure (V := V) R Set.univ) := by
  rw [IntegrableOn, kochLammLateStShell, kochLammTail_restrict]
  exact (kochLammFluxCover_est (V := V) h w x hR (Nat.cast_nonneg k) hRT s
    (kochLammLateShell_mble (V := V) x R k)
    (fun _ hy ↦ hcover (kochLammLateShell_sub (V := V) x R k hy))
    (kochLammLateShell_far (V := V) x R k)).1

omit [CompleteSpace F] in
theorem kochLammFluxSt_abs {T R : ℝ} {A₂ Aₚ : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceOne T A₂ Aₚ f) (w x : V)
    (hR : 0 < R) (hRT : R ^ 2 ≤ T) (k : ℕ) (s : Finset V)
    (hcard : s.card ≤ (5 * (k + 1)) ^ Module.finrank ℝ V)
    (hcover : Metric.closedBall x (((k + 1 : ℕ) : ℝ) * R) ⊆
      ⋃ c ∈ s, Metric.ball c R) :
    (∫ z : ℝ × V in kochLammLateStShell x R k,
        ‖kochLammFluxKernel (R ^ 2) w x z • f z‖
        ∂kochLammTailMeasure (V := V) R Set.univ) ≤
      kochLammFluxWeight (Module.finrank ℝ V) k *
        (‖w‖ * (kochLammFluxTailC V * (Aₚ : ℝ))) := by
  rw [kochLammLateStShell, kochLammTail_restrict]
  have habs := kochLammFluxShell_abs (V := V) h w x hR hRT k s hcard hcover
  calc
    (∫ z : ℝ × V, ‖kochLammFluxKernel (R ^ 2) w x z • f z‖
        ∂kochLammTailMeasure (V := V) R (kochLammLateShell x R k)) ≤
        (((5 * (k + 1)) ^ Module.finrank ℝ V : ℕ) : ℝ) *
          (‖w‖ * Real.exp (-(8 : ℝ)⁻¹ * (k : ℝ) ^ 2) *
            (kochLammFluxTailC V * (Aₚ : ℝ))) := habs
    _ = kochLammFluxWeight (Module.finrank ℝ V) k *
        (‖w‖ * (kochLammFluxTailC V * (Aₚ : ℝ))) := by
      unfold kochLammFluxWeight
      push_cast
      ring

omit [CompleteSpace F] in
theorem kochLammFluxAbs_sum {T R : ℝ} {A₂ Aₚ : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceOne T A₂ Aₚ f) (w x : V)
    (hR : 0 < R) (hRT : R ^ 2 ≤ T) (s : ℕ → Finset V)
    (hcard : ∀ k, (s k).card ≤
      (5 * (k + 1)) ^ Module.finrank ℝ V)
    (hcover : ∀ k, Metric.closedBall x (((k + 1 : ℕ) : ℝ) * R) ⊆
      ⋃ c ∈ s k, Metric.ball c R) :
    Summable (fun k : ℕ ↦
      ∫ z : ℝ × V in kochLammLateStShell x R k,
        ‖kochLammFluxKernel (R ^ 2) w x z • f z‖
        ∂kochLammTailMeasure (V := V) R Set.univ) := by
  let C : ℝ := ‖w‖ * (kochLammFluxTailC V * (Aₚ : ℝ))
  exact Summable.of_nonneg_of_le
    (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun k ↦ by
      simpa only [C] using
        (kochLammFluxSt_abs (V := V) h w x hR hRT k (s k)
          (hcard k) (hcover k)))
    ((kochLammFluxWeight_sum (Module.finrank ℝ V)).mul_right C)

omit [CompleteSpace F] in
theorem kochLammFluxKernel_smul_integrable {T R : ℝ} {A₂ Aₚ : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceOne T A₂ Aₚ f) (w x : V)
    (hR : 0 < R) (hRT : R ^ 2 ≤ T) (s : ℕ → Finset V)
    (hcard : ∀ k, (s k).card ≤
      (5 * (k + 1)) ^ Module.finrank ℝ V)
    (hcover : ∀ k, Metric.closedBall x (((k + 1 : ℕ) : ℝ) * R) ⊆
      ⋃ c ∈ s k, Metric.ball c R) :
    Integrable (fun z : ℝ × V ↦ kochLammFluxKernel (R ^ 2) w x z • f z)
      (kochLammTermMeasure (V := V) (R ^ 2)) := by
  rw [kochLammTerm_eq_tail (V := V) R]
  have hU := integrableOn_iUnion_of_summable_integral_norm
    (fun k ↦ kochLammFluxSt_int (V := V) h w x hR hRT k (s k)
      (hcover k))
    (kochLammFluxAbs_sum (V := V) h w x hR hRT s hcard hcover)
  rw [kochLammLateSt_union (V := V) x hR] at hU
  simpa only [IntegrableOn, Measure.restrict_univ] using hU

omit [CompleteSpace F] in
theorem hasSum_klFluxPiece_klFluxPotential {T R : ℝ} {A₂ Aₚ : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceOne T A₂ Aₚ f) (w x : V)
    (hR : 0 < R) (hRT : R ^ 2 ≤ T) (s : ℕ → Finset V)
    (hcard : ∀ k, (s k).card ≤
      (5 * (k + 1)) ^ Module.finrank ℝ V)
    (hcover : ∀ k, Metric.closedBall x (((k + 1 : ℕ) : ℝ) * R) ⊆
      ⋃ c ∈ s k, Metric.ball c R) :
    HasSum (fun k : ℕ ↦
      kochLammFluxPiece1 R w f x (kochLammLateShell x R k))
      (kochLammFluxPotential R w f x) := by
  let μ := kochLammTailMeasure (V := V) R Set.univ
  let g : ℝ × V → F := fun z ↦ kochLammFluxKernel (R ^ 2) w x z • f z
  have hU : IntegrableOn g (⋃ k : ℕ, kochLammLateStShell x R k) μ := by
    rw [kochLammLateSt_union (V := V) x hR]
    simpa only [IntegrableOn, Measure.restrict_univ, μ, g,
      ← kochLammTerm_eq_tail (V := V) R] using
      (kochLammFluxKernel_smul_integrable (V := V) h w x hR hRT s hcard hcover)
  have hsum := hasSum_integral_iUnion
    (f := g) (μ := μ) (fun k ↦ kochLammLateSt_mble (V := V) x R k)
    (kochLammLateSt_disj (V := V) x hR) hU
  have hfun : (fun k : ℕ ↦ kochLammFluxPiece1 R w f x (kochLammLateShell x R k)) =
      fun k : ℕ ↦ ∫ z : ℝ × V in kochLammLateStShell x R k, g z ∂μ := by
    funext k
    simp only [kochLammFluxPiece1, g, μ, kochLammLateStShell]
    rw [kochLammTail_restrict]
  have hval : kochLammFluxPotential R w f x =
      ∫ z : ℝ × V in ⋃ k : ℕ, kochLammLateStShell x R k, g z ∂μ := by
    simp only [kochLammFluxPotential, g, μ]
    rw [kochLammLateSt_union (V := V) x hR, Measure.restrict_univ,
      kochLammTerm_eq_tail (V := V) R]
  rw [hfun, hval]
  exact hsum

omit [CompleteSpace F] in
theorem norm_klFluxPotential_le_of_shellCover {T R : ℝ} {A₂ Aₚ : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceOne T A₂ Aₚ f) (w x : V)
    (hR : 0 < R) (hRT : R ^ 2 ≤ T) (s : ℕ → Finset V)
    (hcard : ∀ k, (s k).card ≤
      (5 * (k + 1)) ^ Module.finrank ℝ V)
    (hcover : ∀ k, Metric.closedBall x (((k + 1 : ℕ) : ℝ) * R) ⊆
      ⋃ c ∈ s k, Metric.ball c R) :
    ‖kochLammFluxPotential R w f x‖ ≤
      kochLammFluxSeries (Module.finrank ℝ V) *
        (‖w‖ * (kochLammFluxTailC V * (Aₚ : ℝ))) := by
  let μ := kochLammTailMeasure (V := V) R Set.univ
  let g : ℝ × V → F := fun z ↦ kochLammFluxKernel (R ^ 2) w x z • f z
  let C : ℝ := ‖w‖ * (kochLammFluxTailC V * (Aₚ : ℝ))
  have hint : Integrable g μ := by
    simpa only [μ, g, ← kochLammTerm_eq_tail (V := V) R] using
      (kochLammFluxKernel_smul_integrable (V := V) h w x hR hRT s hcard hcover)
  have habs := kochLammFluxAbs_sum (V := V) h w x hR hRT s hcard hcover
  have hmaj := (kochLammFluxWeight_sum (Module.finrank ℝ V)).mul_right C
  have hdecomp := integral_iUnion
    (f := fun z ↦ ‖g z‖) (μ := μ)
    (fun k ↦ kochLammLateSt_mble (V := V) x R k)
    (kochLammLateSt_disj (V := V) x hR) hint.norm.integrableOn
  rw [kochLammLateSt_union (V := V) x hR, Measure.restrict_univ] at hdecomp
  calc
    ‖kochLammFluxPotential R w f x‖ = ‖∫ z, g z ∂μ‖ := by
      simp only [kochLammFluxPotential, g, μ]
      rw [kochLammTerm_eq_tail (V := V) R]
    _ ≤ ∫ z, ‖g z‖ ∂μ := norm_integral_le_integral_norm g
    _ = ∑' k : ℕ, ∫ z in kochLammLateStShell x R k, ‖g z‖ ∂μ := hdecomp
    _ ≤ ∑' k : ℕ, kochLammFluxWeight (Module.finrank ℝ V) k * C :=
      habs.tsum_le_tsum
        (fun k ↦ by
          simpa only [g, μ, C] using
            (kochLammFluxSt_abs (V := V) h w x hR hRT k (s k)
              (hcard k) (hcover k))) hmaj
    _ = kochLammFluxSeries (Module.finrank ℝ V) * C := by
      rw [tsum_mul_right]
      rfl

omit [CompleteSpace F] in
theorem norm_klFluxPotential_le {T R : ℝ} {A₂ Aₚ : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceOne T A₂ Aₚ f) (w x : V)
    (hR : 0 < R) (hRT : R ^ 2 ≤ T) :
    ‖kochLammFluxPotential R w f x‖ ≤
      kochLammFluxSeries (Module.finrank ℝ V) *
        (‖w‖ * (kochLammFluxTailC V * (Aₚ : ℝ))) := by
  classical
  choose s hcard hcover using
    fun k : ℕ ↦ exists_shell_cover (V := V) x hR k
  exact norm_klFluxPotential_le_of_shellCover (V := V) h w x hR hRT s hcard hcover

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end
