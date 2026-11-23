module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.ScalarHeat.MildSolution
public import DifferentialGeometry.Analysis.ODE.Gronwall.Integral

@[expose] public section

section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace QuasiLinear

open DifferentialGeometry.Analysis.ODE

theorem mild_solution_norm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : BoundedC0Semigroup X) (u₀ : X)
    {N : X → X} {L : ℝ≥0} (hN : LipschitzWith L N)
    {T : ℝ} (hT : 0 ≤ T) {u : ℝ → X}
    (hu_cont : ContinuousOn u (Set.Icc 0 T))
    (hu_eq : ∀ t ∈ Set.Icc (0 : ℝ) T,
      u t = S t u₀ + ∫ s in (0 : ℝ)..t, S (t - s) (N (u s))) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖u t‖ ≤ (‖u₀‖ + ‖N 0‖ * t) * Real.exp ((L : ℝ) * t) := by
  set f : ℝ → ℝ := fun t => ‖u t‖ with hf_def
  have hf_cont : ContinuousOn f (Set.Icc 0 T) := hu_cont.norm
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := L.coe_nonneg
  have hN0_nn : (0 : ℝ) ≤ ‖N 0‖ := norm_nonneg _
  have hN_bound : ∀ x : X, ‖N x‖ ≤ (L : ℝ) * ‖x‖ + ‖N 0‖ := by
    intro x
    have h_dist := hN.dist_le_mul x 0
    have h_norm : ‖N x - N 0‖ ≤ (L : ℝ) * ‖x‖ := by
      rw [dist_eq_norm, dist_zero_right] at h_dist
      exact h_dist
    calc
      ‖N x‖ = ‖(N x - N 0) + N 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖N x - N 0‖ + ‖N 0‖ := norm_add_le _ _
      _ ≤ (L : ℝ) * ‖x‖ + ‖N 0‖ := add_le_add h_norm le_rfl
  have hf_int :
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        f t ≤ ‖u₀‖ + ‖N 0‖ * t + (L : ℝ) * ∫ τ in (0 : ℝ)..t, f τ := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hIcc_sub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
      Set.Icc_subset_Icc le_rfl ht.2
    have hf_cont_t : ContinuousOn f (Set.Icc 0 t) := hf_cont.mono hIcc_sub
    have hf_ii : IntervalIntegrable f volume 0 t :=
      hf_cont_t.intervalIntegrable_of_Icc ht0
    have hg_ii : IntervalIntegrable (fun τ : ℝ => (L : ℝ) * f τ + ‖N 0‖)
        volume 0 t :=
      (hf_ii.const_mul (L : ℝ)).add intervalIntegrable_const
    have h_ptw : ∀ τ ∈ Set.Ioc (0 : ℝ) t,
        ‖S (t - τ) (N (u τ))‖ ≤ (L : ℝ) * f τ + ‖N 0‖ := by
      intro τ hτ
      have hsub : 0 ≤ t - τ := sub_nonneg.mpr hτ.2
      refine (S.norm_apply_le hsub (N (u τ))).trans ?_
      rw [hf_def]
      exact hN_bound (u τ)
    have h_int_le :
        ‖∫ τ in (0 : ℝ)..t, S (t - τ) (N (u τ))‖ ≤
          ∫ τ in (0 : ℝ)..t, ((L : ℝ) * f τ + ‖N 0‖) :=
      intervalIntegral.norm_integral_le_of_norm_le ht0
        (Filter.Eventually.of_forall h_ptw) hg_ii
    have h_int_split :
        ∫ τ in (0 : ℝ)..t, ((L : ℝ) * f τ + ‖N 0‖) =
          (L : ℝ) * (∫ τ in (0 : ℝ)..t, f τ) + ‖N 0‖ * t := by
      rw [intervalIntegral.integral_add (hf_ii.const_mul (L : ℝ))
        intervalIntegrable_const,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const]
      simp only [smul_eq_mul, sub_zero]
      rw [mul_comm t]
    calc
      f t ≤ ‖S t u₀‖ +
            ‖∫ τ in (0 : ℝ)..t, S (t - τ) (N (u τ))‖ := by
            rw [hf_def]
            change ‖u t‖ ≤ _
            rw [hu_eq t ht]
            exact norm_add_le _ _
      _ ≤ ‖u₀‖ + ∫ τ in (0 : ℝ)..t, ((L : ℝ) * f τ + ‖N 0‖) :=
            add_le_add (S.norm_apply_le ht0 u₀) h_int_le
      _ = ‖u₀‖ + ‖N 0‖ * t + (L : ℝ) * ∫ τ in (0 : ℝ)..t, f τ := by
            rw [h_int_split]
            abel
  intro t ht
  exact integral_gronwall_le_affine hT hN0_nn hL_nn hf_cont hf_int t ht

end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry

end

end

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff BigOperators NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace QuasiLinear
namespace EnergyEstimates

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Hs
open DifferentialGeometry.Analysis.Laplacian.Spectral
open DifferentialGeometry.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem mild_solution_norm_le
    {g : SmoothRiemannianMetric I M} {σ : ℝ} (u₀ : ScalarHs (I := I) (M := M) g σ)
    {N : ScalarHs (I := I) (M := M) g σ → ScalarHs (I := I) (M := M) g σ}
    {L : NNReal} (hN : LipschitzWith L N)
    {T : ℝ} (hT : 0 ≤ T) {u : ℝ → ScalarHs (I := I) (M := M) g σ}
    (hu_cont : ContinuousOn u (Set.Icc 0 T))
    (hu_eq : ∀ t ∈ Set.Icc (0 : ℝ) T,
      u t = heatSemigroupHsExt (I := I) (M := M) g σ t u₀ +
        ∫ τ in (0 : ℝ)..t,
          heatSemigroupHsExt (I := I) (M := M) g σ (t - τ) (N (u τ))) :
    ∀ t ∈ Set.Icc (0:ℝ) T,
      ‖u t‖ ≤ (‖u₀‖ + ‖N 0‖ * t) * Real.exp ((L : ℝ) * t) := by
  refine DifferentialGeometry.Analysis.Parabolic.QuasiLinear.mild_solution_norm_le
    (S := scalarHsBoundedC0Semigroup (I := I) (M := M) g σ)
    (u₀ := u₀) (N := N) (L := L) hN hT (u := u) hu_cont ?_
  intro t ht
  simpa only [scalarHsBoundedC0Semigroup_apply] using hu_eq t ht

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem scalar_quasilinear_local_existence_with_norm_bound
    (g : SmoothRiemannianMetric I M) (σ : ℝ)
    (u₀ : ScalarHs (I := I) (M := M) g σ)
    {N : ScalarHs (I := I) (M := M) g σ → ScalarHs (I := I) (M := M) g σ}
    {L : ℝ≥0} (hN : LipschitzWith L N) :
    ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → ScalarHs (I := I) (M := M) g σ,
      ContinuousOn u (Set.Icc 0 T) ∧
      u 0 = u₀ ∧
      (∀ t ∈ Set.Icc (0:ℝ) T,
        u t = heatSemigroupHsExt (I := I) (M := M) g σ t u₀ +
          ∫ τ in (0:ℝ)..t,
            heatSemigroupHsExt (I := I) (M := M) g σ (t - τ) (N (u τ))) ∧
      (∀ t ∈ Set.Icc (0:ℝ) T,
        ‖u t‖ ≤ (‖u₀‖ + ‖N 0‖ * t) * Real.exp ((L : ℝ) * t)) := by
  obtain ⟨T, hT_pos, u, hu_cont, hu_zero, hu_eq⟩ :=
    scalar_quasilinear_local_existence (I := I) (M := M) g σ u₀ hN
  refine ⟨T, hT_pos, u, hu_cont, hu_zero, hu_eq, ?_⟩
  exact mild_solution_norm_le (I := I) (M := M) (g := g) (σ := σ) u₀ hN
    hT_pos.le hu_cont hu_eq

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem scalar_quasilinear_local_existence_with_norm_bound_Hk
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (u₀ : HkScalar (I := I) (M := M) g k)
    {N : HkScalar (I := I) (M := M) g k → HkScalar (I := I) (M := M) g k}
    {L : ℝ≥0} (hN : LipschitzWith L N) :
    ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → HkScalar (I := I) (M := M) g k,
      ContinuousOn u (Set.Icc 0 T) ∧
      u 0 = u₀ ∧
      (∀ t ∈ Set.Icc (0:ℝ) T,
        u t = heatSemigroupHsExt (I := I) (M := M) g (k : ℝ) t u₀ +
          ∫ τ in (0:ℝ)..t,
            heatSemigroupHsExt (I := I) (M := M) g (k : ℝ) (t - τ) (N (u τ))) ∧
      (∀ t ∈ Set.Icc (0:ℝ) T,
        ‖u t‖ ≤ (‖u₀‖ + ‖N 0‖ * t) * Real.exp ((L : ℝ) * t)) :=
  scalar_quasilinear_local_existence_with_norm_bound (I := I) (M := M) g
    (k : ℝ) u₀ hN

end EnergyEstimates
end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry

end
