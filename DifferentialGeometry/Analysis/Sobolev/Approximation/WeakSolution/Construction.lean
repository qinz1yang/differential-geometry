import DifferentialGeometry.Analysis.Sobolev.Solutions.SmoothSequence

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open scoped ENNReal NNReal Convolution Pointwise BigOperators

namespace DifferentialGeometry.Analysis.Sobolev.BoundedSmoothSolutionSequence

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private lemma exists_abs_bound_of_continuous_compactSupport
    {h : E → ℝ} (h_cont : Continuous h) (h_cs : HasCompactSupport h) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E, |h x| ≤ M := by
  rcases h_cont.bounded_above_of_compact_support h_cs with ⟨M, hM⟩
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  exact (hM x).trans (le_max_left _ _)

omit [NeZero d] in
private lemma memLp_two_restrict_of_continuous_compactSupport
    {h : E → ℝ} (h_cont : Continuous h) (h_cs : HasCompactSupport h)
    (S : Set E) :
    MemLp h 2 (volume.restrict S) := by
  have hMemLp_volume : MemLp h 2 (volume : Measure E) :=
    h_cont.memLp_of_hasCompactSupport (μ := (volume : Measure E)) h_cs
  exact hMemLp_volume.restrict S

omit [NeZero d] in
private lemma exists_grad_component_bound
    {u : E → ℝ}
    (hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u) (hu_cs : HasCompactSupport u) :
    ∃ N : ℝ, 0 ≤ N ∧
      ∀ j : Fin d, ∀ x : E,
        |(fderiv ℝ u x) (EuclideanSpace.single j 1)| ≤ N := by
  classical
  have h_each : ∀ j : Fin d, ∃ N_j : ℝ, 0 ≤ N_j ∧
      ∀ x : E, |(fderiv ℝ u x) (EuclideanSpace.single j 1)| ≤ N_j := by
    intro j
    have h_cont : Continuous
        (fun x : E => (fderiv ℝ u x) (EuclideanSpace.single j 1)) :=
      (hu_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
    have h_cs : HasCompactSupport
        (fun x : E => (fderiv ℝ u x) (EuclideanSpace.single j 1)) :=
      hu_cs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)
    exact exists_abs_bound_of_continuous_compactSupport h_cont h_cs
  let N_fun : Fin d → ℝ := fun j => Classical.choose (h_each j)
  have hN_fun_nn : ∀ j, 0 ≤ N_fun j := fun j =>
    (Classical.choose_spec (h_each j)).1
  have hN_fun_le : ∀ j : Fin d, ∀ x : E,
      |(fderiv ℝ u x) (EuclideanSpace.single j 1)| ≤ N_fun j :=
    fun j => (Classical.choose_spec (h_each j)).2
  let N : ℝ := ∑ j : Fin d, N_fun j
  have hN_nn : 0 ≤ N := Finset.sum_nonneg (fun j _ => hN_fun_nn j)
  refine ⟨N, hN_nn, fun j x => ?_⟩
  have hsingle : N_fun j ≤ N := by
    refine Finset.single_le_sum (f := N_fun) (s := Finset.univ) ?_
      (Finset.mem_univ j)
    intro k _
    exact hN_fun_nn k
  exact (hN_fun_le j x).trans hsingle

theorem exists_const
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u f : E → ℝ}
    (h_sws : B.IsSmoothWeakSolution u f)
    (hu_cs : HasCompactSupport u)
    (hf_cont : Continuous f)
    (hf_cs : HasCompactSupport f) :
    ∃ S : BoundedSmoothSolutionSequence B,
      S.uSeq = (fun _ => u) ∧ S.fSeq = (fun _ => f) := by
  classical
  have hu_smooth := h_sws.1
  obtain ⟨M_u, hM_u_nn, hM_u_le⟩ :=
    exists_abs_bound_of_continuous_compactSupport
      (h_cont := hu_smooth.continuous) (h_cs := hu_cs)
  obtain ⟨N_grad, hN_grad_nn, hN_grad_le⟩ :=
    exists_grad_component_bound (u := u) hu_smooth hu_cs
  obtain ⟨M_f, hM_f_nn, hM_f_le⟩ :=
    exists_abs_bound_of_continuous_compactSupport
      (h_cont := hf_cont) (h_cs := hf_cs)
  set D : ℝ := M_u ^ 2 + (Fintype.card (Fin d) : ℝ) * N_grad ^ 2 + M_f ^ 2
    with hD_def
  have hD_nn : 0 ≤ D := by
    refine add_nonneg (add_nonneg (sq_nonneg _) ?_) (sq_nonneg _)
    exact mul_nonneg (by exact_mod_cast Nat.zero_le _) (sq_nonneg _)
  have hu_cont : Continuous u := hu_smooth.continuous
  have h_grad_cont : ∀ j : Fin d, Continuous
      (fun x : E => (fderiv ℝ u x) (EuclideanSpace.single j 1)) := by
    intro j
    exact (hu_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hu_grad_cs : ∀ j : Fin d, HasCompactSupport
      (fun x : E => (fderiv ℝ u x) (EuclideanSpace.single j 1)) := by
    intro j
    exact hu_cs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)
  refine ⟨{
    uSeq := fun _ => u
    fSeq := fun _ => f
    u_seq_smooth := fun _ => hu_smooth
    is_smooth_weak_solution := fun _ => h_sws
    f_seq_l2_local := fun _ {S} _hS_cc =>
      memLp_two_restrict_of_continuous_compactSupport hf_cont hf_cs S
    u_seq_l2_local := fun _ {S} _hS_cc =>
      memLp_two_restrict_of_continuous_compactSupport hu_cont hu_cs S
    grad_seq_l2_local := fun _ {S} _hS_cc j =>
      memLp_two_restrict_of_continuous_compactSupport
        (h_grad_cont j) (hu_grad_cs j) S
    dataBound := D
    data_bound_nn := hD_nn
    data_integrated_bound := ?_
  }, rfl, rfl⟩
  · intro Ω' hΩ'_open hΩ'_cc
    let μ : Measure E := volume
    have h_volume_lt_top : volume Ω' < ⊤ :=
      lt_of_le_of_lt (measure_mono subset_closure) hΩ'_cc.measure_lt_top
    set V : ℝ := (μ Ω').toReal with hV_def
    have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
    have : IsFiniteMeasure (μ.restrict Ω') := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact h_volume_lt_top
    have h_const_int : ∀ c : ℝ,
        ∫ _x in Ω', c ∂μ = c * V := by
      intro c
      rw [setIntegral_const, smul_eq_mul, mul_comm, hV_def]
      rfl
    refine ⟨V, hV_nn, fun _ => ?_⟩
    have h_sq_pt : ∀ (g : E → ℝ), ∀ C : ℝ, (∀ x : E, |g x| ≤ C) →
        ∀ y : E, (g y) ^ 2 ≤ C ^ 2 := by
      intro g C hC y
      rw [show (g y) ^ 2 = |g y| ^ 2 from (sq_abs _).symm]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC y) 2
    have h_sq_int : ∀ (g : E → ℝ), Continuous g → ∀ C : ℝ, (∀ x : E, |g x| ≤ C) →
        Integrable (fun y : E => (g y) ^ 2) (μ.restrict Ω') := by
      intro g hg_cont C hC
      have h_cont_sq : Continuous (fun y : E => (g y) ^ 2) := hg_cont.pow 2
      refine MemLp.integrable (le_refl 1) ?_
      refine MemLp.of_bound h_cont_sq.aestronglyMeasurable (C ^ 2) ?_
      rw [ae_restrict_iff' hΩ'_open.measurableSet]
      exact Filter.Eventually.of_forall fun y _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact h_sq_pt g C hC y
    have h_sq_le : ∀ (g : E → ℝ), Continuous g → ∀ C : ℝ, (∀ x : E, |g x| ≤ C) →
        ∫ y in Ω', (g y) ^ 2 ∂μ ≤ C ^ 2 * V := by
      intro g hg_cont C hC
      have h_le_int := integral_mono_ae (h_sq_int g hg_cont C hC) (integrable_const (C ^ 2))
        (Filter.Eventually.of_forall (h_sq_pt g C hC))
      rwa [h_const_int (C ^ 2)] at h_le_int
    have h_grad_sum_int :
        ∫ y in Ω', ∑ j : Fin d,
            ((fderiv ℝ u y) (EuclideanSpace.single j 1)) ^ 2
          ∂μ ≤
          (Fintype.card (Fin d) : ℝ) * N_grad ^ 2 * V := by
      have h_sum_swap :
          ∫ y in Ω', ∑ j : Fin d,
              ((fderiv ℝ u y) (EuclideanSpace.single j 1)) ^ 2
            ∂μ =
          ∑ j : Fin d, ∫ y in Ω',
              ((fderiv ℝ u y) (EuclideanSpace.single j 1)) ^ 2
            ∂μ := by
        refine integral_finsetSum (μ := μ.restrict Ω') Finset.univ ?_
        intro j _
        exact h_sq_int (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1))
          (h_grad_cont j) N_grad (hN_grad_le j)
      rw [h_sum_swap]
      have h_const_sum :
          ∑ _j : Fin d, N_grad ^ 2 * V =
            (Fintype.card (Fin d) : ℝ) * N_grad ^ 2 * V := by
        rw [Finset.sum_const, Finset.card_univ]
        ring
      rw [← h_const_sum]
      exact Finset.sum_le_sum (fun j _ =>
        h_sq_le (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1))
          (h_grad_cont j) N_grad (hN_grad_le j))
    have h_combine_eq :
        (Fintype.card (Fin d) : ℝ) * N_grad ^ 2 * V + M_u ^ 2 * V + M_f ^ 2 * V =
          V * D := by
      rw [hD_def]; ring
    rw [← h_combine_eq]
    exact add_le_add (add_le_add h_grad_sum_int (h_sq_le u hu_cont M_u hM_u_le))
      (h_sq_le f hf_cont M_f hM_f_le)

end DifferentialGeometry.Analysis.Sobolev.BoundedSmoothSolutionSequence
