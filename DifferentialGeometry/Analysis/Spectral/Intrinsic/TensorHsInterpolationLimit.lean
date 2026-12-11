module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.CompactResolvent
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Basic.FractionalPower
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Interpolation
public import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.Spectral.Plancherel
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.TensorHsInterpolationLimit.Defs

@[expose] public section


noncomputable section

open Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral


namespace Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial
open DifferentialGeometry.Analysis.Spectral

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompleteSpace E] in
lemma mem_eigenFinset (g : SmoothRiemannianMetric I M) (r s n : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    i ∈ TensorHsInterpolationLimit.eigenFinset (I := I) (M := M) g r s n ↔
      1 + TensorEigenIdx.lambda (I := I) (M := M) i < (n : ℝ) + 1 := by
  unfold TensorHsInterpolationLimit.eigenFinset
  rw [Set.Finite.mem_toFinset]
  rfl

omit [CompleteSpace E] in
lemma eigenFinset_mono (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    Monotone (TensorHsInterpolationLimit.eigenFinset (I := I) (M := M) g r s) := by
  intro m n hmn i hi
  rw [mem_eigenFinset] at hi ⊢
  have hcast : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    linarith
  exact hi.trans_le hcast

omit [CompleteSpace E] in
lemma eigenFinset_exhaust (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ∃ n : ℕ, i ∈ TensorHsInterpolationLimit.eigenFinset (I := I) (M := M) g r s n := by
  obtain ⟨n, hn⟩ :=
    exists_nat_gt (1 + TensorEigenIdx.lambda (I := I) (M := M) i)
  refine ⟨n, ?_⟩
  rw [mem_eigenFinset]
  linarith

omit [CompleteSpace E] in
lemma eigenFinset_tendsto (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    Tendsto (TensorHsInterpolationLimit.eigenFinset (I := I) (M := M) g r s) atTop atTop :=
  tendsto_atTop_finset_of_monotone
    (eigenFinset_mono (I := I) (M := M) g r s)
    (eigenFinset_exhaust (I := I) (M := M) g r s)

namespace TensorHs

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
lemma _root_.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.TensorHs.coeff_tendsto_zero_of_norm_tendsto_zero {σ : ℝ}
    (d : ℕ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (hd : Tendsto (fun n => ‖d n‖) atTop (𝓝 0))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    Tendsto (fun n => (d n).coeff i) atTop (𝓝 0) := by
  have hbd : ∀ n, |(d n).coeff i| ≤
      (Real.sqrt (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ))⁻¹ * ‖d n‖ := by
    intro n
    have hwpos : 0 < Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ :=
      Tensor.SobolevScale.tensorSobolevWeight_pos (I := I) (M := M) i σ
    have hsqrtpos : 0 < Real.sqrt (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ) :=
      Real.sqrt_pos.mpr hwpos
    have hterm : Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ * ((d n).coeff i) ^ 2 ≤
        ‖d n‖ ^ 2 := DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.tensorHsWeightMulCoeffSqLeNormSq (I := I) (M := M) (d n) i
    have hsq : ((d n).coeff i) ^ 2 ≤
        ((Real.sqrt (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ))⁻¹ * ‖d n‖) ^ 2 := by
      have hsqrt_sq :
          Real.sqrt (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ) ^ 2 =
            Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ :=
        Tensor.SobolevScale.sq_sqrt_tensorSobolevWeight (I := I) (M := M) i σ
      rw [mul_pow, inv_pow, hsqrt_sq, inv_mul_eq_div, le_div_iff₀ hwpos, mul_comm]
      exact hterm
    have hrhs_nonneg :
        0 ≤ (Real.sqrt (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ))⁻¹ * ‖d n‖ :=
      mul_nonneg (le_of_lt (inv_pos.mpr hsqrtpos)) (norm_nonneg (d n))
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hrhs_nonneg] at h
  have hupper :
      Tendsto (fun n => (Real.sqrt (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ))⁻¹ *
        ‖d n‖) atTop (𝓝 0) := by
    have := hd.const_mul
      (Real.sqrt (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ))⁻¹
    simpa using this
  have habs : Tendsto (fun n => |(d n).coeff i|) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => abs_nonneg _) hbd hupper
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr habs

end TensorHs

omit [CompleteSpace E] in
theorem tendsto_of_coeff
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ' σ'' : ℝ}
    (hσ'σ'' : σ' < σ'')
    (d : ℕ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ'')
    {C : ℝ} (hC : 0 ≤ C) (hCbd : ∀ n, ‖d n‖ ≤ C)
    (hcoeff0 : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      Tendsto (fun n => (d n).coeff i) atTop (𝓝 0)) :
    Tendsto (fun n =>
      ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        hσ'σ''.le (d n)‖) atTop (𝓝 0) := by
  classical
  set ι := TensorEigenIdx (I := I) (M := M) g r s
  have hnormsq : ∀ n,
      ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          hσ'σ''.le (d n)‖ ^ 2 =
        ∑' i : ι, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ' *
          ((d n).coeff i) ^ 2 := by
    intro n
    have h := Tensor.SobolevScale.TensorHs.norm_sq_eq_tsum (I := I) (M := M)
      (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        hσ'σ''.le (d n))
    rwa [Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff] at h
  have hsumm' : ∀ n, Summable (fun i : ι =>
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ' * ((d n).coeff i) ^ 2) :=
    fun n => Tensor.SobolevScale.TensorHs.weighted_summable_of_le (I := I) (M := M) hσ'σ''.le (d n)
  have hmass'' : ∀ n,
      ∑' i : ι, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ'' * ((d n).coeff i) ^ 2
        = ‖d n‖ ^ 2 :=
    fun n => (Tensor.SobolevScale.TensorHs.norm_sq_eq_tsum (I := I) (M := M) (d n)).symm
  suffices hsq : Tendsto (fun n =>
      ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        hσ'σ''.le (d n)‖ ^ 2) atTop (𝓝 0) by
    have hnn : ∀ n,
        0 ≤ ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          hσ'σ''.le (d n)‖ := fun n => norm_nonneg _
    have hsqrt :
        Tendsto (fun n => Real.sqrt
          (‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
            hσ'σ''.le (d n)‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr (fun n => ?_)
    rw [Real.sqrt_sq (hnn n)]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hexp : σ' - σ'' < 0 := sub_neg.mpr hσ'σ''
  obtain ⟨Λ, hΛgt1, hΛtail⟩ :
      ∃ Λ : ℝ, 1 < Λ ∧ Λ ^ (σ' - σ'') * C ^ 2 < ε / 2 := by
    set δ : ℝ := (ε / 2) / (C ^ 2 + 1) with hδ_def
    have hdenom : (0 : ℝ) < C ^ 2 + 1 :=
      add_pos_of_nonneg_of_pos (sq_nonneg C) zero_lt_one
    have hδ_pos : 0 < δ := div_pos (half_pos hε) hdenom
    have htend : Tendsto (fun x : ℝ => x ^ (σ' - σ'')) atTop (𝓝 0) := by
      have h := tendsto_rpow_neg_atTop (y := σ'' - σ') (sub_pos.mpr hσ'σ'')
      rwa [neg_sub] at h
    have hev : ∀ᶠ x : ℝ in atTop, x ^ (σ' - σ'') < δ :=
      htend.eventually_lt_const hδ_pos
    obtain ⟨Λ, hΛ1, hΛδ⟩ := ((eventually_gt_atTop 1).and hev).exists
    refine ⟨Λ, hΛ1, ?_⟩
    have hCsq_nn : 0 ≤ C ^ 2 := sq_nonneg C
    have h1 : Λ ^ (σ' - σ'') * C ^ 2 ≤ δ * C ^ 2 :=
      mul_le_mul_of_nonneg_right hΛδ.le hCsq_nn
    have h2 : δ * C ^ 2 < ε / 2 := by
      calc
        δ * C ^ 2 < δ * (C ^ 2 + 1) :=
          mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) hδ_pos
        _ = ε / 2 := by rw [hδ_def, div_mul_cancel₀ _ (ne_of_gt hdenom)]
    exact lt_of_le_of_lt h1 h2
  have hΛnn : 0 ≤ Λ := zero_le_one.trans hΛgt1.le
  set F : Finset ι :=
    (TensorHsInterpolationLimit.tensorEigenIdx_one_add_lambda_lt_finite (I := I) (M := M) g r s Λ).toFinset
    with hF_def
  have hmemF : ∀ i : ι, i ∈ F ↔
      1 + TensorEigenIdx.lambda (I := I) (M := M) i < Λ := by
    intro i; rw [hF_def, Set.Finite.mem_toFinset]; rfl
  have hcompl_bd : ∀ (n : ℕ) (i : ι), i ∉ F →
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ' * ((d n).coeff i) ^ 2 ≤
        Λ ^ (σ' - σ'') *
          (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ'' * ((d n).coeff i) ^ 2) := by
    intro n i hi
    have hΛle : Λ ≤ 1 + TensorEigenIdx.lambda (I := I) (M := M) i := by
      by_contra hcon
      exact hi ((hmemF i).2 (lt_of_not_ge hcon))
    have hsplit : Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ' =
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (σ' - σ'') *
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ'' := by
      rw [← Tensor.SobolevScale.TensorHs.tensorSobolevWeight_add (I := I) (M := M), sub_add_cancel]
    have hratio : Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (σ' - σ'') ≤
        Λ ^ (σ' - σ'') := by
      unfold Tensor.SobolevScale.tensorSobolevWeight
      exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hΛgt1) hΛle hexp.le
    have hw''_nn : 0 ≤ Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ'' :=
      Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) i σ''
    have hcoeff_nn : 0 ≤ ((d n).coeff i) ^ 2 := sq_nonneg _
    calc
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ' * ((d n).coeff i) ^ 2
          = Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (σ' - σ'') *
              (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ'' * ((d n).coeff i) ^ 2) := by
            rw [hsplit, mul_assoc]
      _ ≤ Λ ^ (σ' - σ'') *
              (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ'' * ((d n).coeff i) ^ 2) :=
            mul_le_mul_of_nonneg_right hratio (mul_nonneg hw''_nn hcoeff_nn)
  have htail : ∀ n,
      ∑' i : { i : ι // i ∉ F },
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) (i : ι) σ' * ((d n).coeff i) ^ 2 ≤
        Λ ^ (σ' - σ'') * C ^ 2 := by
    intro n
    have hsub_summ' : Summable (fun i : { i : ι // i ∉ F } =>
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) (i : ι) σ' * ((d n).coeff i) ^ 2) :=
      (hsumm' n).subtype _
    have hsub_summ'' : Summable (fun i : { i : ι // i ∉ F } =>
        Λ ^ (σ' - σ'') *
          (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) (i : ι) σ'' * ((d n).coeff i) ^ 2)) :=
      ((d n).weighted_summable.subtype _).mul_left _
    calc
      ∑' i : { i : ι // i ∉ F },
            Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) (i : ι) σ' * ((d n).coeff i) ^ 2
          ≤ ∑' i : { i : ι // i ∉ F },
              Λ ^ (σ' - σ'') *
                (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) (i : ι) σ'' *
                  ((d n).coeff i) ^ 2) :=
            hsub_summ'.tsum_le_tsum
              (fun i => hcompl_bd n i.1 i.2) hsub_summ''
      _ = Λ ^ (σ' - σ'') *
            ∑' i : { i : ι // i ∉ F },
              Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) (i : ι) σ'' * ((d n).coeff i) ^ 2 :=
            (tsum_mul_left)
      _ ≤ Λ ^ (σ' - σ'') *
            ∑' i : ι, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ'' *
              ((d n).coeff i) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hΛnn _)
            refine ((d n).weighted_summable.subtype _).tsum_le_tsum_of_inj
              Subtype.val Subtype.val_injective (fun i _ => ?_) (fun i => le_refl _)
              (d n).weighted_summable
            have hw : 0 ≤ Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ'' :=
              Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) i σ''
            exact mul_nonneg hw (sq_nonneg _)
      _ ≤ Λ ^ (σ' - σ'') * C ^ 2 := by
            rw [hmass'' n]
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hΛnn _)
            simpa only [pow_two] using
              mul_le_mul (hCbd n) (hCbd n) (norm_nonneg _) hC
  have hfin0 : Tendsto (fun n =>
      ∑ i ∈ F, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ' * ((d n).coeff i) ^ 2)
      atTop (𝓝 0) := by
    have h := tendsto_finsetSum (s := F)
      (f := fun i n => Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ' * ((d n).coeff i) ^ 2)
      (a := fun _ : ι => (0 : ℝ))
      (fun i _ => by
        have hc : Tendsto (fun n => ((d n).coeff i) ^ 2) atTop (𝓝 (0 ^ 2)) :=
          (hcoeff0 i).pow 2
        rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at hc
        have := hc.const_mul (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ')
        simpa only [mul_zero] using this)
    simpa only [Finset.sum_const_zero] using h
  rw [Metric.tendsto_atTop] at hfin0
  obtain ⟨N, hN⟩ := hfin0 (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hsplit_sum :
      ∑' i : ι, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ' * ((d n).coeff i) ^ 2 =
        (∑ i ∈ F, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ' * ((d n).coeff i) ^ 2) +
          ∑' i : { i : ι // i ∉ F },
            Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) (i : ι) σ' * ((d n).coeff i) ^ 2 :=
    ((hsumm' n).sum_add_tsum_subtype_compl F).symm
  have hfin_lt : ∑ i ∈ F,
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ' * ((d n).coeff i) ^ 2 < ε / 2 := by
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero] at hd
    calc ∑ i ∈ F, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ' * ((d n).coeff i) ^ 2
        ≤ |∑ i ∈ F, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ' * ((d n).coeff i) ^ 2| :=
          le_abs_self _
      _ < ε / 2 := hd
  have htail_lt : ∑' i : { i : ι // i ∉ F },
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) (i : ι) σ' * ((d n).coeff i) ^ 2 < ε / 2 :=
    lt_of_le_of_lt (htail n) hΛtail
  have hbound : ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
      hσ'σ''.le (d n)‖ ^ 2 < ε := by
    rw [hnormsq n, hsplit_sum]
    exact (add_lt_add hfin_lt htail_lt).trans_eq (add_halves ε)
  rw [Real.dist_eq, sub_zero]
  have hnn : 0 ≤ ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
      hσ'σ''.le (d n)‖ ^ 2 := sq_nonneg _
  rwa [abs_of_nonneg hnn]

omit [CompleteSpace E] in
theorem cont_of_coeff
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ' σ'' : ℝ}
    (hσ'σ'' : σ' < σ'') (W : X → Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ'')
    {C : ℝ} (hC : 0 ≤ C) (hCbd : ∀ x, ‖W x‖ ≤ C)
    (hcoeff : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      Continuous (fun x => (W x).coeff i)) :
    Continuous (fun x =>
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        hσ'σ''.le (W x)) := by
  rw [continuous_iff_seqContinuous]
  intro x x₀ hx
  let d : ℕ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ'' :=
    fun n => W (x n) - W x₀
  have hd_bound (n : ℕ) : ‖d n‖ ≤ 2 * C := by
    calc
      ‖d n‖ = ‖W (x n) - W x₀‖ := rfl
      _ ≤ ‖W (x n)‖ + ‖W x₀‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hCbd _) (hCbd _)
      _ = 2 * C := by ring
  have hd_coeff (i : TensorEigenIdx (I := I) (M := M) g r s) :
      Tendsto (fun n => (d n).coeff i) atTop (𝓝 0) := by
    have hi := ((hcoeff i).tendsto x₀).comp hx
    have hi' : Tendsto (fun n => (W (x n)).coeff i - (W x₀).coeff i)
        atTop (𝓝 0) := tendsto_sub_nhds_zero_iff.mpr hi
    simpa only [d, sub_eq_add_neg, Tensor.SobolevScale.TensorHs.add_coeff, Tensor.SobolevScale.TensorHs.neg_coeff,
      Pi.add_apply, Pi.neg_apply] using hi'
  have hnorm := tendsto_of_coeff (I := I) (M := M) hσ'σ'' d
    (mul_nonneg (by norm_num) hC) hd_bound hd_coeff
  have hzero : Tendsto (fun n =>
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        hσ'σ''.le (d n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hsub : Tendsto (fun n =>
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          hσ'σ''.le (W (x n)) -
        Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          hσ'σ''.le (W x₀)) atTop (𝓝 0) := by
    refine hzero.congr' (Eventually.of_forall fun n => ?_)
    simp only [d, map_sub]
  exact tendsto_sub_nhds_zero_iff.mp hsub

omit [CompleteSpace E] in
theorem tensorHs_norm_tendsto_zero_of_low_tendsto_of_uniform
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ σ' σ'' : ℝ}
    (hσσ' : σ ≤ σ') (hσ'σ'' : σ' < σ'')
    (d : ℕ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ'')
    {C : ℝ} (hC : 0 ≤ C) (hCbd : ∀ n, ‖d n‖ ≤ C)
    (hlow : Tendsto (fun n =>
      ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (hσσ'.trans hσ'σ''.le) (d n)‖) atTop (𝓝 0)) :
    Tendsto (fun n =>
      ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        hσ'σ''.le (d n)‖) atTop (𝓝 0) := by
  classical
  let w : TensorEigenIdx (I := I) (M := M) g r s → ℝ :=
    fun i => 1 + TensorEigenIdx.lambda (I := I) (M := M) i
  have hw : ∀ i, 1 ≤ w i := fun i => Tensor.SobolevScale.one_le_one_add_lambda (I := I) (M := M) i
  have hfin : ∀ Λ : ℝ, {i : TensorEigenIdx (I := I) (M := M) g r s | w i < Λ}.Finite :=
    fun Λ => TensorHsInterpolationLimit.tensorEigenIdx_one_add_lambda_lt_finite (I := I) (M := M) g r s Λ
  have hsumm : ∀ n, Summable (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
      w i ^ σ'' * ((d n).coeff i) ^ 2) := by
    intro n
    simpa only [w, Tensor.SobolevScale.tensorSobolevWeight] using (d n).weighted_summable
  have hmass : ∀ n, ∑' i : TensorEigenIdx (I := I) (M := M) g r s,
      w i ^ σ'' * ((d n).coeff i) ^ 2 ≤ C ^ 2 := by
    intro n
    have h := (Tensor.SobolevScale.TensorHs.norm_sq_eq_tsum (I := I) (M := M) (d n)).symm
    have h' : ∑' i : TensorEigenIdx (I := I) (M := M) g r s,
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ'' * ((d n).coeff i) ^ 2 ≤ C ^ 2 := by
      rw [h]
      nlinarith [hC, hCbd n, norm_nonneg (d n)]
    simpa only [w, Tensor.SobolevScale.tensorSobolevWeight] using h'
  have hsumm_σ : ∀ n, Summable (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
      w i ^ σ * ((d n).coeff i) ^ 2) :=
    fun n => summable_weighted_sq_of_le hw (hσσ'.trans hσ'σ''.le) _ (hsumm n)
  have hlow' : Tendsto (fun n => ∑' i : TensorEigenIdx (I := I) (M := M) g r s,
      w i ^ σ * ((d n).coeff i) ^ 2) atTop (𝓝 0) := by
    have hsq : (fun n => ∑' i : TensorEigenIdx (I := I) (M := M) g r s,
        w i ^ σ * ((d n).coeff i) ^ 2) =
        (fun n => ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (hσσ'.trans hσ'σ''.le) (d n)‖ ^ 2) := by
      funext n
      rw [Tensor.SobolevScale.TensorHs.norm_sq_eq_tsum, Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff]
      refine tsum_congr (fun i => ?_)
      simp only [w, Tensor.SobolevScale.tensorSobolevWeight]
    rw [hsq]
    have hpow : Tendsto (fun n =>
        ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (hσσ'.trans hσ'σ''.le) (d n)‖ ^ 2) atTop (𝓝 (0 ^ 2)) := hlow.pow 2
    simpa using hpow
  have hcoeff : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      Tendsto (fun n => (d n).coeff i) atTop (𝓝 0) := by
    have hzero : Tendsto (fun n => ∑' i : TensorEigenIdx (I := I) (M := M) g r s,
        w i ^ σ * ((d n).coeff i - 0) ^ 2) atTop (𝓝 0) := by
      simpa only [sub_zero] using hlow'
    exact tendsto_coeff_of_tendsto_weighted_mass w hw (fun n i => (d n).coeff i)
      (fun _ => 0) (fun n => by simpa only [sub_zero] using hsumm_σ n) hzero
  have hmain := tendsto_of_tendsto_of_uniform_weighted_mass
    (ι := TensorEigenIdx (I := I) (M := M) g r s) w hw hfin hσ'σ''
    (fun n i => (d n).coeff i) (fun _ => 0)
    (hu_summ := fun n => hsumm n)
    (hl_summ := by simp [w])
    (humass := hmass)
    (hlmass := by simpa [w] using (sq_nonneg C))
    (hconv := hcoeff)
  have hsq : Tendsto (fun n =>
      ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        hσ'σ''.le (d n)‖ ^ 2) atTop (𝓝 0) := by
    convert hmain using 1
    funext n
    rw [Tensor.SobolevScale.TensorHs.norm_sq_eq_tsum, Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff]
    refine tsum_congr (fun i => ?_)
    simp only [w, Tensor.SobolevScale.tensorSobolevWeight, sub_zero]
  have hnn : ∀ n,
      0 ≤ ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        hσ'σ''.le (d n)‖ := fun n => norm_nonneg _
  have hsqrt : Tendsto (fun n => Real.sqrt
      (‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        hσ'σ''.le (d n)‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr (fun n => ?_)
  rw [Real.sqrt_sq (hnn n)]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma norm_le_sqrt_of_weightedMass_le
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ'' : ℝ}
    (T : Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ'') {B : ℝ}
    (hB : ∑' i : TensorEigenIdx (I := I) (M := M) g r s,
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ'' * (T.coeff i) ^ 2 ≤ B) :
    ‖T‖ ≤ Real.sqrt B := by
  have hsq : ‖T‖ ^ 2 ≤ B := by
    rw [Tensor.SobolevScale.TensorHs.norm_sq_eq_tsum (I := I) (M := M) T]; exact hB
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg T)] at h

omit [CompleteSpace E] in
theorem tensorHs_tendsto_of_tendsto_of_uniform_weightedMass
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ σ' σ'' : ℝ}
    (hσσ' : σ ≤ σ') (hσ'σ'' : σ' < σ'')
    (u : ℕ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ'')
    (ulim : Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ'') {B : ℝ}
    (hconv : Tendsto (fun n =>
        Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (hσσ'.trans hσ'σ''.le) (u n)) atTop
        (𝓝 (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (hσσ'.trans hσ'σ''.le) ulim)))
    (humass : ∀ n, ∑' i : TensorEigenIdx (I := I) (M := M) g r s,
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ'' * ((u n).coeff i) ^ 2 ≤ B)
    (hlmass : ∑' i : TensorEigenIdx (I := I) (M := M) g r s,
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ'' * (ulim.coeff i) ^ 2 ≤ B) :
    Tendsto (fun n =>
      ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        hσ'σ''.le (u n - ulim)‖) atTop (𝓝 0) := by
  set d : ℕ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ'' := fun n => u n - ulim with hd_def
  have hBnn : 0 ≤ B :=
    le_trans (tsum_nonneg (fun i => by
      have hw : 0 ≤ Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ'' :=
        Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) i σ''
      positivity)) hlmass
  have hCbd : ∀ n, ‖d n‖ ≤ 2 * Real.sqrt B := by
    intro n
    have hu : ‖u n‖ ≤ Real.sqrt B :=
      norm_le_sqrt_of_weightedMass_le (I := I) (M := M) (u n) (humass n)
    have hl : ‖ulim‖ ≤ Real.sqrt B :=
      norm_le_sqrt_of_weightedMass_le (I := I) (M := M) ulim hlmass
    calc ‖d n‖ = ‖u n - ulim‖ := by rw [hd_def]
      _ ≤ ‖u n‖ + ‖ulim‖ := norm_sub_le _ _
      _ ≤ Real.sqrt B + Real.sqrt B := add_le_add hu hl
      _ = 2 * Real.sqrt B := by ring
  have hlow : Tendsto (fun n =>
      ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (hσσ'.trans hσ'σ''.le) (d n)‖) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n =>
        Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (hσσ'.trans hσ'σ''.le) (u n) -
        Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (hσσ'.trans hσ'σ''.le) ulim) atTop (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.mpr hconv
    have heq : ∀ n,
        Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
            (hσσ'.trans hσ'σ''.le) (u n) -
          Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
            (hσσ'.trans hσ'σ''.le) ulim =
          Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
            (hσσ'.trans hσ'σ''.le) (d n) := by
      intro n; rw [hd_def, map_sub]
    rw [tendsto_zero_iff_norm_tendsto_zero] at hsub
    exact hsub.congr (fun n => by rw [heq n])
  exact tensorHs_norm_tendsto_zero_of_low_tendsto_of_uniform (I := I) (M := M)
    hσσ' hσ'σ'' d (by positivity) hCbd hlow

end Intrinsic


end DifferentialGeometry.Analysis.Spectral
