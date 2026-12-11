module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.LinearResponse
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.FixedPoint.TimeDependentForcing
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.TimeSupremumTrace
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.State.TensorSobolevLower

public section

open DifferentialGeometry.Analysis.Spectral

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem maximalRegularityDuhamelSolutionField_mem_lowerStateRS
    (g₀ : SmoothRiemannianMetric I M) (r s a : ℕ) {T ρ R : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (hρR : 2 * ρ ≤ R)
    (F : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s (a : ℝ)) T)
    (hF : ‖F‖ ≤ ρ) :
    ∀ᵐ t ∂(timeMeasure T),
      maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
          (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s ((a : ℝ) + 2)) F t ∈
        lowerStateRS (I := I) (M := M) g₀ r s a R := by
  let field := maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
    (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s ((a : ℝ) + 2)) F
  have hincl :
      ⇑(timeL2Inclusion (I := I) (M := M) (g := g₀) (r := r) (s := s)
          (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) field)
        =ᵐ[timeMeasure T]
          fun t => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := r) (s := s)
            (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (field t) :=
    (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := r) (s := s)
      (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith)).coeFn_compLpL
      (p := 2) (μ := timeMeasure T) field
  have hpoint := maximalRegularityDuhamelSolutionField_inclusion_Ha1_ae_pointwise_le
    (I := I) (M := M) (g₀ := g₀) hT F
  have hsqrt : Real.sqrt (1 + T) ≤ 2 := by
    have hsq : Real.sqrt (1 + T) ≤ 1 + T :=
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (1 + T)])).trans
        (le_of_eq (Real.sqrt_sq (by linarith)))
    linarith
  filter_upwards [hincl, hpoint] with t htincl ht
  change ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := r) (s := s)
      (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (field t)‖ ≤ R
  refine le_trans (le_of_eq ?_) (le_trans ht ?_)
  · rw [htincl]
  · exact le_trans (mul_le_mul hsqrt hF (norm_nonneg F) zero_le_two) hρR

private theorem time_partial_tame_at
    (g₀ : SmoothRiemannianMetric I M) (r s a : ℕ)
    {R τ T : ℝ} (hR : 0 < R) (hT : 0 < T) (hT1 : T ≤ 1)
    (hTτ : T ≤ τ)
    (Nfun : ℝ → lowerStateRS (I := I) (M := M) g₀ r s a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s (a : ℝ))
    (hNmeas : TimeNemyMeas
      (zero_mem_lowerRS (I := I) (M := M) g₀ r s a hR.le) Nfun τ)
    (A B C : ℝ≥0) (D : ℝ) (hD : 0 ≤ D)
    (hTlo : T ≤ 1 / (64 * ((B : ℝ) + 1) ^ 2))
    (hTstay : T ≤ ((R / 4) / (2 * (D + 1))) ^ 2)
    (hzero : ∀ t ∈ Icc (0 : ℝ) τ,
      ‖Nfun t ⟨0, zero_mem_lowerRS (I := I) (M := M) g₀ r s a hR.le⟩‖ ≤ D)
    (hsmallA : (A : ℝ) * R ≤ 1 / 16)
    (hsmallC : (C : ℝ) * R ≤ 1 / 16)
    (hsingle : ∀ t ∈ Icc (0 : ℝ) τ,
      ∀ u u' : lowerStateRS (I := I) (M := M) g₀ r s a R,
      ‖Nfun t u - Nfun t u'‖ ≤
        (A : ℝ) * R *
            ‖(u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s ((a : ℝ) + 2)) - (u' : _)‖ +
          (B : ℝ) *
            ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := r) (s := s)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖ +
          (C : ℝ) *
              (‖(u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s ((a : ℝ) + 2))‖ +
                ‖(u' : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s ((a : ℝ) + 2))‖) *
            ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := r) (s := s)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖) :
    ∃ (u : MaximalRegularitySolutionSpace (I := I) (M := M) (g := g₀)
        (r := r) (s := s) (a : ℝ) T)
      (gforce : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s (a : ℝ)) T),
      let field := maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
        (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s ((a : ℝ) + 2)) gforce
      u = maximalRegularityDuhamelMap (I := I) (M := M) (a : ℝ) hT
          (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s ((a : ℝ) + 2)) gforce ∧
        (∀ᵐ t ∂(timeMeasure T),
          field t ∈ lowerStateRS (I := I) (M := M) g₀ r s a R) ∧
        gforce =ᵐ[timeMeasure T]
          (fun t => Nfun t (aeSetLift
            (zero_mem_lowerRS (I := I) (M := M) g₀ r s a hR.le) field t)) ∧
        timeH1.trace0 _ T u = 0 ∧
        timeH1.timeDeriv _ T u =
          timeScaleLaplacian (I := I) (M := M) (a : ℝ) field + gforce ∧
        ‖gforce‖ ≤ R / 4 := by
  classical
  let X := Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s ((a : ℝ) + 2)
  let Y := Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s (a : ℝ)
  let J := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := r) (s := s)
    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith)
  let L := maximalRegularitySolutionFieldL (I := I) (M := M) (g := g₀) (r := r) (s := s)
    (a : ℝ) hT.le
  have hL (F : timeL2 Y T) : ‖L F‖ ≤ (1 + T) * ‖F‖ := by
    exact (L.le_opNorm F).trans (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (by linarith) _) (norm_nonneg F))
  have hpoint (F : timeL2 Y T) : ∀ᵐ t ∂(timeMeasure T), ‖J (L F t)‖ ≤
      Real.sqrt (1 + T) * ‖F‖ := by
    have hp := maximalRegularityDuhamelSolutionField_inclusion_Ha1_ae_pointwise_le hT F
    have heq := J.coeFn_compLpL (p := 2) (μ := timeMeasure T)
      (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT (0 : X) F)
    filter_upwards [hp, heq] with t ht he
    change ‖J (maximalRegularitySolutionFieldL (a : ℝ) hT.le F t)‖ ≤ _
    rw [maximalRegularitySolutionFieldL_eq_duhamel hT F]
    exact he ▸ ht
  let ρ := R / 4
  let κ := (A : ℝ) * R * (1 + T) + (B : ℝ) * Real.sqrt T * Real.sqrt (1 + T) +
    2 * (C : ℝ) * ρ * Real.sqrt (1 + T) * (1 + T)
  obtain ⟨hPR, hκle, hstay⟩ := tame_forcing_contraction_bounds hR.le hT1
    A B C hD hTlo hTstay hsmallA hsmallC
  change κ ≤ 1 / 2 at hκle
  have htime : ∀ᵐ t ∂(timeMeasure T), t ∈ Icc (0 : ℝ) τ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact ⟨ht.1, ht.2.trans hTτ⟩
  obtain ⟨F, hF, hstate, hforce⟩ := exists_fixed_forcing_of_tame hR.le
    (show 0 ≤ ρ by dsimp only [ρ]; exact div_nonneg hR.le (by norm_num))
    (add_nonneg zero_le_one hT.le)
    (Real.sqrt_nonneg (1 + T)) J L hL hpoint
    hPR
    Nfun A B C D hD
    (by filter_upwards [htime] with t ht; exact hzero t ht)
    (by filter_upwards [htime] with t ht; exact hsingle t ht)
    (fun f hf => hNmeas hTτ f hf) (lt_of_le_of_lt hκle (by norm_num)) hstay
  refine ⟨maximalRegularityDuhamelMap (I := I) (M := M) (a : ℝ) hT (0 : X) F, F, rfl, ?_, ?_, ?_, ?_, hF⟩
  · change ∀ᵐ t ∂(timeMeasure T), L F t ∈ lowerStateRS (I := I) (M := M) g₀ r s a R at hstate
    dsimp only [L] at hstate
    rw [maximalRegularitySolutionFieldL_eq_duhamel hT F] at hstate
    exact hstate
  · dsimp only [L] at hforce
    rw [maximalRegularitySolutionFieldL_eq_duhamel hT F] at hforce
    exact hforce
  · rw [maximalRegularityDuhamelMap_trace0, map_zero]
  · exact maximalRegularityDuhamelMap_timeDeriv_eq hT
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ r s) (0 : X) F

theorem time_partial_tame
    (g₀ : SmoothRiemannianMetric I M) (r s a : ℕ)
    {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ)
    (Nfun : ℝ → lowerStateRS (I := I) (M := M) g₀ r s a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s (a : ℝ))
    (hNmeas : TimeNemyMeas
      (zero_mem_lowerRS (I := I) (M := M) g₀ r s a hR.le) Nfun τ)
    (A B C : ℝ≥0) (D : ℝ) (hD : 0 ≤ D)
    (hzero : ∀ t ∈ Icc (0 : ℝ) τ,
      ‖Nfun t ⟨0, zero_mem_lowerRS (I := I) (M := M) g₀ r s a hR.le⟩‖ ≤ D)
    (hsmallA : (A : ℝ) * R ≤ 1 / 16)
    (hsmallC : (C : ℝ) * R ≤ 1 / 16)
    (hsingle : ∀ t ∈ Icc (0 : ℝ) τ,
      ∀ u u' : lowerStateRS (I := I) (M := M) g₀ r s a R,
      ‖Nfun t u - Nfun t u'‖ ≤
        (A : ℝ) * R *
            ‖(u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s ((a : ℝ) + 2)) - (u' : _)‖ +
          (B : ℝ) *
            ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := r) (s := s)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖ +
          (C : ℝ) *
              (‖(u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s ((a : ℝ) + 2))‖ +
                ‖(u' : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s ((a : ℝ) + 2))‖) *
            ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := r) (s := s)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖) :
    ∃ T₀ : ℝ,
      T₀ = min τ (min 1 (min (1 / (64 * ((B : ℝ) + 1) ^ 2))
        ((((R / 4) / (2 * (D + 1))) ^ 2)))) ∧
      0 < T₀ ∧ ∀ {T : ℝ} (hT : 0 < T) (_hTT₀ : T ≤ T₀),
      ∃ (u : MaximalRegularitySolutionSpace (I := I) (M := M) (g := g₀)
          (r := r) (s := s) (a : ℝ) T)
        (gforce : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s (a : ℝ)) T),
        let field := maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
          (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s ((a : ℝ) + 2)) gforce
        u = maximalRegularityDuhamelMap (I := I) (M := M) (a : ℝ) hT
            (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s ((a : ℝ) + 2)) gforce ∧
          (∀ᵐ t ∂(timeMeasure T),
            field t ∈ lowerStateRS (I := I) (M := M) g₀ r s a R) ∧
          gforce =ᵐ[timeMeasure T]
            (fun t => Nfun t (aeSetLift
              (zero_mem_lowerRS (I := I) (M := M) g₀ r s a hR.le) field t)) ∧
          timeH1.trace0 _ T u = 0 ∧
          timeH1.timeDeriv _ T u =
            timeScaleLaplacian (I := I) (M := M) (a : ℝ) field + gforce ∧
          ‖gforce‖ ≤ R / 4 := by
  have hD1 : 0 < D + 1 := by linarith
  refine ⟨min τ (min 1 (min (1 / (64 * ((B : ℝ) + 1) ^ 2))
    (((R / 4) / (2 * (D + 1))) ^ 2))), rfl, ?_, ?_⟩
  · refine lt_min hτ (lt_min one_pos (lt_min ?_ ?_))
    · exact div_pos one_pos
        (mul_pos (by norm_num) (pow_pos (by linarith [B.coe_nonneg]) 2))
    · exact pow_pos (div_pos (div_pos hR (by norm_num)) (mul_pos (by norm_num) hD1)) 2
  · intro T hT hTT₀
    have hTτ : T ≤ τ := le_trans hTT₀ (min_le_left _ _)
    have hTbase : T ≤ min 1 (min (1 / (64 * ((B : ℝ) + 1) ^ 2))
        (((R / 4) / (2 * (D + 1))) ^ 2)) :=
      le_trans hTT₀ (min_le_right _ _)
    have hT1 : T ≤ 1 := le_trans hTbase (min_le_left _ _)
    have hTlo : T ≤ 1 / (64 * ((B : ℝ) + 1) ^ 2) :=
      le_trans hTbase (le_trans (min_le_right _ _) (min_le_left _ _))
    have hTstay : T ≤ ((R / 4) / (2 * (D + 1))) ^ 2 :=
      le_trans hTbase (le_trans (min_le_right _ _) (min_le_right _ _))
    exact time_partial_tame_at (I := I) (M := M) g₀ r s a hR hT hT1 hTτ
      Nfun hNmeas A B C D hD hTlo hTstay hzero hsmallA hsmallC hsingle

end DifferentialGeometry.Analysis.Parabolic

end
