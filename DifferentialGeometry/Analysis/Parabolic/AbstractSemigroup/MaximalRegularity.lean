module

public import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.PerMode.L2

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Parabolic

noncomputable section

open Filter MeasureTheory Set
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open scoped ENNReal NNReal Topology InnerProductSpace

universe uι uX uY

structure SpectralFrame (ι : Type uι) (X : Type uX)
    [NormedAddCommGroup X] (T : Real) where
  weight : ι → Real
  weight_pos : ∀ i, 0 < weight i
  coeff : timeL2 X T → ι → timeL2 Real T
  synth : (ι → timeL2 Real T) → timeL2 X T
  coeff_synth : ∀ g, Summable (fun i => weight i * ‖g i‖ ^ 2) →
    coeff (synth g) = g
  synth_coeff : ∀ f, synth (coeff f) = f
  coeff_add : ∀ f g, coeff (f + g) = coeff f + coeff g
  norm_sq_eq_tsum : ∀ f, ‖f‖ ^ 2 =
    ∑' i, weight i * ‖coeff f i‖ ^ 2
  coeff_summable : ∀ f, Summable (fun i => weight i * ‖coeff f i‖ ^ 2)

theorem norm_le_of_weighted_coeff {ι : Type uι} {X : Type uX}
    [NormedAddCommGroup X] {T : Real}
    {weight : ι → Real} (hweight : ∀ i, 0 < weight i)
    {coeff : timeL2 X T → ι → timeL2 Real T}
    (hnorm : ∀ f, ‖f‖ ^ 2 = ∑' i, weight i * ‖coeff f i‖ ^ 2)
    {v f : timeL2 X T}
    (hsumv : Summable (fun i => weight i * ‖coeff v i‖ ^ 2))
    (hsumf : Summable (fun i => weight i * ‖coeff f i‖ ^ 2))
    (hcoeff : ∀ i, ‖coeff v i‖ ≤ 2 * ‖coeff f i‖) :
    ‖v‖ ≤ 2 * ‖f‖ := by
  have hpoint : ∀ i, weight i * ‖coeff v i‖ ^ 2 ≤
      4 * (weight i * ‖coeff f i‖ ^ 2) := by
    intro i
    have hw : 0 ≤ weight i := (hweight i).le
    have hsq : ‖coeff v i‖ ^ 2 ≤ (2 * ‖coeff f i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hcoeff i) 2
    calc
      weight i * ‖coeff v i‖ ^ 2 ≤ weight i * (2 * ‖coeff f i‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hw
      _ = 4 * (weight i * ‖coeff f i‖ ^ 2) := by ring
  have hle : ∑' i, weight i * ‖coeff v i‖ ^ 2 ≤
      ∑' i, 4 * (weight i * ‖coeff f i‖ ^ 2) :=
    Summable.tsum_le_tsum hpoint hsumv (hsumf.mul_left 4)
  have hvnorm := hnorm v
  have hfnorm := hnorm f
  have hsum4 : (∑' i, 4 * (weight i * ‖coeff f i‖ ^ 2)) =
      4 * ∑' i, weight i * ‖coeff f i‖ ^ 2 := by
    rw [tsum_mul_left]
  have hsq : ‖v‖ ^ 2 ≤ (2 * ‖f‖) ^ 2 := by
    rw [hvnorm]
    calc
      ∑' i, weight i * ‖coeff v i‖ ^ 2 ≤
          ∑' i, 4 * (weight i * ‖coeff f i‖ ^ 2) := hle
      _ = 4 * ∑' i, weight i * ‖coeff f i‖ ^ 2 := hsum4
      _ = (2 * ‖f‖) ^ 2 := by
        rw [show (2 * ‖f‖) ^ 2 = 4 * ‖f‖ ^ 2 by ring, hfnorm]
  have hroot := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (by norm_num) (norm_nonneg _))] at hroot

namespace SpectralFrame

variable {ι : Type uι} {X : Type uX} [NormedAddCommGroup X] [NormedSpace Real X] [CompleteSpace X] {T : Real}

omit [CompleteSpace X] [NormedSpace ℝ X] in
theorem norm_le (F : SpectralFrame ι X T) {v f : timeL2 X T}
    (hsumv : Summable (fun i => F.weight i * ‖F.coeff v i‖ ^ 2))
    (hcoeff : ∀ i, ‖F.coeff v i‖ ≤ 2 * ‖F.coeff f i‖) :
    ‖v‖ ≤ 2 * ‖f‖ := by
  have hf := F.coeff_summable f
  have hpoint : ∀ i, F.weight i * ‖F.coeff v i‖ ^ 2 ≤
      4 * (F.weight i * ‖F.coeff f i‖ ^ 2) := by
    intro i
    have hw : 0 ≤ F.weight i := (F.weight_pos i).le
    have hsq : ‖F.coeff v i‖ ^ 2 ≤ (2 * ‖F.coeff f i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hcoeff i) 2
    calc
      F.weight i * ‖F.coeff v i‖ ^ 2 ≤
          F.weight i * (2 * ‖F.coeff f i‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hw
      _ = 4 * (F.weight i * ‖F.coeff f i‖ ^ 2) := by ring
  have hle : ∑' i, F.weight i * ‖F.coeff v i‖ ^ 2 ≤
      ∑' i, 4 * (F.weight i * ‖F.coeff f i‖ ^ 2) :=
    Summable.tsum_le_tsum hpoint hsumv (hf.mul_left 4)
  have hvnorm := F.norm_sq_eq_tsum v
  have hfnorm := F.norm_sq_eq_tsum f
  have hsum4 : (∑' i, 4 * (F.weight i * ‖F.coeff f i‖ ^ 2)) =
      4 * ∑' i, F.weight i * ‖F.coeff f i‖ ^ 2 := by
    rw [tsum_mul_left]
  have hsq : ‖v‖ ^ 2 ≤ (2 * ‖f‖) ^ 2 := by
    rw [hvnorm]
    calc
      ∑' i, F.weight i * ‖F.coeff v i‖ ^ 2 ≤
          ∑' i, 4 * (F.weight i * ‖F.coeff f i‖ ^ 2) := hle
      _ = 4 * ∑' i, F.weight i * ‖F.coeff f i‖ ^ 2 := hsum4
      _ = (2 * ‖f‖) ^ 2 := by
        rw [show (2 * ‖f‖) ^ 2 = 4 * ‖f‖ ^ 2 by ring, hfnorm]
  have hroot := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (by norm_num) (norm_nonneg _))] at hroot

end SpectralFrame

structure SpectralMaximalRegularity (ι : Type uι) (X : Type uX) (Y : Type uY)
    [NormedAddCommGroup X]
    [NormedAddCommGroup Y] (T : Real) where
  lam : ι → Real
  hlam : ∀ i, 0 ≤ lam i
  domain : SpectralFrame ι X T
  target : SpectralFrame ι Y T
  lap : timeL2 Y T → timeL2 X T
  lap_coeff : ∀ v i, domain.coeff (lap v) i =
    -lam i • target.coeff v i

namespace SpectralMaximalRegularity

variable {ι : Type uι} {X : Type uX} {Y : Type uY}
variable [NormedAddCommGroup X] [NormedSpace Real X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [NormedSpace Real Y] [CompleteSpace Y]
variable {T : Real}

def derivMode (D : SpectralMaximalRegularity ι X Y T) (hT : 0 ≤ T)
    (f : timeL2 X T) (i : ι) : timeL2 Real T :=
  perModeConvolutionDerivL2 (D.lam i) (D.hlam i) hT (D.domain.coeff f i)

def solutionMode (D : SpectralMaximalRegularity ι X Y T) (hT : 0 ≤ T)
    (f : timeL2 X T) (i : ι) : timeL2 Real T :=
  perModeConvolutionL2 (D.lam i) (D.hlam i) hT (D.domain.coeff f i)

def spectralDeriv (D : SpectralMaximalRegularity ι X Y T) (hT : 0 ≤ T)
    (f : timeL2 X T) : timeL2 X T :=
  D.domain.synth (fun i => D.derivMode hT f i)

def spectralSolution (D : SpectralMaximalRegularity ι X Y T) (hT : 0 ≤ T)
    (f : timeL2 X T) : timeL2 Y T :=
  D.target.synth (fun i => D.solutionMode hT f i)

def spectralOp (D : SpectralMaximalRegularity ι X Y T) (hT : 0 ≤ T)
    (f : timeL2 X T) : timeH1 X T :=
  timeH1.mk 0 (D.spectralDeriv hT f)

def spectralLaplacian (D : SpectralMaximalRegularity ι X Y T) :
    timeL2 Y T → timeL2 X T :=
  D.lap

omit [CompleteSpace X] [CompleteSpace Y] [NormedSpace ℝ X] [NormedSpace ℝ Y] in
private theorem summable_deriv (D : SpectralMaximalRegularity ι X Y T)
    (hT : 0 ≤ T) (f : timeL2 X T) :
    Summable (fun i => D.domain.weight i * ‖D.derivMode hT f i‖ ^ 2) := by
  have hbase := D.domain.coeff_summable f
  have hbound : ∀ i, D.domain.weight i * ‖D.derivMode hT f i‖ ^ 2 ≤
      4 * (D.domain.weight i * ‖D.domain.coeff f i‖ ^ 2) := by
    intro i
    have h := perModeConvolutionDerivL2_sq_le (D.lam i) (D.hlam i) hT
      (D.domain.coeff f i)
    have hw : 0 ≤ D.domain.weight i := (D.domain.weight_pos i).le
    have h' : ‖D.derivMode hT f i‖ ≤ 2 * ‖D.domain.coeff f i‖ := by
      simpa only [derivMode] using h
    have hsq : ‖D.derivMode hT f i‖ ^ 2 ≤
        (2 * ‖D.domain.coeff f i‖) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) h' 2
    calc
      D.domain.weight i * ‖D.derivMode hT f i‖ ^ 2 ≤
          D.domain.weight i * (2 * ‖D.domain.coeff f i‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hw
      _ = 4 * (D.domain.weight i * ‖D.domain.coeff f i‖ ^ 2) := by ring
  exact Summable.of_nonneg_of_le
    (fun i => mul_nonneg (D.domain.weight_pos i).le (sq_nonneg _))
    hbound (hbase.mul_left 4)

omit [CompleteSpace X] [CompleteSpace Y] [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem coeff_spectralDeriv (D : SpectralMaximalRegularity ι X Y T)
    (hT : 0 ≤ T) (f : timeL2 X T) :
    D.domain.coeff (D.spectralDeriv hT f) = fun i => D.derivMode hT f i :=
  D.domain.coeff_synth _ (D.summable_deriv hT f)

omit [CompleteSpace X] [CompleteSpace Y] [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem coeff_spectralSolution (D : SpectralMaximalRegularity ι X Y T)
    (hT : 0 ≤ T) (f : timeL2 X T)
    (hsum : Summable (fun i => D.target.weight i * ‖D.solutionMode hT f i‖ ^ 2)) :
    D.target.coeff (D.spectralSolution hT f) = fun i => D.solutionMode hT f i :=
  D.target.coeff_synth _ hsum

omit [CompleteSpace X] [CompleteSpace Y] [NormedSpace ℝ Y] in
theorem spectralOp_trace0 (D : SpectralMaximalRegularity ι X Y T)
    (hT : 0 ≤ T) (f : timeL2 X T) :
    timeH1.trace0 X T (D.spectralOp hT f) = 0 := rfl

omit [CompleteSpace X] [CompleteSpace Y] [NormedSpace ℝ Y] in
theorem spectralOp_timeDeriv (D : SpectralMaximalRegularity ι X Y T)
    (hT : 0 ≤ T) (f : timeL2 X T) :
    timeH1.timeDeriv X T (D.spectralOp hT f) = D.spectralDeriv hT f := rfl

omit [CompleteSpace X] [CompleteSpace Y] [NormedSpace Real Y] in
theorem spectralOp_solves_perMode (D : SpectralMaximalRegularity ι X Y T)
    (hT : 0 ≤ T) (f : timeL2 X T)
    (hsum : Summable (fun i => D.target.weight i * ‖D.solutionMode hT f i‖ ^ 2))
    (i : ι) :
    D.domain.coeff (timeH1.timeDeriv X T (D.spectralOp hT f)) i =
      -D.lam i • D.target.coeff (D.spectralSolution hT f) i +
        D.domain.coeff f i := by
  rw [D.spectralOp_timeDeriv, congrFun (D.coeff_spectralDeriv hT f) i,
    congrFun (D.coeff_spectralSolution hT f hsum) i]
  unfold derivMode solutionMode
  rw [perModeConvolutionDerivL2_apply, sub_eq_neg_add]
  simp only [neg_smul]

omit [CompleteSpace X] [CompleteSpace Y] [NormedSpace Real Y] in
theorem spectralOp_solves (D : SpectralMaximalRegularity ι X Y T)
    (hT : 0 ≤ T) (f : timeL2 X T)
    (hsum : Summable (fun i => D.target.weight i * ‖D.solutionMode hT f i‖ ^ 2)) :
    timeH1.timeDeriv X T (D.spectralOp hT f) =
      D.spectralLaplacian (D.spectralSolution hT f) + f := by
  have hcoeff : D.domain.coeff (D.spectralLaplacian (D.spectralSolution hT f) + f) =
      D.domain.coeff (D.spectralDeriv hT f) := by
    funext i
    dsimp only [spectralLaplacian]
    rw [D.domain.coeff_add, Pi.add_apply, D.lap_coeff,
      congrFun (D.coeff_spectralSolution hT f hsum) i,
      congrFun (D.coeff_spectralDeriv hT f) i]
    unfold derivMode solutionMode
    rw [perModeConvolutionDerivL2_apply, sub_eq_neg_add]
    simp only [neg_smul]
  calc
    timeH1.timeDeriv X T (D.spectralOp hT f) = D.spectralDeriv hT f :=
      D.spectralOp_timeDeriv hT f
    _ = D.domain.synth (D.domain.coeff (D.spectralDeriv hT f)) :=
      (D.domain.synth_coeff _).symm
    _ = D.domain.synth (D.domain.coeff
          (D.spectralLaplacian (D.spectralSolution hT f) + f)) := by rw [hcoeff]
    _ = D.spectralLaplacian (D.spectralSolution hT f) + f :=
      D.domain.synth_coeff _

omit [CompleteSpace X] [CompleteSpace Y] [NormedSpace Real X] [NormedSpace Real Y] in
theorem spectralOp_norm_le (D : SpectralMaximalRegularity ι X Y T)
    (hT : 0 < T) (f : timeL2 X T) :
    ‖D.spectralOp hT.le f‖ ≤ 2 * ‖f‖ := by
  have hderiv := D.summable_deriv hT.le f
  have hf := D.domain.coeff_summable f
  have hpoint : ∀ i, D.domain.weight i * ‖D.domain.coeff (D.spectralDeriv hT.le f) i‖ ^ 2 ≤
      4 * (D.domain.weight i * ‖D.domain.coeff f i‖ ^ 2) := by
    intro i
    have h := perModeConvolutionDerivL2_sq_le (D.lam i) (D.hlam i) hT.le
      (D.domain.coeff f i)
    have hw : 0 ≤ D.domain.weight i := (D.domain.weight_pos i).le
    have h' : ‖D.derivMode hT.le f i‖ ≤ 2 * ‖D.domain.coeff f i‖ := by
      simpa only [derivMode] using h
    have hsq : ‖D.derivMode hT.le f i‖ ^ 2 ≤
        (2 * ‖D.domain.coeff f i‖) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) h' 2
    rw [congrFun (D.coeff_spectralDeriv hT.le f) i]
    calc
      D.domain.weight i * ‖D.derivMode hT.le f i‖ ^ 2 ≤
          D.domain.weight i * (2 * ‖D.domain.coeff f i‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hw
      _ = 4 * (D.domain.weight i * ‖D.domain.coeff f i‖ ^ 2) := by ring
  have hderiv' : Summable (fun i => D.domain.weight i *
      ‖D.domain.coeff (D.spectralDeriv hT.le f) i‖ ^ 2) := by
    simpa only [D.coeff_spectralDeriv hT.le f] using hderiv
  have hle : ∑' i, D.domain.weight i *
        ‖D.domain.coeff (D.spectralDeriv hT.le f) i‖ ^ 2 ≤
      ∑' i, 4 * (D.domain.weight i * ‖D.domain.coeff f i‖ ^ 2) := by
    refine Summable.tsum_le_tsum hpoint hderiv' ?_
    exact hf.mul_left 4
  have hnorm := D.domain.norm_sq_eq_tsum (D.spectralDeriv hT.le f)
  have hfnorm := D.domain.norm_sq_eq_tsum f
  have hsum4 : (∑' i, 4 * (D.domain.weight i * ‖D.domain.coeff f i‖ ^ 2)) =
      4 * ∑' i, D.domain.weight i * ‖D.domain.coeff f i‖ ^ 2 := by
    rw [tsum_mul_left]
  have hsq : ‖D.spectralOp hT.le f‖ ^ 2 ≤ (2 * ‖f‖) ^ 2 := by
    rw [show D.spectralOp hT.le f = timeH1.mk 0 (D.spectralDeriv hT.le f) from rfl,
      timeH1.norm_sq_eq, timeH1.initial_mk, norm_zero]
    change 0 ^ 2 + ‖D.spectralDeriv hT.le f‖ ^ 2 ≤ (2 * ‖f‖) ^ 2
    rw [zero_pow (by norm_num), zero_add, hnorm]
    calc
      ∑' i, D.domain.weight i * ‖D.domain.coeff (D.spectralDeriv hT.le f) i‖ ^ 2 ≤
          ∑' i, 4 * (D.domain.weight i * ‖D.domain.coeff f i‖ ^ 2) := hle
      _ = 4 * ∑' i, D.domain.weight i * ‖D.domain.coeff f i‖ ^ 2 := hsum4
      _ = (2 * ‖f‖) ^ 2 := by
        rw [show (2 * ‖f‖) ^ 2 = 4 * ‖f‖ ^ 2 by ring, hfnorm]
  have hroot := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (by norm_num) (norm_nonneg _))] at hroot

omit [CompleteSpace X] [CompleteSpace Y] [NormedSpace Real Y] in
theorem exists_maximalRegularitySolution (D : SpectralMaximalRegularity ι X Y T)
    (hT : 0 < T) (f : timeL2 X T)
    (hsum : Summable (fun i => D.target.weight i * ‖D.solutionMode hT.le f i‖ ^ 2)) :
    ∃ u : timeH1 X T, timeH1.trace0 X T u = 0 ∧
      timeH1.timeDeriv X T u = D.spectralLaplacian (D.spectralSolution hT.le f) + f ∧
      ‖u‖ ≤ 2 * ‖f‖ :=
  ⟨D.spectralOp hT.le f, D.spectralOp_trace0 hT.le f,
    D.spectralOp_solves hT.le f hsum, D.spectralOp_norm_le hT f⟩

end SpectralMaximalRegularity

end

end DifferentialGeometry.Analysis.Parabolic
