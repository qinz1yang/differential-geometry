module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.Space

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M}

noncomputable def timeL2Map
    (S : ∀ σ : ℝ, 0 ≤ σ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ →L[ℝ]
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
    {σ T : ℝ} (hσ : 0 ≤ σ)
    (F : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ) T) :
    timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ) T :=
  (S σ hσ).compLpL 2 (timeMeasure T) F

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem timeL2Map_coeFn
    (S : ∀ σ : ℝ, 0 ≤ σ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ →L[ℝ]
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
    {σ T : ℝ} (hσ : 0 ≤ σ)
    (F : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ) T) :
    timeL2Map (I := I) (M := M) (g := g) S hσ F =ᵐ[timeMeasure T]
      fun t => S σ hσ (F t) :=
  (S σ hσ).coeFn_compLpL (p := 2) (μ := timeMeasure T) F

omit [BoundarylessManifold I M] in
lemma coeFn_sum_smul {ι : Type*} {T : ℝ} (s : Finset ι) (c : ι → ℝ)
    (f : ι → timeL2 ℝ T) :
    ⇑(∑ k ∈ s, c k • f k) =ᵐ[timeMeasure T]
      fun t => ∑ k ∈ s, c k * (f k) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ 2 (timeMeasure T)] with t ht
      simpa using ht
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [MeasureTheory.Lp.coeFn_add (c a • f a) (∑ k ∈ s, c k • f k),
        MeasureTheory.Lp.coeFn_smul (c a) (f a), ih] with t ht1 ht2 ht3
      rw [ht1, Pi.add_apply, ht2, Pi.smul_apply, ht3, Finset.sum_insert ha,
        smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem timeModeCoeff_timeL2Map
    (S : ∀ σ : ℝ, 0 ≤ σ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ →L[ℝ]
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
    (block : TensorEigenIdx (I := I) (M := M) g 0 2 →
      Finset (TensorEigenIdx (I := I) (M := M) g 0 2))
    (A : TensorEigenIdx (I := I) (M := M) g 0 2 →
      TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ)
    (hS : ∀ (σ : ℝ) (hσ : 0 ≤ σ) (u : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
      (i : TensorEigenIdx (I := I) (M := M) g 0 2),
      (S σ hσ u).coeff i = ∑ j ∈ block i, A i j * u.coeff j)
    {σ T : ℝ} (hσ : 0 ≤ σ)
    (F : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ) T)
    (i : TensorEigenIdx (I := I) (M := M) g 0 2) :
    timeModeCoeff (I := I) (M := M)
        (timeL2Map (I := I) (M := M) (g := g) S hσ F) i =
      ∑ j ∈ block i, A i j • timeModeCoeff (I := I) (M := M) F j := by
  refine MeasureTheory.Lp.ext ?_
  have h4 : ∀ᵐ t ∂timeMeasure T,
      ∀ j ∈ block i,
        (timeModeCoeff (I := I) (M := M) F j) t = (F t).coeff j :=
    (Filter.eventually_all_finset _).2
      (fun j _ => timeModeCoeff_coeFn (I := I) (M := M) F j)
  filter_upwards [timeModeCoeff_coeFn (I := I) (M := M)
      (timeL2Map (I := I) (M := M) (g := g) S hσ F) i,
    timeL2Map_coeFn (I := I) (M := M) (g := g) S hσ F,
    coeFn_sum_smul (T := T) (block i) (fun j => A i j)
      (fun j => timeModeCoeff (I := I) (M := M) F j), h4] with t ht1 ht2 ht3 ht4
  rw [ht1, ht2, ht3, hS σ hσ (F t) i]
  exact Finset.sum_congr rfl (fun j hj => by rw [ht4 j hj])

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem timeL2Map_add
    (S : ∀ σ : ℝ, 0 ≤ σ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ →L[ℝ]
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
    {σ T : ℝ} (hσ : 0 ≤ σ)
    (F G : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ) T) :
    timeL2Map (I := I) (M := M) (g := g) S hσ (F + G) =
      timeL2Map (I := I) (M := M) (g := g) S hσ F +
        timeL2Map (I := I) (M := M) (g := g) S hσ G := by
  dsimp only [timeL2Map]
  rw [map_add]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma homModeCoeff_coeFn {a T : ℝ}
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (a + 2))
    (j : TensorEigenIdx (I := I) (M := M) g 0 2) :
    ⇑(homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ j) =ᵐ[timeMeasure T]
      fun t => Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) j) * t) *
        u₀.coeff j :=
  coeFn_ofContinuousOn _

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma perModeConvolutionL2_congr {lam lam' T : ℝ} (h : lam = lam')
    (hlam : 0 ≤ lam) (hlam' : 0 ≤ lam') (hT : 0 ≤ T) (f : timeL2 ℝ T) :
    perModeConvolutionL2 lam hlam hT f = perModeConvolutionL2 lam' hlam' hT f := by
  subst h
  rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem homModeCoeff_timeL2Map
    (S : ∀ σ : ℝ, 0 ≤ σ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ →L[ℝ]
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
    (block : TensorEigenIdx (I := I) (M := M) g 0 2 →
      Finset (TensorEigenIdx (I := I) (M := M) g 0 2))
    (A : TensorEigenIdx (I := I) (M := M) g 0 2 →
      TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ)
    (hblock : ∀ i j : TensorEigenIdx (I := I) (M := M) g 0 2,
      j ∈ block i → TensorEigenIdx.lambda (I := I) (M := M) j =
        TensorEigenIdx.lambda (I := I) (M := M) i)
    (hS : ∀ (σ : ℝ) (hσ : 0 ≤ σ) (u : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
      (i : TensorEigenIdx (I := I) (M := M) g 0 2),
      (S σ hσ u).coeff i = ∑ j ∈ block i, A i j * u.coeff j)
    {a T : ℝ} (h2 : (0 : ℝ) ≤ a + 2)
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (a + 2))
    (i : TensorEigenIdx (I := I) (M := M) g 0 2) :
    homModeCoeff (I := I) (M := M) (a := a) (T := T)
        (S (a + 2) h2 u₀) i =
      ∑ j ∈ block i, A i j •
        homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ j := by
  refine MeasureTheory.Lp.ext ?_
  have h4 : ∀ᵐ t ∂timeMeasure T, ∀ j ∈ block i,
      (homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ j) t =
        Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) j) * t) *
          u₀.coeff j :=
    (Filter.eventually_all_finset _).2
      (fun j _ => homModeCoeff_coeFn (I := I) (M := M) (a := a) (T := T) u₀ j)
  filter_upwards [homModeCoeff_coeFn (I := I) (M := M) (a := a) (T := T)
      (S (a + 2) h2 u₀) i,
    coeFn_sum_smul (T := T) (block i) (fun j => A i j)
      (fun j => homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ j), h4] with t ht1 ht2 ht3
  rw [ht1, ht2, hS (a + 2) h2 u₀ i, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [ht3 j hj, hblock i j hj]
  ring

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem solutionModeCoeff_timeL2Map
    (S : ∀ σ : ℝ, 0 ≤ σ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ →L[ℝ]
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
    (block : TensorEigenIdx (I := I) (M := M) g 0 2 →
      Finset (TensorEigenIdx (I := I) (M := M) g 0 2))
    (A : TensorEigenIdx (I := I) (M := M) g 0 2 →
      TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ)
    (hblock : ∀ i j : TensorEigenIdx (I := I) (M := M) g 0 2,
      j ∈ block i → TensorEigenIdx.lambda (I := I) (M := M) j =
        TensorEigenIdx.lambda (I := I) (M := M) i)
    (hS : ∀ (σ : ℝ) (hσ : 0 ≤ σ) (u : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
      (i : TensorEigenIdx (I := I) (M := M) g 0 2),
      (S σ hσ u).coeff i = ∑ j ∈ block i, A i j * u.coeff j)
    {a T : ℝ} (ha : (0 : ℝ) ≤ a) (hT : 0 ≤ T)
    (f : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 a) T)
    (i : TensorEigenIdx (I := I) (M := M) g 0 2) :
    solutionModeCoeff (I := I) (M := M) (a := a) hT
        (timeL2Map (I := I) (M := M) (g := g) S ha f) i =
      ∑ j ∈ block i, A i j •
        solutionModeCoeff (I := I) (M := M) (a := a) hT f j := by
  rw [solutionModeCoeff, timeModeCoeff_timeL2Map (I := I) (M := M)
      (g := g) S block A hS ha f i, map_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [map_smul, solutionModeCoeff]
  refine congrArg (fun z => A i j • z) ?_
  exact (perModeConvolutionL2_congr
    (hblock i j hj)
    (tensor_lambda_nonneg (I := I) (M := M) j)
    (tensor_lambda_nonneg (I := I) (M := M) i) hT
    (timeModeCoeff (I := I) (M := M) f j)).symm

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem homogeneousSolutionField_timeL2Map
    (S : ∀ σ : ℝ, 0 ≤ σ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ →L[ℝ]
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
    (block : TensorEigenIdx (I := I) (M := M) g 0 2 →
      Finset (TensorEigenIdx (I := I) (M := M) g 0 2))
    (A : TensorEigenIdx (I := I) (M := M) g 0 2 →
      TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ)
    (hblock : ∀ i j : TensorEigenIdx (I := I) (M := M) g 0 2,
      j ∈ block i → TensorEigenIdx.lambda (I := I) (M := M) j =
        TensorEigenIdx.lambda (I := I) (M := M) i)
    (hS : ∀ (σ : ℝ) (hσ : 0 ≤ σ) (u : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
      (i : TensorEigenIdx (I := I) (M := M) g 0 2),
      (S σ hσ u).coeff i = ∑ j ∈ block i, A i j * u.coeff j)
    (hCompact : IsCompactOperator ⇑(Spectral.Tensor.Spectrum.tensorResolventL2 (I := I) (M := M) g 0 2))
    {a T : ℝ} (h2 : (0 : ℝ) ≤ a + 2) (hT : 0 ≤ T)
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (a + 2)) :
    timeL2Map (I := I) (M := M) (g := g) S h2
        (maximalRegularityHomogeneousSolutionField (I := I) (M := M) a T u₀) =
      maximalRegularityHomogeneousSolutionField (I := I) (M := M) a T
        (S (a + 2) h2 u₀) := by
  refine timeModeCoeff_injective (I := I) (M := M) hCompact (fun i => ?_)
  rw [timeModeCoeff_timeL2Map (I := I) (M := M) (g := g) S block A hS h2 _ i,
    maximalRegularityHomogeneousSolutionField_timeModeCoeff (I := I) (M := M)
      (a := a) (T := T) hT (S (a + 2) h2 u₀) i,
    homModeCoeff_timeL2Map (I := I) (M := M) (g := g) S block A hblock hS h2 u₀ i]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [maximalRegularityHomogeneousSolutionField_timeModeCoeff (I := I) (M := M)
    (a := a) (T := T) hT u₀ j]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem solutionField_timeL2Map
    (S : ∀ σ : ℝ, 0 ≤ σ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ →L[ℝ]
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
    (block : TensorEigenIdx (I := I) (M := M) g 0 2 →
      Finset (TensorEigenIdx (I := I) (M := M) g 0 2))
    (A : TensorEigenIdx (I := I) (M := M) g 0 2 →
      TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ)
    (hblock : ∀ i j : TensorEigenIdx (I := I) (M := M) g 0 2,
      j ∈ block i → TensorEigenIdx.lambda (I := I) (M := M) j =
        TensorEigenIdx.lambda (I := I) (M := M) i)
    (hS : ∀ (σ : ℝ) (hσ : 0 ≤ σ) (u : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
      (i : TensorEigenIdx (I := I) (M := M) g 0 2),
      (S σ hσ u).coeff i = ∑ j ∈ block i, A i j * u.coeff j)
    (hCompact : IsCompactOperator ⇑(Spectral.Tensor.Spectrum.tensorResolventL2 (I := I) (M := M) g 0 2))
    {a T : ℝ} (ha : (0 : ℝ) ≤ a) (h2 : (0 : ℝ) ≤ a + 2) (hT : 0 ≤ T)
    (f : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 a) T) :
    timeL2Map (I := I) (M := M) (g := g) S h2
        (maximalRegularitySolutionField (I := I) (M := M) a hT f) =
      maximalRegularitySolutionField (I := I) (M := M) a hT
        (timeL2Map (I := I) (M := M) (g := g) S ha f) := by
  refine timeModeCoeff_injective (I := I) (M := M) hCompact (fun i => ?_)
  rw [timeModeCoeff_timeL2Map (I := I) (M := M) (g := g) S block A hS h2 _ i,
    maximalRegularitySolutionField_timeModeCoeff (I := I) (M := M) (a := a)
      hT hCompact (timeL2Map (I := I) (M := M) (g := g) S ha f) i,
    solutionModeCoeff_timeL2Map (I := I) (M := M) (g := g) S block A hblock hS ha hT f i]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [maximalRegularitySolutionField_timeModeCoeff (I := I) (M := M) (a := a)
    hT hCompact f j]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem commute_duhamel_of_eigenspace_invariant
    (S : ∀ σ : ℝ, 0 ≤ σ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ →L[ℝ]
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
    (block : TensorEigenIdx (I := I) (M := M) g 0 2 →
      Finset (TensorEigenIdx (I := I) (M := M) g 0 2))
    (A : TensorEigenIdx (I := I) (M := M) g 0 2 →
      TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ)
    (hblock : ∀ i j : TensorEigenIdx (I := I) (M := M) g 0 2,
      j ∈ block i → TensorEigenIdx.lambda (I := I) (M := M) j =
        TensorEigenIdx.lambda (I := I) (M := M) i)
    (hS : ∀ (σ : ℝ) (hσ : 0 ≤ σ) (u : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
      (i : TensorEigenIdx (I := I) (M := M) g 0 2),
      (S σ hσ u).coeff i = ∑ j ∈ block i, A i j * u.coeff j)
    (hCompact : IsCompactOperator ⇑(Spectral.Tensor.Spectrum.tensorResolventL2 (I := I) (M := M) g 0 2))
    {a T : ℝ} (ha : (0 : ℝ) ≤ a) (h2 : (0 : ℝ) ≤ a + 2) (hT : 0 < T)
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (a + 2))
    (f : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 a) T) :
    timeL2Map (I := I) (M := M) (g := g) S h2
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ f) =
      maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT
        (S (a + 2) h2 u₀) (timeL2Map (I := I) (M := M) (g := g) S ha f) := by
  rw [maximalRegularityDuhamelSolutionField, maximalRegularityDuhamelSolutionField,
    timeL2Map_add,
    homogeneousSolutionField_timeL2Map (I := I) (M := M) (g := g) S block A hblock hS
      hCompact h2 hT.le u₀,
    solutionField_timeL2Map (I := I) (M := M) (g := g) S block A hblock hS
      hCompact ha h2 hT.le f]

end DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
