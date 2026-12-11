module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.AddCircleDifferentiation
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.Inclusion
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleDerivativeComposition
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleMultiplication
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.MultiplicationInclusion
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2

@[expose] public section

section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {T : ℝ}
  {XH XL YH YL ZH ZL : Type*}
  [NormedAddCommGroup XH] [NormedSpace ℝ XH]
  [NormedAddCommGroup XL] [NormedSpace ℝ XL]
  [NormedAddCommGroup YH] [NormedSpace ℝ YH]
  [NormedAddCommGroup YL] [NormedSpace ℝ YL]

theorem exists_forcing_lift
    (J : XH →L[ℝ] XL) (K : YH →L[ℝ] YL)
    (Lh : YH →L[ℝ] XH) (Ll : YL →L[ℝ] XL)
    (Qh : YH →L[ℝ] XH) (Ql : YL →L[ℝ] XL)
    (mh : ZH → XH → XH) (ml : ZL → XL → XL)
    (aH : ℝ → ZH) (aL : ℝ → ZL) (f0 : YH) (U : timeL2 YH T)
    (F : timeL2 XL T) (b : timeL2 XH T)
    (hL : ∀ x, J (Lh x) = Ll (K x))
    (hQ : ∀ x, J (Qh x) = Ql (K x))
    (hM : ∀ t x, J (mh (aH t) x) = ml (aL t) (J x))
    (hlow : ∀ᵐ t ∂(timeMeasure T),
      Ll (K (U t)) + F t = ml (aL t) (Ql (K (f0 + U t))) + J (b t))
    (hmem : MemLp (fun t => mh (aH t) (Qh (f0 + U t)) + b t - Lh (U t))
      2 (timeMeasure T)) :
    ∃ FH : timeL2 XH T,
      J.compLpL 2 (timeMeasure T) FH = F ∧
      ∀ᵐ t ∂(timeMeasure T),
        Lh (U t) + FH t = mh (aH t) (Qh (f0 + U t)) + b t := by
  let H : ℝ → XH := fun t => mh (aH t) (Qh (f0 + U t)) + b t - Lh (U t)
  let FH := hmem.toLp H
  have hFH : ∀ᵐ t ∂(timeMeasure T), FH t = H t := hmem.coeFn_toLp
  refine ⟨FH, ?_, ?_⟩
  · apply Lp.ext
    filter_upwards [J.coeFn_compLpL (p := 2) (μ := timeMeasure T) FH,
      hFH, hlow] with t hj hf hl
    rw [hj, hf]
    change J (mh (aH t) (Qh (f0 + U t)) + b t - Lh (U t)) = F t
    rw [map_sub, map_add, hM, hQ, hL]
    exact (eq_sub_of_add_eq' hl).symm
  · filter_upwards [hFH] with t ht
    rw [ht]
    change Lh (U t) + (mh (aH t) (Qh (f0 + U t)) + b t - Lh (U t)) = _
    abel

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

end

noncomputable section

open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

def parameterDerivativeParabolicForcing
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (a b : Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))
    (f₀ : Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))
    (v : Tensor.SobolevScale.TensorHs g 0 0 (((0 : ℕ) : ℝ) + 2)) : Tensor.SobolevScale.TensorHs g 0 0 0 :=
    let D := (parameterDerivativeHs g 0).comp (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ)))
    let Dh := (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ))).comp
        ((parameterDerivativeHs g 2).comp (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : ((2 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)))
    let Z := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
    let C := (scalarH1ToContinuous g).comp (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
    let Q₁ := parameterSecondDerivativeHs g 1
    let Q₀ := parameterSecondDerivativeHs g 0
    let R := (parameterDerivativeHs g 1).comp (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((0 : ℕ) : ℝ) + 2))
    let L₀ := tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((0 : ℕ) : ℝ)
    scalarH0ContinuousMul g (C a) (Z (Q₀ v)) +
      scalarH0ContinuousMul g (C (R v)) (Z (D a)) - Z (L₀ v) +
      (scalarH0ContinuousMul g (C a) (Z (Q₀ (Dh f₀))) +
        scalarH0ContinuousMul g (C (Q₁ f₀)) (Z (D a)) + Z (D b))

theorem parameterDerivative_parabolic_equation
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (f₀ u : Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))
    (a b f : Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)) :
    let D := (parameterDerivativeHs g 0).comp (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ)))
    let Dh := (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ))).comp
        ((parameterDerivativeHs g 2).comp (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : ((2 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)))
    let Z := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
    let C := (scalarH1ToContinuous g).comp (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
    let Q₁ := parameterSecondDerivativeHs g 1
    let Q₀ := parameterSecondDerivativeHs g 0
    let R := (parameterDerivativeHs g 1).comp (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((0 : ℕ) : ℝ) + 2))
    let L₁ := tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((1 : ℕ) : ℝ)
    let L₀ := tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((0 : ℕ) : ℝ)
    L₁ u + f = scalarHsMul g 1 (by norm_num) a (Q₁ (f₀ + u)) + b →
      Z (D f + (D.comp L₁ - L₀.comp Dh) u) =
        scalarH0ContinuousMul g (C a) (Z (Q₀ (Dh u))) +
          scalarH0ContinuousMul g (C (R (Dh u))) (Z (D a)) - Z (L₀ (Dh u)) +
          (scalarH0ContinuousMul g (C a) (Z (Q₀ (Dh f₀))) +
            scalarH0ContinuousMul g (C (Q₁ f₀)) (Z (D a)) + Z (D b)) := by
  intro D Dh Z C Q₁ Q₀ R L₁ L₀ heq
  have hmul : Z (D (scalarHsMul g 1 (by norm_num) a (Q₁ (f₀ + u)))) =
      scalarH0ContinuousMul g (C a) (Z (D (Q₁ (f₀ + u)))) +
        scalarH0ContinuousMul g (C (Q₁ (f₀ + u))) (Z (D a)) :=
    parameterDerivativeHs_scalarHsMul g a (Q₁ (f₀ + u))
  have hcomm (v : Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) :
      D (Q₁ v) = Q₀ (Dh v) :=
    parameterDerivativeHs_parameterSecondDerivativeHs g 0 v
  have hfirst : Q₁ u = R (Dh u) := by
    simp only [Q₁, R, Dh, parameterSecondDerivativeHs, ContinuousLinearMap.comp_apply]
    rw [← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply]
  have h : Z (D (L₁ u)) + Z (D f) =
      Z (D (scalarHsMul g 1 (by norm_num) a (Q₁ (f₀ + u)))) + Z (D b) := by
    rw [← Z.map_add, ← D.map_add, heq, D.map_add, Z.map_add]
  rw [hmul, hcomm] at h
  simp only [map_add, add_apply] at h
  rw [hfirst] at h
  calc
    _ = Z (D (L₁ u)) + Z (D f) - Z (L₀ (Dh u)) := by
      simp only [sub_apply, ContinuousLinearMap.comp_apply, map_add, map_sub]
      abel
    _ = _ := by rw [h]; abel

def parameterDerivativeParabolicForcingHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (n : ℕ) (hn : 1 ≤ n)
    (a b : Tensor.SobolevScale.TensorHs g 0 0 ((n + 1 : ℕ) : ℝ))
    (f₀ : Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 : ℕ) : ℝ) + 2))
    (v : Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2)) : Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ) :=
  let D := (parameterDerivativeHs g n).comp (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
    (g := g) (r := 0) (s := 0) (by norm_num))
  let J := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
    (show (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ n)
  let Dh := (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
    (show (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ) by norm_num)).comp
      ((parameterDerivativeHs g (n + 2)).comp (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := 0) (s := 0)
        (show ((n + 2 : ℕ) : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 2 by push_cast; linarith)))
  let R := (parameterDerivativeHs g n).comp (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
    (g := g) (r := 0) (s := 0)
    (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith))
  let m := scalarHsMul g n (by simpa using hn)
  let Qhi := parameterSecondDerivativeHs g (n + 1)
  let Qlo := parameterSecondDerivativeHs g n
  let L := tensorScaleLaplacian (g := g) (r := 0) (s := 0) (n : ℝ)
  m (J a) (Qlo v) + m (R v) (D a) - L v +
    (m (J a) (Qlo (Dh f₀)) + m (J (Qhi f₀)) (D a) + D b)

theorem parameterDerivative_parabolic_equation_of_one_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n : ℕ} (hn : 1 ≤ n)
    (f₀ u : Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 : ℕ) : ℝ) + 2))
    (a b f : Tensor.SobolevScale.TensorHs g 0 0 ((n + 1 : ℕ) : ℝ)) :
    let D := (parameterDerivativeHs g n).comp (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (g := g) (r := 0) (s := 0) (by norm_num))
    let Dh := (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (show (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ) by norm_num)).comp
        ((parameterDerivativeHs g (n + 2)).comp (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
          (g := g) (r := 0) (s := 0)
          (show ((n + 2 : ℕ) : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 2 by push_cast; linarith)))
    let Lhi := tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((n + 1 : ℕ) : ℝ)
    let Llo := tensorScaleLaplacian (g := g) (r := 0) (s := 0) (n : ℝ)
    Lhi u + f = scalarHsMul g (n + 1) (by simp) a
        (parameterSecondDerivativeHs g (n + 1) (f₀ + u)) + b →
      D f + (D.comp Lhi - Llo.comp Dh) u =
        parameterDerivativeParabolicForcingHs g n hn a b f₀ (Dh u) := by
  intro D Dh Lhi Llo heq
  let J := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
    (show (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ n)
  let R := (parameterDerivativeHs g n).comp (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
    (g := g) (r := 0) (s := 0)
    (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith))
  let m := scalarHsMul g n (by simpa using hn)
  let Qhi := parameterSecondDerivativeHs g (n + 1)
  let Qlo := parameterSecondDerivativeHs g n
  have hmul : D (scalarHsMul g (n + 1) (by simp) a (Qhi (f₀ + u))) =
      m (J a) (D (Qhi (f₀ + u))) + m (J (Qhi (f₀ + u))) (D a) :=
    parameterDerivativeHs_scalarHsMul_of_one_le g hn a (Qhi (f₀ + u))
  have hcomm (v : Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 : ℕ) : ℝ) + 2)) :
      D (Qhi v) = Qlo (Dh v) :=
    parameterDerivativeHs_parameterSecondDerivativeHs g n v
  have hfirst : J (Qhi u) = R (Dh u) := by
    refine (ccToHsLin_dense g 0 (by positivity :
      (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 2)).induction_on u ?_ ?_
    · exact isClosed_eq (J.continuous.comp Qhi.continuous) (R.continuous.comp Dh.continuous)
    intro S
    simp only [ccToHsLin_apply, J, R, Dh, Qhi, ContinuousLinearMap.comp_apply,
      tensorHsInclusion_ccTensorToHs, parameterDerivativeHs_apply_ccTensorToHs,
      parameterSecondDerivativeHs_apply_ccTensorToHs]
  have h : D (Lhi u) + D f =
      D (scalarHsMul g (n + 1) (by simp) a (Qhi (f₀ + u))) + D b := by
    rw [← D.map_add, heq, D.map_add]
  rw [hmul, hcomm] at h
  simp only [map_add, add_apply] at h
  rw [hfirst] at h
  change D f + (D.comp Lhi - Llo.comp Dh) u =
    m (J a) (Qlo (Dh u)) + m (R (Dh u)) (D a) - Llo (Dh u) +
      (m (J a) (Qlo (Dh f₀)) + m (J (Qhi f₀)) (D a) + D b)
  calc
    _ = D (Lhi u) + D f - Llo (Dh u) := by
      simp only [sub_apply, ContinuousLinearMap.comp_apply]
      abel
    _ = _ := by rw [h]; abel

section

open MeasureTheory Filter Set
open scoped ENNReal
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private theorem memLp_bilinear_of_bound_left
    {Ω A B C : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C) {μ : Measure Ω} {p : ℝ≥0∞}
    {a : Ω → A} {b : Ω → B} (ha : AEStronglyMeasurable a μ)
    (hb : MemLp b p μ) {R : ℝ} (hR : ∀ᵐ t ∂μ, ‖a t‖ ≤ R) :
    MemLp (fun t => m (a t) (b t)) p μ := by
  refine MemLp.of_le_mul (c := ‖m‖ * R) hb
    (m.aestronglyMeasurable_comp₂ ha hb.aestronglyMeasurable) ?_
  filter_upwards [hR] with t ht
  exact (m.le_opNorm₂ _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
      (norm_nonneg _))

private theorem memLp_nonlinear_parabolic_forcing
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {m : ℕ} (hm : 1 ≤ m) {T : ℝ}
    (f₀ : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((m : ℝ) + 2)))
    (U : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((m : ℝ) + 2))) T)
    (a : ℝ → Tensor.SobolevScale.TensorHs g 0 0 (m : ℝ))
    (ha : AEStronglyMeasurable a (timeMeasure T))
    {C : ℝ} (haC : ∀ᵐ t ∂timeMeasure T, ‖a t‖ ≤ C)
    (b : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (m : ℝ))) T) :
    MemLp (fun t => WithLp.toLp 2 (fun i : ι =>
      scalarHsMul g m (by simpa using hm) (a t)
        (parameterSecondDerivativeHs g m (f₀ i + U t i)) + b t i -
          tensorScaleLaplacian (g := g) (r := 0) (s := 0) (m : ℝ) (U t i)))
      2 (timeMeasure T) := by
  let mh := scalarHsMul g m (by simpa using hm)
  let Lh := tensorScaleLaplacian (g := g) (r := 0) (s := 0) (m : ℝ)
  have hUi (i : ι) : MemLp (fun t => U t i) 2 (timeMeasure T) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((m : ℝ) + 2)) i).comp_memLp' (Lp.memLp U)
  have hbi (i : ι) : MemLp (fun t => b t i) 2 (timeMeasure T) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (m : ℝ)) i).comp_memLp' (Lp.memLp b)
  apply MemLp.of_eval_piLp
  intro i
  have hv : MemLp (fun t => parameterSecondDerivativeHs g m (f₀ i + U t i)) 2
      (timeMeasure T) :=
    (parameterSecondDerivativeHs g m).comp_memLp' ((memLp_const (f₀ i)).add (hUi i))
  have hp : MemLp (fun t => mh (a t)
      (parameterSecondDerivativeHs g m (f₀ i + U t i))) 2 (timeMeasure T) :=
    memLp_bilinear_of_bound_left mh ha hv haC
  exact (hp.add (hbi i)).sub (Lh.comp_memLp' (hUi i))

theorem exists_timeL2_parabolic_forcing_lift
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) {T : ℝ}
    (f₀ : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((m : ℝ) + 2)))
    (U : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((m : ℝ) + 2))) T)
    (F : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ))) T)
    (a : ℝ → Tensor.SobolevScale.TensorHs g 0 0 (m : ℝ))
    (ha : AEStronglyMeasurable a (timeMeasure T))
    {C : ℝ} (haC : ∀ᵐ t ∂timeMeasure T, ‖a t‖ ≤ C)
    (b : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (m : ℝ))) T) :
    let J := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast hnm)
    let K := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (show (n : ℝ) + 2 ≤ (m : ℝ) + 2 by exact_mod_cast Nat.add_le_add_right hnm 2)
    let ml := scalarHsMul g n (by simpa using hn)
    let mh := scalarHsMul g m (by simpa using hn.trans hnm)
    let Ll := tensorScaleLaplacian (g := g) (r := 0) (s := 0) (n : ℝ)
    let Lh := tensorScaleLaplacian (g := g) (r := 0) (s := 0) (m : ℝ)
    (∀ᵐ t ∂timeMeasure T, ∀ i,
      Ll (K (U t i)) + F t i =
        ml (J (a t)) (parameterSecondDerivativeHs g n (K (f₀ i + U t i))) + J (b t i)) →
    ∃ FH : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (m : ℝ))) T,
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)).compLpL 2 (timeMeasure T) FH = F ∧
      ∀ᵐ t ∂timeMeasure T, ∀ i,
        Lh (U t i) + FH t i =
          mh (a t) (parameterSecondDerivativeHs g m (f₀ i + U t i)) + b t i := by
  intro J K ml mh Ll Lh heq
  let JV : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (m : ℝ)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ)) :=
    ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
  let KV : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((m : ℝ) + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2)) :=
    ContinuousLinearMap.piLpMap 2 (fun _ : ι => K)
  let LhV : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((m : ℝ) + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (m : ℝ)) :=
    ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) (m : ℝ))
  let LlV : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ)) :=
    ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) (n : ℝ))
  let QhV : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((m : ℝ) + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (m : ℝ)) :=
    ContinuousLinearMap.piLpMap 2 (fun _ : ι => parameterSecondDerivativeHs g m)
  let QlV : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ)) :=
    ContinuousLinearMap.piLpMap 2 (fun _ : ι => parameterSecondDerivativeHs g n)
  let mhV : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (m : ℝ)) →
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (m : ℝ)) →
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (m : ℝ)) :=
    fun z x => WithLp.toLp 2 (fun i : ι => mh (z i) (x i))
  let mlV : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ)) →
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ)) →
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ)) :=
    fun z x => WithLp.toLp 2 (fun i : ι => ml (z i) (x i))
  let aH : ℝ → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (m : ℝ)) :=
    fun t => WithLp.toLp 2 (fun _ : ι => a t)
  let aL : ℝ → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ)) := fun t => JV (aH t)
  have hL (v : Tensor.SobolevScale.TensorHs g 0 0 ((m : ℝ) + 2)) : J (Lh v) = Ll (K v) := by
    apply Tensor.SobolevScale.TensorHs.ext
    funext i
    simp only [J, K, Lh, Ll, Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, tensorScaleLaplacian_coeff]
  have hQ (v : Tensor.SobolevScale.TensorHs g 0 0 ((m : ℝ) + 2)) :
      J (parameterSecondDerivativeHs g m v) = parameterSecondDerivativeHs g n (K v) :=
    (parameterSecondDerivativeHs_tensorHsInclusion g hnm v).symm
  have hM (v w : Tensor.SobolevScale.TensorHs g 0 0 (m : ℝ)) : J (mh v w) = ml (J v) (J w) :=
    tensorHsInclusion_scalarHsMul g (by simpa using hn) hnm v w
  have hLs : ∀ x, JV (LhV x) = LlV (KV x) := by
    intro x
    apply PiLp.ext
    intro i
    exact hL (x i)
  have hQs : ∀ x, JV (QhV x) = QlV (KV x) := by
    intro x
    apply PiLp.ext
    intro i
    exact hQ (x i)
  have hMs : ∀ t x, JV (mhV (aH t) x) = mlV (aL t) (JV x) := by
    intro t x
    apply PiLp.ext
    intro i
    exact hM (a t) (x i)
  have hlow : ∀ᵐ t ∂timeMeasure T,
      LlV (KV (U t)) + F t = mlV (aL t) (QlV (KV (f₀ + U t))) + JV (b t) := by
    filter_upwards [heq] with t ht
    apply PiLp.ext
    intro i
    simpa only [JV, KV, LlV, QlV, mlV, aL, PiLp.add_apply,
      ContinuousLinearMap.piLpMap_apply] using ht i
  have hmem : MemLp (fun t => mhV (aH t) (QhV (f₀ + U t)) + b t - LhV (U t))
      2 (timeMeasure T) := by
    convert memLp_nonlinear_parabolic_forcing g (hn.trans hnm) f₀ U a ha haC b using 1
    funext t
    apply PiLp.ext
    intro i
    rfl
  obtain ⟨FH, hFH, hhigh⟩ :=
    DifferentialGeometry.Analysis.Parabolic.QuasiLinear.exists_forcing_lift
      JV KV LhV LlV QhV QlV mhV mlV aH aL f₀ U F b hLs hQs hMs hlow hmem
  refine ⟨FH, hFH, ?_⟩
  filter_upwards [hhigh] with t ht i
  simpa only [LhV, QhV, mhV, PiLp.add_apply,
    ContinuousLinearMap.piLpMap_apply] using congrArg (fun v => v i) ht

open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

theorem exists_timeL2_parabolic_forcing_lift_of_continuousOn
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) {T : ℝ} (hT : 0 < T)
    (f₀ : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((m : ℝ) + 2)))
    (U : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((m : ℝ) + 2))) T)
    (F : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ))) T)
    (a : ℝ → Tensor.SobolevScale.TensorHs g 0 0 (m : ℝ))
    (b : ℝ → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (m : ℝ)))
    (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T)) :
    let J := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast hnm)
    let K := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (show (n : ℝ) + 2 ≤ (m : ℝ) + 2 by exact_mod_cast Nat.add_le_add_right hnm 2)
    let ml := scalarHsMul g n (by simpa using hn)
    let mh := scalarHsMul g m (by simpa using hn.trans hnm)
    let Ll := tensorScaleLaplacian (g := g) (r := 0) (s := 0) (n : ℝ)
    let Lh := tensorScaleLaplacian (g := g) (r := 0) (s := 0) (m : ℝ)
    (ContinuousLinearMap.piLpMap 2 (fun _ : ι => K)).compLpL 2 (timeMeasure T) U =
      maximalRegularityDuhamelVectorField hT 0 F →
    (∀ᵐ t ∂timeMeasure T, ∀ i,
      Ll (K (U t i)) + F t i =
        ml (J (a t)) (parameterSecondDerivativeHs g n (K (f₀ i + U t i))) + J (b t i)) →
    ∃ FH : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (m : ℝ))) T,
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)).compLpL 2 (timeMeasure T) FH = F ∧
      U = maximalRegularityDuhamelVectorField hT 0 FH ∧
      ∀ᵐ t ∂timeMeasure T, ∀ i,
        Lh (U t i) + FH t i =
          mh (a t) (parameterSecondDerivativeHs g m (f₀ i + U t i)) + b t i := by
  intro J K ml mh Ll Lh hU heq
  have hbm : MemLp b 2 (timeMeasure T) := memLp_of_continuousOn hb
  let B := hbm.toLp b
  have hB : ∀ᵐ t ∂timeMeasure T, B t = b t := MemLp.coeFn_toLp hbm
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  have haC : ∀ᵐ t ∂timeMeasure T, ‖a t‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hC t ht
  have heqB : ∀ᵐ t ∂timeMeasure T, ∀ i,
      Ll (K (U t i)) + F t i =
        ml (J (a t)) (parameterSecondDerivativeHs g n (K (f₀ i + U t i))) + J (B t i) := by
    filter_upwards [heq, hB] with t ht hb
    rw [hb]
    exact ht
  obtain ⟨FH, hFH, hhigh⟩ := exists_timeL2_parabolic_forcing_lift g hn hnm f₀ U F a
    (ha.aestronglyMeasurable measurableSet_Icc) haC B heqB
  refine ⟨FH, hFH, ?_, ?_⟩
  · apply eq_maximalRegularityDuhamelVectorField_of_tensorHsInclusion_eq
      (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast hnm) hT
      (tensorResolventL2_isCompactOperator g 0 0) 0 F FH U hFH
    simpa only [map_zero] using hU
  · filter_upwards [hhigh, hB] with t ht hb
    rw [hb] at ht
    exact ht

end

end AddCircle

open MeasureTheory Filter Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open TimeSobolev MaximalRegularity
open DifferentialGeometry.Analysis.Spectral

private theorem compLpL_add_apply_ae
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {T : ℝ}
    (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (F : timeL2 X T) (U : timeL2 Y T) :
    ∀ᵐ t ∂timeMeasure T,
      (A.compLpL 2 (timeMeasure T) F + B.compLpL 2 (timeMeasure T) U) t =
        A (F t) + B (U t) := by
  filter_upwards [Lp.coeFn_add (A.compLpL 2 (timeMeasure T) F)
    (B.compLpL 2 (timeMeasure T) U), A.coeFn_compLpL F, B.coeFn_compLpL U]
    with t ha hA hB
  rw [ha, Pi.add_apply, hA, hB]

private theorem parameterDerivativeDuhamelForcing_apply_ae
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    {T : ℝ} (hT : 0 < T)
    (F : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n + 1 : ℕ) : ℝ))) T) :
    let D : (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 : ℕ) : ℝ)))) →L[ℝ] (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ)))) :=
      (AddCircle.parameterDerivativeHsPi (ι := ι) g n).comp
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := 0) (s := 0)
          (by push_cast; rfl : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ))))
    let Dh : (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 : ℕ) : ℝ) + 2))) →L[ℝ] (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2))) :=
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := 0) (s := 0)
          (by push_cast; rfl : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ)))).comp
      ((AddCircle.parameterDerivativeHsPi (ι := ι) g (n + 2)).comp
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
          (g := g) (r := 0) (s := 0)
            (by push_cast; linarith : ((n + 2 : ℕ) : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 2))))
    let U : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 : ℕ) : ℝ) + 2))) T :=
      maximalRegularityDuhamelVectorField (g := g) (r := 0) (s := 0)
      (a := ((n + 1 : ℕ) : ℝ)) hT 0 F
    let L₁ : (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 : ℕ) : ℝ) + 2))) →L[ℝ] (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 : ℕ) : ℝ)))) :=
      ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((n + 1 : ℕ) : ℝ))
    let L₀ : (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2))) →L[ℝ] (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ)))) :=
      ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) (n : ℝ))
    let G : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ))) T :=
      parameterDerivativeDuhamelForcing g n hT F
    ∀ᵐ t ∂timeMeasure T, G t =
      D (F t) + (D.comp L₁ - L₀.comp Dh) (U t) := by
  intro D Dh U L₁ L₀ G
  unfold G parameterDerivativeDuhamelForcing
  exact compLpL_add_apply_ae D (D.comp L₁ - L₀.comp Dh) F U

private theorem parameterDerivative_duhamel_vector_field_apply_ae
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    {T : ℝ} (hT : 0 < T)
    (F : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n + 1 : ℕ) : ℝ))) T) :
    let Dh : (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 : ℕ) : ℝ) + 2))) →L[ℝ] (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2))) :=
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := 0) (s := 0)
          (by push_cast; rfl : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ)))).comp
      ((AddCircle.parameterDerivativeHsPi (ι := ι) g (n + 2)).comp
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
          (g := g) (r := 0) (s := 0)
            (by push_cast; linarith : ((n + 2 : ℕ) : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 2))))
    let U : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 : ℕ) : ℝ) + 2))) T :=
      maximalRegularityDuhamelVectorField (g := g) (r := 0) (s := 0)
      (a := ((n + 1 : ℕ) : ℝ)) hT 0 F
    let G : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ))) T :=
      parameterDerivativeDuhamelForcing g n hT F
    let V : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2))) T :=
      maximalRegularityDuhamelVectorField (g := g) (r := 0) (s := 0)
        (a := (n : ℝ)) hT 0 G
    ∀ᵐ t ∂timeMeasure T, Dh (U t) = V t := by
  intro Dh U G V
  have hV : Dh.compLpL 2 (timeMeasure T) U = V :=
    (parameterDerivative_duhamel_vector_eq g n hT F).1
  have h := Dh.coeFn_compLpL U
  rw [hV] at h
  exact h.symm

theorem parameterDerivativeDuhamelForcing_ae_eq
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T)
    (F : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (f₀ : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)))
    (a : ℝ → Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))
    (b : ℝ → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))) :
    let Z : Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 0 :=
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
    let Q₁ := AddCircle.parameterSecondDerivativeHs g 1
    let L₁ := tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((1 : ℕ) : ℝ)
    let U : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))) T :=
      maximalRegularityDuhamelVectorField (g := g) (r := 0) (s := 0)
      (a := ((1 : ℕ) : ℝ)) hT 0 F
    let G : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ))) T :=
      parameterDerivativeDuhamelForcing g 0 hT F
    let V : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((0 : ℕ) : ℝ) + 2))) T :=
      maximalRegularityDuhamelVectorField (g := g) (r := 0) (s := 0)
      (a := ((0 : ℕ) : ℝ)) hT 0 G
    (∀ᵐ t ∂timeMeasure T, ∀ i,
      L₁ (U t i) + F t i = scalarHsMul g 1 (by norm_num) (a t) (Q₁ (f₀ i + U t i)) + b t i) →
    ∀ᵐ t ∂timeMeasure T, ∀ i,
      Z (G t i) = AddCircle.parameterDerivativeParabolicForcing g (a t) (b t i) (f₀ i) (V t i) := by
  intro Z Q₁ L₁ U G V heq
  let L₀ := tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((0 : ℕ) : ℝ)
  let Dv : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ)) := (AddCircle.parameterDerivativeHsPi (ι := ι) g 0).comp
    (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (g := g) (r := 0) (s := 0)
        (by norm_num : ((0 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ))))
  let Dhv : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((0 : ℕ) : ℝ) + 2)) := (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (g := g) (r := 0) (s := 0)
        (by norm_num : ((0 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ)))).comp
    ((AddCircle.parameterDerivativeHsPi g 2).comp
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := 0) (s := 0)
          (by norm_num : ((2 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2))))
  let L₁v : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)) := ContinuousLinearMap.piLpMap 2 (fun _ : ι => L₁)
  let L₀v : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((0 : ℕ) : ℝ) + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ)) := ContinuousLinearMap.piLpMap 2 (fun _ : ι => L₀)
  have hVa : ∀ᵐ t ∂timeMeasure T, Dhv (U t) = V t :=
    parameterDerivative_duhamel_vector_field_apply_ae g 0 hT F
  have hG : ∀ᵐ t ∂timeMeasure T,
      G t = Dv (F t) + (Dv.comp L₁v - L₀v.comp Dhv) (U t) :=
    parameterDerivativeDuhamelForcing_apply_ae g 0 hT F
  filter_upwards [heq, hG, hVa] with t ht hgt hvt
  intro i
  have hvti : Dhv (U t) i = V t i := congrArg (fun v => v i) hvt
  calc
    Z (G t i) = Z ((Dv (F t) + (Dv.comp L₁v - L₀v.comp Dhv) (U t)) i) :=
      congrArg (fun v => Z (v i)) hgt
    _ = AddCircle.parameterDerivativeParabolicForcing g (a t) (b t i) (f₀ i)
        (Dhv (U t) i) :=
      AddCircle.parameterDerivative_parabolic_equation g (f₀ i) (U t i) (a t) (b t i)
        (F t i) (ht i)
    _ = AddCircle.parameterDerivativeParabolicForcing g (a t) (b t i) (f₀ i)
        (V t i) :=
      congrArg (AddCircle.parameterDerivativeParabolicForcing g (a t) (b t i) (f₀ i)) hvti

theorem parameterDerivativeDuhamelForcing_ae_eq_of_one_le
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T)
    (F : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n + 1 : ℕ) : ℝ))) T)
    (f₀ : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 : ℕ) : ℝ) + 2)))
    (a : ℝ → Tensor.SobolevScale.TensorHs g 0 0 ((n + 1 : ℕ) : ℝ))
    (b : ℝ → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n + 1 : ℕ) : ℝ))) :
    let Qhi := AddCircle.parameterSecondDerivativeHs g (n + 1)
    let Lhi := tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((n + 1 : ℕ) : ℝ)
    let U := maximalRegularityDuhamelVectorField (g := g) (r := 0) (s := 0)
      (a := ((n + 1 : ℕ) : ℝ)) hT 0 F
    let G := parameterDerivativeDuhamelForcing g n hT F
    let V := maximalRegularityDuhamelVectorField (g := g) (r := 0) (s := 0)
      (a := (n : ℝ)) hT 0 G
    (∀ᵐ t ∂timeMeasure T, ∀ i, Lhi (U t i) + F t i =
      scalarHsMul g (n + 1) (by simp) (a t) (Qhi (f₀ i + U t i)) + b t i) →
    ∀ᵐ t ∂timeMeasure T, ∀ i,
      G t i = AddCircle.parameterDerivativeParabolicForcingHs g n hn
        (a t) (b t i) (f₀ i) (V t i) := by
  intro Qhi Lhi U G V heq
  let D := (AddCircle.parameterDerivativeHsPi (ι := ι) g n).comp
    (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (g := g) (r := 0) (s := 0)
      (show (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) by norm_num)))
  let Dh := (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (g := g) (r := 0) (s := 0)
      (show (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ) by norm_num))).comp
    ((AddCircle.parameterDerivativeHsPi g (n + 2)).comp
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := 0) (s := 0)
        (show ((n + 2 : ℕ) : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 2 by push_cast; linarith only))))
  let Lh := ContinuousLinearMap.piLpMap 2 (fun _ : ι => Lhi)
  let Ll := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorScaleLaplacian (g := g) (r := 0) (s := 0) (n : ℝ))
  let K := D.comp Lh - Ll.comp Dh
  have hVa : ∀ᵐ t ∂timeMeasure T, Dh (U t) = V t :=
    parameterDerivative_duhamel_vector_field_apply_ae g n hT F
  have hG : ∀ᵐ t ∂timeMeasure T, G t = D (F t) + K (U t) :=
    parameterDerivativeDuhamelForcing_apply_ae g n hT F
  filter_upwards [heq, hG, hVa] with t ht hgt hvt
  intro i
  have hvti : Dh (U t) i = V t i := congrArg (fun v => v i) hvt
  calc
    G t i = (D (F t) + K (U t)) i := congrArg (fun v => v i) hgt
    _ = AddCircle.parameterDerivativeParabolicForcingHs g n hn
        (a t) (b t i) (f₀ i) (Dh (U t) i) :=
      AddCircle.parameterDerivative_parabolic_equation_of_one_le g hn
        (f₀ i) (U t i) (a t) (b t i) (F t i) (ht i)
    _ = AddCircle.parameterDerivativeParabolicForcingHs g n hn
        (a t) (b t i) (f₀ i) (V t i) :=
      congrArg (AddCircle.parameterDerivativeParabolicForcingHs g n hn
        (a t) (b t i) (f₀ i)) hvti

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

noncomputable section

open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private theorem parabolic_equation_of_tensorHsInclusion
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (f U : Tensor.SobolevScale.TensorHs g 0 0 ((m : ℝ) + 2)) (F a b : Tensor.SobolevScale.TensorHs g 0 0 (m : ℝ)) :
    let J := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast hnm)
    let K := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (show (n : ℝ) + 2 ≤ (m : ℝ) + 2 by exact_mod_cast Nat.add_le_add_right hnm 2)
    tensorScaleLaplacian (g := g) (r := 0) (s := 0) (n : ℝ) (K U) + J F =
      scalarHsMul g n (by simpa using hn) (J a)
        (parameterSecondDerivativeHs g n (K f + K U)) + J b →
    tensorScaleLaplacian (g := g) (r := 0) (s := 0) (m : ℝ) U + F =
      scalarHsMul g m (by simpa using hn.trans hnm) a
        (parameterSecondDerivativeHs g m (f + U)) + b := by
  intro J K hPDE
  have hL : J (tensorScaleLaplacian (g := g) (r := 0) (s := 0) (m : ℝ) U) =
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) (n : ℝ) (K U) := by
    apply Tensor.SobolevScale.TensorHs.ext
    funext i
    simp only [J, K, Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, tensorScaleLaplacian_coeff]
  have hQ : J (parameterSecondDerivativeHs g m (f + U)) =
      parameterSecondDerivativeHs g n (K (f + U)) :=
    (parameterSecondDerivativeHs_tensorHsInclusion g hnm (f + U)).symm
  have hM := tensorHsInclusion_scalarHsMul g (by simpa using hn) hnm a
    (parameterSecondDerivativeHs g m (f + U))
  apply Tensor.SobolevScale.Embedding.tensorHsInclusion_injective
    (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast hnm)
  change J (_ + F) = J (_ + b)
  rw [J.map_add, J.map_add, hL, hM, hQ, K.map_add]
  exact hPDE

end AddCircle

end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open DifferentialGeometry.Analysis.Spectral
open TimeSobolev MaximalRegularity
open AddCircle

private theorem duhamel_parabolic_equation_of_forcing_projection
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) {T : ℝ} (hT : 0 < T)
    (f : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((m : ℝ) + 2)))
    (fLow : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2)))
    (F : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (m : ℝ))) T)
    (FLow : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ))) T)
    (a : ℝ → Tensor.SobolevScale.TensorHs g 0 0 (m : ℝ))
    (b : ℝ → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (m : ℝ)))
    (aLow : ℝ → Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ))
    (bLow : ℝ → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ))) :
    let J := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast hnm)
    let K := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (show (n : ℝ) + 2 ≤ (m : ℝ) + 2 by exact_mod_cast Nat.add_le_add_right hnm 2)
    let U := maximalRegularityDuhamelVectorField hT 0 F
    let ULow := maximalRegularityDuhamelVectorField hT 0 FLow
    ContinuousLinearMap.piLpMap 2 (fun _ : ι => K) f = fLow →
    (ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)).compLpL 2 (timeMeasure T) F = FLow →
    (∀ᵐ t ∂timeMeasure T, J (a t) = aLow t) →
    (∀ᵐ t ∂timeMeasure T, ∀ i, J (b t i) = bLow t i) →
    (∀ᵐ t ∂timeMeasure T, ∀ i,
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) (n : ℝ) (ULow t i) + FLow t i =
        scalarHsMul g n (by simpa using hn) (aLow t)
          (parameterSecondDerivativeHs g n (fLow i + ULow t i)) + bLow t i) →
    ∀ᵐ t ∂timeMeasure T, ∀ i,
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) (m : ℝ) (U t i) + F t i =
        scalarHsMul g m (by simpa using hn.trans hnm) (a t)
          (parameterSecondDerivativeHs g m (f i + U t i)) + b t i := by
  intro J K U ULow hf hF ha hb hPDE
  let JV := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
  let KV := ContinuousLinearMap.piLpMap 2 (fun _ : ι => K)
  change JV.compLpL 2 (timeMeasure T) F = FLow at hF
  have hU : KV.compLpL 2 (timeMeasure T) U = ULow := by
    have hnat : KV.compLpL 2 (timeMeasure T) U =
        maximalRegularityDuhamelVectorField hT (KV 0)
          (JV.compLpL 2 (timeMeasure T) F) :=
      maximalRegularityDuhamelVectorField_compLpL_tensorHsInclusion
        (g := g) (r := 0) (s := 0) (ι := ι)
        (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast hnm) hT
        (tensorResolventL2_isCompactOperator g 0 0) 0 F
    rw [map_zero, hF] at hnat
    exact hnat
  have hFae := JV.coeFn_compLpL (p := 2) (μ := timeMeasure T) F
  have hUae := KV.coeFn_compLpL (p := 2) (μ := timeMeasure T) U
  rw [hF] at hFae
  rw [hU] at hUae
  filter_upwards [ha, hb, hPDE, hFae, hUae] with t hat hbt hpt hft hut
  intro i
  apply parabolic_equation_of_tensorHsInclusion g hn hnm (f i) (U t i) (F t i) (a t) (b t i)
  have hfi := congrArg (fun z => z i) hf
  have hFi := congrArg (fun z => z i) hft
  have hUi := congrArg (fun z => z i) hut
  change K (f i) = fLow i at hfi
  change FLow t i = J (F t i) at hFi
  change ULow t i = K (U t i) at hUi
  rw [← hUi, ← hFi, hat, hbt i, hfi]
  exact hpt i

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

end

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open MeasureTheory Filter Set
open scoped ENNReal
open TimeSobolev MaximalRegularity
open DifferentialGeometry.Analysis.Spectral
open AddCircle

private theorem duhamel_parabolic_equation_of_common_baseline
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    {T : ℝ} (hT : 0 < T)
    (fbase : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)))
    (H : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2)))
    (f₀ : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((2 : ℕ) : ℝ) + 2)))
    (force : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((k + 2 : ℕ) : ℝ))) T)
    (F₂ : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((2 : ℕ) : ℝ))) T)
    (a : ℝ → Tensor.SobolevScale.TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))
    (b : ℝ → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)))
    (a₂ : ℝ → Tensor.SobolevScale.TensorHs g 0 0 ((2 : ℕ) : ℝ))
    (b₂ : ℝ → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((2 : ℕ) : ℝ))) :
    let J := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show k + 2 ≤ k + 3 by omega) :
        ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let P := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : ((k + 2 : ℕ) : ℝ) + 2 ≤ ((k + 3 : ℕ) : ℝ) + 2)
    let P₂ := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show 2 ≤ k + 3 by omega) :
        ((2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let R := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show 2 ≤ k + 2 by omega) :
        ((2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ))
    let BH := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
          ((1 : ℕ) : ℝ) + 2 ≤ ((k + 3 : ℕ) : ℝ) + 2))
    let B₀ := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2))
    let U := maximalRegularityDuhamelVectorField hT 0 force
    let U₂ := maximalRegularityDuhamelVectorField hT 0 F₂
    BH H = fbase → B₀ f₀ = fbase →
    (ContinuousLinearMap.piLpMap 2 (fun _ : ι => R)).compLpL
      2 (timeMeasure T) force = F₂ →
    (fun t => P₂ (a t)) =ᵐ[timeMeasure T] a₂ →
    (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : ι => P₂) (b t))
      =ᵐ[timeMeasure T] b₂ →
    (∀ᵐ t ∂timeMeasure T, ∀ i,
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((2 : ℕ) : ℝ) (U₂ t i) + F₂ t i =
        scalarHsMul g 2 (by norm_num) (a₂ t)
          (parameterSecondDerivativeHs g 2 (f₀ i + U₂ t i)) + b₂ t i) →
    ∀ᵐ t ∂timeMeasure T, ∀ i,
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((k + 2 : ℕ) : ℝ) (U t i) + force t i =
        scalarHsMul g (k + 2) (by simp) (J (a t))
          (parameterSecondDerivativeHs g (k + 2) (P (H i) + U t i)) + J (b t i) := by
  intro J P P₂ R BH B₀ U U₂ hH hf₀ hforce₂ ha₂proj hb₂proj hPDE₂
  apply duhamel_parabolic_equation_of_forcing_projection
    g (by norm_num : 1 ≤ 2) (by omega : 2 ≤ k + 2) hT
    (ContinuousLinearMap.piLpMap 2 (fun _ : ι => P) H) f₀
    force F₂ (fun t => J (a t))
    (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : ι => J) (b t)) a₂ b₂
  · apply PiLp.ext
    intro i
    apply Tensor.SobolevScale.Embedding.tensorHsInclusion_injective
      (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2)
    have hi := congrArg (fun z => z i) (hH.trans hf₀.symm)
    simpa only [BH, B₀, P, ContinuousLinearMap.piLpMap_apply,
      ← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply] using hi
  · exact hforce₂
  · filter_upwards [ha₂proj] with t ht
    simpa only [J, P₂, ← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply] using ht
  · filter_upwards [hb₂proj] with t ht
    intro i
    simpa only [J, P₂, ContinuousLinearMap.piLpMap_apply,
      ← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply] using congrArg (fun z => z i) ht
  · exact hPDE₂

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
