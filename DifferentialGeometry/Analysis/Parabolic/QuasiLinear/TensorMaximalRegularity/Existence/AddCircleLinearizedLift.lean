module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.AddCircleLinearizedBaseline
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.AddCircleLinearizedOperators
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.AddCircleDriftMemLp
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.LinearTimeDependentInclusion
import all DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.LinearTimeDependent
import all DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.LinearTimeDependentInclusion
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.FixedPoint.Mixed

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

variable {ι : Type*} [Fintype ι]

theorem memLp_parameterDrift_low
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    (a₂ : timeL2 (Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T)
    (Z : (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (0 : ℝ))) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ))) :
    MemLp (fun t => Z.comp (AddCircle.parameterDriftOperatorH0Pi (ι := ι) g (a₂ t)))
      2 (timeMeasure T) :=
  (AddCircle.memLp_parameterDriftOperatorH0Pi (ι := ι) g (Lp.memLp a₂)).continuousLinearMap_comp
    (ContinuousLinearMap.compL ℝ
      (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((0 : ℕ) : ℝ) + 1)))
      (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (0 : ℝ)))
      (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ))) Z)

def affineHeatEquation
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (a : ℝ)
    {T : ℝ} (hT : 0 < T)
    (A2 : ℝ → (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (a + 2))) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 a))
    (A1 : ℝ → (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (a + 1))) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 a))
    (f₀ F : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 a)) T) : Prop :=
  let V : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (a + 2))) T :=
    heatDuhamelVectorField (g := g) (r := 0) (s := 0) (a := a) hT 0 F
  let K : (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (a + 2))) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (a + 1)) :=
    ContinuousLinearMap.piLpMap 2 fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (g := g) (r := 0) (s := 0) (by linarith : a + 1 ≤ a + 2)
  ∀ᵐ t ∂timeMeasure T, F t = A2 t (V t) + A1 t (K (V t)) + f₀ t

def timeH1ToH0
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (T : ℝ) :
    timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))) T →L[ℝ]
      timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ))) T :=
  let J : (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ)) :=
    ContinuousLinearMap.piLpMap 2 fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (g := g) (r := 0) (s := 0) (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ))
  J.compLpL 2 (timeMeasure T)

private theorem parameterDerivativeBaselineForcingLp_low_ae
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    (f₀ : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((2 : ℕ) : ℝ) + 2)))
    (a₂ : timeL2 (Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T)
    (b₂ : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))) T) :
    let J : Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1) →L[ℝ]
        Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)
    let P : Tensor.SobolevScale.TensorHs g 0 0 (((2 : ℕ) : ℝ) + 2) →L[ℝ]
        Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2) := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2)
    let Z : (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (0 : ℝ))) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ)) := ContinuousLinearMap.piLpMap 2 fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (g := g) (r := 0) (s := 0) (by norm_num : ((0 : ℕ) : ℝ) ≤ (0 : ℝ))
    let fhigh : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))) T :=
      AddCircle.parameterDerivativeBaselineForcingLp g f₀ a₂ b₂
    let fLow : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ))) T :=
      timeH1ToH0 g T fhigh
    ∀ᵐ t ∂timeMeasure T, fLow t =
      Z (WithLp.toLp 2 (fun i => AddCircle.parameterDerivativeParabolicForcing g
        (J (a₂ t)) (J (b₂ t i)) (P (f₀ i)) 0)) := by
  intro J P Z fhigh fLow
  let J₀ : (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ)) :=
    ContinuousLinearMap.piLpMap 2 fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (g := g) (r := 0) (s := 0) (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ))
  filter_upwards [J₀.coeFn_compLpL fhigh,
    AddCircle.parameterDerivativeBaselineForcingLp_ae g f₀ a₂ b₂] with t hj hf
  change fLow t = J₀ (fhigh t) at hj
  rw [hj, hf]
  have hp := congrArg Z (AddCircle.tensorHsInclusion_parameterDerivativeBaselineForcingHsPi
    g f₀ (a₂ t) (b₂ t))
  refine Eq.trans ?_ hp
  apply PiLp.ext
  intro i
  apply Tensor.SobolevScale.TensorHs.ext
  rfl

private theorem parameterDerivativeParabolicForcing_eq_low_operators
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (a₂ : Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))
    (b : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (f₀ : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)))
    (v : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((0 : ℕ) : ℝ) + 2)))
    (w : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ))) :
    let J : Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1) →L[ℝ]
        Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) :=
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)
    let Z₀ : Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 (0 : ℝ) :=
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
    let Z : (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (0 : ℝ))) →L[ℝ]
        PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ)) :=
      ContinuousLinearMap.piLpMap 2 fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := 0) (s := 0) (by norm_num : ((0 : ℕ) : ℝ) ≤ (0 : ℝ))
    let K : (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((0 : ℕ) : ℝ) + 2))) →L[ℝ]
        PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((0 : ℕ) : ℝ) + 1)) :=
      ContinuousLinearMap.piLpMap 2 fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := 0) (s := 0)
          (by norm_num : ((0 : ℕ) : ℝ) + 1 ≤ ((0 : ℕ) : ℝ) + 2)
    (∀ i, Z₀ (w i) = AddCircle.parameterDerivativeParabolicForcing g
      (J a₂) (b i) (f₀ i) (v i)) →
    w = (Z.comp (AddCircle.parameterPrincipalOperatorH0Pi g (J a₂))) v +
      (Z.comp (AddCircle.parameterDriftOperatorH0Pi g a₂)) (K v) +
      Z (WithLp.toLp 2 (fun i => AddCircle.parameterDerivativeParabolicForcing g
        (J a₂) (b i) (f₀ i) 0)) := by
  intro J Z₀ Z K hw
  have he : w = Z (WithLp.toLp 2 (fun i =>
      AddCircle.parameterDerivativeParabolicForcing g (J a₂) (b i) (f₀ i) (v i))) := by
    apply PiLp.ext
    intro i
    change w i = Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (by norm_num : ((0 : ℕ) : ℝ) ≤ (0 : ℝ)) (AddCircle.parameterDerivativeParabolicForcing g
      (J a₂) (b i) (f₀ i) (v i))
    rw [← hw i]
    apply Tensor.SobolevScale.TensorHs.ext
    rfl
  refine he.trans ?_
  have hp := congrArg Z (AddCircle.parameterDerivativeParabolicForcing_eq_operators
    g a₂ b f₀ v)
  simpa only [J, K, ContinuousLinearMap.comp_apply, map_add] using hp

private theorem parameterDerivativeDuhamelForcing_affineHeatEquation
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T)
    (F : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (f₀ : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((2 : ℕ) : ℝ) + 2)))
    (a₂ : timeL2 (Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T)
    (b₂ : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))) T) :
    let J : Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1) →L[ℝ]
        Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) :=
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)
    let P : Tensor.SobolevScale.TensorHs g 0 0 (((2 : ℕ) : ℝ) + 2) →L[ℝ]
        Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2) :=
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2)
    let Z : (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (0 : ℝ))) →L[ℝ]
        PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ)) :=
      ContinuousLinearMap.piLpMap 2 fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := 0) (s := 0) (by norm_num : ((0 : ℕ) : ℝ) ≤ (0 : ℝ))
    let A2l : ℝ → (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((0 : ℕ) : ℝ) + 2))) →L[ℝ]
        PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ)) :=
      fun t => Z.comp (AddCircle.parameterPrincipalOperatorH0Pi (ι := ι) g (J (a₂ t)))
    let A1l : ℝ → (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((0 : ℕ) : ℝ) + 1))) →L[ℝ]
        PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ)) :=
      fun t => Z.comp (AddCircle.parameterDriftOperatorH0Pi (ι := ι) g (a₂ t))
    let fhigh : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))) T :=
      AddCircle.parameterDerivativeBaselineForcingLp g f₀ a₂ b₂
    let U : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))) T :=
      maximalRegularityDuhamelVectorField (g := g) (r := 0) (s := 0)
        (a := ((1 : ℕ) : ℝ)) hT 0 F
    let G : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ))) T :=
      parameterDerivativeDuhamelForcing g 0 hT F
    (∀ᵐ t ∂timeMeasure T, ∀ i,
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((1 : ℕ) : ℝ) (U t i) + F t i =
        scalarHsMul g 1 (by norm_num) (J (a₂ t))
          (AddCircle.parameterSecondDerivativeHs g 1 (P (f₀ i) + U t i)) + J (b₂ t i)) →
    affineHeatEquation g ((0 : ℕ) : ℝ) hT A2l A1l (timeH1ToH0 g T fhigh) G := by
  intro J P Z A2l A1l fhigh U G heq
  let V : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((0 : ℕ) : ℝ) + 2))) T :=
    maximalRegularityDuhamelVectorField (g := g) (r := 0) (s := 0)
      (a := ((0 : ℕ) : ℝ)) hT 0 G
  have hweak := parameterDerivativeDuhamelForcing_ae_eq g hT F
    (ContinuousLinearMap.piLpMap 2 (fun _ : ι => P) f₀)
    (fun t => J (a₂ t))
    (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : ι => J) (b₂ t)) heq
  have hbase := parameterDerivativeBaselineForcingLp_low_ae g f₀ a₂ b₂
  have hheat : heatDuhamelVectorField (g := g) (r := 0) (s := 0)
      (a := ((0 : ℕ) : ℝ)) hT 0 G = V := by
    simpa only [map_zero] using heatDuhamelVectorField_inclusion (g := g) (r := 0) (s := 0)
      (a := ((0 : ℕ) : ℝ)) hT (tensorResolventL2_isCompactOperator g 0 0) 0 G
  unfold affineHeatEquation
  rw [hheat]
  filter_upwards [hweak, hbase] with t hw hb
  rw [hb]
  exact parameterDerivativeParabolicForcing_eq_low_operators g (a₂ t)
    (ContinuousLinearMap.piLpMap 2 (fun _ : ι => J) (b₂ t))
    (ContinuousLinearMap.piLpMap 2 (fun _ : ι => P) f₀) (V t) (G t) hw

def affineHeatLift
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ} (hT : 0 < T)
    (A2 : ℝ → (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (A1 : ℝ → (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (fhigh : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (G : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ))) T)
    (FH : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))) T) : Prop :=
  affineHeatEquation g ((1 : ℕ) : ℝ) hT A2 A1 fhigh FH ∧ G = timeH1ToH0 g T FH

def coefficientContractionBound
    {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    (A : ℝ → E) (hA : MemLp A 2 (timeMeasure T)) (C : ℝ≥0) : Prop :=
  (C : ℝ) * (1 + T) + Real.sqrt (1 + T) * ‖hA.toLp A‖ < 1

private theorem memLp_parameterPrincipal_high
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    (a₂ : timeL2 (Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T)
    (J : Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)) :
    MemLp (fun t => AddCircle.parameterPrincipalOperatorHsPi (ι := ι) g (J (a₂ t)))
      2 (timeMeasure T) :=
  AddCircle.memLp_parameterPrincipalOperatorHsPi (ι := ι) g
    ((Lp.memLp a₂).continuousLinearMap_comp J)

private theorem memLp_parameterPrincipal_low
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    (a₂ : timeL2 (Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T)
    (J : Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))
    (Z : (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (0 : ℝ))) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ))) :
    MemLp (fun t => Z.comp (AddCircle.parameterPrincipalOperatorH0Pi (ι := ι) g (J (a₂ t))))
      2 (timeMeasure T) :=
  ((AddCircle.memLp_parameterPrincipalOperatorH0Pi (ι := ι) g
    ((Lp.memLp a₂).continuousLinearMap_comp J))).continuousLinearMap_comp
      (ContinuousLinearMap.compL ℝ
        (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((0 : ℕ) : ℝ) + 2)))
        (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (0 : ℝ)))
        (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ))) Z)

private theorem parameterPrincipalOperator_normalized_compatibility
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (a : Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))
    (v : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))) :
    let Z : (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (0 : ℝ))) →L[ℝ]
        PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ)) :=
      ContinuousLinearMap.piLpMap 2 fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := 0) (s := 0) (by norm_num : ((0 : ℕ) : ℝ) ≤ (0 : ℝ))
    (ContinuousLinearMap.piLpMap 2 fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (g := g) (r := 0) (s := 0) (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ)))
        (AddCircle.parameterPrincipalOperatorHsPi g a v) =
      (Z.comp (AddCircle.parameterPrincipalOperatorH0Pi g a))
        ((ContinuousLinearMap.piLpMap 2 fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
          (g := g) (r := 0) (s := 0)
            (by norm_num : ((0 : ℕ) : ℝ) + 2 ≤ ((1 : ℕ) : ℝ) + 2)) v) := by
  intro Z
  have hp := congrArg Z (AddCircle.tensorHsInclusion_parameterPrincipalOperatorHsPi g a v)
  refine Eq.trans ?_ hp
  apply PiLp.ext
  intro i
  apply Tensor.SobolevScale.TensorHs.ext
  rfl

private theorem parameterDriftOperator_normalized_compatibility
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (a₂ : Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))
    (v : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))) :
    let Z : (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (0 : ℝ))) →L[ℝ]
        PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ)) :=
      ContinuousLinearMap.piLpMap 2 fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := 0) (s := 0) (by norm_num : ((0 : ℕ) : ℝ) ≤ (0 : ℝ))
    (ContinuousLinearMap.piLpMap 2 fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (g := g) (r := 0) (s := 0) (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ)))
        (AddCircle.parameterDriftOperatorHsPi g a₂ v) =
      (Z.comp (AddCircle.parameterDriftOperatorH0Pi g a₂))
        ((ContinuousLinearMap.piLpMap 2 fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
          (g := g) (r := 0) (s := 0)
            (by norm_num : ((0 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 1)) v) := by
  intro Z
  have hnormalize (w : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))) :
      (ContinuousLinearMap.piLpMap 2 fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := 0) (s := 0)
          (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ))) w =
        Z ((ContinuousLinearMap.piLpMap 2 fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
          (g := g) (r := 0) (s := 0)
            (by norm_num : (0 : ℝ) ≤ ((1 : ℕ) : ℝ))) w) := by
    apply PiLp.ext
    intro i
    apply Tensor.SobolevScale.TensorHs.ext
    rfl
  simp only [ContinuousLinearMap.comp_apply]
  rw [← AddCircle.tensorHsInclusion_parameterDriftOperatorHsPi g a₂ v]
  exact hnormalize (AddCircle.parameterDriftOperatorHsPi g a₂ v)

def lowerCoefficient
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) :=
  Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)

def normalizeZeroPi
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (0 : ℝ))) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ)) :=
  ContinuousLinearMap.piLpMap 2 fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
    (g := g) (r := 0) (s := 0) (by norm_num : ((0 : ℕ) : ℝ) ≤ (0 : ℝ))

def principalOperatorHigh
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    (a₂ : timeL2 (Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T) :
    ℝ → (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)) :=
  fun t => AddCircle.parameterPrincipalOperatorHsPi g (lowerCoefficient g (a₂ t))

def principalOperatorLow
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    (a₂ : timeL2 (Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T) :
    ℝ → (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((0 : ℕ) : ℝ) + 2))) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ)) :=
  fun t => (normalizeZeroPi g).comp
    (AddCircle.parameterPrincipalOperatorH0Pi g (lowerCoefficient g (a₂ t)))

def driftOperatorHigh
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    (a₂ : timeL2 (Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T) :
    ℝ → (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)) :=
  fun t => AddCircle.parameterDriftOperatorHsPi g (a₂ t)

def driftOperatorLow
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    (a₂ : timeL2 (Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T) :
    ℝ → (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((0 : ℕ) : ℝ) + 1))) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ)) :=
  fun t => (normalizeZeroPi g).comp (AddCircle.parameterDriftOperatorH0Pi g (a₂ t))

def weakParameterEquation
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T)
    (F : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (f₀ : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((2 : ℕ) : ℝ) + 2)))
    (a₂ : timeL2 (Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T)
    (b₂ : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))) T) : Prop :=
  let J := lowerCoefficient g
  let P : Tensor.SobolevScale.TensorHs g 0 0 (((2 : ℕ) : ℝ) + 2) →L[ℝ]
      Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2) :=
    Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2)
  let U : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))) T :=
    maximalRegularityDuhamelVectorField (g := g) (r := 0) (s := 0)
      (a := ((1 : ℕ) : ℝ)) hT 0 F
  ∀ᵐ t ∂timeMeasure T, ∀ i,
    tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((1 : ℕ) : ℝ) (U t i) + F t i =
      scalarHsMul g 1 (by norm_num) (J (a₂ t))
        (AddCircle.parameterSecondDerivativeHs g 1 (P (f₀ i) + U t i)) + J (b₂ t i)

private abbrev affineHeatLiftOfHighCoefficients
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ} (hT : 0 < T)
    (a₂ : timeL2 (Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T)
    (C2h : ℝ≥0)
    (hC2h : ∀ᵐ t ∂timeMeasure T, ‖principalOperatorHigh (ι := ι) g a₂ t‖ ≤ C2h)
    (fhigh : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (hsmallh : coefficientContractionBound (driftOperatorHigh (ι := ι) g a₂)
      (AddCircle.drift_high_memLp (ι := ι) g a₂) C2h) :=
  exists_unique_heat_vector_forcing_lift_of_l2_coefficients
    (ι := ι) (E := ℝ) (H := ℝ) (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ))
    (g := g) (r := 0) (s := 0) (a := ((0 : ℕ) : ℝ)) (b := ((1 : ℕ) : ℝ))
    (by norm_num) hT 0 0 (map_zero _).symm
    (principalOperatorHigh g a₂)
    (memLp_parameterPrincipal_high (ι := ι) g a₂ (lowerCoefficient g)).aestronglyMeasurable
    C2h hC2h (driftOperatorHigh g a₂) (AddCircle.drift_high_memLp (ι := ι) g a₂) fhigh hsmallh

private abbrev affineHeatLiftOfCoefficients
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ} (hT : 0 < T)
    (a₂ : timeL2 (Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T)
    (C2h C2l : ℝ≥0)
    (hC2h : ∀ᵐ t ∂timeMeasure T, ‖principalOperatorHigh (ι := ι) g a₂ t‖ ≤ C2h)
    (hC2l : ∀ᵐ t ∂timeMeasure T, ‖principalOperatorLow (ι := ι) g a₂ t‖ ≤ C2l)
    (fhigh : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (hsmallh : coefficientContractionBound (driftOperatorHigh (ι := ι) g a₂)
      (AddCircle.drift_high_memLp (ι := ι) g a₂) C2h)
    (hsmalll : coefficientContractionBound (driftOperatorLow (ι := ι) g a₂)
      (memLp_parameterDrift_low (ι := ι) g a₂ (normalizeZeroPi g)) C2l) :=
  affineHeatLiftOfHighCoefficients (ι := ι) g hT a₂ C2h hC2h fhigh hsmallh
    (principalOperatorLow g a₂)
    (memLp_parameterPrincipal_low (ι := ι) g a₂ (lowerCoefficient g)
      (normalizeZeroPi g)).aestronglyMeasurable C2l hC2l
    (driftOperatorLow g a₂) (memLp_parameterDrift_low (ι := ι) g a₂ (normalizeZeroPi g))
    (timeH1ToH0 (ι := ι) g T fhigh) hsmalll
    (Filter.Eventually.of_forall fun t v =>
      parameterPrincipalOperator_normalized_compatibility g (lowerCoefficient g (a₂ t)) v)
    (Filter.Eventually.of_forall fun t v =>
      parameterDriftOperator_normalized_compatibility g (a₂ t) v)
    (by unfold timeH1ToH0; rfl)

private theorem exists_unique_affineHeatLift
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ} (hT : 0 < T)
    (a₂ : timeL2 (Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T)
    (C2h C2l : ℝ≥0)
    (hC2h : ∀ᵐ t ∂timeMeasure T, ‖principalOperatorHigh (ι := ι) g a₂ t‖ ≤ C2h)
    (hC2l : ∀ᵐ t ∂timeMeasure T, ‖principalOperatorLow (ι := ι) g a₂ t‖ ≤ C2l)
    (fhigh : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (hsmallh : coefficientContractionBound (driftOperatorHigh (ι := ι) g a₂)
      (AddCircle.drift_high_memLp (ι := ι) g a₂) C2h)
    (hsmalll : coefficientContractionBound (driftOperatorLow (ι := ι) g a₂)
      (memLp_parameterDrift_low (ι := ι) g a₂ (normalizeZeroPi g)) C2l)
    (G : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ))) T)
    (hG : affineHeatEquation (ι := ι) g ((0 : ℕ) : ℝ) hT
      (principalOperatorLow g a₂) (driftOperatorLow g a₂) (timeH1ToH0 g T fhigh) G) :
    ExistsUnique (affineHeatLift (ι := ι) g hT
      (principalOperatorHigh g a₂) (driftOperatorHigh g a₂) fhigh G) := by
  refine affineHeatLiftOfCoefficients (ι := ι) g hT a₂ C2h C2l hC2h hC2l
    fhigh hsmallh hsmalll G ?_
  exact hG

theorem exists_unique_parameterDerivativeDuhamelForcing_lift
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T)
    (F : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (f₀ : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((2 : ℕ) : ℝ) + 2)))
    (a₂ : timeL2 (Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T)
    (b₂ : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))) T)
    (C2h C2l : ℝ≥0) :
    let A2h := principalOperatorHigh (ι := ι) g a₂
    let A2l := principalOperatorLow (ι := ι) g a₂
    let A1h := driftOperatorHigh (ι := ι) g a₂
    let A1l := driftOperatorLow (ι := ι) g a₂
    let hA1h : MemLp A1h 2 (timeMeasure T) := AddCircle.drift_high_memLp (ι := ι) g a₂
    let hA1l : MemLp A1l 2 (timeMeasure T) :=
      memLp_parameterDrift_low (ι := ι) g a₂ (normalizeZeroPi g)
    let fhigh := AddCircle.parameterDerivativeBaselineForcingLp (ι := ι) g f₀ a₂ b₂
    let G := parameterDerivativeDuhamelForcing (ι := ι) g 0 hT F
    (∀ᵐ t ∂timeMeasure T, ‖A2h t‖ ≤ C2h) →
    (∀ᵐ t ∂timeMeasure T, ‖A2l t‖ ≤ C2l) →
    coefficientContractionBound A1h hA1h C2h →
    coefficientContractionBound A1l hA1l C2l →
    weakParameterEquation g hT F f₀ a₂ b₂ →
    ExistsUnique (affineHeatLift (ι := ι) g hT A2h A1h fhigh G) := by
  intro A2h A2l A1h A1l hA1h hA1l fhigh G hC2h hC2l hsmallh hsmalll heq
  exact exists_unique_affineHeatLift (ι := ι) g hT a₂ C2h C2l hC2h hC2l
    fhigh hsmallh hsmalll G
    (parameterDerivativeDuhamelForcing_affineHeatEquation g hT F f₀ a₂ b₂ heq)

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

noncomputable section
open MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
variable {ι : Type*} [Fintype ι]

private theorem affineHeatEquation_norm_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (a : ℝ)
    {T : ℝ} (hT : 0 < T)
    (A2 : ℝ → (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (a + 2))) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 a))
    (hA2 : AEStronglyMeasurable A2 (timeMeasure T))
    (C2 : ℝ≥0) (hC2 : ∀ᵐ t ∂timeMeasure T, ‖A2 t‖ ≤ C2)
    (A1 : ℝ → (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (a + 1))) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 a))
    (hA1 : MemLp A1 2 (timeMeasure T))
    (fhigh FH : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 a)) T)
    (q : ℝ) (hq : q < 1)
    (hmargin : (C2 : ℝ) * (1 + T) + Real.sqrt (1 + T) * ‖hA1.toLp A1‖ ≤ q)
    (hf : affineHeatEquation g a hT A2 A1 fhigh FH) :
    ‖FH‖ ≤ ‖fhigh‖ / (1 - q) := by
  have hsmall := lt_of_le_of_lt hmargin hq
  have hheat : heatDuhamelVectorField (g := g) (r := 0) (s := 0) (a := a) hT 0 FH =
      maximalRegularityDuhamelVectorField (g := g) (r := 0) (s := 0) (a := a) hT 0 FH := by
    simpa only [map_zero] using heatDuhamelVectorField_inclusion (g := g) (r := 0) (s := 0)
      (a := a) hT (tensorResolventL2_isCompactOperator g 0 0) 0 FH
  unfold affineHeatEquation at hf
  rw [hheat] at hf
  have hnorm := vector_forcing_norm_le_of_l2_coefficients (g := g) (r := 0) (s := 0)
    (a := a) hT A2 hA2 C2 hC2 A1 hA1 fhigh hsmall FH hf
  apply hnorm.trans
  apply (div_le_div_iff₀ (sub_pos.mpr hsmall) (sub_pos.mpr hq)).mpr
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hmargin 1) (norm_nonneg fhigh)

private theorem parameterDerivativeBaseline_affineHeatEquation_norm_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T)
    (f₀ : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((2 : ℕ) : ℝ) + 2)))
    (a₂ : timeL2 (Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T)
    (b₂ : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))) T)
    (C2h : ℝ≥0) (q : ℝ) (hq : q < 1)
    (hC2h : ∀ᵐ t ∂timeMeasure T, ‖principalOperatorHigh (ι := ι) g a₂ t‖ ≤ C2h)
    (hmargin : (C2h : ℝ) * (1 + T) + Real.sqrt (1 + T) *
      ‖(AddCircle.drift_high_memLp (ι := ι) g a₂).toLp (driftOperatorHigh g a₂)‖ ≤ q)
    (FH : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (hf : affineHeatEquation g ((1 : ℕ) : ℝ) hT
      (principalOperatorHigh g a₂) (driftOperatorHigh g a₂)
      (AddCircle.parameterDerivativeBaselineForcingLp g f₀ a₂ b₂) FH) :
    ‖FH‖ ≤ ‖AddCircle.parameterDerivativeBaselineForcingHsPi g f₀‖ *
      (‖a₂‖ + ‖b₂‖) / (1 - q) := by
  have hnorm : ‖FH‖ ≤ ‖AddCircle.parameterDerivativeBaselineForcingLp g f₀ a₂ b₂‖ / (1 - q) := by
    apply affineHeatEquation_norm_le g ((1 : ℕ) : ℝ) hT (principalOperatorHigh g a₂)
      (memLp_parameterPrincipal_high (ι := ι) g a₂ (lowerCoefficient g)).aestronglyMeasurable
      C2h hC2h (driftOperatorHigh g a₂) (AddCircle.drift_high_memLp g a₂)
      (AddCircle.parameterDerivativeBaselineForcingLp g f₀ a₂ b₂) FH q hq hmargin
    exact hf
  apply hnorm.trans
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr hq).le
  apply AddCircle.parameterDerivativeBaselineForcingLp_norm_le

section

variable (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
variable {T : ℝ} (hT : 0 < T)
variable (F : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
variable (f₀ : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((2 : ℕ) : ℝ) + 2)))
variable (a₂ : timeL2 (Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T)
variable (b₂ : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))) T)
variable (C2h C2l : ℝ≥0) (q : ℝ) (hq : q < 1)
variable (hC2h : ∀ᵐ t ∂timeMeasure T, ‖principalOperatorHigh (ι := ι) g a₂ t‖ ≤ C2h)
variable (hC2l : ∀ᵐ t ∂timeMeasure T, ‖principalOperatorLow (ι := ι) g a₂ t‖ ≤ C2l)
variable (hmargin : (C2h : ℝ) * (1 + T) + Real.sqrt (1 + T) *
  ‖(AddCircle.drift_high_memLp (ι := ι) g a₂).toLp (driftOperatorHigh g a₂)‖ ≤ q)
variable (hsmalll : coefficientContractionBound (driftOperatorLow (ι := ι) g a₂)
  (memLp_parameterDrift_low (ι := ι) g a₂ (normalizeZeroPi g)) C2l)

private abbrev parameterDerivativeLiftWithPrincipalBounds :=
  exists_unique_parameterDerivativeDuhamelForcing_lift (ι := ι)
    g hT F f₀ a₂ b₂ C2h C2l hC2h hC2l

private abbrev parameterDerivativeLiftWithContractionBounds :=
  parameterDerivativeLiftWithPrincipalBounds (ι := ι) g hT F f₀ a₂ b₂ C2h C2l hC2h hC2l
    (lt_of_le_of_lt hmargin hq) hsmalll

include hC2h hC2l hmargin hq hsmalll in
 theorem exists_parameterDerivativeDuhamelForcing_lift_norm_le
    (heq : weakParameterEquation g hT F f₀ a₂ b₂) :
    ∃ FH : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))) T,
      affineHeatLift (ι := ι) g hT (principalOperatorHigh g a₂) (driftOperatorHigh g a₂)
        (AddCircle.parameterDerivativeBaselineForcingLp g f₀ a₂ b₂)
        (parameterDerivativeDuhamelForcing (ι := ι) g 0 hT F) FH ∧
      ‖FH‖ ≤ ‖AddCircle.parameterDerivativeBaselineForcingHsPi g f₀‖ *
        (‖a₂‖ + ‖b₂‖) / (1 - q) := by
  obtain ⟨FH, hFH, _⟩ : ExistsUnique (affineHeatLift (ι := ι) g hT
      (principalOperatorHigh g a₂) (driftOperatorHigh g a₂)
      (AddCircle.parameterDerivativeBaselineForcingLp g f₀ a₂ b₂)
      (parameterDerivativeDuhamelForcing (ι := ι) g 0 hT F)) :=
    parameterDerivativeLiftWithContractionBounds (ι := ι)
      g hT F f₀ a₂ b₂ C2h C2l q hq hC2h hC2l hmargin hsmalll heq
  exact ⟨FH, hFH, parameterDerivativeBaseline_affineHeatEquation_norm_le
    g hT f₀ a₂ b₂ C2h q hq hC2h hmargin FH hFH.1⟩

end
end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
end

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {a T : ℝ}

abbrev CircleSobolevSection
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (r s : ℕ) (σ : ℝ) : Type _ :=
  Spectral.Tensor.SobolevScale.TensorHs (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) g r s σ

abbrev CircleMaximalRegularitySolutionSpace
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (r s : ℕ) (a T : ℝ) : Type _ :=
  timeH1 (CircleSobolevSection g r s a) T

theorem circleSobolevSection_nonempty
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (r s : ℕ) (σ : ℝ) :
    Nonempty (CircleSobolevSection g r s σ) :=
  ⟨0⟩

theorem circleMaximalRegularitySolutionSpace_nonempty
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (r s : ℕ) (a T : ℝ) :
    Nonempty (CircleMaximalRegularitySolutionSpace g r s a T) :=
  ⟨0⟩

def IsMixedSmall (L2 L1 : ℝ≥0) (T : ℝ) : Prop :=
  (L2 : ℝ) * (1 + T) + (L1 : ℝ) * (2 * Real.sqrt T) < 1

theorem isMixedSmall_of_le_mixedHorizon {L2 L1 : ℝ≥0} {T : ℝ}
    (hL2 : 2 * (L2 : ℝ) < 1) (hT : T ≤ mixedHorizon L2 L1) :
    IsMixedSmall L2 L1 T :=
  mixedHorizon_small hL2 hT

theorem not_isMixedSmall_one_zero_zero : ¬ IsMixedSmall 1 0 0 := by
  norm_num [IsMixedSmall]

structure TensorNemytskiiSplit
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ) where
  L2 : ℝ≥0
  L1 : ℝ≥0
  regularityLossTwoMap : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2) →
    Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a
  regularityLossOneMap : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1) →
    Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a
  lipschitz_regularity_loss_two : LipschitzWith L2 regularityLossTwoMap
  lipschitz_regularity_loss_one : LipschitzWith L1 regularityLossOneMap

namespace TensorNemytskiiSplit

def IsSmall (S : TensorNemytskiiSplit g r s a) (T : ℝ) : Prop :=
  IsMixedSmall S.L2 S.L1 T

def zero (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ) :
    TensorNemytskiiSplit g r s a where
  L2 := 0
  L1 := 0
  regularityLossTwoMap := fun _ => 0
  regularityLossOneMap := fun _ => 0
  lipschitz_regularity_loss_two := LipschitzWith.const 0
  lipschitz_regularity_loss_one := LipschitzWith.const 0

omit [NeZero (Module.finrank ℝ E)] in
theorem zero_isSmall (g : SmoothRiemannianMetric I M) (r s : ℕ) (a T : ℝ) :
    (zero g r s a).IsSmall T := by
  norm_num [IsSmall, IsMixedSmall, zero]

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_strong_solution
    (S : TensorNemytskiiSplit g r s a)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (hT : 0 < T) (hT1 : T ≤ 1)
    (u0 : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (hsmall : S.IsSmall T) :
    ∃ (u : MaximalRegularitySolutionSpace (I := I) (M := M)
        (g := g) (r := r) (s := s) a T)
      (force : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T),
      u = maximalRegularityDuhamelMap (I := I) (M := M) a hT u0 force ∧
        force =
          nemytskii (I := I) (M := M) S.lipschitz_regularity_loss_two
              (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force) +
            nemytskiiHa1 (I := I) (M := M) S.lipschitz_regularity_loss_one
              (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0 force) ∧
        DifferentialGeometry.Analysis.Parabolic.TimeSobolev.timeH1.trace0 _ T u =
          Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
            (show a ≤ a + 2 by linarith) u0 ∧
        DifferentialGeometry.Analysis.Parabolic.TimeSobolev.timeH1.timeDeriv _ T u =
          timeScaleLaplacian (I := I) (M := M) a
              (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force) +
            (nemytskii (I := I) (M := M) S.lipschitz_regularity_loss_two
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force) +
              nemytskiiHa1 (I := I) (M := M) S.lipschitz_regularity_loss_one
                (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0
                  force)) :=
  exists_mixed_strong_solution (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT hT1 u0 S.regularityLossTwoMap S.lipschitz_regularity_loss_two
    S.regularityLossOneMap S.lipschitz_regularity_loss_one hsmall

end TensorNemytskiiSplit

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorNemytskiiSplit_nonempty
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ) :
    Nonempty (TensorNemytskiiSplit g r s a) :=
  ⟨TensorNemytskiiSplit.zero g r s a⟩

theorem circleTensorNemytskiiSplit_exists_strong_solution
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (r s : ℕ) (a T : ℝ)
    (S : TensorNemytskiiSplit (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) g r s a)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) g r s))
    (hT : 0 < T) (hT1 : T ≤ 1)
    (u0 : CircleSobolevSection g r s (a + 2))
    (hsmall : S.IsSmall T) :
    ∃ (u : CircleMaximalRegularitySolutionSpace g r s a T)
      (force : timeL2 (CircleSobolevSection g r s a) T),
      u = maximalRegularityDuhamelMap (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ))
        a hT u0 force ∧
        force =
          nemytskii (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) S.lipschitz_regularity_loss_two
              (maximalRegularityDuhamelSolutionField (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ))
                a hT u0 force) +
            nemytskiiHa1 (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) S.lipschitz_regularity_loss_one
              (maximalRegularityDuhamelSolutionFieldHa1
                (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) a hT u0 force) ∧
        DifferentialGeometry.Analysis.Parabolic.TimeSobolev.timeH1.trace0 _ T u =
          Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ))
            (g := g) (r := r) (s := s) (show a ≤ a + 2 by linarith) u0 ∧
        DifferentialGeometry.Analysis.Parabolic.TimeSobolev.timeH1.timeDeriv _ T u =
          timeScaleLaplacian (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) a
              (maximalRegularityDuhamelSolutionField (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ))
                a hT u0 force) +
            (nemytskii (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) S.lipschitz_regularity_loss_two
                (maximalRegularityDuhamelSolutionField
                  (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) a hT u0 force) +
              nemytskiiHa1 (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) S.lipschitz_regularity_loss_one
                (maximalRegularityDuhamelSolutionFieldHa1
                  (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) a hT u0 force)) :=
  S.exists_strong_solution h_compact hT hT1 u0 hsmall

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
