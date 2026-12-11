module

public import DifferentialGeometry.Analysis.FunctionalAnalysis.PiLpOperators
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.ScalarContinuous
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.ContinuousMultiplier
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.Multiplication
public import DifferentialGeometry.Geometry.Operator.Laplacian.AddCircle

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev

variable {ι : Type*} [Fintype ι]

def parameterPrincipalOperatorHsPi
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (a : Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)) :
    PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)) :=
    ((ContinuousLinearMap.piLpMapL 2).comp
      (ContinuousLinearMap.pi fun _ : ι =>
        ((parameterSecondDerivativeHs g 1).precomp _).comp
          (scalarHsMul g 1 (by norm_num))))
      (a - TensorHilbert.CovariantJet.ccTensorToHs g 0 ((1 : ℕ) : ℝ) (scalarCc g (laplacianPrincipalCoefficient g)))

def parameterDriftOperatorHsPi
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (a : Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) :
    PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)) :=
    ((ContinuousLinearMap.piLpMapL 2).comp
      (ContinuousLinearMap.pi fun _ : ι =>
        ((parameterDerivativeHs g 1).precomp _).comp
          (scalarHsMul g 1 (by norm_num))))
      (parameterDerivativeHs g 1 a -
        TensorHilbert.CovariantJet.ccTensorToHs g 0 ((1 : ℕ) : ℝ) (scalarCc g (laplacianDriftCoefficient g)))

def parameterPrincipalOperatorH0Pi
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (a : Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)) :
    PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((0 : ℕ) : ℝ) + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (0 : ℝ)) :=
    let C := (scalarH1ToContinuous g).comp (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
    let Z := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
    ((ContinuousLinearMap.piLpMapL 2).comp
      (ContinuousLinearMap.pi fun _ : ι =>
        (((Z.comp (parameterSecondDerivativeHs g 0)).precomp _).comp
          (scalarH0ContinuousMul g)).comp C))
      (a - TensorHilbert.CovariantJet.ccTensorToHs g 0 ((1 : ℕ) : ℝ) (scalarCc g (laplacianPrincipalCoefficient g)))

def parameterDriftOperatorH0Pi
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (a : Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) :
    PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((0 : ℕ) : ℝ) + 1)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (0 : ℝ)) :=
    let C := (scalarH1ToContinuous g).comp (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
    let Z := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
    ((ContinuousLinearMap.piLpMapL 2).comp
      (ContinuousLinearMap.pi fun _ : ι =>
        (((Z.comp (parameterDerivativeHs g 0)).precomp _).comp
          (scalarH0ContinuousMul g)).comp C))
      (parameterDerivativeHs g 1 a -
        TensorHilbert.CovariantJet.ccTensorToHs g 0 ((1 : ℕ) : ℝ) (scalarCc g (laplacianDriftCoefficient g)))

end AddCircle
