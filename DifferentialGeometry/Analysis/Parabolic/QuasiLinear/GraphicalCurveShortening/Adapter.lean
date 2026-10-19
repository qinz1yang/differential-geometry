import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nemytskii.TimeInterval
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.GraphicalCurveShortening.Coefficients
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.H0MultiplicationInclusion
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleDerivative
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.FixedPoint.FiniteProduct
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.AddCircleShiftedCoefficients

noncomputable section
open Set
open scoped Manifold ContDiff NNReal ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic
private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

abbrev GraphCircleHs (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (ι : Type*) (σ : ℝ) := PiLp 2 (fun _ : ι => TensorHs g 0 0 σ)

private def vectorCoordinateMultiplication
    {ι A X : Type*} [Fintype ι] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : A →L[ℝ] X →L[ℝ] X) :
    A →L[ℝ] PiLp 2 (fun _ : ι => X) →L[ℝ] PiLp 2 (fun _ : ι => X) :=
  LinearMap.mkContinuous
    { toFun := fun x => ContinuousLinearMap.piLpMap 2 (fun _ : ι => m x)
      map_add' := by
        intro x y
        ext v i
        simp only [ContinuousLinearMap.piLpMap_apply, map_add, add_apply, PiLp.add_apply]
      map_smul' := by
        intro c x
        ext v i
        simp only [ContinuousLinearMap.piLpMap_apply, map_smul, smul_apply, PiLp.smul_apply,
          RingHom.id_apply] }
    ‖m‖ (fun x => (ContinuousLinearMap.norm_piLpMap_le
      (fun _ : ι => m x) (norm_nonneg (m x)) (fun _ => le_rfl)).trans (m.le_opNorm x))

private def vectorHsCongr
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {σ τ : ℝ} (h : σ = τ) : GraphCircleHs g ι σ →L[ℝ] GraphCircleHs g ι τ :=
by
  let _ : Fintype ι := inferInstance
  exact ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsCongrL g 0 0 h)

noncomputable def graphDiffusionCoefficientContinuous
    {n : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (v : GraphCircleHs g (Fin n) 1) : C(AddCircle (1 : ℝ), ℝ) :=
  ⟨fun x => graphDiffusionCoefficient
      (WithLp.toLp 2 (fun i : Fin n =>
        DifferentialGeometry.Analysis.Spectral.scalarH1ToContinuous g (v i) x)) - 1, by
    have hvlp : Continuous (fun x : AddCircle (1 : ℝ) =>
        WithLp.toLp 2 (fun i : Fin n => DifferentialGeometry.Analysis.Spectral.scalarH1ToContinuous g (v i) x)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
        (continuous_pi (fun i =>
          (DifferentialGeometry.Analysis.Spectral.scalarH1ToContinuous g (v i)).continuous))
    exact (contDiff_graphDiffusionCoefficient (E := EuclideanSpace ℝ (Fin n))).continuous.comp hvlp |>.sub
      continuous_const⟩

def graphCurveShorteningN
    {n : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (reaction : ℝ → GraphCircleHs g (Fin n) 2 → GraphCircleHs g (Fin n) 1 → GraphCircleHs g (Fin n) 0)
    {R : ℝ} (t : ℝ)
    (u : {u : GraphCircleHs g (Fin n) 2 |
      ‖(ContinuousLinearMap.piLpMap 2 (fun _ : Fin n =>
        tensorHsInclusion (r := 0) (s := 0) (show (1 : ℝ) ≤ 2 by norm_num))) u‖ ≤ R}) :
    GraphCircleHs g (Fin n) 0 :=
  let u12 := vectorHsCongr g (ι := Fin n) (by norm_num : (2 : ℝ) = ((1 : ℕ) : ℝ) + 1) u.1
  let d1raw := AddCircle.parameterDerivativeHsPi g 1 u12
  let d1 := vectorHsCongr g (ι := Fin n) (by norm_num : ((1 : ℕ) : ℝ) = 1) d1raw
  let u02 := vectorHsCongr g (ι := Fin n) (by norm_num : (2 : ℝ) = ((0 : ℕ) : ℝ) + 2) u.1
  let qraw := AddCircle.parameterSecondDerivativeHsPi g 0 u02
  let q := vectorHsCongr g (ι := Fin n) (by norm_num : ((0 : ℕ) : ℝ) = 0) qraw
  vectorCoordinateMultiplication (ι := Fin n)
      (DifferentialGeometry.Analysis.Spectral.scalarH0ContinuousMul g)
      (graphDiffusionCoefficientContinuous g d1) q + reaction t u.1 d1

theorem graphCurveShorteningN_zero_eq
    {n : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (reaction : ℝ → GraphCircleHs g (Fin n) 2 → GraphCircleHs g (Fin n) 1 → GraphCircleHs g (Fin n) 0)
    {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    graphCurveShorteningN g reaction (R := R) t
      ⟨0, by simpa using hR⟩ = reaction t 0 0 := by
  simp only [graphCurveShorteningN, ContinuousLinearMap.map_zero, zero_add]

theorem graphCurveShorteningN_zero_norm_le
    {n : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (reaction : ℝ → GraphCircleHs g (Fin n) 2 → GraphCircleHs g (Fin n) 1 → GraphCircleHs g (Fin n) 0)
    {R D : ℝ} (hR : 0 ≤ R) (t : ℝ)
    (hzero : ‖reaction t 0 0‖ ≤ D) :
    ‖graphCurveShorteningN g reaction (R := R) t
      ⟨0, by simpa using hR⟩‖ ≤ D := by
  rw [graphCurveShorteningN_zero_eq g reaction hR t]
  exact hzero

theorem graphCurveShorteningN_zero
    {n : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (reaction : ℝ → GraphCircleHs g (Fin n) 2 → GraphCircleHs g (Fin n) 1 → GraphCircleHs g (Fin n) 0)
    {R : ℝ} (hR : 0 ≤ R) (t : ℝ) (hreaction : reaction t 0 = 0) :
    ‖graphCurveShorteningN g reaction (R := R) t
      ⟨0, by simpa using hR⟩‖ ≤ 0 := by
  rw [graphCurveShorteningN_zero_eq g reaction hR t, hreaction]
  exact norm_zero.le

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

abbrev GraphState
    {n : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (R : ℝ) :=
  {u : GraphCircleHs g (Fin n) 2 |
    ‖(ContinuousLinearMap.piLpMap 2 (fun _ : Fin n =>
      tensorHsInclusion (r := 0) (s := 0) (show (1 : ℝ) ≤ 2 by norm_num))) u‖ ≤ R}

theorem graphDiffusionCoefficientContinuous_continuous
    {n : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    Continuous (graphDiffusionCoefficientContinuous g :
      GraphCircleHs g (Fin n) 1 → C(AddCircle (1 : ℝ), ℝ)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hpi : Continuous (fun p : GraphCircleHs g (Fin n) 1 × AddCircle (1 : ℝ) =>
      fun i : Fin n => DifferentialGeometry.Analysis.Spectral.scalarH1ToContinuous g
        (p.1 i) p.2) := by
    apply continuous_pi
    intro i
    exact continuous_eval.comp
      (((DifferentialGeometry.Analysis.Spectral.scalarH1ToContinuous g).continuous.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin n => TensorHs g 0 0 1) i).comp continuous_fst)).prodMk
          continuous_snd)
  have hto : Continuous (fun p : GraphCircleHs g (Fin n) 1 × AddCircle (1 : ℝ) =>
      WithLp.toLp 2 (fun i : Fin n => DifferentialGeometry.Analysis.Spectral.scalarH1ToContinuous g
        (p.1 i) p.2)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp hpi
  exact (contDiff_graphDiffusionCoefficient (E := EuclideanSpace ℝ (Fin n))).continuous.comp hto |>.sub
    continuous_const

theorem graphCurveShorteningN_continuous
    {n : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (reaction : ℝ → GraphCircleHs g (Fin n) 2 → GraphCircleHs g (Fin n) 1 → GraphCircleHs g (Fin n) 0)
    {R τ : ℝ}
    (hreaction : Continuous (fun p : ℝ × GraphCircleHs g (Fin n) 2 × GraphCircleHs g (Fin n) 1 =>
      reaction p.1 p.2.1 p.2.2)) :
    Continuous (fun p : Icc (0 : ℝ) τ × GraphState (n := n) g R =>
      graphCurveShorteningN g reaction p.1 p.2) := by
  let P := Icc (0 : ℝ) τ × GraphState (n := n) g R
  let d1 := fun p : P =>
    WithLp.toLp 2 (fun i : Fin n =>
      tensorHsCongrL (g := g) 0 0 (by norm_num : ((1 : ℕ) : ℝ) = 1)
        (AddCircle.parameterDerivativeHs g 1
          (tensorHsCongrL (g := g) 0 0
            (by norm_num : (2 : ℝ) = ((1 : ℕ) : ℝ) + 1) (p.2.1 i))))
  let q := fun p : P =>
    WithLp.toLp 2 (fun i : Fin n =>
      tensorHsCongrL (g := g) 0 0 (by norm_num : ((0 : ℕ) : ℝ) = 0)
        (AddCircle.parameterSecondDerivativeHs g 0
          (tensorHsCongrL (g := g) 0 0
            (by norm_num : (2 : ℝ) = ((0 : ℕ) : ℝ) + 2) (p.2.1 i))))
  have hd1 : Continuous d1 :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n => TensorHs g 0 0 1)).comp (by
      apply continuous_pi
      intro i
      exact (tensorHsCongrL (g := g) 0 0
          (by norm_num : ((1 : ℕ) : ℝ) = 1)).continuous.comp
        ((AddCircle.parameterDerivativeHs g 1).continuous.comp
          ((tensorHsCongrL (g := g) 0 0
            (by norm_num : (2 : ℝ) = ((1 : ℕ) : ℝ) + 1)).continuous.comp
            ((PiLp.continuous_apply 2 (fun _ : Fin n => TensorHs g 0 0 2) i).comp
              (continuous_subtype_val.comp continuous_snd)))))
  have hq : Continuous q :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n => TensorHs g 0 0 0)).comp (by
      apply continuous_pi
      intro i
      exact (tensorHsCongrL (g := g) 0 0
          (by norm_num : ((0 : ℕ) : ℝ) = 0)).continuous.comp
        ((AddCircle.parameterSecondDerivativeHs g 0).continuous.comp
          ((tensorHsCongrL (g := g) 0 0
            (by norm_num : (2 : ℝ) = ((0 : ℕ) : ℝ) + 2)).continuous.comp
            ((PiLp.continuous_apply 2 (fun _ : Fin n => TensorHs g 0 0 2) i).comp
              (continuous_subtype_val.comp continuous_snd)))))
  have hcoef : Continuous (fun p : P => graphDiffusionCoefficientContinuous g (d1 p)) :=
    graphDiffusionCoefficientContinuous_continuous g |>.comp hd1
  let mulFun : P → GraphCircleHs g (Fin n) 0 := fun p =>
    WithLp.toLp 2 (fun i : Fin n =>
      DifferentialGeometry.Analysis.Spectral.scalarH0ContinuousMul g
        (graphDiffusionCoefficientContinuous g (d1 p)) (q p i))
  have hmul : Continuous mulFun :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n => TensorHs g 0 0 0)).comp (by
      apply continuous_pi
      intro i
      exact (((DifferentialGeometry.Analysis.Spectral.scalarH0ContinuousMul g).continuous.comp
          hcoef).clm_apply
        ((PiLp.continuous_apply 2 (fun _ : Fin n => TensorHs g 0 0 0) i).comp hq)))
  have hmap := (continuous_subtype_val.comp continuous_fst).prodMk
    ((continuous_subtype_val.comp continuous_snd).prodMk hd1)
  exact hmul.add (hreaction.comp hmap)

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral
private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

theorem graphCurveShorteningN_timeNemyMeas
    {n : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (reaction : ℝ → GraphCircleHs g (Fin n) 2 → GraphCircleHs g (Fin n) 1 → GraphCircleHs g (Fin n) 0)
    {R τ : ℝ} (hR : 0 ≤ R)
    (hreaction : Continuous (fun p : ℝ × GraphCircleHs g (Fin n) 2 × GraphCircleHs g (Fin n) 1 =>
      reaction p.1 p.2.1 p.2.2)) :
    TimeNemyMeas
      (show (0 : GraphCircleHs g (Fin n) 2) ∈ GraphState (n := n) g R by
        simpa [GraphState] using hR)
      (fun t u => graphCurveShorteningN g reaction t u) τ := by
  apply timeNemy_of_contOn_Icc
  exact graphCurveShorteningN_continuous g reaction hreaction

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
