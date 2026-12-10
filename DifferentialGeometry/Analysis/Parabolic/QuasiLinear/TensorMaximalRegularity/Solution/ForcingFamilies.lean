module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.AddCircleForcingContinuity
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.AddCircleLinearizedLift
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.ContinuousRepresentative
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.AddCircleShiftedCoefficients.Defs
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.RepresentativeDependence
import all DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.AddCircleForcingContinuity
import all DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.AddCircleLinearizedLift
import all DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.AddCircleShiftedCoefficients.Defs
import all DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.RepresentativeDependence
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

open DifferentialGeometry.Analysis.Parabolic.QuasiLinear (CircleHsPi circleHsPiInclusion)
open DifferentialGeometry.Analysis.Parabolic (circleHsPiCongr)

noncomputable section

open Filter MeasureTheory Set
open scoped Manifold ContDiff _root_.Topology ENNReal NNReal

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Spectral
open TimeSobolev MaximalRegularity QuasiLinear

local instance QuasiLinear.TensorMaximalRegularity.Solution.vectorTensorHsNormedSpace {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (a : ℝ) :
    NormedSpace ℝ (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 a)) := inferInstance

attribute [local instance] TensorMaximalRegularity.Solution.vectorTensorHsNormedSpace

open AddCircle (exists_tendsto_timeL2_parabolic_forcing_lift)
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear (weakParameterEquation)

private theorem reference_initial_forcing_weak_equation_of_projection
    {n : ℕ}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T)
    (gforce : timeL2 (CircleHsPi g₀ (Fin n) ((1 : ℕ) : ℝ)) T)
    (f₄ : CircleHsPi g₀ (Fin n) (((2 : ℕ) : ℝ) + 2))
    (a₂ : timeL2 (Tensor.SobolevScale.TensorHs g₀ 0 0 (((1 : ℕ) : ℝ) + 1)) T)
    (b₂ : timeL2 (CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1)) T)
    (V₄ : timeL2 (CircleHsPi g₀ (Fin n) (((2 : ℕ) : ℝ) + 2)) T)
    (aN : Lp (Tensor.SobolevScale.TensorHs g₀ 0 0 ((2 : ℕ) : ℝ)) ∞ (timeMeasure T))
    (bN : timeL2 (CircleHsPi g₀ (Fin n) ((2 : ℕ) : ℝ)) T) :
    let M₂ := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by norm_num : ((2 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)
    let MP₂ := ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => M₂)
    let J₂₁ := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ))
    let Kscalar := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2)
    let V := maximalRegularityDuhamelVectorField hT 0 gforce
    weakParameterEquation g₀ hT gforce f₄ a₂ b₂ →
    (ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => Kscalar)).compLpL
      2 (timeMeasure T) V₄ = V →
    aN =ᵐ[timeMeasure T] (fun t => M₂ (a₂ t)) →
    bN =ᵐ[timeMeasure T] (fun t => MP₂ (b₂ t)) →
    ∀ᵐ t ∂timeMeasure T, ∀ i,
      tensorScaleLaplacian (g := g₀) (r := 0) (s := 0) ((1 : ℕ) : ℝ)
        (Kscalar (V₄ t i)) + gforce t i =
        scalarHsMul g₀ 1 (by norm_num) (J₂₁ (aN t))
          (AddCircle.parameterSecondDerivativeHs g₀ 1 (Kscalar (f₄ i + V₄ t i))) +
            J₂₁ (bN t i) := by
  intro M₂ MP₂ J₂₁ Kscalar V hw hv haN hbN
  let AH := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g₀) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)
  have hJM₂ (v : Tensor.SobolevScale.TensorHs g₀ 0 0 (((1 : ℕ) : ℝ) + 1)) :
      J₂₁ (M₂ v) = AH v := by
    apply Tensor.SobolevScale.TensorHs.ext
    rfl
  have hprojection := (ContinuousLinearMap.piLpMap 2
    (fun _ : Fin n => Kscalar)).coeFn_compLpL V₄
  rw [hv] at hprojection
  filter_upwards [hw, haN, hbN, hprojection] with t hwt hat hbt hvt
  intro i
  have hvi := congrArg (fun z => z i) hvt
  change V t i = Kscalar (V₄ t i) at hvi
  have hbi : bN t i = M₂ (b₂ t i) := congrArg (fun z => z i) hbt
  rw [hat, hbi, hJM₂, hJM₂, Kscalar.map_add, ← hvi]
  exact hwt i

private theorem reference_h2_forcing_eq_of_projection
    {n : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    (F G : timeL2 (PiLp 2 (fun _ : Fin n => Tensor.SobolevScale.TensorHs g 0 0 ((2 : ℕ) : ℝ))) T) :
    let J := ContinuousLinearMap.piLpMap 2 (fun _ : Fin n =>
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ)))
    J.compLpL 2 (timeMeasure T) F = J.compLpL 2 (timeMeasure T) G → F = G := by
  intro J h
  exact MeasureTheory.Lp.compLpL_injective (L := J) (fun x y hxy => by
    apply PiLp.ext
    intro i
    apply Tensor.SobolevScale.Embedding.tensorHsInclusion_injective (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ))
    simpa only [J, ContinuousLinearMap.piLpMap_apply] using congrArg (fun v => v i) hxy) h

private theorem reference_exists_normalized_h2_forcing_coefficients
    {X : Type*} {n : ℕ} {l : Filter X}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T) (x₀ : X)
    (f₄ : X → CircleHsPi g₀ (Fin n) (((2 : ℕ) : ℝ) + 2))
    (V₄ : X → timeL2 (CircleHsPi g₀ (Fin n) (((2 : ℕ) : ℝ) + 2)) T)
    (gforce : X → timeL2 (CircleHsPi g₀ (Fin n) ((1 : ℕ) : ℝ)) T)
    (a₂ : X → timeL2 (Tensor.SobolevScale.TensorHs g₀ 0 0 (((1 : ℕ) : ℝ) + 1)) T)
    (b₂ : X → timeL2 (CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1)) T)
    (aTop₂ : X → Lp (Tensor.SobolevScale.TensorHs g₀ 0 0 (((1 : ℕ) : ℝ) + 1)) ∞ (timeMeasure T))
    (haTop₂lim : Tendsto aTop₂ l (𝓝 (aTop₂ x₀)))
    (hb₂lim : Tendsto b₂ l (𝓝 (b₂ x₀)))
    (haTop₂eq : ∀ x, aTop₂ x =ᵐ[timeMeasure T] a₂ x)
    (hweak : ∀ x, weakParameterEquation g₀ hT (gforce x) (f₄ x) (a₂ x) (b₂ x)) :
    let M₂ := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by norm_num : ((2 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)
    let V := fun x => maximalRegularityDuhamelVectorField hT 0 (gforce x)
    (∀ x, (circleHsPiInclusion g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2)).compLpL
        2 (timeMeasure T) (V₄ x) = V x) →
    ∃ (aN : X → Lp (Tensor.SobolevScale.TensorHs g₀ 0 0 ((2 : ℕ) : ℝ)) ∞ (timeMeasure T))
      (bN : X → timeL2 (CircleHsPi g₀ (Fin n) ((2 : ℕ) : ℝ)) T),
      Tendsto aN l (𝓝 (aN x₀)) ∧ Tendsto bN l (𝓝 (bN x₀)) ∧
      (∀ x, aN x =ᵐ[timeMeasure T] fun t => M₂ (a₂ x t)) ∧
      (∀ x, bN x =ᵐ[timeMeasure T]
        fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => M₂) (b₂ x t)) ∧
      let J₂₁ := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g₀) (r := 0) (s := 0)
        (by norm_num : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ))
      let Kscalar := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g₀) (r := 0) (s := 0)
        (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2)
      ∀ x, ∀ᵐ t ∂timeMeasure T, ∀ i,
        tensorScaleLaplacian (g := g₀) (r := 0) (s := 0) ((1 : ℕ) : ℝ)
          (Kscalar (V₄ x t i)) + gforce x t i =
          scalarHsMul g₀ 1 (by norm_num) (J₂₁ (aN x t))
            (AddCircle.parameterSecondDerivativeHs g₀ 1 (Kscalar (f₄ x i + V₄ x t i))) +
              J₂₁ (bN x t i) := by
  intro M₂ V hV₄
  let MP₂ : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) →L[ℝ]
      CircleHsPi g₀ (Fin n) ((2 : ℕ) : ℝ) :=
    ContinuousLinearMap.piLpMap (𝕜 := ℝ)
      (E := fun _ : Fin n => Tensor.SobolevScale.TensorHs g₀ 0 0 (((1 : ℕ) : ℝ) + 1))
      (F := fun _ : Fin n => Tensor.SobolevScale.TensorHs g₀ 0 0 ((2 : ℕ) : ℝ))
      2 (fun _ : Fin n => M₂)
  let aTop₂N := fun x => M₂.compLpL ∞ (timeMeasure T) (aTop₂ x)
  let b₂N := fun x => MP₂.compLpL 2 (timeMeasure T) (b₂ x)
  have haTop₂Nlim : Tendsto aTop₂N l (𝓝 (aTop₂N x₀)) :=
    ((M₂.compLpL ∞ (timeMeasure T)).continuous.tendsto (aTop₂ x₀)).comp haTop₂lim
  have hb₂Nlim : Tendsto b₂N l (𝓝 (b₂N x₀)) :=
    ((MP₂.compLpL 2 (timeMeasure T)).continuous.tendsto (b₂ x₀)).comp hb₂lim
  have haTop₂Nae (x : X) : aTop₂N x =ᵐ[timeMeasure T] fun t => M₂ (a₂ x t) :=
    (M₂.coeFn_compLpL (aTop₂ x)).trans ((haTop₂eq x).fun_comp M₂)
  have hb₂Nae (x : X) : b₂N x =ᵐ[timeMeasure T] fun t => MP₂ (b₂ x t) :=
    MP₂.coeFn_compLpL (b₂ x)
  let J₂₁ := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g₀) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ))
  let Kscalar := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g₀) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2)
  have hlowPDE (x : X) : ∀ᵐ t ∂timeMeasure T, ∀ i,
      tensorScaleLaplacian (g := g₀) (r := 0) (s := 0) ((1 : ℕ) : ℝ)
        (Kscalar (V₄ x t i)) + gforce x t i =
        scalarHsMul g₀ 1 (by norm_num) (J₂₁ (aTop₂N x t))
          (AddCircle.parameterSecondDerivativeHs g₀ 1 (Kscalar (f₄ x i + V₄ x t i))) +
            J₂₁ (b₂N x t i) := by
    exact reference_initial_forcing_weak_equation_of_projection g₀ hT (gforce x) (f₄ x)
      (a₂ x) (b₂ x) (V₄ x) (aTop₂N x) (b₂N x) (hweak x) (hV₄ x)
      (haTop₂Nae x) (hb₂Nae x)
  exact ⟨aTop₂N, b₂N, haTop₂Nlim, hb₂Nlim, haTop₂Nae, hb₂Nae, hlowPDE⟩

private theorem reference_exists_h2_forcing_representative
    {X : Type*} {n : ℕ} {l : Filter X}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T) (x₀ : X)
    (f₄ : X → CircleHsPi g₀ (Fin n) (((2 : ℕ) : ℝ) + 2))
    (V₄ : X → timeL2 (CircleHsPi g₀ (Fin n) (((2 : ℕ) : ℝ) + 2)) T)
    (gforce : X → timeL2 (CircleHsPi g₀ (Fin n) ((1 : ℕ) : ℝ)) T)
    (a₂ : X → timeL2 (Tensor.SobolevScale.TensorHs g₀ 0 0 (((1 : ℕ) : ℝ) + 1)) T)
    (b₂ : X → timeL2 (CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1)) T)
    (aTop₂ : X → Lp (Tensor.SobolevScale.TensorHs g₀ 0 0 (((1 : ℕ) : ℝ) + 1)) ∞ (timeMeasure T))
    (hf₄ : Tendsto f₄ l (𝓝 (f₄ x₀)))
    (hV₄lim : Tendsto V₄ l (𝓝 (V₄ x₀)))
    (haTop₂lim : Tendsto aTop₂ l (𝓝 (aTop₂ x₀)))
    (hb₂lim : Tendsto b₂ l (𝓝 (b₂ x₀)))
    (haTop₂eq : ∀ x, aTop₂ x =ᵐ[timeMeasure T] a₂ x)
    (hweak : ∀ x, weakParameterEquation g₀ hT (gforce x) (f₄ x) (a₂ x) (b₂ x)) :
    let M₂ := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by norm_num : ((2 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)
    let V := fun x => maximalRegularityDuhamelVectorField hT 0 (gforce x)
    (∀ x, (circleHsPiInclusion g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2)).compLpL
        2 (timeMeasure T) (V₄ x) = V x) →
    ∃ F₂ : X → timeL2 (CircleHsPi g₀ (Fin n) ((2 : ℕ) : ℝ)) T,
      (∀ x, (circleHsPiInclusion g₀ (Fin n)
        (by norm_num : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ))).compLpL
          2 (timeMeasure T) (F₂ x) = gforce x) ∧
      (∀ x, V₄ x = maximalRegularityDuhamelVectorField hT 0 (F₂ x)) ∧
      (∀ x, ∀ᵐ t ∂timeMeasure T, ∀ i,
        tensorScaleLaplacian (g := g₀) (r := 0) (s := 0) ((2 : ℕ) : ℝ)
          (V₄ x t i) + F₂ x t i =
          scalarHsMul g₀ 2 (by norm_num) (M₂ (a₂ x t))
            (AddCircle.parameterSecondDerivativeHs g₀ 2
              (f₄ x i + V₄ x t i)) + M₂ (b₂ x t i)) ∧
      Tendsto F₂ l (𝓝 (F₂ x₀)) := by
  intro M₂ V hV₄
  obtain ⟨aTop₂N, b₂N, haTop₂Nlim, hb₂Nlim, haTop₂Nae, hb₂Nae, hlowPDE⟩ :=
    reference_exists_normalized_h2_forcing_coefficients g₀ hT x₀ f₄ V₄ gforce a₂ b₂ aTop₂
      haTop₂lim hb₂lim haTop₂eq hweak hV₄
  obtain ⟨F₂, hF₂, hV₂, hPDE₂, hF₂lim⟩ :=
    exists_tendsto_timeL2_parabolic_forcing_lift
      (P := X) (ι := Fin n) (l := l) (n := 1) (m := 2) (T := T)
      g₀ (by decide : 1 ≤ 1)
      (by decide : 1 ≤ 2) hT x₀ f₄ V₄ gforce aTop₂N b₂N hf₄ hV₄lim haTop₂Nlim hb₂Nlim
      hV₄ hlowPDE
  refine ⟨F₂, hF₂, hV₂, ?_, hF₂lim⟩
  intro x
  filter_upwards [hPDE₂ x, haTop₂Nae x, hb₂Nae x] with t ht hat hbt
  intro i
  have hbi : b₂N x t i = M₂ (b₂ x t i) := congrArg (fun z => z i) hbt
  simpa only [hat, hbi] using ht i

private theorem reference_h2_forcing_representative_transport
    {n : ℕ}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T)
    (f₄ : CircleHsPi g₀ (Fin n) (((2 : ℕ) : ℝ) + 2))
    (F : timeL2 (CircleHsPi g₀ (Fin n) ((1 : ℕ) : ℝ)) T)
    (F₂ : timeL2 (CircleHsPi g₀ (Fin n) ((2 : ℕ) : ℝ)) T)
    (V₄ : timeL2 (CircleHsPi g₀ (Fin n) (((2 : ℕ) : ℝ) + 2)) T)
    (a₂ : timeL2 (Tensor.SobolevScale.TensorHs g₀ 0 0 (((1 : ℕ) : ℝ) + 1)) T)
    (b₂ : timeL2 (CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1)) T) :
    let M₂ := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by norm_num : ((2 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)
    let K₄ := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2)
    K₄.compLpL 2 (timeMeasure T) V₄ = maximalRegularityDuhamelVectorField hT 0 F →
    V₄ = maximalRegularityDuhamelVectorField hT 0 F₂ →
    (∀ᵐ t ∂timeMeasure T, ∀ i,
      tensorScaleLaplacian (g := g₀) (r := 0) (s := 0) ((2 : ℕ) : ℝ)
        (V₄ t i) + F₂ t i =
        scalarHsMul g₀ 2 (by norm_num) (M₂ (a₂ t))
          (AddCircle.parameterSecondDerivativeHs g₀ 2 (f₄ i + V₄ t i)) + M₂ (b₂ t i)) →
    K₄.compLpL 2 (timeMeasure T)
      (maximalRegularityDuhamelVectorField hT 0 F₂) =
        maximalRegularityDuhamelVectorField hT 0 F ∧
    ∀ᵐ t ∂timeMeasure T, ∀ i,
      tensorScaleLaplacian (g := g₀) (r := 0) (s := 0) ((2 : ℕ) : ℝ)
        (maximalRegularityDuhamelVectorField hT 0 F₂ t i) + F₂ t i =
        scalarHsMul g₀ 2 (by norm_num) (M₂ (a₂ t))
          (AddCircle.parameterSecondDerivativeHs g₀ 2
            (f₄ i + maximalRegularityDuhamelVectorField hT 0 F₂ t i)) + M₂ (b₂ t i) := by
  intro M₂ K₄ hproject hfield heq
  constructor
  · exact (congrArg (fun v => K₄.compLpL 2 (timeMeasure T) v) hfield).symm.trans hproject
  · exact hfield ▸ heq

private theorem reference_exists_h2_forcing_solution
    {X : Type*} {n : ℕ} {l : Filter X}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T) (x₀ : X)
    (f₄ : X → CircleHsPi g₀ (Fin n) (((2 : ℕ) : ℝ) + 2))
    (V₄ : X → timeL2 (CircleHsPi g₀ (Fin n) (((2 : ℕ) : ℝ) + 2)) T)
    (gforce : X → timeL2 (CircleHsPi g₀ (Fin n) ((1 : ℕ) : ℝ)) T)
    (a₂ : X → timeL2 (Tensor.SobolevScale.TensorHs g₀ 0 0 (((1 : ℕ) : ℝ) + 1)) T)
    (b₂ : X → timeL2 (CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1)) T)
    (aTop₂ : X → Lp (Tensor.SobolevScale.TensorHs g₀ 0 0 (((1 : ℕ) : ℝ) + 1)) ∞ (timeMeasure T))
    (hf₄ : Tendsto f₄ l (𝓝 (f₄ x₀)))
    (hV₄lim : Tendsto V₄ l (𝓝 (V₄ x₀)))
    (haTop₂lim : Tendsto aTop₂ l (𝓝 (aTop₂ x₀)))
    (hb₂lim : Tendsto b₂ l (𝓝 (b₂ x₀)))
    (haTop₂eq : ∀ x, aTop₂ x =ᵐ[timeMeasure T] a₂ x)
    (hweak : ∀ x, weakParameterEquation g₀ hT (gforce x) (f₄ x) (a₂ x) (b₂ x)) :
    let M₂ := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by norm_num : ((2 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)
    let V := fun x => maximalRegularityDuhamelVectorField hT 0 (gforce x)
    (∀ x, (circleHsPiInclusion g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2)).compLpL
        2 (timeMeasure T) (V₄ x) = V x) →
    ∃ F₂ : X → timeL2 (CircleHsPi g₀ (Fin n) ((2 : ℕ) : ℝ)) T,
      (∀ x, (circleHsPiInclusion g₀ (Fin n)
        (by norm_num : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ))).compLpL
          2 (timeMeasure T) (F₂ x) = gforce x) ∧
      (∀ x, (circleHsPiInclusion g₀ (Fin n)
        (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2)).compLpL
          2 (timeMeasure T) (maximalRegularityDuhamelVectorField hT 0 (F₂ x)) = V x) ∧
      (∀ x, ∀ᵐ t ∂timeMeasure T, ∀ i,
        tensorScaleLaplacian (g := g₀) (r := 0) (s := 0) ((2 : ℕ) : ℝ)
          (maximalRegularityDuhamelVectorField hT 0 (F₂ x) t i) + F₂ x t i =
          scalarHsMul g₀ 2 (by norm_num) (M₂ (a₂ x t))
            (AddCircle.parameterSecondDerivativeHs g₀ 2
              (f₄ x i + maximalRegularityDuhamelVectorField hT 0 (F₂ x) t i)) + M₂ (b₂ x t i)) ∧
      Tendsto F₂ l (𝓝 (F₂ x₀)) := by
  intro M₂ V hV₄
  obtain ⟨F₂, hF₂, hV₂, hPDE₂, hF₂lim⟩ :=
    reference_exists_h2_forcing_representative g₀ hT x₀ f₄ V₄ gforce a₂ b₂ aTop₂
      hf₄ hV₄lim haTop₂lim hb₂lim haTop₂eq hweak hV₄
  have htransport (x : X) := reference_h2_forcing_representative_transport
    g₀ hT (f₄ x) (gforce x) (F₂ x) (V₄ x) (a₂ x) (b₂ x)
    (hV₄ x) (hV₂ x) (hPDE₂ x)
  exact ⟨F₂, hF₂, fun x => (htransport x).1, fun x => (htransport x).2, hF₂lim⟩

theorem exists_h2_forcing_of_weak_equation
    {X : Type*} {n : ℕ} {l : Filter X}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T) (x₀ : X)
    (f₄ : X → CircleHsPi g₀ (Fin n) (((2 : ℕ) : ℝ) + 2))
    (V₄ : X → timeL2 (CircleHsPi g₀ (Fin n) (((2 : ℕ) : ℝ) + 2)) T)
    (gforce : X → timeL2 (CircleHsPi g₀ (Fin n) ((1 : ℕ) : ℝ)) T)
    (a₂ : X → timeL2 (Tensor.SobolevScale.TensorHs g₀ 0 0 (((1 : ℕ) : ℝ) + 1)) T)
    (b₂ : X → timeL2 (CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1)) T)
    (aTop₂ : X → Lp (Tensor.SobolevScale.TensorHs g₀ 0 0 (((1 : ℕ) : ℝ) + 1)) ∞ (timeMeasure T))
    (hf₄ : Tendsto f₄ l (𝓝 (f₄ x₀)))
    (hV₄lim : Tendsto V₄ l (𝓝 (V₄ x₀)))
    (haTop₂lim : Tendsto aTop₂ l (𝓝 (aTop₂ x₀)))
    (hb₂lim : Tendsto b₂ l (𝓝 (b₂ x₀)))
    (haTop₂eq : ∀ x, aTop₂ x =ᵐ[timeMeasure T] a₂ x)
    (hweak : ∀ x, weakParameterEquation g₀ hT (gforce x) (f₄ x) (a₂ x) (b₂ x)) :
    let M₂ := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by norm_num : ((2 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)
    let V := fun x => maximalRegularityDuhamelVectorField hT 0 (gforce x)
    (∀ x, (circleHsPiInclusion g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2)).compLpL
        2 (timeMeasure T) (V₄ x) = V x) →
    ∃ F₂ : X → timeL2 (CircleHsPi g₀ (Fin n) ((2 : ℕ) : ℝ)) T,
      (∀ x, (circleHsPiInclusion g₀ (Fin n)
        (by norm_num : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ))).compLpL
          2 (timeMeasure T) (F₂ x) = gforce x) ∧
      (∀ x, V₄ x = maximalRegularityDuhamelVectorField hT 0 (F₂ x)) ∧
      (∀ x, (circleHsPiInclusion g₀ (Fin n)
        (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2)).compLpL
          2 (timeMeasure T) (maximalRegularityDuhamelVectorField hT 0 (F₂ x)) = V x) ∧
      (∀ x, ∀ᵐ t ∂timeMeasure T, ∀ i,
        tensorScaleLaplacian (g := g₀) (r := 0) (s := 0) ((2 : ℕ) : ℝ)
          (maximalRegularityDuhamelVectorField hT 0 (F₂ x) t i) + F₂ x t i =
          scalarHsMul g₀ 2 (by norm_num) (M₂ (a₂ x t))
            (AddCircle.parameterSecondDerivativeHs g₀ 2
              (f₄ x i + maximalRegularityDuhamelVectorField hT 0 (F₂ x) t i)) + M₂ (b₂ x t i)) ∧
      (∀ x, ∀ᵐ t ∂timeMeasure T, ∀ i,
        tensorScaleLaplacian (g := g₀) (r := 0) (s := 0) ((2 : ℕ) : ℝ)
          (V₄ x t i) + F₂ x t i =
          scalarHsMul g₀ 2 (by norm_num) (M₂ (a₂ x t))
            (AddCircle.parameterSecondDerivativeHs g₀ 2
              (f₄ x i + V₄ x t i)) + M₂ (b₂ x t i)) ∧
      Tendsto F₂ l (𝓝 (F₂ x₀)) ∧
      ∀ F₂' : X → timeL2 (CircleHsPi g₀ (Fin n) ((2 : ℕ) : ℝ)) T,
        (∀ x, (circleHsPiInclusion g₀ (Fin n)
          (by norm_num : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ))).compLpL
            2 (timeMeasure T) (F₂' x) = gforce x) →
        Tendsto F₂' l (𝓝 (F₂' x₀)) := by
  intro M₂ V hV₄
  obtain ⟨F₂, hF₂, hV₄eq, hPDE₄, hF₂lim⟩ :=
    reference_exists_h2_forcing_representative g₀ hT x₀ f₄ V₄ gforce a₂ b₂ aTop₂
      hf₄ hV₄lim haTop₂lim hb₂lim haTop₂eq hweak hV₄
  have hVproj (x : X) : (circleHsPiInclusion g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2)).compLpL
        2 (timeMeasure T) (maximalRegularityDuhamelVectorField hT 0 (F₂ x)) = V x := by
    rw [← hV₄eq x]
    exact hV₄ x
  have hPDE₂ (x : X) : ∀ᵐ t ∂timeMeasure T, ∀ i,
      tensorScaleLaplacian (g := g₀) (r := 0) (s := 0) ((2 : ℕ) : ℝ)
        (maximalRegularityDuhamelVectorField hT 0 (F₂ x) t i) + F₂ x t i =
        scalarHsMul g₀ 2 (by norm_num) (M₂ (a₂ x t))
          (AddCircle.parameterSecondDerivativeHs g₀ 2
            (f₄ x i + maximalRegularityDuhamelVectorField hT 0 (F₂ x) t i)) +
          M₂ (b₂ x t i) := by
    filter_upwards [hPDE₄ x] with t ht
    simpa only [hV₄eq x] using ht
  refine ⟨F₂, hF₂, hV₄eq, hVproj, hPDE₂, hPDE₄, hF₂lim, ?_⟩
  intro F₂' hF₂'
  have hfamily : F₂' = F₂ := funext fun x =>
    reference_h2_forcing_eq_of_projection g₀ (F₂' x) (F₂ x)
      ((hF₂' x).trans (hF₂ x).symm)
  simpa only [hfamily] using hF₂lim

namespace QuasiLinear

theorem exists_continuousOn_forcing_family_h3_state
    {X : Type*} [TopologicalSpace X] {n : ℕ} {U : Set X}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T)
    (F₁ : X → timeL2 (CircleHsPi g₀ (Fin n) ((1 : ℕ) : ℝ)) T)
    (F₂ : X → timeL2 (CircleHsPi g₀ (Fin n) ((2 : ℕ) : ℝ)) T)
    (W₂ : X → ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1))
    (hF₂ : ContinuousOn F₂ U)
    (hW₂ : ∀ x, ContinuousOn (W₂ x) (Icc 0 T)) :
    let J₂₁ := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ))
    let K₂₃ := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let K₃₄ := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : ((3 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ) + 2)
    let K₂₃' := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((3 : ℕ) : ℝ))
    (∀ x, J₂₁.compLpL 2 (timeMeasure T) (F₂ x) = F₁ x) →
    (∀ x, W₂ x =ᵐ[timeMeasure T] fun t =>
      K₂₃ (maximalRegularityDuhamelVectorField hT 0 (F₁ x) t)) →
    ∃ W₃ : X → ℝ → CircleHsPi g₀ (Fin n) ((3 : ℕ) : ℝ),
      (∀ x, ContinuousOn (W₃ x) (Icc 0 T)) ∧
      (∀ x, W₃ x =ᵐ[timeMeasure T] fun t =>
        K₃₄ (maximalRegularityDuhamelVectorField hT 0 (F₂ x) t)) ∧
      (∀ x, ∀ t ∈ Icc 0 T, K₂₃' (W₃ x t) = W₂ x t) ∧
      ∀ x₀ ∈ U, TendstoUniformlyOn W₃ (W₃ x₀) (𝓝[U] x₀) (Icc 0 T) := by
  classical
  intro J₂₁ K₂₃ K₃₄ K₂₃' hFpin hWpin
  have hc := tensorResolventL2_isCompactOperator
    (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) g₀ 0 0
  let R := circleHsPiInclusion g₀ (Fin n)
    (by norm_num : ((2 : ℕ) : ℝ) + 1 ≤ ((2 : ℕ) : ℝ) + 2)
  have hex (x : X) :
      ∃ W : ℝ → CircleHsPi g₀ (Fin n) (((2 : ℕ) : ℝ) + 1),
        ContinuousOn W (Icc 0 T) ∧
        W =ᵐ[timeMeasure T] fun t =>
          R (maximalRegularityDuhamelVectorField hT 0 (F₂ x) t) := by
    obtain ⟨W, hW, _, hpin⟩ :=
      maximalRegularityDuhamelVectorMap_exists_continuousOn_representative hT hc 0 (F₂ x)
    exact ⟨W, hW, hpin⟩
  choose W hW hpin using hex
  let N := circleHsPiInclusion g₀ (Fin n)
    (by norm_num : ((3 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ) + 1)
  let W₃ := fun x t => N (W x t)
  have hW₃ (x : X) : ContinuousOn (W₃ x) (Icc 0 T) :=
    N.continuous.comp_continuousOn (hW x)
  have hN (v : CircleHsPi g₀ (Fin n) (((2 : ℕ) : ℝ) + 2)) :
      N (R v) = K₃₄ v := by
    apply PiLp.ext
    intro i
    apply Tensor.SobolevScale.TensorHs.ext
    rfl
  have hpin₃ (x : X) : W₃ x =ᵐ[timeMeasure T] fun t =>
      K₃₄ (maximalRegularityDuhamelVectorField hT 0 (F₂ x) t) := by
    filter_upwards [hpin x] with t ht
    change N (W x t) = _
    rw [ht]
    exact hN _
  let L := circleHsPiInclusion g₀ (Fin n)
    (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2)
  have hfield (x : X) :
      L.compLpL 2 (timeMeasure T) (maximalRegularityDuhamelVectorField hT 0 (F₂ x)) =
        maximalRegularityDuhamelVectorField hT 0 (F₁ x) := by
    have h := maximalRegularityDuhamelVectorField_compLpL_tensorHsInclusion
      (by norm_num : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ)) hT hc 0 (F₂ x)
    change L.compLpL 2 (timeMeasure T) (maximalRegularityDuhamelVectorField hT 0 (F₂ x)) =
      maximalRegularityDuhamelVectorField hT (L 0)
        (J₂₁.compLpL 2 (timeMeasure T) (F₂ x)) at h
    rw [map_zero, hFpin x] at h
    exact h
  have hlow (x : X) : (fun t => K₂₃' (W₃ x t)) =ᵐ[timeMeasure T] W₂ x := by
    have hprojection := L.coeFn_compLpL (maximalRegularityDuhamelVectorField hT 0 (F₂ x))
    rw [hfield x] at hprojection
    filter_upwards [hpin₃ x, hWpin x, hprojection] with t h₃ h₂ hp
    rw [h₃, h₂, hp]
    apply PiLp.ext
    intro i
    apply Tensor.SobolevScale.TensorHs.ext
    rfl
  refine ⟨W₃, hW₃, hpin₃, ?_, ?_⟩
  · intro x t ht
    exact Measure.eqOn_Icc_of_ae_eq (μ := (volume : Measure ℝ)) hT.ne (hlow x)
      (K₂₃'.continuous.comp_continuousOn (hW₃ x)) (hW₂ x) ht
  · intro x₀ hx₀
    have hlim := tendstoUniformlyOn_continuousOn_duhamel_representatives hT
      (F₂ x₀) F₂ (W x₀) W (hW x₀) hW (hpin x₀) hpin (hF₂ x₀ hx₀)
    exact N.uniformContinuous.comp_tendstoUniformlyOn hlim

end QuasiLinear

end DifferentialGeometry.Analysis.Parabolic
