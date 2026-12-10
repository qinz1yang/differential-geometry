module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.LinearTimeDependent
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.HeatEvolutionInclusion
import all DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.LinearTimeDependent

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Spectral

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {a b T : ℝ}

abbrev TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi (q : ℝ) := PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s q)

theorem exists_unique_heat_vector_forcing_lift_of_l2_coefficients
    (hab : a ≤ b) (hT : 0 < T)
    (u₀H : TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi (b + 1)) (u₀L : TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi (a + 1))
    (hu₀ : u₀L = (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (g := g) (r := r) (s := s) (show a + 1 ≤ b + 1 by linarith))) u₀H)
    (A2h : ℝ → TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi (b + 2) →L[ℝ] TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi b)
    (hA2h : AEStronglyMeasurable A2h (timeMeasure T))
    (C2h : ℝ≥0) (hC2h : ∀ᵐ t ∂timeMeasure T, ‖A2h t‖ ≤ C2h)
    (A1h : ℝ → TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi (b + 1) →L[ℝ] TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi b)
    (hA1h : MemLp A1h 2 (timeMeasure T))
    (f0h : timeL2 (TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi b) T)
    (hsmallh : (C2h : ℝ) * (1 + T) + Real.sqrt (1 + T) * ‖hA1h.toLp A1h‖ < 1)
    (A2l : ℝ → TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi (a + 2) →L[ℝ] TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi a)
    (hA2l : AEStronglyMeasurable A2l (timeMeasure T))
    (C2l : ℝ≥0) (hC2l : ∀ᵐ t ∂timeMeasure T, ‖A2l t‖ ≤ C2l)
    (A1l : ℝ → TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi (a + 1) →L[ℝ] TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi a)
    (hA1l : MemLp A1l 2 (timeMeasure T))
    (f0l : timeL2 (TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi a) T)
    (hsmalll : (C2l : ℝ) * (1 + T) + Real.sqrt (1 + T) * ‖hA1l.toLp A1l‖ < 1)
    (hA2 : ∀ᵐ t ∂timeMeasure T, ∀ x,
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := r) (s := s) hab)) (A2h t x) =
      A2l t ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := r) (s := s)
          (show a + 2 ≤ b + 2 by linarith))) x))
    (hA1 : ∀ᵐ t ∂timeMeasure T, ∀ x,
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := r) (s := s) hab)) (A1h t x) =
      A1l t ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := r) (s := s)
          (show a + 1 ≤ b + 1 by linarith))) x))
    (hf0 : f0l =
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := r) (s := s)
          hab)).compLpL 2 (timeMeasure T) f0h)
    (fL : timeL2 (TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi a) T)
    (hfLeq : ∀ᵐ t ∂timeMeasure T,
      fL t = A2l t (heatDuhamelVectorField hT u₀L fL t) +
        A1l t ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
          (g := g) (r := r) (s := s)
            (show a + 1 ≤ a + 2 by linarith)))
          (heatDuhamelVectorField hT u₀L fL t)) + f0l t) :
    ∃! fH : timeL2 (TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi b) T,
      (∀ᵐ t ∂timeMeasure T,
        fH t = A2h t (heatDuhamelVectorField hT u₀H fH t) +
          A1h t ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
            (g := g) (r := r) (s := s)
              (show b + 1 ≤ b + 2 by linarith)))
            (heatDuhamelVectorField hT u₀H fH t)) + f0h t) ∧
      fL = (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := r) (s := s) hab)).compLpL 2 (timeMeasure T) fH := by
  obtain ⟨fH, hfH, huniqH⟩ := exists_unique_heat_vector_forcing_of_l2_coefficients
    (g := g) (r := r) (s := s) hT u₀H A2h hA2h C2h hC2h A1h hA1h f0h hsmallh
  obtain ⟨funiqL, _, huniqL⟩ := exists_unique_heat_vector_forcing_of_l2_coefficients
    (g := g) (r := r) (s := s) hT u₀L A2l hA2l C2l hC2l A1l hA1l f0l hsmalll
  exact
    let J0 : TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi b →L[ℝ] TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi a :=
      ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (g := g) (r := r) (s := s) hab)
    let J2 : TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi (b + 2) →L[ℝ] TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi (a + 2) :=
      ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := r) (s := s) (add_le_add_left hab 2))
    let J1 : TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi (b + 1) →L[ℝ] TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi (a + 1) :=
      ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := r) (s := s) (add_le_add_left hab 1))
    let K1h : TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi (b + 2) →L[ℝ] TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi (b + 1) :=
      ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := r) (s := s) (add_le_add_right (one_le_two : (1 : ℝ) ≤ 2) b))
    let K1l : TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi (a + 2) →L[ℝ] TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi (a + 1) :=
      ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := r) (s := s) (add_le_add_right (one_le_two : (1 : ℝ) ≤ 2) a))
    let fdown : timeL2 (TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi a) T := J0.compLpL 2 (timeMeasure T) fH
    have hD : J2.compLpL 2 (timeMeasure T)
        (heatDuhamelVectorField hT u₀H fH) =
        heatDuhamelVectorField hT u₀L fdown := by
      exact hu₀.symm ▸ heatDuhamelVectorField_compLpL_tensorHsInclusion
        (g := g) (r := r) (s := s) (a := a) (b := b) hab hT
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) u₀H fH
    have hDae : ∀ᵐ t ∂timeMeasure T,
        J2 (heatDuhamelVectorField hT u₀H fH t) =
        heatDuhamelVectorField hT u₀L fdown t := by
      have h := J2.coeFn_compLpL (p := 2) (μ := timeMeasure T)
        (heatDuhamelVectorField hT u₀H fH)
      exact hD ▸ h.symm
    have hfdown : ∀ᵐ t ∂timeMeasure T, fdown t = J0 (fH t) :=
      J0.coeFn_compLpL (p := 2) (μ := timeMeasure T) fH
    have hf0ae : ∀ᵐ t ∂timeMeasure T, f0l t = J0 (f0h t) := by
      exact hf0.symm ▸ J0.coeFn_compLpL (p := 2) (μ := timeMeasure T) f0h
    have hJK (x : TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi (b + 2)) : J1 (K1h x) = K1l (J2 x) := by
      apply PiLp.ext
      intro _
      apply Tensor.SobolevScale.TensorHs.ext
      rfl
    have hprojected : ∀ᵐ t ∂timeMeasure T,
        fdown t = A2l t (heatDuhamelVectorField hT u₀L fdown t) +
          A1l t (K1l (heatDuhamelVectorField hT u₀L fdown t)) + f0l t := by
      filter_upwards [hfH, hDae, hfdown, hf0ae, hA2, hA1]
        with t he hdt hft h0t ha2 ha1
      let uh : TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi (b + 2) := heatDuhamelVectorField hT u₀H fH t
      let ul : TensorMaximalRegularity.Existence.LinearTimeDependentInclusion.HsPi (a + 2) := heatDuhamelVectorField hT u₀L fdown t
      have h2 : J0 (A2h t uh) = A2l t ul :=
        (ha2 uh).trans (congrArg (A2l t) hdt)
      have h1 : J0 (A1h t (K1h uh)) = A1l t (K1l ul) :=
        (ha1 (K1h uh)).trans
          (congrArg (A1l t) ((hJK uh).trans (congrArg K1l hdt)))
      have hsum : J0 (A2h t uh + A1h t (K1h uh) + f0h t) =
          J0 (A2h t uh) + J0 (A1h t (K1h uh)) + J0 (f0h t) :=
        (J0.map_add _ _).trans
          (congrArg (fun v => v + J0 (f0h t)) (J0.map_add _ _))
      exact hft.trans ((congrArg J0 he).trans (hsum.trans
        (congrArg₂ (fun x y => x + y)
          (congrArg₂ (fun x y => x + y) h2 h1) h0t.symm)))
    ⟨fH, ⟨hfH, (huniqL fL hfLeq).trans (huniqL _ hprojected).symm⟩,
      fun fH' h' => huniqH fH' h'.1⟩

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
