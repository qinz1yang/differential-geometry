module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.AddCircleDriftMemLp
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.AddCircleLinearizedOperators
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.AffineMajorant

public section
section

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {ι : Type*} [Fintype ι]

private theorem drift_bound_expand (M D A d : ℝ) :
    M * (D * A + d) * D = (M * D ^ 2) * A + M * d * D := by
  ring

private theorem drift_continuous_bound_expand (M C D D₀ A d : ℝ) :
    M * (C * (D * A + d)) * D₀ = (M * C * D * D₀) * A + M * C * d * D₀ := by
  ring

theorem norm_parameterDriftOperatorHsPi_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (a : Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) :
    let D : Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) := parameterDerivativeHs g 1
    let m : Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) := scalarHsMul g 1 (by norm_num)
    let d : Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) := TensorHilbert.CovariantJet.ccTensorToHs g 0 ((1 : ℕ) : ℝ) (scalarCc g (laplacianDriftCoefficient g))
    ‖parameterDriftOperatorHsPi (ι := ι) g a‖ ≤
      (‖m‖ * ‖D‖ ^ 2) * ‖a‖ + ‖m‖ * ‖d‖ * ‖D‖ := by
  intro D m d
  have hbase : ‖parameterDriftOperatorHsPi (ι := ι) g a‖ ≤
      ‖m‖ * ‖D a - d‖ * ‖D‖ := by
    apply ContinuousLinearMap.norm_piLpMap_le _
      (mul_nonneg (mul_nonneg (norm_nonneg m) (norm_nonneg (D a - d))) (norm_nonneg D))
    intro i
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (m.le_opNorm _) (norm_nonneg _))
  calc
    _ ≤ ‖m‖ * ‖D a - d‖ * ‖D‖ := hbase
    _ ≤ ‖m‖ * (‖D‖ * ‖a‖ + ‖d‖) * ‖D‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (norm_sub_le (D a) d).trans (add_le_add (D.le_opNorm a) le_rfl)
    _ = _ := drift_bound_expand ‖m‖ ‖D‖ ‖a‖ ‖d‖

theorem norm_parameterDriftOperatorH0Pi_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (a : Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) :
    let C := (scalarH1ToContinuous g).comp (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
    let Z := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
    let D : Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) := parameterDerivativeHs g 1
    let D₀ := Z.comp (parameterDerivativeHs g 0)
    let m := scalarH0ContinuousMul g
    let d : Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) := TensorHilbert.CovariantJet.ccTensorToHs g 0 ((1 : ℕ) : ℝ) (scalarCc g (laplacianDriftCoefficient g))
    ‖parameterDriftOperatorH0Pi (ι := ι) g a‖ ≤
      (‖m‖ * ‖C‖ * ‖D‖ * ‖D₀‖) * ‖a‖ + ‖m‖ * ‖C‖ * ‖d‖ * ‖D₀‖ := by
  intro C Z D D₀ m d
  have hm : ‖m (C (D a - d))‖ ≤ ‖m‖ * (‖C‖ * ‖D a - d‖) :=
    (m.le_opNorm (C (D a - d))).trans
      (mul_le_mul_of_nonneg_left (C.le_opNorm (D a - d)) (norm_nonneg m))
  have hcomp : ‖(m (C (D a - d))).comp D₀‖ ≤
      ‖m‖ * (‖C‖ * ‖D a - d‖) * ‖D₀‖ :=
    (ContinuousLinearMap.opNorm_comp_le (m (C (D a - d))) D₀).trans
      (mul_le_mul_of_nonneg_right hm (norm_nonneg D₀))
  have hbase : ‖parameterDriftOperatorH0Pi (ι := ι) g a‖ ≤
      ‖m‖ * (‖C‖ * ‖D a - d‖) * ‖D₀‖ := by
    change ‖ContinuousLinearMap.piLpMap 2
      (fun _ : ι => (m (C (D a - d))).comp D₀)‖ ≤ _
    exact ContinuousLinearMap.norm_piLpMap_le _
      (mul_nonneg (mul_nonneg (norm_nonneg m)
        (mul_nonneg (norm_nonneg C) (norm_nonneg (D a - d)))) (norm_nonneg D₀))
      (fun _ => hcomp)
  calc
    _ ≤ ‖m‖ * (‖C‖ * ‖D a - d‖) * ‖D₀‖ := hbase
    _ ≤ ‖m‖ * (‖C‖ * (‖D‖ * ‖a‖ + ‖d‖)) * ‖D₀‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (norm_sub_le (D a) d).trans (add_le_add (D.le_opNorm a) le_rfl)
    _ = _ := drift_continuous_bound_expand ‖m‖ ‖C‖ ‖D‖ ‖D₀‖ ‖a‖ ‖d‖

theorem norm_toLp_parameterDriftOperatorHsPi_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (a : timeL2 (Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T) :
    let D : Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) := parameterDerivativeHs g 1
    let m : Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) := scalarHsMul g 1 (by norm_num)
    let d : Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) := TensorHilbert.CovariantJet.ccTensorToHs g 0 ((1 : ℕ) : ℝ) (scalarCc g (laplacianDriftCoefficient g))
    let h := memLp_parameterDriftOperatorHsPi (ι := ι) g (Lp.memLp a)
    ‖h.toLp (fun t => parameterDriftOperatorHsPi (ι := ι) g (a t))‖ ≤
      (‖m‖ * ‖D‖ ^ 2) * ‖a‖ + Real.sqrt T * (‖m‖ * ‖d‖ * ‖D‖) := by
  intro D m d h
  apply timeL2_norm_le_of_ae_affine_bound _ a
    (mul_nonneg (norm_nonneg m) (sq_nonneg ‖D‖))
    (mul_nonneg (mul_nonneg (norm_nonneg m) (norm_nonneg d)) (norm_nonneg D))
  exact h.coeFn_toLp.mono fun t ht =>
    (congrArg norm ht).trans_le (norm_parameterDriftOperatorHsPi_le (ι := ι) g (a t))

theorem norm_toLp_parameterDriftOperatorH0Pi_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (a : timeL2 (Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T) :
    let C := (scalarH1ToContinuous g).comp (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
    let Z := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
    let D : Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) := parameterDerivativeHs g 1
    let D₀ := Z.comp (parameterDerivativeHs g 0)
    let m := scalarH0ContinuousMul g
    let d : Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) := TensorHilbert.CovariantJet.ccTensorToHs g 0 ((1 : ℕ) : ℝ) (scalarCc g (laplacianDriftCoefficient g))
    let h := memLp_parameterDriftOperatorH0Pi (ι := ι) g (Lp.memLp a)
    ‖h.toLp (fun t => parameterDriftOperatorH0Pi (ι := ι) g (a t))‖ ≤
      (‖m‖ * ‖C‖ * ‖D‖ * ‖D₀‖) * ‖a‖ +
        Real.sqrt T * (‖m‖ * ‖C‖ * ‖d‖ * ‖D₀‖) := by
  intro C Z D D₀ m d h
  apply timeL2_norm_le_of_ae_affine_bound _ a
    (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg m) (norm_nonneg C))
      (norm_nonneg D)) (norm_nonneg D₀))
    (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg m) (norm_nonneg C))
      (norm_nonneg d)) (norm_nonneg D₀))
  exact h.coeFn_toLp.mono fun t ht =>
    (congrArg norm ht).trans_le (norm_parameterDriftOperatorH0Pi_le (ι := ι) g (a t))

end AddCircle

end

end

noncomputable section

open MeasureTheory Filter
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private theorem exists_pos_contraction_radius
    (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    {R : ℝ} (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧ δ ≤ 1 ∧ ∀ {r T : ℝ},
      0 ≤ T → T ≤ r → r ≤ δ →
      A * r * (1 + T) + Real.sqrt (1 + T) *
        (B * (Real.sqrt T + (1 + T) * r / 4) + C * Real.sqrt T) < 1 := by
  let f : ℝ → ℝ := fun r => A * r * (1 + r) + Real.sqrt (1 + r) *
    (B * (Real.sqrt r + (1 + r) * r / 4) + C * Real.sqrt r)
  have hf : ContinuousAt f 0 := by fun_prop
  have hf0 : f 0 = 0 := by simp [f]
  have hevent : ∀ᶠ r in 𝓝 (0 : ℝ), f r < 1 :=
    hf.eventually_lt_const (by rw [hf0]; norm_num)
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hevent
  let δ := min R (min 1 (ε / 2))
  have hδ : 0 < δ := lt_min hR (lt_min zero_lt_one (by positivity))
  refine ⟨δ, hδ, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro r T hT hTr hrδ
  have hr : 0 ≤ r := hT.trans hTr
  have hrε : r < ε := lt_of_le_of_lt
    (hrδ.trans ((min_le_right _ _).trans (min_le_right _ _))) (by linarith)
  have hfr : f r < 1 := he (by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hr] using hrε)
  refine lt_of_le_of_lt ?_ hfr
  dsimp only [f]
  gcongr

variable {ι : Type*} [Fintype ι]

theorem drift_low_memLp
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (a : timeL2 (Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T) :
    MemLp (fun t => parameterDriftOperatorH0Pi (ι := ι) g (a t)) 2 (timeMeasure T) :=
  memLp_parameterDriftOperatorH0Pi (ι := ι) g (Lp.memLp a)

theorem exists_pos_parameterDerivativeHsPi_contraction_radius
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (Cα C : ℝ≥0) {R : ℝ} (hR : 0 < R) :
    let J := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)
    let q := TensorHilbert.CovariantJet.ccTensorToHs g 0 ((1 : ℕ) : ℝ) (scalarCc g (laplacianPrincipalCoefficient g))
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧ δ ≤ 1 ∧ ∀ {r T : ℝ},
      0 < T → T ≤ r → r ≤ δ →
      ∀ a₂ : timeL2 (Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T,
      (∀ᵐ t ∂timeMeasure T, ‖J (a₂ t) - q‖ ≤ Cα * r) →
      ‖a₂‖ ≤ C * (Real.sqrt T + (1 + T) * r / 4) →
      let hh := drift_high_memLp (ι := ι) g a₂
      ∃ C2 : ℝ≥0,
        (∀ᵐ t ∂timeMeasure T, ‖parameterPrincipalOperatorHsPi (ι := ι) g (J (a₂ t))‖ ≤ C2) ∧
        (C2 : ℝ) * (1 + T) + Real.sqrt (1 + T) *
          ‖hh.toLp (fun t => parameterDriftOperatorHsPi (ι := ι) g (a₂ t))‖ < 1 := by
  intro J q
  let D : Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) := parameterDerivativeHs g 1
  let m : Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) := scalarHsMul g 1 (by norm_num)
  let d : Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) := TensorHilbert.CovariantJet.ccTensorToHs g 0 ((1 : ℕ) : ℝ) (scalarCc g (laplacianDriftCoefficient g))
  let A : ℝ≥0 := ‖m‖₊ * ‖parameterSecondDerivativeHs g 1‖₊ * Cα
  let K := ‖m‖ * ‖D‖ ^ 2
  let B := ‖m‖ * ‖d‖ * ‖D‖
  obtain ⟨δ, hδ, hδR, hδ1, hsmall⟩ := exists_pos_contraction_radius
    A (K * C) B A.coe_nonneg (by positivity) (by positivity) hR
  refine ⟨δ, hδ, hδR, hδ1, ?_⟩
  intro r T hT hTr hrδ a₂ hclose hnorm hh
  have hr : 0 ≤ r := hT.le.trans hTr
  let C2 : ℝ≥0 := A * ⟨r, hr⟩
  have hbound : ∀ᵐ t ∂timeMeasure T,
      ‖parameterPrincipalOperatorHsPi (ι := ι) g (J (a₂ t))‖ ≤ C2 := by
    filter_upwards [hclose] with t ht
    calc
      _ ≤ ‖m‖ * ‖J (a₂ t) - q‖ * ‖parameterSecondDerivativeHs g 1‖ :=
        norm_parameterPrincipalOperatorHsPi_le g (J (a₂ t))
      _ ≤ ‖m‖ * (Cα * r) * ‖parameterSecondDerivativeHs g 1‖ := by gcongr
      _ = C2 := by
        change ‖m‖ * (Cα * r) * ‖parameterSecondDerivativeHs g 1‖ =
          (‖m‖ * ‖parameterSecondDerivativeHs g 1‖ * Cα) * r
        ring
  refine ⟨C2, hbound, ?_⟩
  have hn : ‖hh.toLp (fun t => parameterDriftOperatorHsPi (ι := ι) g (a₂ t))‖ ≤
      K * ‖a₂‖ + Real.sqrt T * B := norm_toLp_parameterDriftOperatorHsPi_le g a₂
  apply lt_of_le_of_lt _ (hsmall hT.le hTr hrδ)
  change (A : ℝ) * r * (1 + T) + _ ≤ _
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  calc
    _ ≤ K * ‖a₂‖ + Real.sqrt T * B := hn
    _ ≤ K * (C * (Real.sqrt T + (1 + T) * r / 4)) + Real.sqrt T * B := by gcongr
    _ = _ := by ring

private theorem principal_coefficient_mul_le
    (m c z α r x : ℝ) (hm : 0 ≤ m) (hc : 0 ≤ c) (hz : 0 ≤ z)
    (hx : x ≤ α * r) :
    m * (c * x) * z ≤ (m * c * z * α) * r := by
  calc
    _ ≤ m * (c * (α * r)) * z :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hc) hm) hz
    _ = _ := by ring

private theorem contraction_of_drift_bound
    {A K C B r T a d : ℝ} (hK : 0 ≤ K)
    (ha : a ≤ C * (Real.sqrt T + (1 + T) * r / 4))
    (hd : d ≤ K * a + Real.sqrt T * B)
    (hsmall : A * r * (1 + T) + Real.sqrt (1 + T) *
      ((K * C) * (Real.sqrt T + (1 + T) * r / 4) + B * Real.sqrt T) < 1) :
    A * r * (1 + T) + Real.sqrt (1 + T) * d < 1 := by
  apply lt_of_le_of_lt _ hsmall
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  calc
    _ ≤ K * a + Real.sqrt T * B := hd
    _ ≤ K * (C * (Real.sqrt T + (1 + T) * r / 4)) + Real.sqrt T * B :=
      add_le_add (mul_le_mul_of_nonneg_left ha hK) le_rfl
    _ = _ := by ring

theorem exists_pos_parameterDerivativeH0Pi_contraction_radius
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (Cα C : ℝ≥0) {R : ℝ} (hR : 0 < R) :
    let J := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)
    let q := TensorHilbert.CovariantJet.ccTensorToHs g 0 ((1 : ℕ) : ℝ) (scalarCc g (laplacianPrincipalCoefficient g))
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧ δ ≤ 1 ∧ ∀ {r T : ℝ},
      0 < T → T ≤ r → r ≤ δ →
      ∀ a₂ : timeL2 (Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T,
      (∀ᵐ t ∂timeMeasure T, ‖J (a₂ t) - q‖ ≤ Cα * r) →
      ‖a₂‖ ≤ C * (Real.sqrt T + (1 + T) * r / 4) →
      let hl := drift_low_memLp (ι := ι) g a₂
      ∃ C2 : ℝ≥0,
        (∀ᵐ t ∂timeMeasure T, ‖parameterPrincipalOperatorH0Pi (ι := ι) g (J (a₂ t))‖ ≤ C2) ∧
        (C2 : ℝ) * (1 + T) + Real.sqrt (1 + T) *
          ‖hl.toLp (fun t => parameterDriftOperatorH0Pi (ι := ι) g (a₂ t))‖ < 1 := by
  intro J q
  let D : Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) := parameterDerivativeHs g 1
  let d : Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) := TensorHilbert.CovariantJet.ccTensorToHs g 0 ((1 : ℕ) : ℝ) (scalarCc g (laplacianDriftCoefficient g))
  let c : Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ) →L[ℝ] C(AddCircle (1 : ℝ), ℝ) := (scalarH1ToContinuous g).comp (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
  let Z : Tensor.SobolevScale.TensorHs g 0 0 ((0 : ℕ) : ℝ) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 (0 : ℝ) := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
  let D₀ : Tensor.SobolevScale.TensorHs g 0 0 (((0 : ℕ) : ℝ) + 1) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 (0 : ℝ) := Z.comp (parameterDerivativeHs g 0)
  let M : C(AddCircle (1 : ℝ), ℝ) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 (0 : ℝ) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 (0 : ℝ) := scalarH0ContinuousMul g
  let A : ℝ≥0 := ‖M‖₊ * ‖c‖₊ * ‖Z.comp (parameterSecondDerivativeHs g 0)‖₊ * Cα
  let K := ‖M‖ * ‖c‖ * ‖D‖ * ‖D₀‖
  let B := ‖M‖ * ‖c‖ * ‖d‖ * ‖D₀‖
  have hK : 0 ≤ K :=
    mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg M) (norm_nonneg c))
      (norm_nonneg D)) (norm_nonneg D₀)
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg M) (norm_nonneg c))
      (norm_nonneg d)) (norm_nonneg D₀)
  obtain ⟨δ, hδ, hδR, hδ1, hsmall⟩ := exists_pos_contraction_radius
    A (K * C) B A.coe_nonneg (mul_nonneg hK C.coe_nonneg) hB hR
  refine ⟨δ, hδ, hδR, hδ1, ?_⟩
  intro r T hT hTr hrδ a₂ hclose hnorm hl
  have hr : 0 ≤ r := hT.le.trans hTr
  let C2 : ℝ≥0 := A * ⟨r, hr⟩
  refine ⟨C2, ?_, ?_⟩
  · filter_upwards [hclose] with t ht
    exact (norm_parameterPrincipalOperatorH0Pi_le (ι := ι) g (J (a₂ t))).trans
      (principal_coefficient_mul_le ‖M‖ ‖c‖ ‖Z.comp (parameterSecondDerivativeHs g 0)‖
        Cα r ‖J (a₂ t) - q‖ (norm_nonneg M) (norm_nonneg c) (norm_nonneg _) ht)
  · have hn := norm_toLp_parameterDriftOperatorH0Pi_le (ι := ι) g a₂
    exact contraction_of_drift_bound hK hnorm hn (hsmall hT.le hTr hrδ)

end AddCircle
