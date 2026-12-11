module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import DifferentialGeometry.Analysis.Sobolev.Nemytskii.Composition
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.Product
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.ScalarContinuousInjective
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.ScalarComposition
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleLaplacian
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.ProductDifference

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet
open DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion

public section

noncomputable section

open scoped Manifold ContDiff BigOperators NNReal ENNReal

namespace AddCircle

open Set
open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev

private theorem scalar0_ccOperatorFieldComp
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (S T : SmoothCcTensor g 0 0) (x : AddCircle (1 : ℝ)) :
    TensorRSField.scalar0 (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp g 0 0 0 S T).toSection x =
      TensorRSField.scalar0 S.toSection x * TensorRSField.scalar0 T.toSection x := by
  let f : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯ :=
    ⟨TensorRSField.scalar0 S.toSection, TensorRSField.scalar0_smooth S.toSection⟩
  have hS : scalarCc g f = S := SmoothCcTensor.ext_scalar0 (scalar0_scalarCc g f)
  rw [← hS, DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply, app_scalarCc,
    scalar0_smul_cc, scalar0_scalarCc]

private theorem scalar0_sum {ι : Type*}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (s : Finset ι) (u : ι → SmoothCcTensor g 0 0) :
    TensorRSField.scalar0 (∑ i ∈ s, u i).toSection =
      ∑ i ∈ s, TensorRSField.scalar0 (u i).toSection := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, SmoothCcTensor.toSection_zero,
      TensorRSField.scalar0_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, SmoothCcTensor.toSection_add,
      TensorRSField.scalar0_add, ih]

open scoped Classical in
private theorem parameterDerivativeCcTensor_scalarCompOn
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (u : ι → SmoothCcTensor g 0 0) (F : (ι → ℝ) → ℝ)
    {U : Set (ι → ℝ)} (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    (hu : ∀ x, (fun i => TensorRSField.scalar0 (u i).toSection x) ∈ U) :
    parameterDerivativeCcTensor g (SmoothCcTensor.scalarCompOn u F hF hu) =
      ∑ i, DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp g 0 0 0
        (SmoothCcTensor.scalarCompOn u
          (fun z => fderiv ℝ F z (Pi.single i 1))
          ((hF.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const) hu)
        (parameterDerivativeCcTensor g (u i)) := by
  classical
  apply SmoothCcTensor.ext_scalar0
  funext z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [scalar0_parameterDerivativeCcTensor_coe, SmoothCcTensor.scalar0_scalarCompOn,
    scalar0_sum]
  simp only [Finset.sum_apply, scalar0_ccOperatorFieldComp,
    SmoothCcTensor.scalar0_scalarCompOn, scalar0_parameterDerivativeCcTensor_coe]
  let v : ℝ → ι → ℝ := fun t i => TensorRSField.scalar0 (u i).toSection (t : AddCircle (1 : ℝ))
  have hv (i : ι) : DifferentiableAt ℝ (fun t => v t i) x :=
    (((TensorRSField.scalar0_smooth (u i).toSection).comp contMDiff_coe).contDiff).differentiable (by simp) x
  have hFx : DifferentiableAt ℝ F (v x) :=
    (hF.contDiffAt (hU.mem_nhds (hu (x : AddCircle (1 : ℝ))))).differentiableAt (by simp)
  have hchain := hFx.hasFDerivAt.comp_hasDerivAt x
    ((differentiableAt_pi.mpr hv).hasDerivAt)
  change deriv (F ∘ v) x = _
  rw [hchain.deriv, deriv_pi hv, pi_eq_sum_univ' (fun i => deriv (fun t => v t i) x), map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, smul_eq_mul]
  exact mul_comm _ _

private theorem parameterDerivativeCcTensor_sub
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (S T : SmoothCcTensor g 0 0) :
    parameterDerivativeCcTensor g (S - T) =
      parameterDerivativeCcTensor g S - parameterDerivativeCcTensor g T := by
  simp only [parameterDerivativeCcTensor, covGrad_sub, DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.operatorFieldApplication_sub_right]

private theorem scalar0_sub_norm_le_sum_hs {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {σ : ℝ} (hσ : 1 ≤ σ)
    (u v : ι → SmoothCcTensor g 0 0) (x : AddCircle (1 : ℝ)) :
    ‖(fun i => TensorRSField.scalar0 (u i).toSection x) -
      (fun i => TensorRSField.scalar0 (v i).toSection x)‖ ≤
      ‖scalarH1ToContinuous g‖ * ∑ i, ‖ccTensorToHs g 0 σ (u i - v i)‖ := by
  classical
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  have hh := ((ContinuousMap.norm_coe_le_norm
    (scalarH1ToContinuous g (ccTensorToHs g 0 1 (u i - v i))) x).trans
      ((scalarH1ToContinuous g).le_opNorm (ccTensorToHs g 0 1 (u i - v i))))
  rw [scalarH1ToContinuous_apply_ccTensorToHs, SmoothCcTensor.toSection_sub,
    TensorRSField.scalar0_sub] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    ((ccToHs_norm_mono g 0 hσ _).trans
      (Finset.single_le_sum (fun j _ => norm_nonneg (ccTensorToHs g 0 σ (u j - v j)))
        (Finset.mem_univ i))) (norm_nonneg _))

private theorem absolute_bound_of_difference {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (σ : ℝ) (F : (ι → ℝ) → ℝ) {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hKU : K ⊆ U) (R C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ (u v : ι → SmoothCcTensor g 0 0)
      (hu : ∀ x, (fun i => TensorRSField.scalar0 (u i).toSection x) ∈ K)
      (hv : ∀ x, (fun i => TensorRSField.scalar0 (v i).toSection x) ∈ K),
      (∑ i, ‖ccTensorToHs g 0 σ (u i)‖) ≤ R →
      (∑ i, ‖ccTensorToHs g 0 σ (v i)‖) ≤ R →
      ‖ccTensorToHs g 0 σ
        (SmoothCcTensor.scalarCompOn u F hF (fun x => hKU (hu x)) -
          SmoothCcTensor.scalarCompOn v F hF (fun x => hKU (hv x)))‖ ≤
        C * ∑ i, ‖ccTensorToHs g 0 σ (u i - v i)‖) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (u : ι → SmoothCcTensor g 0 0)
      (hu : ∀ x, (fun i => TensorRSField.scalar0 (u i).toSection x) ∈ K),
      (∑ i, ‖ccTensorToHs g 0 σ (u i)‖) ≤ R →
      ‖ccTensorToHs g 0 σ
        (SmoothCcTensor.scalarCompOn u F hF (fun x => hKU (hu x)))‖ ≤ A := by
  classical
  by_cases hex : ∃ v : ι → SmoothCcTensor g 0 0,
      (∀ x, (fun i => TensorRSField.scalar0 (v i).toSection x) ∈ K) ∧
      (∑ i, ‖ccTensorToHs g 0 σ (v i)‖) ≤ R
  · obtain ⟨v, hv, hnv⟩ := hex
    let B := ‖ccTensorToHs g 0 σ
      (SmoothCcTensor.scalarCompOn v F hF (fun x => hKU (hv x)))‖
    have hR : 0 ≤ R := (Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hnv
    refine ⟨C * (2 * R) + B, by positivity, ?_⟩
    intro u hu hnu
    have hsum : ∑ i, ‖ccTensorToHs g 0 σ (u i - v i)‖ ≤ 2 * R := by
      calc
        _ ≤ ∑ i, (‖ccTensorToHs g 0 σ (u i)‖ + ‖ccTensorToHs g 0 σ (v i)‖) := by
          apply Finset.sum_le_sum
          intro i _
          rw [show ccTensorToHs g 0 σ (u i - v i) =
            ccTensorToHs g 0 σ (u i) - ccTensorToHs g 0 σ (v i) from
              (ccToHsLin g 0 σ).map_sub _ _]
          exact norm_sub_le _ _
        _ ≤ 2 * R := by rw [Finset.sum_add_distrib]; linarith
    have hd := (hbound u v hu hv hnu hnv).trans (mul_le_mul_of_nonneg_left hsum hC)
    have h := norm_le_norm_sub_add (ccTensorToHs g 0 σ
      (SmoothCcTensor.scalarCompOn u F hF (fun x => hKU (hu x))))
      (ccTensorToHs g 0 σ (SmoothCcTensor.scalarCompOn v F hF (fun x => hKU (hv x))))
    have heq := (ccToHsLin g 0 σ).map_sub
      (SmoothCcTensor.scalarCompOn u F hF (fun x => hKU (hu x)))
      (SmoothCcTensor.scalarCompOn v F hF (fun x => hKU (hv x)))
    change ccTensorToHs g 0 σ _ =
      ccTensorToHs g 0 σ (SmoothCcTensor.scalarCompOn u F hF (fun x => hKU (hu x))) -
      ccTensorToHs g 0 σ (SmoothCcTensor.scalarCompOn v F hF (fun x => hKU (hv x))) at heq
    rw [← heq] at h
    exact h.trans (add_le_add hd le_rfl)
  · exact ⟨0, le_rfl, fun u hu hnu => False.elim (hex ⟨u, hu, hnu⟩)⟩

theorem exists_norm_comp_sub_le
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (F : (ι → ℝ) → ℝ) {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : ι → SmoothCcTensor g 0 0)
      (hu : ∀ x, (fun i => TensorRSField.scalar0 (u i).toSection x) ∈ K)
      (hv : ∀ x, (fun i => TensorRSField.scalar0 (v i).toSection x) ∈ K),
      (∑ i, ‖ccTensorToHs g 0 ((n : ℝ) + 1) (u i)‖) ≤ R →
      (∑ i, ‖ccTensorToHs g 0 ((n : ℝ) + 1) (v i)‖) ≤ R →
      ‖ccTensorToHs g 0 ((n : ℝ) + 1)
        (SmoothCcTensor.scalarCompOn u F hF (fun x => hKU (hu x)) -
          SmoothCcTensor.scalarCompOn v F hF (fun x => hKU (hv x)))‖ ≤
        C * ∑ i, ‖ccTensorToHs g 0 ((n : ℝ) + 1) (u i - v i)‖ := by
  classical
  by_cases hR : 0 ≤ R
  case neg =>
    refine ⟨0, le_rfl, ?_⟩
    intro u v hu hv hnu hnv
    exact False.elim (hR ((Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hnu))
  case pos =>
    have hnorm {a b : ℝ} (h : a = b) (W : SmoothCcTensor g 0 0) :
        ‖ccTensorToHs g 0 a W‖ = ‖ccTensorToHs g 0 b W‖ :=
      congrArg (fun σ : ℝ => ‖ccTensorToHs g 0 σ W‖) h
    change ∀ ⦃z⦄, z ∈ K → z ∈ U at hKU
    induction n generalizing F with
    | zero =>
        simp_rw [hnorm (show ((0 : ℕ) : ℝ) + 1 = 1 by norm_num)]
        obtain ⟨C, hC, hc⟩ :=
          DifferentialGeometry.Analysis.Spectral.exists_norm_ccTensorToHs_scalarCompOn_sub_le_of_isCompact
            g F hF hU hK hKU
        let E := ‖scalarH1ToContinuous g‖
        refine ⟨C * (1 + E * R), by positivity, ?_⟩
        intro u v hu hv _ hnv
        let d := ∑ i, ‖ccTensorToHs g 0 1 (u i - v i)‖
        have hd : 0 ≤ d := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
        have h := hc u v hu hv (E * d) (by positivity)
          (fun x => scalar0_sub_norm_le_sum_hs g le_rfl u v x)
        calc
          _ ≤ C * (d + E * d * ∑ i, ‖ccTensorToHs g 0 1 (v i)‖) := h
          _ ≤ C * (d + E * d * R) := by gcongr
          _ = _ := by ring
    | succ n ih =>
        simp_rw [hnorm (show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 1 + 1 by norm_num)]
        let G (i : ι) (z : ι → ℝ) := fderiv ℝ F z (Pi.single i 1)
        have hG (i : ι) : ContDiffOn ℝ ∞ (G i) U :=
          (hF.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
        choose B hB hb using fun i => ih (G i) (hG i)
        choose A hA ha using fun i =>
          absolute_bound_of_difference g ((n : ℝ) + 1) (G i) (hG i) hKU R (B i) (hB i) (hb i)
        let A₀ := ∑ i, A i
        let B₀ := ∑ i, B i
        have hA₀ : 0 ≤ A₀ := Finset.sum_nonneg (fun i _ => hA i)
        have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg (fun i _ => hB i)
        have hAi (i : ι) : A i ≤ A₀ := Finset.single_le_sum (fun j _ => hA j) (Finset.mem_univ i)
        have hBi (i : ι) : B i ≤ B₀ := Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i)
        obtain ⟨V, hV, hvb⟩ := ih F hF
        let D := ‖parameterDerivativeHs g (n + 1)‖
        have hD : 0 ≤ D := norm_nonneg _
        have hd' (S : SmoothCcTensor g 0 0) :
            ‖ccTensorToHs g 0 (((n + 1 : ℕ) : ℝ)) (parameterDerivativeCcTensor g S)‖ ≤
              D * ‖ccTensorToHs g 0 (((n + 1 : ℕ) : ℝ) + 1) S‖ := by
          have h := (parameterDerivativeHs g (n + 1)).le_opNorm
            (ccTensorToHs g 0 (((n + 1 : ℕ) : ℝ) + 1) S)
          rw [parameterDerivativeHs_apply_ccTensorToHs] at h
          exact h
        have hd (W : SmoothCcTensor g 0 0) :
            ‖ccTensorToHs g 0 ((n : ℝ) + 1) (parameterDerivativeCcTensor g W)‖ ≤
              D * ‖ccTensorToHs g 0 ((n : ℝ) + 1 + 1) W‖ := by
          simpa only [hnorm (show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by norm_num),
            hnorm (show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 1 + 1 by norm_num)] using hd' W
        obtain ⟨P, hP, hp'⟩ := scalar_product_sub_hs_bound g (n + 1) (by simp)
        have hp (A B D T : SmoothCcTensor g 0 0) :
            ‖ccTensorToHs g 0 ((n : ℝ) + 1)
              (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp g 0 0 0 A B - DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp g 0 0 0 D T)‖ ≤
              P * (‖ccTensorToHs g 0 ((n : ℝ) + 1) A‖ *
                ‖ccTensorToHs g 0 ((n : ℝ) + 1) (B - T)‖ +
                ‖ccTensorToHs g 0 ((n : ℝ) + 1) (A - D)‖ *
                ‖ccTensorToHs g 0 ((n : ℝ) + 1) T‖) := by
          simpa only [hnorm (show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by norm_num)] using hp' A B D T
        obtain ⟨H, hH, hh'⟩ := exists_norm_ccTensorToHs_add_two_le_add_parameterDerivative g n
        have hh (W : SmoothCcTensor g 0 0) :
            ‖ccTensorToHs g 0 ((n : ℝ) + 1 + 1) W‖ ≤
              H * (‖ccTensorToHs g 0 (n : ℝ) W‖ +
                ‖ccTensorToHs g 0 ((n : ℝ) + 1) (parameterDerivativeCcTensor g W)‖) := by
          rw [hnorm (show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring)]
          exact hh' W
        let Q := P * (A₀ * D + B₀ * D * R)
        have hQ : 0 ≤ Q := by positivity
        refine ⟨H * (V + Q), by positivity, ?_⟩
        intro u v hu hv hnu hnv
        let L₁ := ccToHsLin g 0 ((n : ℝ) + 1)
        let L₂ := ccToHsLin g 0 ((n : ℝ) + 1 + 1)
        let d := ∑ i, ‖L₂ (u i - v i)‖
        have hd₀ : 0 ≤ d := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
        have hlo (w : ι → SmoothCcTensor g 0 0) :
            (∑ i, ‖ccTensorToHs g 0 ((n : ℝ) + 1) (w i)‖) ≤
              ∑ i, ‖L₂ (w i)‖ :=
          Finset.sum_le_sum (fun _ _ => ccToHs_norm_mono g 0 (by linarith) _)
        let Pu := SmoothCcTensor.scalarCompOn u F hF (fun x => hKU (hu x))
        let Pv := SmoothCcTensor.scalarCompOn v F hF (fun x => hKU (hv x))
        let Gu (i : ι) := SmoothCcTensor.scalarCompOn u (G i) (hG i) (fun x => hKU (hu x))
        let Gv (i : ι) := SmoothCcTensor.scalarCompOn v (G i) (hG i) (fun x => hKU (hv x))
        have habs (i : ι) : ‖L₁ (Gu i)‖ ≤ A₀ :=
          (ha i u hu ((hlo u).trans hnu)).trans (hAi i)
        have hdiff (i : ι) : ‖L₁ (Gu i - Gv i)‖ ≤ B₀ * d :=
          (hb i u v hu hv ((hlo u).trans hnu) ((hlo v).trans hnv)).trans
            (mul_le_mul (hBi i) (hlo (fun j => u j - v j))
              (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hB₀)
        have hprod (i : ι) :
            ‖L₁ (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp g 0 0 0 (Gu i) (parameterDerivativeCcTensor g (u i)) -
              DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp g 0 0 0 (Gv i) (parameterDerivativeCcTensor g (v i)))‖ ≤
              P * (A₀ * (D * ‖L₂ (u i - v i)‖) +
                (B₀ * d) * (D * ‖L₂ (v i)‖)) := by
          have h := hp (Gu i) (parameterDerivativeCcTensor g (u i))
            (Gv i) (parameterDerivativeCcTensor g (v i))
          rw [← parameterDerivativeCcTensor_sub] at h
          exact h.trans (mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul (habs i) (hd (u i - v i)) (norm_nonneg _) hA₀)
            (mul_le_mul (hdiff i) (hd (v i)) (norm_nonneg _) (mul_nonneg hB₀ hd₀))) hP)
        have hder : ‖L₁ (parameterDerivativeCcTensor g (Pu - Pv))‖ ≤ Q * d := by
          have heq : parameterDerivativeCcTensor g (Pu - Pv) =
              ∑ i, (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp g 0 0 0 (Gu i) (parameterDerivativeCcTensor g (u i)) -
                DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp g 0 0 0 (Gv i) (parameterDerivativeCcTensor g (v i))) := by
            rw [parameterDerivativeCcTensor_sub]
            dsimp only [Pu, Pv]
            rw [parameterDerivativeCcTensor_scalarCompOn g u F hF hU,
              parameterDerivativeCcTensor_scalarCompOn g v F hF hU]
            exact (Finset.sum_sub_distrib _ _).symm
          rw [heq, map_sum]
          calc
            _ ≤ ∑ i, ‖L₁ (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp g 0 0 0 (Gu i) (parameterDerivativeCcTensor g (u i)) -
                DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp g 0 0 0 (Gv i) (parameterDerivativeCcTensor g (v i)))‖ :=
              norm_sum_le _ _
            _ ≤ ∑ i, P * (A₀ * (D * ‖L₂ (u i - v i)‖) +
                (B₀ * d) * (D * ‖L₂ (v i)‖)) := Finset.sum_le_sum (fun i _ => hprod i)
            _ = P * (A₀ * (D * d) + (B₀ * d) * (D * ∑ i, ‖L₂ (v i)‖)) := by
              simp only [mul_add, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
              rfl
            _ ≤ P * (A₀ * (D * d) + (B₀ * d) * (D * R)) :=
              mul_le_mul_of_nonneg_left (add_le_add le_rfl
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnv hD)
                  (mul_nonneg hB₀ hd₀))) hP
            _ = Q * d := by dsimp only [Q]; ring
        have hval : ‖ccTensorToHs g 0 (n : ℝ) (Pu - Pv)‖ ≤ V * d :=
          (ccToHs_norm_mono g 0 (by linarith) _).trans
            ((hvb u v hu hv ((hlo u).trans hnu) ((hlo v).trans hnv)).trans
              (mul_le_mul_of_nonneg_left (hlo (fun j => u j - v j)) hV))
        calc
          _ ≤ H * (‖ccTensorToHs g 0 (n : ℝ) (Pu - Pv)‖ +
              ‖ccTensorToHs g 0 ((n : ℝ) + 1) (parameterDerivativeCcTensor g (Pu - Pv))‖) := hh _
          _ ≤ H * (V * d + Q * d) := mul_le_mul_of_nonneg_left (add_le_add hval hder) hH
          _ = _ := by change H * (V * d + Q * d) = H * (V + Q) * d; ring

private theorem exists_norm_ccTensorToHs_scalarCompOn_sub_le_on_ball
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (F : (ι → ℝ) → ℝ) {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (c0 : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((k : ℝ) + 1))) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S T : ι → SmoothCcTensor g 0 0)
      (hS : ∀ x, (fun i => TensorRSField.scalar0 (S i).toSection x) ∈ K)
      (hT : ∀ x, (fun i => TensorRSField.scalar0 (T i).toSection x) ∈ K)
      (_hbS : WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((k : ℝ) + 1) (S i)) ∈ Metric.ball c0 r)
      (_hbT : WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((k : ℝ) + 1) (T i)) ∈ Metric.ball c0 r),
      ‖ccTensorToHs g 0 ((k : ℝ) + 1)
        (SmoothCcTensor.scalarCompOn S F hF (fun x => hKU (hS x)) -
          SmoothCcTensor.scalarCompOn T F hF (fun x => hKU (hT x)))‖ ≤
        C * ‖WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((k : ℝ) + 1) (S i)) -
          WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((k : ℝ) + 1) (T i))‖ := by
  let n : ℝ := Fintype.card ι
  let R := max 0 (‖c0‖ + r)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨C, hC, hbound⟩ := exists_norm_comp_sub_le g k F hF hU hK hKU (n * R)
  refine ⟨C * n, mul_nonneg hC hn, ?_⟩
  intro S T hS hT _hbS _hbT
  let eS := WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((k : ℝ) + 1) (S i))
  let eT := WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((k : ℝ) + 1) (T i))
  have hsum (W : ι → SmoothCcTensor g 0 0)
      (hW : WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((k : ℝ) + 1) (W i)) ∈ Metric.ball c0 r) :
      (∑ i, ‖ccTensorToHs g 0 ((k : ℝ) + 1) (W i)‖) ≤ n * R := by
    have hw : ‖WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((k : ℝ) + 1) (W i))‖ ≤ R :=
      (norm_lt_of_mem_ball hW).le.trans (le_max_right _ _)
    calc
      _ ≤ ∑ _i : ι, R := Finset.sum_le_sum
        (fun i _ => (PiLp.norm_apply_le _ i).trans hw)
      _ = _ := by simp [n]
  have hd : (∑ i, ‖ccTensorToHs g 0 ((k : ℝ) + 1) (S i - T i)‖) ≤ n * ‖eS - eT‖ := by
    calc
      _ ≤ ∑ _i : ι, ‖eS - eT‖ := by
        apply Finset.sum_le_sum
        intro i _
        change ‖ccToHsLin g 0 ((k : ℝ) + 1) (S i - T i)‖ ≤ _
        rw [map_sub]
        exact PiLp.norm_apply_le (eS - eT) i
      _ = _ := by simp [n]
  exact (hbound S T hS hT (hsum S _hbS) (hsum T _hbT)).trans
    ((mul_le_mul_of_nonneg_left hd hC).trans_eq (mul_assoc _ _ _).symm)

theorem exists_continuous_nemytskii
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (F : (ι → ℝ) → ℝ) {U : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    ∃ N : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((k : ℝ) + 1)) →
        Tensor.SobolevScale.TensorHs g 0 0 ((k : ℝ) + 1),
      ContinuousOn N {u | range (scalarH1PiToContinuous g (P u)) ⊆ U} ∧
      (∀ u, range (scalarH1PiToContinuous g (P u)) ⊆ U →
        ∀ x, scalarH1ToContinuous g (J (N u)) x =
          F (scalarH1PiToContinuous g (P u) x)) ∧
      (∀ u, range (scalarH1PiToContinuous g (P u)) ⊆ U →
        ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0,
          (∀ v ∈ Metric.ball u r, range (scalarH1PiToContinuous g (P v)) ⊆ U) ∧
          LipschitzOnWith C N (Metric.ball u r)) ∧
      ∀ (S : ι → SmoothCcTensor g 0 0)
        (hSU : ∀ x, (fun i => TensorRSField.scalar0 (S i).toSection x) ∈ U),
        N (WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((k : ℝ) + 1) (S i))) =
          ccTensorToHs g 0 ((k : ℝ) + 1) (SmoothCcTensor.scalarCompOn S F hF hSU) := by
  classical
  let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1)
  let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
  let A := (scalarH1PiToContinuous g).comp P
  let B := (scalarH1ToContinuous g).comp J
  let e : (ι → SmoothCcTensor g 0 0) → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((k : ℝ) + 1)) :=
    fun S => WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((k : ℝ) + 1) (S i))
  have ha (S : ι → SmoothCcTensor g 0 0) (x : AddCircle (1 : ℝ)) :
      A (e S) x = fun i => TensorRSField.scalar0 (S i).toSection x := by
    ext i
    change scalarH1ToContinuous g
      (tensorHsInclusion (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1)
        (ccTensorToHs g 0 ((k : ℝ) + 1) (S i))) x = _
    rw [tensorHsInclusion_ccTensorToHs, scalarH1ToContinuous_apply_ccTensorToHs]
  have hb (S : SmoothCcTensor g 0 0) (x : AddCircle (1 : ℝ)) :
      B (ccTensorToHs g 0 ((k : ℝ) + 1) S) x = TensorRSField.scalar0 S.toSection x := by
    change scalarH1ToContinuous g
      (tensorHsInclusion (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1)
        (ccTensorToHs g 0 ((k : ℝ) + 1) S)) x = _
    rw [tensorHsInclusion_ccTensorToHs, scalarH1ToContinuous_apply_ccTensorToHs]
  have hBinj : Function.Injective B := by
    intro S T hST
    apply Tensor.SobolevScale.Embedding.tensorHsInclusion_injective (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1)
    apply scalarH1ToContinuous_injective g
    exact hST
  let comp (S : ι → SmoothCcTensor g 0 0) : Tensor.SobolevScale.TensorHs g 0 0 ((k : ℝ) + 1) :=
    if h : range (A (e S)) ⊆ U then
      ccTensorToHs g 0 ((k : ℝ) + 1) (SmoothCcTensor.scalarCompOn S F hF
        (fun x => by
          rw [← ha S x]
          exact h (mem_range_self x)))
    else 0
  have hcomp (S : ι → SmoothCcTensor g 0 0) (hS : range (A (e S)) ⊆ U) :
      comp S = ccTensorToHs g 0 ((k : ℝ) + 1) (SmoothCcTensor.scalarCompOn S F hF
        (fun x => by
          rw [← ha S x]
          exact hS (mem_range_self x))) := by
    dsimp only [comp]
    rw [dite_eq_left hS]
  have hbound : ∀ (K : Set (ι → ℝ)) (c0 : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((k : ℝ) + 1)))
      (r : ℝ), IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧ ∀ S T,
      (∀ x, A (e S) x ∈ K) → (∀ x, A (e T) x ∈ K) →
      e S ∈ Metric.ball c0 r → e T ∈ Metric.ball c0 r →
      dist (comp S) (comp T) ≤ C * dist (e S) (e T) := by
    intro K c0 r hK hKU
    obtain ⟨C, hC, hCbound⟩ :=
      exists_norm_ccTensorToHs_scalarCompOn_sub_le_on_ball g k F hF hU hK hKU c0 r
    refine ⟨C, hC, ?_⟩
    intro S T hS hT hbS hbT
    have hS' : ∀ x, (fun i => TensorRSField.scalar0 (S i).toSection x) ∈ K := by
      intro x
      rw [← ha S x]
      exact hS x
    have hT' : ∀ x, (fun i => TensorRSField.scalar0 (T i).toSection x) ∈ K := by
      intro x
      rw [← ha T x]
      exact hT x
    rw [hcomp S (fun y hy => by
        obtain ⟨x, hx⟩ := hy
        rw [← hx, ha S x]
        exact hKU (hS' x)),
      hcomp T (fun y hy => by
        obtain ⟨x, hx⟩ := hy
        rw [← hx, ha T x]
        exact hKU (hT' x))]
    rw [dist_eq_norm, dist_eq_norm]
    simp only [← ccToHsLin_apply]
    rw [← (ccToHsLin g 0 ((k : ℝ) + 1)).map_sub]
    exact hCbound S T hS' hT' hbS hbT
  have hagree : ∀ S : ι → SmoothCcTensor g 0 0,
      (∀ x, A (e S) x ∈ U) →
      ∀ x, B (comp S) x = F (A (e S) x) := by
    intro S hS x
    have hS' : ∀ x, (fun i => TensorRSField.scalar0 (S i).toSection x) ∈ U := by
      intro x
      rw [← ha S x]
      exact hS x
    have hrange : range (A (e S)) ⊆ U := by
      rintro y ⟨x, rfl⟩
      exact hS x
    rw [hcomp S hrange, hb, SmoothCcTensor.scalar0_scalarCompOn, ha S x]
  obtain ⟨N, hNcont, hNeval, hNlip, hNcore⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_continuous_nemytskii
      e (denseRange_ccTensorToHs_piLp g 0 (by positivity) 2)
      A A.continuous B B.continuous hBinj F hF.continuousOn hU comp hbound hagree
  refine ⟨N, hNcont, hNeval, hNlip, ?_⟩
  intro S hSU
  have hrange : range (A (e S)) ⊆ U := by
    rintro y ⟨x, rfl⟩
    rw [ha S x]
    exact hSU x
  rw [hNcore S hrange, hcomp S hrange]

end AddCircle
