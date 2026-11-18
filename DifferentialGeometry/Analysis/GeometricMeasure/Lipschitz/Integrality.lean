/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Basic
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.FormsDuality
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.LocalEquality
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.BesicovitchFedererProjection
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.CoareaPieces

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz

open Currents
open CurrentOn
open AreaFormula Rectifiable

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

private theorem simple_nvector_unit_facts :
    ((∀ (P n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin P)),
        ‖simpleNVector v‖ ^ 2 = (Matrix.of fun i j => inner ℝ (v i) (v j)).det) ∧
      ∀ (P n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → EuclideanSpace ℝ (Fin P)),
        simpleNVector (fun i => ∑ j, B i j • τ j) = B.det • simpleNVector τ) →
    (∀ (Q n : ℕ) (σ : Fin n → EuclideanSpace ℝ (Fin Q)), Orthonormal ℝ σ → ‖simpleNVector σ‖ = 1) ∧
      ∀ (Q n : ℕ) (σ σ' : Fin n → EuclideanSpace ℝ (Fin Q)), Orthonormal ℝ σ → Orthonormal ℝ σ' →
        Submodule.span ℝ (range σ) = Submodule.span ℝ (range σ') →
          simpleNVector σ' = simpleNVector σ ∨ simpleNVector σ' = -simpleNVector σ := by
  rintro ⟨hgram, hdet⟩
  have hunit : ∀ (Q n : ℕ) (σ : Fin n → EuclideanSpace ℝ (Fin Q)), Orthonormal ℝ σ → ‖simpleNVector σ‖ = 1 := by
    intro Q n σ hσ
    have hG : (Matrix.of fun i j => inner ℝ (σ i) (σ j)) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      simp [Matrix.one_apply, orthonormal_iff_ite.mp hσ i j]
    have h := hgram Q n σ
    rw [hG, Matrix.det_one] at h
    exact (pow_eq_one_iff_of_nonneg (ContinuousLinearMap.opNorm_nonneg _) two_ne_zero).mp h
  refine ⟨hunit, fun Q n σ σ' hσ hσ' hspan => ?_⟩
  have hnorm_smul : ∀ (c : ℝ) (w : NVector (EuclideanSpace ℝ (Fin Q)) n), ‖c • w‖ = |c| * ‖w‖ := by
    intro c w
    apply le_antisymm
    · simpa [Real.norm_eq_abs] using ContinuousLinearMap.opNorm_smul_le c w
    · rcases eq_or_ne c 0 with rfl | hc
      · rw [abs_zero, zero_mul]
        exact ContinuousLinearMap.opNorm_nonneg _
      · have h := ContinuousLinearMap.opNorm_smul_le c⁻¹ (c • w)
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv, Real.norm_eq_abs] at h
        exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp h
  have hmem : ∀ i, σ' i ∈ Submodule.span ℝ (range σ) := fun i => by
    rw [hspan]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose B hB using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hmem i)
  have hexp : (fun i => ∑ j, B i j • σ j) = σ' := funext hB
  have key : simpleNVector σ' = Matrix.det B • simpleNVector σ := by
    rw [← hexp]
    exact hdet Q n B σ
  have habs : |Matrix.det B| = 1 :=
    calc |Matrix.det B| = |Matrix.det B| * ‖simpleNVector σ‖ := by rw [hunit Q n σ hσ, mul_one]
      _ = ‖simpleNVector σ'‖ := by rw [key, hnorm_smul]
      _ = 1 := hunit Q n σ' hσ'
  rcases (abs_eq zero_le_one).mp habs with h | h
  · left
    rw [key, h, one_smul]
  · right
    rw [key, h]
    exact neg_one_smul ℝ (simpleNVector σ)

private theorem induced_orientation :
    ((∀ (P n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin P)), ‖simpleNVector v‖ ^ 2 =
        (Matrix.of fun i j => inner ℝ (v i) (v j)).det) ∧
      ∀ (P n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → EuclideanSpace ℝ (Fin P)),
        simpleNVector (fun i => ∑ j, B i j • τ j) = B.det • simpleNVector τ) →
    ∀ (P Q n : ℕ) (τ : Fin n → EuclideanSpace ℝ (Fin P)) (A : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q)) (w : NVector (EuclideanSpace ℝ (Fin P)) n),
      Orthonormal ℝ τ → (w = simpleNVector τ ∨ w = -simpleNVector τ) →
      nVectorPushforward n A w ≠ 0 →
      LinearIndependent ℝ (fun i => A (τ i)) ∧ ∃ σ : Fin n → EuclideanSpace ℝ (Fin Q), Orthonormal ℝ σ ∧
        Submodule.span ℝ (range σ) = Submodule.span ℝ (range (fun i => A (τ i))) ∧
        (nVectorPushforward n A w = ‖nVectorPushforward n A w‖ • simpleNVector σ ∨
          nVectorPushforward n A w = -(‖nVectorPushforward n A w‖ • simpleNVector σ)) := by
  intro hsna P Q n τ A w _hτ hw hne
  have hnorm_smul : ∀ (c : ℝ) (s : NVector (EuclideanSpace ℝ (Fin Q)) n), ‖c • s‖ = |c| * ‖s‖ := by
    intro c s
    apply le_antisymm
    · simpa [Real.norm_eq_abs] using ContinuousLinearMap.opNorm_smul_le c s
    · rcases eq_or_ne c 0 with rfl | hc
      · simp only [abs_zero, zero_mul]
        exact ContinuousLinearMap.opNorm_nonneg _
      · have h := ContinuousLinearMap.opNorm_smul_le c⁻¹ (c • s)
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv, Real.norm_eq_abs] at h
        have hc' : 0 < |c| := abs_pos.mpr hc
        calc |c| * ‖s‖ ≤ |c| * (|c|⁻¹ * ‖c • s‖) := by gcongr
          _ = ‖c • s‖ := by rw [← mul_assoc, mul_inv_cancel₀ hc'.ne', one_mul]
  set v : Fin n → EuclideanSpace ℝ (Fin Q) := fun i => A (τ i)
  have hsimple : nVectorPushforward n A (simpleNVector τ) = simpleNVector v :=
    nVectorPushforward_simple A τ
  obtain ⟨ε, hpush⟩ : ∃ ε : ℝ, nVectorPushforward n A w = ε • simpleNVector v := by
    rcases hw with rfl | rfl
    · exact ⟨1, by rw [hsimple, one_smul]⟩
    · refine ⟨-1, ?_⟩
      ext α
      change -(α (fun i => A (τ i))) = (-1 : ℝ) * α (fun i => A (τ i))
      ring
  have hli : LinearIndependent ℝ v := by
    by_contra h
    apply hne
    have h0 : simpleNVector v = 0 := by
      ext α
      simp only [simpleNVector_apply]
      exact α.toAlternatingMap.map_linearDependent v h
    rw [hpush, h0, smul_zero]
  refine ⟨hli, ?_⟩
  set σ := InnerProductSpace.gramSchmidtNormed ℝ v
  have hσ : Orthonormal ℝ σ := InnerProductSpace.gramSchmidtNormed_orthonormal hli
  have hspan : Submodule.span ℝ (range σ) = Submodule.span ℝ (range v) :=
    (InnerProductSpace.span_gramSchmidtNormed_range v).trans
      (InnerProductSpace.span_gramSchmidt ℝ v)
  refine ⟨σ, hσ, hspan, ?_⟩
  have hmem : ∀ i, v i ∈ Submodule.span ℝ (range σ) := by
    intro i
    rw [hspan]
    exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin n) (Fin n) ℝ, ∀ i, ∑ j, B i j • σ j = v i := by
    choose B hB using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hmem i)
    exact ⟨B, hB⟩
  have hdet := hsna.2 Q n B σ
  rw [show (fun i => ∑ j, B i j • σ j) = v from funext hB] at hdet
  have hpush' : nVectorPushforward n A w = (ε * B.det) • simpleNVector σ := by
    rw [hpush, hdet, smul_smul]
  have hnorm : ‖nVectorPushforward n A w‖ = |ε * B.det| := by
    rw [hpush', hnorm_smul, (simple_nvector_unit_facts hsna).1 Q n σ hσ, mul_one]
  rcases le_or_gt 0 (ε * B.det) with h | h
  · left
    rw [hnorm, abs_of_nonneg h]
    exact hpush'
  · right
    rw [hnorm, abs_of_neg h, hpush']
    ext α
    change (ε * B.det) * simpleNVector σ α = -(-(ε * B.det) * simpleNVector σ α)
    ring

private theorem jacobian_local_bound :
    ∀ (P Q n : ℕ) (U M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n)
      (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (L : EuclideanSpace ℝ (Fin P) → (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q))), IsOpen U →
      IsRectifiableTriple U n M θ ξ → LocallyLipschitzOn U f →
      (∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), ∀ Tx : Submodule ℝ (EuclideanSpace ℝ (Fin P)),
        HasWeightedApproximateTangentSpaceAt n M θ x Tx →
          ∀ v ∈ Tx, HasDerivAt (fun t : ℝ => f (x + t • v)) (L x v) 0) →
      ∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → ∃ C : ℝ,
        ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), x ∈ K →
          ‖nVectorPushforward n (L x) (ξ x)‖ ≤ C := by
  intro P Q n U M θ ξ f L hU htri hf hderiv K hK hKU
  obtain ⟨K', hK'c, hKK', hK'U⟩ := exists_compact_between hK hU hKU
  obtain ⟨Λ, hΛ⟩ := (hf.mono hK'U).exists_lipschitzOnWith_of_compact hK'c
  refine ⟨(Λ : ℝ) ^ n, ?_⟩
  filter_upwards [htri.orients, hderiv] with x hor hdx hxK
  obtain ⟨τ, hτ, htan, hξ⟩ := hor
  have hbound : ∀ i, ‖L x (τ i)‖ ≤ Λ := by
    intro i
    have hd := hdx _ htan (τ i) (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x (hKK' hxK)
    have hg : LipschitzOnWith 1 (fun t : ℝ => x + t • τ i) (Metric.ball 0 ρ) := by
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro s t
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hτ.1 i,
        mul_one, NNReal.coe_one, one_mul]
    have hmaps : MapsTo (fun t : ℝ => x + t • τ i) (Metric.ball 0 ρ) K' := by
      intro t ht
      apply interior_subset
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hτ.1 i, mul_one]
      simpa using ht
    have hlip : LipschitzOnWith Λ (fun t : ℝ => f (x + t • τ i)) (Metric.ball 0 ρ) := by
      have := hΛ.comp hg hmaps
      rwa [mul_one] at this
    exact hd.le_of_lipschitzOn (Metric.ball_mem_nhds 0 hρ) hlip
  have hpush : ‖nVectorPushforward n (L x) (ξ x)‖ = ‖simpleNVector (fun i => L x (τ i))‖ := by
    rcases hξ with h | h
    · rw [h, nVectorPushforward_simple]; rfl
    · rw [h]
      have : nVectorPushforward n (L x) (-simpleNVector τ) =
          -simpleNVector (fun i => L x (τ i)) := by
        ext α; rfl
      rw [this]
      exact norm_neg (simpleNVector (fun i => L x (τ i)))
  rw [hpush]
  calc ‖simpleNVector (fun i => L x (τ i))‖ ≤ ∏ i, ‖L x (τ i)‖ :=
        LinearMap.mkContinuous_norm_le _ (Finset.prod_nonneg fun i _ => norm_nonneg _) _
    _ ≤ ∏ _i : Fin n, (Λ : ℝ) := by
        gcongr with i
        exact hbound i
    _ = (Λ : ℝ) ^ n := by simp

private theorem pushforward_density_aestronglyMeasurable : ∀ (P Q n : ℕ) (U M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n) (L : EuclideanSpace ℝ (Fin P) → (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q))), IsOpen U → IsRectifiableTriple U n M θ ξ → AEStronglyMeasurable L ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) → AEMeasurable θ ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) ∧ AEStronglyMeasurable (fun x => nVectorPushforward n (L x) (ξ x)) ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) := by
  intro P Q n U M θ ξ L hU hT hL
  constructor
  · have hloc : LocallyIntegrableOn θ M (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := by
      intro x hx
      obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU (hT.subset hx)
      exact ⟨M ∩ K, inter_mem_nhdsWithin M (mem_interior_iff_mem_nhds.mp hxK),
        hT.integrableOn K hK hKU⟩
    exact hloc.aestronglyMeasurable.aemeasurable
  · have hΦ : Continuous fun p : (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q)) × NVector (EuclideanSpace ℝ (Fin P)) n =>
        nVectorPushforward n p.1 p.2 :=
      continuous_snd.clm_comp
        (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp continuous_fst)
    exact hΦ.comp_aestronglyMeasurable (hL.prodMk hT.aestronglyMeasurable)

private theorem signed_fibre_sum :
    ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
      (f : X → Y) (A : Set X) (J : X → ℝ≥0∞), AEMeasurable J (μ.restrict A) →
      (∀ h : X → ℝ≥0∞, AEMeasurable h (μ.restrict A) →
        AEMeasurable (fun y => ∑' x : {x : X // x ∈ A ∧ f x = y}, h x) ν ∧
          ∫⁻ x in A, h x * J x ∂μ = ∫⁻ y, ∑' x : {x : X // x ∈ A ∧ f x = y}, h x ∂ν) →
      ∀ g : X → ℝ, AEStronglyMeasurable g (μ.restrict A) → ∫⁻ x in A, ‖g x‖ₑ * J x ∂μ < ∞ →
        (∀ᵐ y ∂ν, Summable (fun x : {x : X // x ∈ A ∧ f x = y} => g x)) ∧
          Integrable (fun y => ∑' x : {x : X // x ∈ A ∧ f x = y}, g x) ν ∧
          ∫ x in A, g x * (J x).toReal ∂μ = ∫ y, ∑' x : {x : X // x ∈ A ∧ f x = y}, g x ∂ν := by
  intro X Y _ _ μ ν f A J hJ harea g hg hfin
  have hp_meas : AEMeasurable (fun x => ENNReal.ofReal (g x)) (μ.restrict A) :=
    hg.aemeasurable.ennreal_ofReal
  have hm_meas : AEMeasurable (fun x => ENNReal.ofReal (-g x)) (μ.restrict A) :=
    hg.aemeasurable.neg.ennreal_ofReal
  obtain ⟨hNp_meas, hNp_eq⟩ := harea _ hp_meas
  obtain ⟨hNm_meas, hNm_eq⟩ := harea _ hm_meas
  have hp_le : ∀ x, ENNReal.ofReal (g x) ≤ ‖g x‖ₑ := fun x => by
    rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hm_le : ∀ x, ENNReal.ofReal (-g x) ≤ ‖g x‖ₑ := fun x => by
    rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
  have hIp_lt : ∫⁻ x in A, ENNReal.ofReal (g x) * J x ∂μ < ∞ :=
    lt_of_le_of_lt (lintegral_mono fun x => mul_le_mul' (hp_le x) le_rfl) hfin
  have hIm_lt : ∫⁻ x in A, ENNReal.ofReal (-g x) * J x ∂μ < ∞ :=
    lt_of_le_of_lt (lintegral_mono fun x => mul_le_mul' (hm_le x) le_rfl) hfin
  have hNp_fin : ∫⁻ y, ∑' x : {x : X // x ∈ A ∧ f x = y}, ENNReal.ofReal (g x) ∂ν ≠ ∞ := by
    rw [← hNp_eq]; exact hIp_lt.ne
  have hNm_fin : ∫⁻ y, ∑' x : {x : X // x ∈ A ∧ f x = y}, ENNReal.ofReal (-g x) ∂ν ≠ ∞ := by
    rw [← hNm_eq]; exact hIm_lt.ne
  have hNp_ae : ∀ᵐ y ∂ν, ∑' x : {x : X // x ∈ A ∧ f x = y}, ENNReal.ofReal (g x) < ∞ :=
    ae_lt_top' hNp_meas hNp_fin
  have hNm_ae : ∀ᵐ y ∂ν, ∑' x : {x : X // x ∈ A ∧ f x = y}, ENNReal.ofReal (-g x) < ∞ :=
    ae_lt_top' hNm_meas hNm_fin
  have hg_eq : ∀ x, g x = (ENNReal.ofReal (g x)).toReal - (ENNReal.ofReal (-g x)).toReal :=
    fun x => by
      rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
      exact (max_zero_sub_max_neg_zero_eq_self (g x)).symm
  have hfib : ∀ y, ∑' x : {x : X // x ∈ A ∧ f x = y}, ENNReal.ofReal (g x) < ∞ →
      ∑' x : {x : X // x ∈ A ∧ f x = y}, ENNReal.ofReal (-g x) < ∞ →
      Summable (fun x : {x : X // x ∈ A ∧ f x = y} => g x) ∧
      ∑' x : {x : X // x ∈ A ∧ f x = y}, g x =
        (∑' x : {x : X // x ∈ A ∧ f x = y}, ENNReal.ofReal (g x)).toReal -
          (∑' x : {x : X // x ∈ A ∧ f x = y}, ENNReal.ofReal (-g x)).toReal := by
    intro y hy1 hy2
    have hs1 : Summable (fun x : {x : X // x ∈ A ∧ f x = y} => (ENNReal.ofReal (g x)).toReal) :=
      ENNReal.summable_toReal hy1.ne
    have hs2 : Summable
        (fun x : {x : X // x ∈ A ∧ f x = y} => (ENNReal.ofReal (-g x)).toReal) :=
      ENNReal.summable_toReal hy2.ne
    refine ⟨(hs1.sub hs2).congr (fun x => (hg_eq x).symm), ?_⟩
    rw [tsum_congr (fun x : {x : X // x ∈ A ∧ f x = y} => hg_eq x), hs1.tsum_sub hs2,
      ENNReal.tsum_toReal_eq (f := fun x : {x : X // x ∈ A ∧ f x = y} => ENNReal.ofReal (g x))
        (fun _ => ENNReal.ofReal_ne_top),
      ENNReal.tsum_toReal_eq (f := fun x : {x : X // x ∈ A ∧ f x = y} => ENNReal.ofReal (-g x))
        (fun _ => ENNReal.ofReal_ne_top)]
  have hae_eq : (fun y => ∑' x : {x : X // x ∈ A ∧ f x = y}, g x) =ᵐ[ν]
      fun y => (∑' x : {x : X // x ∈ A ∧ f x = y}, ENNReal.ofReal (g x)).toReal -
        (∑' x : {x : X // x ∈ A ∧ f x = y}, ENNReal.ofReal (-g x)).toReal := by
    filter_upwards [hNp_ae, hNm_ae] with y hy1 hy2
    exact (hfib y hy1 hy2).2
  have hintp : Integrable
      (fun y => (∑' x : {x : X // x ∈ A ∧ f x = y}, ENNReal.ofReal (g x)).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top hNp_meas hNp_fin
  have hintm : Integrable
      (fun y => (∑' x : {x : X // x ∈ A ∧ f x = y}, ENNReal.ofReal (-g x)).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top hNm_meas hNm_fin
  have hint : Integrable (fun y => ∑' x : {x : X // x ∈ A ∧ f x = y}, g x) ν :=
    (hintp.sub' hintm).congr hae_eq.symm
  refine ⟨?_, hint, ?_⟩
  · filter_upwards [hNp_ae, hNm_ae] with y hy1 hy2
    exact (hfib y hy1 hy2).1
  have htarget : ∫ y, ∑' x : {x : X // x ∈ A ∧ f x = y}, g x ∂ν =
      (∫⁻ x in A, ENNReal.ofReal (g x) * J x ∂μ).toReal -
        (∫⁻ x in A, ENNReal.ofReal (-g x) * J x ∂μ).toReal := by
    rw [integral_congr_ae hae_eq, integral_sub hintp hintm, integral_toReal hNp_meas hNp_ae,
      integral_toReal hNm_meas hNm_ae, ← hNp_eq, ← hNm_eq]
  have hgJ_meas : AEMeasurable (fun x => ‖g x‖ₑ * J x) (μ.restrict A) := hg.enorm.mul hJ
  have hgJ_fin : ∀ᵐ x ∂(μ.restrict A), ‖g x‖ₑ * J x < ∞ := ae_lt_top' hgJ_meas hfin.ne
  have hG_int : Integrable (fun x => g x * (J x).toReal) (μ.restrict A) := by
    refine ⟨hg.mul hJ.ennreal_toReal.aestronglyMeasurable, ?_⟩
    change ∫⁻ x, ‖g x * (J x).toReal‖ₑ ∂(μ.restrict A) < ∞
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hfin
    rw [enorm_mul, Real.enorm_eq_ofReal_abs ((J x).toReal), abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul' le_rfl ENNReal.ofReal_toReal_le
  have hg0 : ∀ᵐ x ∂(μ.restrict A), J x = ∞ → g x = 0 := by
    filter_upwards [hgJ_fin] with x hx hJx
    by_contra hne
    have h1 : ‖g x‖ₑ ≠ 0 := enorm_ne_zero.mpr hne
    rw [hJx, ENNReal.mul_top h1] at hx
    exact lt_irrefl _ hx
  have hpos : ∀ᵐ x ∂(μ.restrict A),
      ENNReal.ofReal (g x * (J x).toReal) = ENNReal.ofReal (g x) * J x := by
    filter_upwards [hg0] with x hx
    by_cases hJx : J x = ∞
    · simp [hx hJx]
    · rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hJx]
  have hneg : ∀ᵐ x ∂(μ.restrict A),
      ENNReal.ofReal (-(g x * (J x).toReal)) = ENNReal.ofReal (-g x) * J x := by
    filter_upwards [hg0] with x hx
    by_cases hJx : J x = ∞
    · simp [hx hJx]
    · rw [← neg_mul, ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hJx]
  have hsource : ∫ x in A, g x * (J x).toReal ∂μ =
      (∫⁻ x in A, ENNReal.ofReal (g x) * J x ∂μ).toReal -
        (∫⁻ x in A, ENNReal.ofReal (-g x) * J x ∂μ).toReal := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hG_int, lintegral_congr_ae hpos,
      lintegral_congr_ae hneg]
  rw [hsource, htarget]

private theorem covector_finiteDimensional :
    ∀ (Q n : ℕ), FiniteDimensional ℝ (Covector (EuclideanSpace ℝ (Fin Q)) n) := by
  intro Q n
  classical
  let e : Fin Q → EuclideanSpace ℝ (Fin Q) := fun j => EuclideanSpace.single j 1
  let F : Covector (EuclideanSpace ℝ (Fin Q)) n →ₗ[ℝ] ((Fin n → Fin Q) → ℝ) :=
    { toFun := fun α r => α (fun i => e (r i))
      map_add' := by intro a b; ext r; simp
      map_smul' := by intro c a; ext r; simp }
  refine Module.Finite.of_injective F ?_
  intro a b hab
  ext v
  have hv : v = fun i => ∑ j, v i j • e j := by
    funext i
    exact ((EuclideanSpace.basisFun (Fin Q) ℝ).sum_repr (v i)).symm.trans (by simp [e])
  have key : ∀ c : Covector (EuclideanSpace ℝ (Fin Q)) n, c (fun i => ∑ j, v i j • e j) =
      ∑ r : Fin n → Fin Q, c (fun i => v i (r i) • e (r i)) :=
    fun c => c.toMultilinearMap.map_sum (fun i j => v i j • e j)
  rw [hv, key a, key b]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 := congrFun hab r
  simp only [F, LinearMap.coe_mk, AddHom.coe_mk] at h1
  rw [a.map_smul_univ, b.map_smul_univ, h1]

private theorem chart_image_rectifiable :
    ∀ (Q n : ℕ) (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q)) (O : Set (EuclideanSpace ℝ (Fin n))), IsOpen O → ContDiffOn ℝ 1 G O →
      CountablyRectifiable n (G '' O) := by
  intro Q n G O hO hG
  have : LocallyCompactSpace O := hO.locallyCompactSpace
  obtain ⟨K, hKc, hKcover⟩ := SigmaCompactSpace.exists_compact_covering (X := O)
  set C : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j => ((↑) : O → EuclideanSpace ℝ (Fin n)) '' K j
  have hCc : ∀ j, IsCompact (C j) := fun j => (hKc j).image continuous_subtype_val
  have hCO : ∀ j, C j ⊆ O := by
    rintro j _ ⟨y, -, rfl⟩
    exact y.2
  have hLip : ∀ j, ∃ L : ℝ≥0, LipschitzOnWith L G (C j) := by
    intro j
    apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (hCc j)
    intro x hx
    obtain ⟨L, t, ht, hGt⟩ := (hG.contDiffAt (hO.mem_nhds (hCO j hx))).exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hGt⟩
  choose L hL using hLip
  choose g hgLip hgEq using fun j => (hL j).extend_finite_dimension
  refine (DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.countablyRectifiable_iUnion (fun j => range (g j))
    fun j => DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.countablyRectifiable_range (hgLip j)).mono ?_
  rintro y ⟨x, hxO, rfl⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hKcover.symm ▸ mem_univ (⟨x, hxO⟩ : O))
  exact mem_iUnion.mpr ⟨j, x, (hgEq j ⟨⟨x, hxO⟩, hj, rfl⟩).symm⟩

private theorem source_charts : ((∀ (P n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin P)), ‖simpleNVector v‖ ^ 2 = (Matrix.of fun i j => inner ℝ (v i) (v j)).det) ∧ ∀ (P n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → EuclideanSpace ℝ (Fin P)), simpleNVector (fun i => ∑ j, B i j • τ j) = B.det • simpleNVector τ) → (∀ (P n : ℕ) (M : Set (EuclideanSpace ℝ (Fin P))), CountablyRectifiable n M → ∃ (Φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)) (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))), (∀ j, IsOpen (Ω j)) ∧ (∀ j, ContDiff ℝ 1 (Φ j)) ∧ (∀ j, ∃ K : ℝ≥0, LipschitzOnWith K (Φ j) (Ω j)) ∧ (∀ j, ∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω j, ∀ w' ∈ Ω j, c * ‖w - w'‖ ≤ ‖Φ j w - Φ j w'‖) ∧ (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (M \ ⋃ j, Φ j '' Ω j) = 0) → (∀ (P Q n : ℕ) (U M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (L : EuclideanSpace ℝ (Fin P) → (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q))) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)) (Ω : Set (EuclideanSpace ℝ (Fin n))), IsOpen U → IsRectifiableTriple U n M θ ξ → LocallyLipschitzOn U f → (∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), ∀ Tx : Submodule ℝ (EuclideanSpace ℝ (Fin P)), HasWeightedApproximateTangentSpaceAt n M θ x Tx → ∀ v ∈ Tx, HasDerivAt (fun t : ℝ => f (x + t • v)) (L x v) 0) → IsOpen Ω → ContDiff ℝ 1 Φ → (∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → ∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Ω ∩ Φ ⁻¹' M)), HasWeightedApproximateTangentSpaceAt n M θ (Φ w) (LinearMap.range (fderiv ℝ Φ w).toLinearMap) ∧ HasFDerivAt (f ∘ Φ) ((L (Φ w)).comp (fderiv ℝ Φ w)) w) → (∀ (n Q : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q)), IsOpen Ω → LocallyLipschitzOn Ω u → ∃ (G : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q)) (O E : ℕ → Set (EuclideanSpace ℝ (Fin n))), (∀ k, IsOpen (O k)) ∧ (∀ k, ContDiff ℝ 1 (G k)) ∧ (∀ k, ∃ c : ℝ, 0 < c ∧ ∀ w ∈ O k, ∀ w' ∈ O k, c * ‖w - w'‖ ≤ ‖G k w - G k w'‖) ∧ (∀ k, MeasurableSet (E k)) ∧ (∀ k, E k ⊆ O k ∩ Ω) ∧ Pairwise (Function.onFun Disjoint E) ∧ (∀ k, ∀ w ∈ E k, u w = G k w ∧ HasFDerivAt u (fderiv ℝ (G k) w) w) ∧ ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), w ∈ Ω → (∃ D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Q), HasFDerivAt u D w ∧ Function.Injective D) → w ∈ ⋃ k, E k) → ∀ (P Q n : ℕ) (U M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (L : EuclideanSpace ℝ (Fin P) → (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q))), IsOpen U → IsRectifiableTriple U n M θ ξ → LocallyLipschitzOn U f → (∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), ∀ Tx : Submodule ℝ (EuclideanSpace ℝ (Fin P)), HasWeightedApproximateTangentSpaceAt n M θ x Tx → ∀ v ∈ Tx, HasDerivAt (fun t : ℝ => f (x + t • v)) (L x v) 0) → ∃ (G : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q)) (O : ℕ → Set (EuclideanSpace ℝ (Fin n))), (∀ k, IsOpen (O k)) ∧ (∀ k, ContDiff ℝ 1 (G k)) ∧ (∀ k, ∃ c : ℝ, 0 < c ∧ ∀ w ∈ O k, ∀ w' ∈ O k, c * ‖w - w'‖ ≤ ‖G k w - G k w'‖) ∧ ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), nVectorPushforward n (L x) (ξ x) ≠ 0 → ∃ k, ∃ w ∈ O k, G k w = f x ∧ ∃ σ : Fin n → EuclideanSpace ℝ (Fin Q), Orthonormal ℝ σ ∧ Submodule.span ℝ (range σ) = LinearMap.range (fderiv ℝ (G k) w).toLinearMap ∧ (nVectorPushforward n (L x) (ξ x) = ‖nVectorPushforward n (L x) (ξ x)‖ • simpleNVector σ ∨ nVectorPushforward n (L x) (ξ x) = -(‖nVectorPushforward n (L x) (ξ x)‖ • simpleNVector σ)) := by
  intro hsna CRC CCR LCIP P Q n U M θ ξ f L hU htri hf hderiv
  have hnull : ∀ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)) (Ω : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ), 0 < c →
      (∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → ∀ (Z : Set (EuclideanSpace ℝ (Fin P))),
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) Z = 0 → (volume : Measure (EuclideanSpace ℝ (Fin n))) (Ω ∩ Φ ⁻¹' Z) = 0 := by
    intro Φ Ω c hc hanti Z hZ
    classical
    have hinj : InjOn Φ Ω := by
      intro w hw w' hw' h
      have h1 := hanti w hw w' hw'
      rw [h, sub_self, norm_zero] at h1
      have h2 : ‖w - w'‖ ≤ 0 := by
        by_contra hcon
        linarith [mul_pos hc (not_le.mp hcon)]
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
    have hΨlip : LipschitzOnWith (Real.toNNReal c⁻¹) (Function.invFunOn Φ Ω) (Φ '' Ω) := by
      apply LipschitzOnWith.of_dist_le_mul
      rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
      rw [hinj.leftInvOn_invFunOn hw, hinj.leftInvOn_invFunOn hw', dist_eq_norm, dist_eq_norm,
        Real.coe_toNNReal _ (inv_nonneg.mpr hc.le), inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
      exact hanti w hw w' hw'
    have hsub : Ω ∩ Φ ⁻¹' Z ⊆ Function.invFunOn Φ Ω '' (Z ∩ Φ '' Ω) := by
      rintro w ⟨hw, hwZ⟩
      exact ⟨Φ w, ⟨hwZ, w, hw, rfl⟩, hinj.leftInvOn_invFunOn hw⟩
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    apply measure_mono_null hsub
    apply le_antisymm _ zero_le
    calc (μHE[n] : Measure (EuclideanSpace ℝ (Fin n))) (Function.invFunOn Φ Ω '' (Z ∩ Φ '' Ω))
        ≤ (Real.toNNReal c⁻¹ : ℝ≥0∞) ^ n * μHE[n] (Z ∩ Φ '' Ω) :=
          (hΨlip.mono inter_subset_right).euclideanHausdorffMeasure_image_le n
      _ = 0 := by rw [measure_mono_null inter_subset_left hZ, mul_zero]
  have hlinalg : ∀ (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin P)) (A : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q)) (τ : Fin n → EuclideanSpace ℝ (Fin P)),
      LinearMap.range D.toLinearMap = Submodule.span ℝ (range τ) →
      LinearIndependent ℝ (fun i => A (τ i)) →
      Function.Injective (A.comp D) ∧
        LinearMap.range (A.comp D).toLinearMap = Submodule.span ℝ (range (fun i => A (τ i))) := by
    intro D A τ hD hAτ
    have hrange : LinearMap.range (A.comp D).toLinearMap = Submodule.span ℝ (range (fun i => A (τ i))) := by
      rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, hD, Submodule.map_span, ← range_comp]
      rfl
    refine ⟨?_, hrange⟩
    have hfr : Module.finrank ℝ (LinearMap.range (A.comp D).toLinearMap) = n := by
      rw [hrange, finrank_span_eq_card hAτ, Fintype.card_fin]
    have hker := LinearMap.finrank_range_add_finrank_ker (A.comp D).toLinearMap
    rw [hfr, finrank_euclideanSpace_fin] at hker
    have hker0 : Module.finrank ℝ (LinearMap.ker (A.comp D).toLinearMap) = 0 := by omega
    have : LinearMap.ker (A.comp D).toLinearMap = ⊥ := Submodule.finrank_eq_zero.mp hker0
    exact LinearMap.ker_eq_bot.mp this
  have hcover_null : ∀ (Φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)) (Ω Ω' : ℕ → Set (EuclideanSpace ℝ (Fin n))), (∀ j, Ω' j ⊆ Ω j) →
      (∀ j, ∀ w ∈ Ω j, Φ j w ∈ M → w ∈ Ω' j) →
      (∀ j, ∃ K : ℝ≥0, LipschitzOnWith K (Φ j) (Ω j)) →
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (M \ ⋃ j, Φ j '' Ω j) = 0 →
      ∀ (good : EuclideanSpace ℝ (Fin P) → Prop),
      (∀ j, (volume : Measure (EuclideanSpace ℝ (Fin n))) {w | w ∈ Ω' j ∧ Φ j w ∈ M ∧ ¬ good (Φ j w)} = 0) →
      ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), good x := by
    intro Φ Ω Ω' hΩ'sub hΩ'cov hΦlip hcover good hbad
    rw [ae_iff, Measure.restrict_apply₀' htri.nullMeasurableSet]
    have hsub : {x | ¬ good x} ∩ M ⊆
        (M \ ⋃ j, Φ j '' Ω j) ∪ ⋃ j, Φ j '' {w | w ∈ Ω' j ∧ Φ j w ∈ M ∧ ¬ good (Φ j w)} := by
      rintro x ⟨hx, hxM⟩
      by_cases hc : x ∈ ⋃ j, Φ j '' Ω j
      · right
        obtain ⟨j, hj⟩ := mem_iUnion.mp hc
        obtain ⟨w, hw, rfl⟩ := hj
        exact mem_iUnion.mpr ⟨j, w, ⟨hΩ'cov j w hw hxM, hxM, hx⟩, rfl⟩
      · left; exact ⟨hxM, hc⟩
    refine measure_mono_null hsub (measure_union_null hcover (measure_iUnion_null fun j => ?_))
    obtain ⟨K, hK⟩ := hΦlip j
    apply le_antisymm _ zero_le
    calc (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (Φ j '' {w | w ∈ Ω' j ∧ Φ j w ∈ M ∧ ¬ good (Φ j w)})
        ≤ (K : ℝ≥0∞) ^ n * μHE[n] {w | w ∈ Ω' j ∧ Φ j w ∈ M ∧ ¬ good (Φ j w)} :=
          (hK.mono fun w hw => hΩ'sub j hw.1).euclideanHausdorffMeasure_image_le n
      _ = 0 := by rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hbad j, mul_zero]
  have hio := induced_orientation hsna
  obtain ⟨Φ, Ω, hΩo, hΦc, hΦlip, hΦanti, hcover⟩ := CRC P n M htri.countablyRectifiable
  have hΩ'o : ∀ j, IsOpen (Ω j ∩ Φ j ⁻¹' U) := fun j =>
    (hΩo j).inter ((hΦc j).continuous.isOpen_preimage U hU)
  have hΦanti' : ∀ j, ∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω j ∩ Φ j ⁻¹' U, ∀ w' ∈ Ω j ∩ Φ j ⁻¹' U,
      c * ‖w - w'‖ ≤ ‖Φ j w - Φ j w'‖ := by
    intro j
    obtain ⟨c, hc, h⟩ := hΦanti j
    exact ⟨c, hc, fun w hw w' hw' => h w hw.1 w' hw'.1⟩
  have hloc : ∀ j, LocallyLipschitzOn (Ω j ∩ Φ j ⁻¹' U) (f ∘ Φ j) := by
    intro j w hw
    obtain ⟨K, hK⟩ := hΦlip j
    obtain ⟨Λ, t, ht, hft⟩ := hf hw.2
    rw [hU.nhdsWithin_eq hw.2] at ht
    refine ⟨Λ * K, (Ω j ∩ Φ j ⁻¹' U) ∩ Φ j ⁻¹' t,
      inter_mem_nhdsWithin _ ((hΦc j).continuous.continuousAt.preimage_mem_nhds ht), ?_⟩
    exact hft.comp (hK.mono fun w hw => hw.1.1) fun w hw => hw.2
  choose G O E hOo hGc hGanti hEm hEsub hEdisj hEeq hEcov using
    fun j => LCIP n Q (Ω j ∩ Φ j ⁻¹' U) (f ∘ Φ j) (hΩ'o j) (hloc j)
  refine ⟨fun m => G m.unpair.1 m.unpair.2, fun m => O m.unpair.1 m.unpair.2,
    fun m => hOo _ _, fun m => hGc _ _, fun m => hGanti _ _, ?_⟩
  have hR : (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) ({x | ¬ ∃ τ : Fin n → EuclideanSpace ℝ (Fin P), Orthonormal ℝ τ ∧
      HasWeightedApproximateTangentSpaceAt n M θ x (Submodule.span ℝ (range τ)) ∧
      (ξ x = simpleNVector τ ∨ ξ x = -simpleNVector τ)} ∩ M) = 0 :=
    le_antisymm ((Measure.le_restrict_apply _ _).trans (ae_iff.mp htri.orients).le) zero_le
  apply hcover_null Φ Ω (fun j => Ω j ∩ Φ j ⁻¹' U)
    (fun j => inter_subset_left) (fun j w hw hwM => ⟨hw, htri.subset hwM⟩) hΦlip hcover
  intro j
  have hCCR := CCR P Q n U M θ ξ f L (Φ j) (Ω j ∩ Φ j ⁻¹' U) hU htri hf hderiv (hΩ'o j) (hΦc j)
    (hΦanti' j)
  have hZa := le_antisymm ((Measure.le_restrict_apply _ _).trans (ae_iff.mp hCCR).le) zero_le
  obtain ⟨c, hc, hanti⟩ := hΦanti' j
  have hZb := hnull (Φ j) (Ω j ∩ Φ j ⁻¹' U) c hc hanti _ hR
  have hZc := ae_iff.mp (hEcov j)
  refine measure_mono_null ?_ (measure_union_null (measure_union_null hZa hZb) hZc)
  rintro w ⟨hw, hxM, hng⟩
  obtain ⟨hΞ, hngood⟩ := not_imp.mp hng
  by_cases ha : HasWeightedApproximateTangentSpaceAt n M θ (Φ j w)
      (LinearMap.range (fderiv ℝ (Φ j) w).toLinearMap) ∧
      HasFDerivAt (f ∘ Φ j) ((L (Φ j w)).comp (fderiv ℝ (Φ j) w)) w
  swap
  · exact Or.inl (Or.inl ⟨ha, hw, hxM⟩)
  by_cases hb : ∃ τ : Fin n → EuclideanSpace ℝ (Fin P), Orthonormal ℝ τ ∧
      HasWeightedApproximateTangentSpaceAt n M θ (Φ j w) (Submodule.span ℝ (range τ)) ∧
      (ξ (Φ j w) = simpleNVector τ ∨ ξ (Φ j w) = -simpleNVector τ)
  swap
  · exact Or.inl (Or.inr ⟨hw, hb, hxM⟩)
  refine Or.inr ?_
  change ¬ _
  intro hc'
  apply hngood
  obtain ⟨τ, hτ, htan, hξ⟩ := hb
  obtain ⟨htanΦ, hfd⟩ := ha
  have huniq : LinearMap.range (fderiv ℝ (Φ j) w).toLinearMap = Submodule.span ℝ (range τ) :=
    htanΦ.unique (htri.pos _ hxM).ne' htan
  obtain ⟨hli, σ, hσ, hσspan, hσeq⟩ := hio P Q n τ (L (Φ j w)) (ξ (Φ j w)) hτ hξ hΞ
  obtain ⟨hinj, hrange⟩ := hlinalg (fderiv ℝ (Φ j) w) (L (Φ j w)) τ huniq hli
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hc' hw ⟨_, hfd, hinj⟩)
  obtain ⟨hueq, hufd⟩ := hEeq j k w hk
  have hDeq : fderiv ℝ (G j k) w = (L (Φ j w)).comp (fderiv ℝ (Φ j) w) := hufd.unique hfd
  refine ⟨Nat.pair j k, w, ?_, ?_, σ, hσ, ?_, hσeq⟩
  · simp only [Nat.unpair_pair]; exact (hEsub j k hk).1
  · simp only [Nat.unpair_pair]; exact hueq.symm
  · simp only [Nat.unpair_pair]; rw [hDeq, hrange, hσspan]

private theorem image_density :
    ∀ (P Q n : ℕ) (V : Set (EuclideanSpace ℝ (Fin Q))) (M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ)
      (Ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin Q)) n) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (G : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q))
      (O : ℕ → Set (EuclideanSpace ℝ (Fin n))) (S : CurrentOn V n),
      IsOpen V → NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) → (∀ x ∈ M, 0 < θ x) →
      (∀ x ∈ M, ∃ k : ℕ, θ x = k) → AEMeasurable θ ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) →
      AEStronglyMeasurable Ξ ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) → ContinuousOn f M →
      MapsTo f M V →
      (∀ Z ⊆ M, (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) Z = 0 → (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (f '' Z) = 0) →
      (∀ (A : Set (EuclideanSpace ℝ (Fin P))) (h : EuclideanSpace ℝ (Fin P) → ℝ≥0∞), A ⊆ M →
        NullMeasurableSet A (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) →
        AEMeasurable h ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict A) →
        AEMeasurable (fun y => ∑' x : {x : EuclideanSpace ℝ (Fin P) // x ∈ A ∧ f x = y}, h x)
          (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) ∧
        ∫⁻ x in A, h x * ‖Ξ x‖ₑ ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) =
          ∫⁻ y, ∑' x : {x : EuclideanSpace ℝ (Fin P) // x ∈ A ∧ f x = y}, h x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))) →
      (∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → K ⊆ V →
        ∫⁻ x in M ∩ f ⁻¹' K, ENNReal.ofReal (θ x) * ‖Ξ x‖ₑ ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) < ∞) →
      (∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), Ξ x ≠ 0 →
        ∃ k, ∃ w ∈ O k, G k w = f x ∧ ∃ σ : Fin n → EuclideanSpace ℝ (Fin Q), Orthonormal ℝ σ ∧
          Submodule.span ℝ (range σ) = LinearMap.range (fderiv ℝ (G k) w).toLinearMap ∧
          (Ξ x = ‖Ξ x‖ • simpleNVector σ ∨ Ξ x = -(‖Ξ x‖ • simpleNVector σ))) →
      (∀ ω : TestFormOn V n, S ω =
        ∫ x in M, θ x * Ξ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) (f x))
          ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) →
      ∃ (Y : Set (EuclideanSpace ℝ (Fin Q))) (Ψ : EuclideanSpace ℝ (Fin Q) → NVector (EuclideanSpace ℝ (Fin Q)) n), Y ⊆ V ∧
        NullMeasurableSet Y (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) ∧
        (∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → K ⊆ V → (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (Y ∩ K) < ∞) ∧
        AEStronglyMeasurable Ψ ((μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))).restrict Y) ∧
        (∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → K ⊆ V →
          IntegrableOn (fun y => ‖Ψ y‖) (Y ∩ K) (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))) ∧
        (∀ᵐ y ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))).restrict Y),
          ∃ (m : ℕ) (a : Fin m → ℤ) (k : Fin m → ℕ) (w : Fin m → EuclideanSpace ℝ (Fin n))
            (σ : Fin m → Fin n → EuclideanSpace ℝ (Fin Q)),
            (∀ i, w i ∈ O (k i) ∧ G (k i) (w i) = y ∧ Orthonormal ℝ (σ i) ∧
              Submodule.span ℝ (range (σ i)) =
                LinearMap.range (fderiv ℝ (G (k i)) (w i)).toLinearMap) ∧
            Ψ y = ∑ i, (a i : ℝ) • simpleNVector (σ i)) ∧
        ∀ ω : TestFormOn V n, S ω =
          ∫ y in Y, Ψ y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) y) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) := by
  intro P Q n V M θ Ξ f G O S hV hM hθpos hθnat hθm hΞm hfc hfV hnull hAF hLF hCH hS
  classical
  generalize hμdef : (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) = μ at *
  generalize hνdef : (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) = ν at *
  have hCA : ContinuousAdd (NVector (EuclideanSpace ℝ (Fin Q)) n) :=
    ⟨(inferInstance : IsTopologicalAddGroup (NVector (EuclideanSpace ℝ (Fin Q)) n)).toContinuousAdd.continuous_add⟩
  have hθ1 : ∀ x ∈ M, 1 ≤ θ x := by
    intro x hx
    obtain ⟨k, hk⟩ := hθnat x hx
    have h0 := hθpos x hx
    rw [hk] at h0 ⊢
    have hk0 : 0 < k := by exact_mod_cast h0
    exact_mod_cast hk0
  obtain ⟨Mp, hMp⟩ : ∃ Mp : Set (EuclideanSpace ℝ (Fin P)), Mp = {x | x ∈ M ∧ Ξ x ≠ 0} := ⟨_, rfl⟩
  have hMp_mem : ∀ x, x ∈ Mp ↔ x ∈ M ∧ Ξ x ≠ 0 := by intro x; rw [hMp]; rfl
  have hMpM : Mp ⊆ M := fun x hx => ((hMp_mem x).1 hx).1
  obtain ⟨M₀, hM₀M, hM₀m, hM₀ae⟩ := hM.exists_measurable_subset_ae_eq
  have hrestr : μ.restrict M₀ = μ.restrict M := Measure.restrict_congr_set hM₀ae
  have hnΞ : AEStronglyMeasurable (fun x => ‖Ξ x‖) (μ.restrict M₀) := by
    rw [hrestr]
    exact (@continuous_norm (NVector (EuclideanSpace ℝ (Fin Q)) n) _).comp_aestronglyMeasurable hΞm
  have hMpnm : NullMeasurableSet Mp μ := by
    obtain ⟨φ, hφm, hφeq⟩ : ∃ φ : EuclideanSpace ℝ (Fin P) → ℝ, Measurable φ ∧
        (fun x => ‖Ξ x‖) =ᵐ[μ.restrict M₀] φ :=
      ⟨hnΞ.mk _, hnΞ.stronglyMeasurable_mk.measurable, hnΞ.ae_eq_mk⟩
    have h1 : ∀ᵐ x ∂μ, x ∈ M₀ → ‖Ξ x‖ = φ x :=
      (ae_restrict_iff' hM₀m).1 hφeq
    have h2 : ∀ᵐ x ∂μ, x ∈ M₀ ↔ x ∈ M := eventuallyEqSet_iff.1 hM₀ae
    have hmeas : MeasurableSet (M₀ ∩ {x | φ x ≠ 0}) :=
      hM₀m.inter (hφm (measurableSet_singleton 0).compl)
    refine hmeas.nullMeasurableSet.congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hMp_mem]
    constructor
    · rintro ⟨hxM₀, hφx⟩
      refine ⟨hx2.1 hxM₀, ?_⟩
      intro hΞx
      apply hφx
      rw [← hx1 hxM₀, hΞx]
      exact ContinuousLinearMap.opNorm_zero
    · rintro ⟨hxM, hΞx⟩
      have hxM₀ : x ∈ M₀ := hx2.2 hxM
      refine ⟨hxM₀, ?_⟩
      change φ x ≠ 0
      rw [← hx1 hxM₀]
      exact fun h => hΞx ((norm_eq_zero (E := NVector (EuclideanSpace ℝ (Fin Q)) n)).1 h)
  have hAFp : ∀ h : EuclideanSpace ℝ (Fin P) → ℝ≥0∞, AEMeasurable h (μ.restrict Mp) →
      AEMeasurable (fun y => ∑' x : {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y}, h x) ν ∧
      ∫⁻ x in Mp, h x * ‖Ξ x‖ₑ ∂μ = ∫⁻ y, ∑' x : {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y}, h x ∂ν :=
    fun h hh => hAF Mp h hMpM hMpnm hh
  obtain ⟨N, hN⟩ : ∃ N : EuclideanSpace ℝ (Fin Q) → ℝ≥0∞,
      N = fun y => ∑' x : {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y}, ENNReal.ofReal (θ x) := ⟨_, rfl⟩
  have hθmp : AEMeasurable (fun x => ENNReal.ofReal (θ x)) (μ.restrict Mp) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable hθm).mono_set hMpM
  have hNm : AEMeasurable N ν := by rw [hN]; exact (hAFp _ hθmp).1
  have hclosed : ∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → K ⊆ V →
      ∃ C : Set (EuclideanSpace ℝ (Fin P)), IsClosed C ∧ (∀ x ∈ M, (x ∈ C ↔ f x ∈ K)) ∧
        ∫⁻ x in Mp, C.indicator (fun x => ENNReal.ofReal (θ x) * ‖Ξ x‖ₑ) x ∂μ < ∞ := by
    intro K hK hKV
    obtain ⟨C, hCc, hCeq⟩ := (continuousOn_iff_isClosed.mp hfc) K hK.isClosed
    refine ⟨C, hCc, ?_, ?_⟩
    · intro x hx
      constructor
      · intro hxC
        have : x ∈ C ∩ M := ⟨hxC, hx⟩
        rw [← hCeq] at this
        exact this.1
      · intro hfx
        have : x ∈ f ⁻¹' K ∩ M := ⟨hfx, hx⟩
        rw [hCeq] at this
        exact this.1
    · calc ∫⁻ x in Mp, C.indicator (fun x => ENNReal.ofReal (θ x) * ‖Ξ x‖ₑ) x ∂μ
          ≤ ∫⁻ x in M, C.indicator (fun x => ENNReal.ofReal (θ x) * ‖Ξ x‖ₑ) x ∂μ :=
            lintegral_mono_set hMpM
        _ = ∫⁻ x in C ∩ M, ENNReal.ofReal (θ x) * ‖Ξ x‖ₑ ∂μ := by
            rw [lintegral_indicator hCc.measurableSet, Measure.restrict_restrict hCc.measurableSet]
        _ = ∫⁻ x in M ∩ f ⁻¹' K, ENNReal.ofReal (θ x) * ‖Ξ x‖ₑ ∂μ := by
            rw [← hCeq, Set.inter_comm]
        _ < ∞ := hLF K hK hKV
  have hfib_ind : ∀ (K : Set (EuclideanSpace ℝ (Fin Q))) (C : Set (EuclideanSpace ℝ (Fin P))), (∀ x ∈ M, (x ∈ C ↔ f x ∈ K)) →
      ∀ (u : EuclideanSpace ℝ (Fin P) → ℝ≥0∞) (y : EuclideanSpace ℝ (Fin Q)),
        ∑' x : {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y}, C.indicator u x =
          K.indicator (fun y => ∑' x : {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y}, u x) y := by
    intro K C hC u y
    by_cases hy : y ∈ K
    · rw [Set.indicator_of_mem hy]
      refine tsum_congr fun x => ?_
      have hxC : (x : EuclideanSpace ℝ (Fin P)) ∈ C := (hC x (hMpM x.2.1)).2 (by rw [x.2.2]; exact hy)
      rw [Set.indicator_of_mem hxC]
    · rw [Set.indicator_of_notMem hy]
      have : ∀ x : {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y}, C.indicator u x = 0 := by
        intro x
        have hxC : (x : EuclideanSpace ℝ (Fin P)) ∉ C := fun h => hy (by rw [← x.2.2]; exact (hC x (hMpM x.2.1)).1 h)
        rw [Set.indicator_of_notMem hxC]
      simp only [this, tsum_zero]
  have hNK : ∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → K ⊆ V → ∫⁻ y, K.indicator N y ∂ν < ∞ := by
    intro K hK hKV
    obtain ⟨C, hCc, hCK, hCfin⟩ := hclosed K hK hKV
    have hh : AEMeasurable (C.indicator (fun x => ENNReal.ofReal (θ x))) (μ.restrict Mp) :=
      hθmp.indicator hCc.measurableSet
    have key := (hAFp _ hh).2
    calc ∫⁻ y, K.indicator N y ∂ν
        = ∫⁻ y, ∑' x : {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y},
            C.indicator (fun x => ENNReal.ofReal (θ x)) x ∂ν := by
          refine lintegral_congr fun y => ?_
          rw [hfib_ind K C hCK, hN]
      _ = ∫⁻ x in Mp, C.indicator (fun x => ENNReal.ofReal (θ x)) x * ‖Ξ x‖ₑ ∂μ := key.symm
      _ = ∫⁻ x in Mp, C.indicator (fun x => ENNReal.ofReal (θ x) * ‖Ξ x‖ₑ) x ∂μ := by
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ C <;> simp [hx]
      _ < ∞ := hCfin
  have hNy : ∀ y, N y = ∑' x : {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y}, ENNReal.ofReal (θ x) := by
    intro y; rw [hN]
  have hfin : ∀ y, N y ≠ ∞ → Finite {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y} := by
    intro y hy
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    apply hy
    rw [hNy, ← top_le_iff]
    calc (∞ : ℝ≥0∞) = ∑' x : {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y}, (1 : ℝ≥0∞) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      _ ≤ ∑' x : {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y}, ENNReal.ofReal (θ x) := by
          refine ENNReal.tsum_le_tsum fun x => ?_
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hθ1 x (hMpM x.2.1))
  have hempty : ∀ y, N y = 0 → IsEmpty {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y} := by
    intro y hy
    rw [hNy, ENNReal.tsum_eq_zero] at hy
    refine ⟨fun x => ?_⟩
    have h1 := hy x
    rw [ENNReal.ofReal_eq_zero] at h1
    linarith [hθ1 x (hMpM x.2.1)]
  have hNge1 : ∀ y, N y ≠ 0 → 1 ≤ N y := by
    intro y hy
    rw [hNy] at hy ⊢
    obtain ⟨x, hx⟩ : ∃ x : {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y}, ENNReal.ofReal (θ x) ≠ 0 := by
      by_contra h
      push Not at h
      exact hy (ENNReal.tsum_eq_zero.2 h)
    calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal (θ x) := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hθ1 x (hMpM x.2.1))
      _ ≤ ∑' x : {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y}, ENNReal.ofReal (θ x) :=
          ENNReal.le_tsum (f := fun x : {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y} => ENNReal.ofReal (θ x)) x
  have hnotV : ∀ y, y ∉ V → IsEmpty {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y} := by
    intro y hy
    refine ⟨fun x => hy ?_⟩
    rw [← x.2.2]
    exact hfV (hMpM x.2.1)
  obtain ⟨Y, hY⟩ : ∃ Y : Set (EuclideanSpace ℝ (Fin Q)), Y = {y | y ∈ V ∧ N y ≠ 0 ∧ N y ≠ ∞} := ⟨_, rfl⟩
  have hY_mem : ∀ y, y ∈ Y ↔ y ∈ V ∧ N y ≠ 0 ∧ N y ≠ ∞ := by intro y; rw [hY]; rfl
  have hYV : Y ⊆ V := fun y hy => ((hY_mem y).1 hy).1
  have hYnm : NullMeasurableSet Y ν := by
    have h1 : NullMeasurableSet (N ⁻¹' {0}ᶜ) ν :=
      hNm.nullMeasurable (measurableSet_singleton 0).compl
    have h2 : NullMeasurableSet (N ⁻¹' {∞}ᶜ) ν :=
      hNm.nullMeasurable (measurableSet_singleton ∞).compl
    have : Y = V ∩ (N ⁻¹' {0}ᶜ ∩ N ⁻¹' {∞}ᶜ) := by
      ext y; rw [hY_mem]; simp
    rw [this]
    exact hV.measurableSet.nullMeasurableSet.inter (h1.inter h2)
  have hYK : ∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → K ⊆ V → ν (Y ∩ K) < ∞ := by
    intro K hK hKV
    have hsub : Y ∩ K ⊆ {y | 1 ≤ K.indicator N y} := by
      rintro y ⟨hyY, hyK⟩
      rw [Set.mem_ofPred_eq, Set.indicator_of_mem hyK]
      exact hNge1 y ((hY_mem y).1 hyY).2.1
    have hmk := mul_meas_ge_le_lintegral₀ (hNm.indicator hK.measurableSet) 1
    rw [one_mul] at hmk
    exact lt_of_le_of_lt (measure_mono hsub) (lt_of_le_of_lt hmk (hNK K hK hKV))
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin Q)) n,
      ϑ = fun x => (θ x * ‖Ξ x‖⁻¹) • Ξ x := ⟨_, rfl⟩
  have hϑx : ∀ x, ϑ x = (θ x * ‖Ξ x‖⁻¹) • Ξ x := fun x => by rw [hϑ]
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : EuclideanSpace ℝ (Fin Q) → NVector (EuclideanSpace ℝ (Fin Q)) n,
      Ψ = fun y => ∑' x : {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y}, ϑ x := ⟨_, rfl⟩
  have hΨy : ∀ y, Ψ y = ∑' x : {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y}, ϑ x := fun y => by rw [hΨ]
  have hnormΞ : AEStronglyMeasurable (fun x => ‖Ξ x‖) (μ.restrict M) :=
    (@continuous_norm (NVector (EuclideanSpace ℝ (Fin Q)) n) _).comp_aestronglyMeasurable hΞm
  have hϑm : AEStronglyMeasurable ϑ (μ.restrict Mp) := by
    rw [hϑ]
    have h1 : AEStronglyMeasurable (fun x => θ x * ‖Ξ x‖⁻¹) (μ.restrict M) :=
      (hθm.mul hnormΞ.aemeasurable.inv).aestronglyMeasurable
    exact (h1.smul hΞm).mono_set hMpM
  have hgβ : ∀ β : Covector (EuclideanSpace ℝ (Fin Q)) n,
      AEStronglyMeasurable (fun x => ϑ x β) (μ.restrict Mp) :=
    fun β => (continuous_id.clm_apply continuous_const).comp_aestronglyMeasurable hϑm
  have hΨβ : ∀ β : Covector (EuclideanSpace ℝ (Fin Q)) n, AEMeasurable (fun y => Ψ y β) (ν.restrict Y) := by
    intro β
    have hp := (hAFp (fun x => ENNReal.ofReal (ϑ x β))
      (ENNReal.measurable_ofReal.comp_aemeasurable (hgβ β).aemeasurable)).1
    have hm := (hAFp (fun x => ENNReal.ofReal (-ϑ x β))
      (ENNReal.measurable_ofReal.comp_aemeasurable (hgβ β).aemeasurable.neg)).1
    refine ((hp.ennreal_toReal.sub hm.ennreal_toReal).mono_measure
      Measure.restrict_le_self).congr ?_
    filter_upwards [ae_restrict_mem₀ hYnm] with y hy
    have hyN : N y ≠ ∞ := ((hY_mem y).1 hy).2.2
    have := hfin y hyN
    have := Fintype.ofFinite {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y}
    simp only [Pi.sub_apply]
    rw [hΨy, tsum_fintype, tsum_fintype, tsum_fintype,
      ENNReal.toReal_sum (fun x _ => ENNReal.ofReal_ne_top),
      ENNReal.toReal_sum (fun x _ => ENNReal.ofReal_ne_top), ← Finset.sum_sub_distrib,
      sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
    exact max_zero_sub_eq_self _
  have := covector_finiteDimensional Q n
  obtain ⟨D, b, bs, hexp⟩ : ∃ (D : ℕ) (b : Fin D → Covector (EuclideanSpace ℝ (Fin Q)) n)
      (bs : Fin D → NVector (EuclideanSpace ℝ (Fin Q)) n), ∀ ζ : NVector (EuclideanSpace ℝ (Fin Q)) n, ζ = ∑ i, ζ (b i) • bs i := by
    let bb := Module.finBasis ℝ (Covector (EuclideanSpace ℝ (Fin Q)) n)
    refine ⟨_, bb, fun i => LinearMap.toContinuousLinearMap (bb.coord i), fun ζ => ?_⟩
    ext α
    have hα : α = ∑ i, bb.repr α i • bb i := (bb.sum_repr α).symm
    calc ζ α = ζ (∑ i, bb.repr α i • bb i) := by rw [← hα]
      _ = ∑ i, bb.repr α i * ζ (bb i) := by simp only [map_sum, map_smul, smul_eq_mul]
      _ = (∑ i, ζ (bb i) • LinearMap.toContinuousLinearMap (bb.coord i)) α := by
          rw [sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [mul_comm]
  have hΨm : AEStronglyMeasurable Ψ (ν.restrict Y) := by
    have h1 : AEStronglyMeasurable (fun y => ∑ i, Ψ y (b i) • bs i) (ν.restrict Y) :=
      Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (hΨβ (b i)).aestronglyMeasurable.smul_const (bs i)
    exact h1.congr (Eventually.of_forall fun y => (hexp (Ψ y)).symm)
  have hϑnorm : ∀ x ∈ Mp, ‖ϑ x‖ ≤ θ x := by
    intro x hx
    obtain ⟨hxM, hΞx⟩ := (hMp_mem x).1 hx
    have hpos : 0 < ‖Ξ x‖ := lt_of_le_of_ne (norm_nonneg (Ξ x))
      (Ne.symm fun h => hΞx ((norm_eq_zero (E := NVector (EuclideanSpace ℝ (Fin Q)) n)).1 h))
    rw [hϑx]
    calc ‖(θ x * ‖Ξ x‖⁻¹) • Ξ x‖ ≤ ‖θ x * ‖Ξ x‖⁻¹‖ * ‖Ξ x‖ :=
          ContinuousLinearMap.opNorm_smul_le _ _
      _ = θ x := by
          rw [Real.norm_eq_abs, abs_of_pos (mul_pos (hθpos x hxM) (inv_pos.2 hpos)),
            inv_mul_cancel_right₀ hpos.ne']
  have hΨnorm : ∀ y ∈ Y, ENNReal.ofReal ‖Ψ y‖ ≤ N y := by
    intro y hy
    have hyN : N y ≠ ∞ := ((hY_mem y).1 hy).2.2
    have := hfin y hyN
    have := Fintype.ofFinite {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y}
    rw [hΨy, hNy, tsum_fintype, tsum_fintype,
      ← ENNReal.ofReal_sum_of_nonneg (fun (x : {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y}) _ =>
        zero_le_one.trans (hθ1 x (hMpM x.2.1)))]
    refine ENNReal.ofReal_le_ofReal ?_
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun x _ => zero_le_one.trans (hθ1 x (hMpM x.2.1))) fun α => ?_
    rw [sum_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hϑnorm x x.2.1) (norm_nonneg α))
  have hint : ∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → K ⊆ V →
      IntegrableOn (fun y => ‖Ψ y‖) (Y ∩ K) ν := by
    intro K hK hKV
    refine ⟨((@continuous_norm (NVector (EuclideanSpace ℝ (Fin Q)) n) _).comp_aestronglyMeasurable hΨm).mono_set
      Set.inter_subset_left, ?_⟩
    change ∫⁻ y in Y ∩ K, ‖‖Ψ y‖‖ₑ ∂ν < ∞
    calc ∫⁻ y in Y ∩ K, ‖‖Ψ y‖‖ₑ ∂ν ≤ ∫⁻ y in Y ∩ K, K.indicator N y ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem₀ (hYnm.inter hK.measurableSet.nullMeasurableSet)]
            with y hy
          rw [Real.enorm_eq_ofReal (norm_nonneg (Ψ y)), Set.indicator_of_mem hy.2]
          exact hΨnorm y hy.1
      _ ≤ ∫⁻ y, K.indicator N y ∂ν := setLIntegral_le_lintegral _ _
      _ < ∞ := hNK K hK hKV
  have hCH' := (ae_restrict_iff'₀ hM).1 hCH
  obtain ⟨Gd, hGd_ae, hGd⟩ := hCH'.exists_mem
  have hGdc : μ Gdᶜ = 0 := mem_ae_iff.1 hGd_ae
  have hBnull : μ (Gdᶜ ∩ M) = 0 := measure_mono_null Set.inter_subset_left hGdc
  have hE : ν (f '' (Gdᶜ ∩ M)) = 0 := hnull _ Set.inter_subset_right hBnull
  have hchart : ∀ᵐ y ∂(ν.restrict Y), ∃ (m : ℕ) (a : Fin m → ℤ) (k : Fin m → ℕ)
      (w : Fin m → EuclideanSpace ℝ (Fin n)) (σ : Fin m → Fin n → EuclideanSpace ℝ (Fin Q)),
      (∀ i, w i ∈ O (k i) ∧ G (k i) (w i) = y ∧ Orthonormal ℝ (σ i) ∧
        Submodule.span ℝ (range (σ i)) = LinearMap.range (fderiv ℝ (G (k i)) (w i)).toLinearMap) ∧
      Ψ y = ∑ i, (a i : ℝ) • simpleNVector (σ i) := by
    have hE' : ∀ᵐ y ∂ν, y ∉ f '' (Gdᶜ ∩ M) := measure_eq_zero_iff_ae_notMem.1 hE
    filter_upwards [ae_restrict_mem₀ hYnm, ae_restrict_of_ae hE'] with y hyY hyE
    have hyN : N y ≠ ∞ := ((hY_mem y).1 hyY).2.2
    have := hfin y hyN
    have := Fintype.ofFinite {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y}
    have hdata : ∀ x : {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y}, ∃ k, ∃ w ∈ O k, G k w = y ∧
        ∃ σ : Fin n → EuclideanSpace ℝ (Fin Q), Orthonormal ℝ σ ∧
          Submodule.span ℝ (range σ) = LinearMap.range (fderiv ℝ (G k) w).toLinearMap ∧
          ∃ a : ℤ, ϑ x = (a : ℝ) • simpleNVector σ := by
      intro x
      obtain ⟨hxM, hΞx⟩ := (hMp_mem x).1 x.2.1
      have hxGd : (x : EuclideanSpace ℝ (Fin P)) ∈ Gd := by
        by_contra hc
        exact hyE ⟨x, ⟨hc, hxM⟩, x.2.2⟩
      obtain ⟨k, w, hw, hGw, σ, hσ, hspan, hsign⟩ := hGd x hxGd hxM hΞx
      obtain ⟨j, hj⟩ := hθnat x hxM
      refine ⟨k, w, hw, hGw.trans x.2.2, σ, hσ, hspan, ?_⟩
      have hpos : ‖Ξ x‖ ≠ 0 := fun h => hΞx ((norm_eq_zero (E := NVector (EuclideanSpace ℝ (Fin Q)) n)).1 h)
      rcases hsign with h | h
      · refine ⟨j, ?_⟩
        calc ϑ x = (θ x * ‖Ξ x‖⁻¹) • Ξ x := hϑx x
          _ = (θ x * ‖Ξ x‖⁻¹) • (‖Ξ x‖ • simpleNVector σ) := by rw [← h]
          _ = (θ x * ‖Ξ x‖⁻¹ * ‖Ξ x‖) • simpleNVector σ := smul_smul _ _ _
          _ = ((j : ℤ) : ℝ) • simpleNVector σ := by
              rw [inv_mul_cancel_right₀ hpos, hj, Int.cast_natCast]
      · refine ⟨-(j : ℤ), ?_⟩
        have hα : ∀ α : Covector (EuclideanSpace ℝ (Fin Q)) n, Ξ x α = -(‖Ξ x‖ * α σ) := fun α =>
          congrArg (fun z : NVector (EuclideanSpace ℝ (Fin Q)) n => z α) h
        rw [hϑx]
        ext α
        change (θ x * ‖Ξ x‖⁻¹) * Ξ x α = ((-(j : ℤ) : ℤ) : ℝ) * α σ
        rw [hα α, hj]
        have hr : ‖Ξ x‖⁻¹ * ‖Ξ x‖ = 1 := inv_mul_cancel₀ hpos
        calc (j : ℝ) * ‖Ξ x‖⁻¹ * -(‖Ξ x‖ * α σ) = -((j : ℝ) * (‖Ξ x‖⁻¹ * ‖Ξ x‖) * α σ) := by
              ring
          _ = ((-(j : ℤ) : ℤ) : ℝ) * α σ := by rw [hr]; push_cast; ring
    choose k w hw hGw σ hσ hspan a ha using hdata
    let e := Fintype.equivFin {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y}
    refine ⟨Fintype.card {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y}, fun i => a (e.symm i),
      fun i => k (e.symm i), fun i => w (e.symm i), fun i => σ (e.symm i),
      fun i => ⟨hw _, hGw _, hσ _, hspan _⟩, ?_⟩
    calc Ψ y = ∑ x : {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y}, ϑ x := by rw [hΨy, tsum_fintype]
      _ = ∑ i, ϑ (e.symm i) := (e.symm.sum_comp (fun x => ϑ x)).symm
      _ = ∑ i, (a (e.symm i) : ℝ) • simpleNVector (σ (e.symm i)) :=
          Finset.sum_congr rfl fun i _ => ha (e.symm i)
  have hrep : ∀ ω : TestFormOn V n,
      S ω = ∫ y in Y, Ψ y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) y) ∂ν := by
    intro ω
    obtain ⟨⟨hωs, hωc⟩, hωV⟩ := ω.2
    obtain ⟨Cω, hCω⟩ := hωc.exists_bound_of_continuous hωs.continuous
    have hCω0 : 0 ≤ Cω := (norm_nonneg _).trans (hCω 0)
    obtain ⟨Cl, hCl_closed, hCl_iff, hCl_fin⟩ := hclosed _ hωc.isCompact hωV
    obtain ⟨g, hg⟩ : ∃ g : EuclideanSpace ℝ (Fin P) → ℝ,
        g = fun x => ϑ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) (f x)) := ⟨_, rfl⟩
    have hgx : ∀ x, g x = ϑ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) (f x)) := fun x => by rw [hg]
    have ha : S ω = ∫ x in Mp, θ x * Ξ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) (f x)) ∂μ := by
      rw [hS ω]
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hM hMpM
        (Eventually.of_forall fun x hx => ?_)
      have : Ξ x = 0 := by
        by_contra hne
        exact hx.2 ((hMp_mem x).2 ⟨hx.1, hne⟩)
      rw [this, _root_.zero_apply, mul_zero]
    have hb : ∫ x in Mp, θ x * Ξ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) (f x)) ∂μ =
        ∫ x in Mp, g x * (‖Ξ x‖ₑ).toReal ∂μ := by
      refine setIntegral_congr_fun₀ hMpnm fun x hx => ?_
      obtain ⟨hxM, hΞx⟩ := (hMp_mem x).1 hx
      have hpos : ‖Ξ x‖ ≠ 0 := fun h => hΞx ((norm_eq_zero (E := NVector (EuclideanSpace ℝ (Fin Q)) n)).1 h)
      rw [hgx, hϑx, toReal_enorm, smul_apply, smul_eq_mul]
      field_simp
    have hωf : AEStronglyMeasurable (fun x => (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) (f x))
        (μ.restrict Mp) := by
      have h0 : AEStronglyMeasurable (fun x => (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) (f x))
          (μ.restrict M₀) :=
        (hωs.continuous.comp_continuousOn (hfc.mono hM₀M)).aestronglyMeasurable hM₀m
      rw [hrestr] at h0
      exact h0.mono_set hMpM
    have hgm : AEStronglyMeasurable g (μ.restrict Mp) := by
      rw [hg]
      exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hϑm.prodMk hωf)
    have hgfin : ∫⁻ x in Mp, ‖g x‖ₑ * ‖Ξ x‖ₑ ∂μ < ∞ := by
      calc ∫⁻ x in Mp, ‖g x‖ₑ * ‖Ξ x‖ₑ ∂μ
          ≤ ∫⁻ x in Mp, ENNReal.ofReal Cω *
              Cl.indicator (fun x => ENNReal.ofReal (θ x) * ‖Ξ x‖ₑ) x ∂μ := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem₀ hMpnm] with x hx
            obtain ⟨hxM, hΞx⟩ := (hMp_mem x).1 hx
            by_cases hxC : x ∈ Cl
            · rw [Set.indicator_of_mem hxC]
              have hgle : ‖g x‖ₑ ≤ ENNReal.ofReal Cω * ENNReal.ofReal (θ x) := by
                rw [← ENNReal.ofReal_mul hCω0, hgx, Real.enorm_eq_ofReal_abs]
                refine ENNReal.ofReal_le_ofReal ?_
                rw [← Real.norm_eq_abs]
                calc ‖ϑ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) (f x))‖
                    ≤ ‖ϑ x‖ * ‖(ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) (f x)‖ :=
                      ContinuousLinearMap.le_opNorm _ _
                  _ ≤ θ x * Cω := mul_le_mul (hϑnorm x hx) (hCω _) (norm_nonneg _)
                      (zero_le_one.trans (hθ1 x hxM))
                  _ = Cω * θ x := mul_comm _ _
              calc ‖g x‖ₑ * ‖Ξ x‖ₑ ≤ (ENNReal.ofReal Cω * ENNReal.ofReal (θ x)) * ‖Ξ x‖ₑ := by
                    gcongr
                _ = ENNReal.ofReal Cω * (ENNReal.ofReal (θ x) * ‖Ξ x‖ₑ) := mul_assoc _ _ _
            · have hfx : f x ∉ tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) :=
                fun h => hxC ((hCl_iff x hxM).2 h)
              have : g x = 0 := by rw [hgx, image_eq_zero_of_notMem_tsupport hfx, map_zero]
              rw [this, enorm_zero, zero_mul]
              exact zero_le
        _ = ENNReal.ofReal Cω *
              ∫⁻ x in Mp, Cl.indicator (fun x => ENNReal.ofReal (θ x) * ‖Ξ x‖ₑ) x ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCl_fin
    have hJm : AEMeasurable (fun x => ‖Ξ x‖ₑ) (μ.restrict Mp) := by
      have h0 := (hnormΞ.aemeasurable.ennreal_ofReal).mono_set hMpM
      exact h0.congr (Eventually.of_forall fun x => ofReal_norm (Ξ x))
    obtain ⟨-, -, heq⟩ := signed_fibre_sum (EuclideanSpace ℝ (Fin P)) (EuclideanSpace ℝ (Fin Q)) μ ν f Mp
      (fun x => ‖Ξ x‖ₑ) hJm hAFp g hgm hgfin
    have hNfin : ∀ᵐ y ∂ν, y ∈ tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) → N y < ∞ := by
      have h1 := ae_lt_top' (hNm.indicator hωc.isCompact.measurableSet)
        (hNK _ hωc.isCompact hωV).ne
      filter_upwards [h1] with y hy hyK
      rwa [Set.indicator_of_mem hyK] at hy
    have hd : (fun y => ∑' x : {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y}, g x) =ᵐ[ν]
        Y.indicator (fun y => Ψ y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) y)) := by
      filter_upwards [hNfin] with y hy
      by_cases hyY : y ∈ Y
      · rw [Set.indicator_of_mem hyY]
        have hyN : N y ≠ ∞ := ((hY_mem y).1 hyY).2.2
        have := hfin y hyN
        have := Fintype.ofFinite {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y}
        rw [tsum_fintype, hΨy, tsum_fintype, sum_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hgx, x.2.2]
      · rw [Set.indicator_of_notMem hyY]
        by_cases hyV : y ∈ V
        · by_cases hN0 : N y = 0
          · have := hempty y hN0
            exact tsum_empty
          · have hNinf : N y = ∞ := by
              by_contra h
              exact hyY ((hY_mem y).2 ⟨hyV, hN0, h⟩)
            have hyK : y ∉ tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) :=
              fun hyK => (hy hyK).ne hNinf
            have : ∀ x : {x : EuclideanSpace ℝ (Fin P) // x ∈ Mp ∧ f x = y}, g x = 0 := by
              intro x
              rw [hgx, x.2.2, image_eq_zero_of_notMem_tsupport hyK, map_zero]
            simp only [this, tsum_zero]
        · have := hnotV y hyV
          exact tsum_empty
    rw [ha, hb]
    refine heq.trans ?_
    rw [integral_congr_ae hd, integral_indicator₀ hYnm]
  exact ⟨Y, Ψ, hYV, hYnm, hYK, hΨm, hint, hchart, hrep⟩

private theorem integer_multiplicity_of_chart_density : (∀ (Q n : ℕ) (V M : Set (EuclideanSpace ℝ (Fin Q))) (θ : EuclideanSpace ℝ (Fin Q) → ℝ) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q)) (Ω : Set (EuclideanSpace ℝ (Fin n))), IsOpen V → M ⊆ V → NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) → (∀ y ∈ M, 0 < θ y) → (∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → K ⊆ V → IntegrableOn θ (M ∩ K) (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))) → IsOpen Ω → ContDiff ℝ 1 Φ → (∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → ∀ᵐ y ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))).restrict (M ∩ Φ '' Ω)), ∀ w ∈ Ω, Φ w = y → HasWeightedApproximateTangentSpaceAt n M θ y (LinearMap.range (fderiv ℝ Φ w).toLinearMap)) → ((∀ (P n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin P)), ‖simpleNVector v‖ ^ 2 = (Matrix.of fun i j => inner ℝ (v i) (v j)).det) ∧ ∀ (P n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → EuclideanSpace ℝ (Fin P)), simpleNVector (fun i => ∑ j, B i j • τ j) = B.det • simpleNVector τ) → ∀ (Q n : ℕ) (V Y : Set (EuclideanSpace ℝ (Fin Q))) (Ψ : EuclideanSpace ℝ (Fin Q) → NVector (EuclideanSpace ℝ (Fin Q)) n) (G : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q)) (O : ℕ → Set (EuclideanSpace ℝ (Fin n))) (S : CurrentOn V n), IsOpen V → (∀ k, IsOpen (O k)) → (∀ k, ContDiff ℝ 1 (G k)) → (∀ k, ∃ c : ℝ, 0 < c ∧ ∀ w ∈ O k, ∀ w' ∈ O k, c * ‖w - w'‖ ≤ ‖G k w - G k w'‖) → Y ⊆ V → NullMeasurableSet Y (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) → (∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → K ⊆ V → (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (Y ∩ K) < ∞) → AEStronglyMeasurable Ψ ((μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))).restrict Y) → (∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → K ⊆ V → IntegrableOn (fun y => ‖Ψ y‖) (Y ∩ K) (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))) → (∀ᵐ y ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))).restrict Y), ∃ (m : ℕ) (a : Fin m → ℤ) (k : Fin m → ℕ) (w : Fin m → EuclideanSpace ℝ (Fin n)) (σ : Fin m → Fin n → EuclideanSpace ℝ (Fin Q)), (∀ i, w i ∈ O (k i) ∧ G (k i) (w i) = y ∧ Orthonormal ℝ (σ i) ∧ Submodule.span ℝ (range (σ i)) = LinearMap.range (fderiv ℝ (G (k i)) (w i)).toLinearMap) ∧ Ψ y = ∑ i, (a i : ℝ) • simpleNVector (σ i)) → (∀ ω : TestFormOn V n, S ω = ∫ y in Y, Ψ y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) y) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))) → IsIntegerMultiplicity S := by
  intro hWTC hSNA Q n V Y Ψ G O S hV hO hG hanti hYV hY hYfin hΨm hΨint hfam hS
  obtain ⟨hunit, hsign⟩ := simple_nvector_unit_facts hSNA
  set μ : Measure (EuclideanSpace ℝ (Fin Q)) := (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) with hμdef
  let TY : ℕ → EuclideanSpace ℝ (Fin Q) → Prop := fun k y => ∀ w ∈ O k, G k w = y →
      HasWeightedApproximateTangentSpaceAt n Y (fun _ => (1:ℝ)) y
        (LinearMap.range (fderiv ℝ (G k) w).toLinearMap)
  have hWY : ∀ k, ∀ᵐ y ∂(μ.restrict (Y ∩ G k '' O k)), TY k y := by
    intro k
    exact hWTC Q n V Y (fun _ => (1:ℝ)) (G k) (O k) hV hYV hY (fun _ _ => one_pos)
      (fun K hK hKV => integrableOn_const (hYfin K hK hKV).ne) (hO k) (hG k) (hanti k)
  let Ek : ℕ → Set (EuclideanSpace ℝ (Fin Q)) := fun k => {y | ¬ TY k y} ∩ (Y ∩ G k '' O k)
  have hEk : ∀ k, μ (Ek k) = 0 := by
    intro k
    have h1 : μ.restrict (Y ∩ G k '' O k) {y | ¬ TY k y} = 0 := ae_iff.mp (hWY k)
    exact le_antisymm ((Measure.le_restrict_apply _ _).trans h1.le) bot_le
  let Fam : EuclideanSpace ℝ (Fin Q) → Prop := fun y => ∃ (m : ℕ) (a : Fin m → ℤ) (k : Fin m → ℕ)
      (w : Fin m → EuclideanSpace ℝ (Fin n)) (σ : Fin m → Fin n → EuclideanSpace ℝ (Fin Q)),
      (∀ i, w i ∈ O (k i) ∧ G (k i) (w i) = y ∧ Orthonormal ℝ (σ i) ∧
        Submodule.span ℝ (range (σ i)) = LinearMap.range (fderiv ℝ (G (k i)) (w i)).toLinearMap) ∧
      Ψ y = ∑ i, (a i : ℝ) • simpleNVector (σ i)
  let E0 : Set (EuclideanSpace ℝ (Fin Q)) := {y | ¬ Fam y} ∩ Y
  have hE0 : μ E0 = 0 := by
    have h1 : μ.restrict Y {y | ¬ Fam y} = 0 := ae_iff.mp hfam
    exact le_antisymm ((Measure.le_restrict_apply _ _).trans h1.le) bot_le
  let E : Set (EuclideanSpace ℝ (Fin Q)) := E0 ∪ ⋃ k, Ek k
  have hE : μ E = 0 := measure_union_null hE0 (measure_iUnion_null hEk)
  have key : ∀ y ∈ Y, y ∉ E → Ψ y ≠ 0 → ∃ (c : ℤ) (k₀ : ℕ) (w₀ : EuclideanSpace ℝ (Fin n)) (σ₀ : Fin n → EuclideanSpace ℝ (Fin Q)),
      w₀ ∈ O k₀ ∧ G k₀ w₀ = y ∧ Orthonormal ℝ σ₀ ∧
      Submodule.span ℝ (range σ₀) = LinearMap.range (fderiv ℝ (G k₀) w₀).toLinearMap ∧
      Ψ y = (c : ℝ) • simpleNVector σ₀ := by
    intro y hyY hyE hΨ0
    have hFam : Fam y := by
      by_contra hc
      exact hyE (Or.inl ⟨hc, hyY⟩)
    obtain ⟨m, a, k, w, σ, hi, hΨy⟩ := hFam
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      exact (hΨ0 (by simpa using hΨy)).elim
    · let i₀ : Fin m := ⟨0, hm⟩
      have htan : ∀ i, HasWeightedApproximateTangentSpaceAt n Y (fun _ => (1:ℝ)) y
          (LinearMap.range (fderiv ℝ (G (k i)) (w i)).toLinearMap) := by
        intro i
        have hyEk : y ∉ Ek (k i) := fun h => hyE (Or.inr (mem_iUnion.mpr ⟨k i, h⟩))
        have hmem : y ∈ Y ∩ G (k i) '' O (k i) := ⟨hyY, w i, (hi i).1, (hi i).2.1⟩
        have hT : TY (k i) y := by
          by_contra hc
          exact hyEk ⟨hc, hmem⟩
        exact hT (w i) (hi i).1 (hi i).2.1
      have hspan : ∀ i, Submodule.span ℝ (range (σ i₀)) = Submodule.span ℝ (range (σ i)) := by
        intro i
        rw [(hi i₀).2.2.2, (hi i).2.2.2]
        exact DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.HasWeightedApproximateTangentSpaceAt.unique
          (by simp) (htan i₀) (htan i)
      have hε : ∀ i, ∃ e : ℤ, simpleNVector (σ i) = (e : ℝ) • simpleNVector (σ i₀) := by
        intro i
        rcases hsign Q n (σ i₀) (σ i) (hi i₀).2.2.1 (hi i).2.2.1 (hspan i) with h | h
        · exact ⟨1, by rw [h, Int.cast_one, one_smul]⟩
        · exact ⟨-1, by rw [h, Int.cast_neg, Int.cast_one]; exact (neg_one_smul ℝ (simpleNVector (σ i₀))).symm⟩
      choose e he using hε
      refine ⟨∑ i, a i * e i, k i₀, w i₀, σ i₀, (hi i₀).1, (hi i₀).2.1, (hi i₀).2.2.1,
        (hi i₀).2.2.2, ?_⟩
      rw [hΨy, Int.cast_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [he i, smul_smul, Int.cast_mul]
  let M' : Set (EuclideanSpace ℝ (Fin Q)) := (Y ∩ {y | ‖Ψ y‖ ≠ 0}) \ E
  let θ' : EuclideanSpace ℝ (Fin Q) → ℝ := fun y => ‖Ψ y‖
  let ξ' : EuclideanSpace ℝ (Fin Q) → NVector (EuclideanSpace ℝ (Fin Q)) n := fun y => ‖Ψ y‖⁻¹ • Ψ y
  have hM'Y : M' ⊆ Y := fun y hy => hy.1.1
  have hM'mem : ∀ y ∈ M', y ∈ Y ∧ y ∉ E ∧ Ψ y ≠ 0 :=
    fun y hy => ⟨hy.1.1, hy.2, fun h0 => (show ‖Ψ y‖ ≠ 0 from hy.1.2) (by rw [h0]; exact ContinuousLinearMap.opNorm_zero)⟩
  have hdata : ∀ y ∈ M', ∃ (c : ℤ) (k₀ : ℕ) (w₀ : EuclideanSpace ℝ (Fin n)) (σ₀ : Fin n → EuclideanSpace ℝ (Fin Q)),
      w₀ ∈ O k₀ ∧ G k₀ w₀ = y ∧ Orthonormal ℝ σ₀ ∧
      Submodule.span ℝ (range σ₀) = LinearMap.range (fderiv ℝ (G k₀) w₀).toLinearMap ∧
      θ' y = (c.natAbs : ℝ) ∧ (ξ' y = simpleNVector σ₀ ∨ ξ' y = -simpleNVector σ₀) := by
    intro y hy
    obtain ⟨hyY, hyE, hΨ0⟩ := hM'mem y hy
    obtain ⟨c, k₀, w₀, σ₀, hw₀, hGw₀, hσ₀, hspan₀, hΨc⟩ := key y hyY hyE hΨ0
    have hnorm : ‖Ψ y‖ = |(c : ℝ)| := by
      have : NormSMulClass ℝ (NVector (EuclideanSpace ℝ (Fin Q)) n) :=
        @NormedSpace.toNormSMulClass ℝ (NVector (EuclideanSpace ℝ (Fin Q)) n) _ _ _
      rw [hΨc, norm_smul, hunit Q n σ₀ hσ₀, mul_one, Real.norm_eq_abs]
    have hc0 : (c : ℝ) ≠ 0 := by
      intro h; apply hΨ0; rw [hΨc, h, zero_smul]
    refine ⟨c, k₀, w₀, σ₀, hw₀, hGw₀, hσ₀, hspan₀, ?_, ?_⟩
    · change ‖Ψ y‖ = _
      rw [hnorm, Nat.cast_natAbs, Int.cast_abs]
    · change ‖Ψ y‖⁻¹ • Ψ y = _ ∨ ‖Ψ y‖⁻¹ • Ψ y = _
      rw [hnorm, hΨc, smul_smul]
      rcases lt_or_gt_of_ne hc0 with hneg | hpos
      · right
        rw [abs_of_neg hneg, inv_neg, neg_mul, inv_mul_cancel₀ hc0]; exact neg_one_smul ℝ (simpleNVector σ₀)
      · left
        rw [abs_of_pos hpos, inv_mul_cancel₀ hc0, one_smul]
  have hnormΨ : AEStronglyMeasurable (fun y => ‖Ψ y‖) (μ.restrict Y) :=
    (@continuous_norm (NVector (EuclideanSpace ℝ (Fin Q)) n) _).comp_aestronglyMeasurable hΨm
  have hM'nm : NullMeasurableSet M' μ := by
    have hg := hnormΨ.aemeasurable
    have hgm : Measurable (hg.mk _) := hg.measurable_mk
    have hae : ∀ᵐ y ∂μ, y ∈ Y → ‖Ψ y‖ = hg.mk _ y := (ae_restrict_iff'₀ hY).mp hg.ae_eq_mk
    have h1 : NullMeasurableSet (Y ∩ (hg.mk _) ⁻¹' {0}ᶜ) μ :=
      hY.inter (hgm (measurableSet_singleton 0).compl).nullMeasurableSet
    have h2 : NullMeasurableSet (Y ∩ {y | ‖Ψ y‖ ≠ 0}) μ := by
      refine h1.congr ?_
      filter_upwards [hae] with y hy
      change (y ∈ Y ∧ hg.mk _ y ≠ 0) = (y ∈ Y ∧ ‖Ψ y‖ ≠ 0)
      apply propext
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [hy h1]⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [← hy h1]⟩
    exact h2.diff (NullMeasurableSet.of_null hE)
  have hM'cov : M' ⊆ ⋃ k, G k '' O k := by
    intro y hy
    obtain ⟨c, k₀, w₀, σ₀, hw₀, hGw₀, -⟩ := hdata y hy
    exact mem_iUnion.mpr ⟨k₀, w₀, hw₀, hGw₀⟩
  have hCR : CountablyRectifiable n M' :=
    (DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.countablyRectifiable_iUnion _ (fun k =>
      chart_image_rectifiable Q n (G k) (O k) (hO k) (hG k).contDiffOn)).mono hM'cov
  have hθ'pos : ∀ y ∈ M', 0 < θ' y := fun y hy => show 0 < ‖Ψ y‖ from
    lt_of_le_of_ne (norm_nonneg (Ψ y)) (Ne.symm (show ‖Ψ y‖ ≠ 0 from hy.1.2))
  have hθ'int : ∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → K ⊆ V → IntegrableOn θ' (M' ∩ K) μ :=
    fun K hK hKV => (hΨint K hK hKV).mono_set (inter_subset_inter_left _ hM'Y)
  have hξ' : AEStronglyMeasurable ξ' (μ.restrict M') :=
    ((hnormΨ.aemeasurable.inv.aestronglyMeasurable).smul hΨm).mono_measure
      (Measure.restrict_mono hM'Y le_rfl)
  let TM : ℕ → EuclideanSpace ℝ (Fin Q) → Prop := fun k y => ∀ w ∈ O k, G k w = y →
      HasWeightedApproximateTangentSpaceAt n M' θ' y (LinearMap.range (fderiv ℝ (G k) w).toLinearMap)
  have hWM : ∀ k, ∀ᵐ y ∂(μ.restrict (M' ∩ G k '' O k)), TM k y := fun k =>
    hWTC Q n V M' θ' (G k) (O k) hV (hM'Y.trans hYV) hM'nm hθ'pos hθ'int (hO k) (hG k) (hanti k)
  let E'k : ℕ → Set (EuclideanSpace ℝ (Fin Q)) := fun k => {y | ¬ TM k y} ∩ (M' ∩ G k '' O k)
  have hE'k : ∀ k, μ (E'k k) = 0 := by
    intro k
    have h1 : μ.restrict (M' ∩ G k '' O k) {y | ¬ TM k y} = 0 := ae_iff.mp (hWM k)
    exact le_antisymm ((Measure.le_restrict_apply _ _).trans h1.le) bot_le
  have hE' : μ (⋃ k, E'k k) = 0 := measure_iUnion_null hE'k
  have horients : ∀ᵐ y ∂(μ.restrict M'), ∃ τ : Fin n → EuclideanSpace ℝ (Fin Q), Orthonormal ℝ τ ∧
      HasWeightedApproximateTangentSpaceAt n M' θ' y (Submodule.span ℝ (range τ)) ∧
      (ξ' y = simpleNVector τ ∨ ξ' y = -simpleNVector τ) := by
    have h1 : ∀ᵐ y ∂(μ.restrict M'), y ∉ ⋃ k, E'k k :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hE')
    filter_upwards [h1, ae_restrict_mem₀ hM'nm] with y hyE' hyM'
    obtain ⟨c, k₀, w₀, σ₀, hw₀, hGw₀, hσ₀, hspan₀, -, hξ⟩ := hdata y hyM'
    refine ⟨σ₀, hσ₀, ?_, hξ⟩
    have hT : TM k₀ y := by
      by_contra hc
      exact hyE' (mem_iUnion.mpr ⟨k₀, hc, hyM', w₀, hw₀, hGw₀⟩)
    rw [hspan₀]
    exact hT w₀ hw₀ hGw₀
  have hrep : ∀ ω : TestFormOn V n, S ω = rectifiableCurrentIntegral n M' θ' ξ' ω := by
    intro ω
    rw [hS ω]
    unfold rectifiableCurrentIntegral
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hY hM'Y ?_]
    · refine setIntegral_congr_fun₀ hM'nm ?_
      intro y hy
      have hne : ‖Ψ y‖ ≠ 0 := hy.1.2
      change Ψ y _ = ‖Ψ y‖ * ((‖Ψ y‖⁻¹ • Ψ y) _)
      rw [_root_.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hE] with y hyE hy
      have h0 : ‖Ψ y‖ = 0 := by
        by_contra hc
        exact hy.2 ⟨⟨hy.1, hc⟩, hyE⟩
      have hΨ0 : Ψ y = 0 := (norm_eq_zero (E := NVector (EuclideanSpace ℝ (Fin Q)) n) (a := Ψ y)).mp h0
      rw [hΨ0]
      rfl
  refine ⟨M', θ', ξ', ⟨hM'Y.trans hYV, hM'nm, hCR, hθ'pos, hθ'int, hξ', horients⟩, ?_, hrep⟩
  intro y hy
  obtain ⟨c, -, -, -, -, -, -, -, hθc, -⟩ := hdata y hy
  exact ⟨c.natAbs, hθc⟩

private theorem null_diff_support_of_local_null : ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (T : CurrentOn U n) (M : Set (EuclideanSpace ℝ (Fin P))) (μ : Measure (EuclideanSpace ℝ (Fin P))), M ⊆ U → (∀ W : Set (EuclideanSpace ℝ (Fin P)), IsOpen W → IsCompact (closure W) → closure W ⊆ U → T.VanishesOn W → μ (M ∩ W) = 0) → μ (M \ T.support) = 0 := by
  intro P n U T M μ hMU hloc
  obtain ⟨S, hSc, hSsub, hSeq⟩ := TopologicalSpace.isOpen_sUnion_countable
    {W : Set (EuclideanSpace ℝ (Fin P)) | IsOpen W ∧ IsCompact (closure W) ∧ closure W ⊆ U ∧ T.VanishesOn W}
    fun W hW => hW.1
  have hsub : M \ T.support ⊆ ⋃ W ∈ S, M ∩ W := by
    rintro x ⟨hxM, hxs⟩
    have hxZ : x ∈ ⋃₀ S := by
      rw [hSeq]
      by_contra hxZ
      exact hxs ⟨hMU hxM, fun h => hxZ (by simpa [CurrentOn.zeroRegion, IsCompactlyContainedOpen, and_assoc] using h)⟩
    obtain ⟨W, hWS, hxW⟩ := hxZ
    exact mem_biUnion hWS ⟨hxM, hxW⟩
  refine measure_mono_null hsub ((measure_biUnion_null_iff hSc).2 fun W hWS => ?_)
  obtain ⟨hWo, hWc, hWU, hWv⟩ := hSsub hWS
  exact hloc W hWo hWc hWU hWv

private theorem exists_covector_separating_family : ∀ (P n : ℕ), ∃ (N : ℕ) (b : Fin N → Covector (EuclideanSpace ℝ (Fin P)) n), ∀ w : NVector (EuclideanSpace ℝ (Fin P)) n, (∀ i, w (b i) = 0) → w = 0 := by
  intro P n
  let e : Module.Basis (Fin P) ℝ (EuclideanSpace ℝ (Fin P)) := (EuclideanSpace.basisFun (Fin P) ℝ).toBasis
  let Φ : Covector (EuclideanSpace ℝ (Fin P)) n →ₗ[ℝ] ((Fin n → Fin P) → ℝ) :=
    { toFun := fun α r => α (fun i => e (r i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hΦ : Function.Injective Φ := by
    intro α β h
    have hm : α.toContinuousMultilinearMap.toMultilinearMap =
        β.toContinuousMultilinearMap.toMultilinearMap :=
      Module.Basis.ext_multilinear (fun _ => e) (fun r => congrFun h r)
    ext v
    exact congrArg (fun m : MultilinearMap ℝ (fun _ : Fin n => EuclideanSpace ℝ (Fin P)) ℝ => m v) hm
  have : FiniteDimensional ℝ (Covector (EuclideanSpace ℝ (Fin P)) n) := FiniteDimensional.of_injective Φ hΦ
  let b := Module.finBasis ℝ (Covector (EuclideanSpace ℝ (Fin P)) n)
  refine ⟨Module.finrank ℝ (Covector (EuclideanSpace ℝ (Fin P)) n), b, ?_⟩
  intro w hw
  have hlin : (w : Covector (EuclideanSpace ℝ (Fin P)) n →ₗ[ℝ] ℝ) = 0 := b.ext (fun i => by simpa using hw i)
  ext α
  simpa using congrArg (fun l : Covector (EuclideanSpace ℝ (Fin P)) n →ₗ[ℝ] ℝ => l α) hlin

private theorem weighted_fundamental_lemma : ∀ (P : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin P))) (M W : Set (EuclideanSpace ℝ (Fin P))) (θ g : EuclideanSpace ℝ (Fin P) → ℝ) (C : ℝ), IsOpen W → NullMeasurableSet M μ → (∀ x ∈ M, 0 < θ x) → IntegrableOn θ (M ∩ W) μ → AEStronglyMeasurable g (μ.restrict M) → (∀ᵐ x ∂(μ.restrict M), |g x| ≤ C) → (∀ φ : EuclideanSpace ℝ (Fin P) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ W → ∫ x in M, θ x * (φ x * g x) ∂μ = 0) → ∀ᵐ x ∂(μ.restrict M), x ∈ W → g x = 0 := by
  intro P μ M W θ g C hW hM hpos hθ hg hgC hint
  have hfint : IntegrableOn (fun x => θ x * g x) W (μ.restrict M) := by
    rw [IntegrableOn, Measure.restrict_restrict hW.measurableSet, Set.inter_comm]
    have hθ' : Integrable θ (μ.restrict (M ∩ W)) := hθ
    have hg' : AEStronglyMeasurable g (μ.restrict (M ∩ W)) :=
      hg.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
    have hgC' : ∀ᵐ x ∂(μ.restrict (M ∩ W)), ‖g x‖ ≤ C := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hgC] with x hx
      simpa [Real.norm_eq_abs] using hx
    exact hθ'.mul_bdd hg' hgC'
  have hzero := hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero hfint.locallyIntegrableOn
    (fun φ hφ hφc hφW => by
      rw [← hint φ hφ hφc hφW]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [smul_eq_mul]
      ring)
  filter_upwards [hzero, ae_restrict_mem₀ hM] with x hx hxM hxW
  rcases mul_eq_zero.mp (hx hxW) with h | h
  · exact absurd h (hpos x hxM).ne'
  · exact h

private theorem local_null : ∀ (P n : ℕ) (U W : Set (EuclideanSpace ℝ (Fin P))) (T : CurrentOn U n) (M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n), IsOpen W → W ⊆ U → T.VanishesOn W → NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) → (∀ x ∈ M, 0 < θ x) → IntegrableOn θ (M ∩ W) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) → AEStronglyMeasurable ξ ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) → (∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), ‖ξ x‖ = 1) → (∀ ω : TestFormOn U n, T ω = rectifiableCurrentIntegral n M θ ξ ω) → (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (M ∩ W) = 0 := by
  intro P n U W T M θ ξ hW hWU hvan hM hpos hθ hξm hξ1 hrep
  have key : ∀ α : Covector (EuclideanSpace ℝ (Fin P)) n,
      ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), x ∈ W → ξ x α = 0 := by
    intro α
    refine weighted_fundamental_lemma P (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) M W θ
      (fun x => ξ x α) ‖α‖ hW hM hpos hθ ?_ ?_ ?_
    · exact (ContinuousLinearMap.apply ℝ ℝ α).continuous.comp_aestronglyMeasurable hξm
    · filter_upwards [hξ1] with x hx
      calc |ξ x α| = ‖ξ x α‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ξ x‖ * ‖α‖ := (ξ x).le_opNorm α
        _ = ‖α‖ := by rw [hx, one_mul]
    · intro φ hφ hφc hφW
      let ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n := fun x => φ x • α
      have hωs : IsSmoothForm ω := hφ.smul contDiff_const
      have hωc : HasCompactSupport ω := hφc.smul_right
      have hωW : tsupport ω ⊆ W := (tsupport_smul_subset_left φ (fun _ => α)).trans hφW
      let ωU : TestFormOn U n := ⟨ω, ⟨hωs, hωc⟩, hωW.trans hWU⟩
      have h0 : T ωU = 0 := hvan ωU hωW
      rw [hrep ωU] at h0
      simpa [rectifiableCurrentIntegral, ωU, ω, map_smul, smul_eq_mul] using h0
  obtain ⟨N, b, hb⟩ := exists_covector_separating_family P n
  have hall : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), ∀ i, x ∈ W → ξ x (b i) = 0 :=
    ae_all_iff.mpr fun i => key (b i)
  have hnotW : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), x ∉ W := by
    filter_upwards [hall, hξ1] with x hx h1 hxW
    rw [hb (ξ x) fun i => hx i hxW, ContinuousLinearMap.opNorm_zero] at h1
    exact zero_ne_one h1
  have hres : (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M W = 0 := by
    rw [ae_iff] at hnotW
    simpa using hnotW
  rwa [Measure.restrict_apply hW.measurableSet, Set.inter_comm] at hres

theorem simple_nvector_algebra : (∀ (P n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin P)), ‖simpleNVector v‖ ^ 2 = (Matrix.of fun i j => inner ℝ (v i) (v j)).det) ∧ ∀ (P n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → EuclideanSpace ℝ (Fin P)), simpleNVector (fun i => ∑ j, B i j • τ j) = B.det • simpleNVector τ := by
  have hframe : ∀ (P n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → EuclideanSpace ℝ (Fin P)),
      simpleNVector (fun i => ∑ j, B i j • τ j) = B.det • simpleNVector τ := by
    intro P n B τ
    ext α
    simp only [simpleNVector_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    set f : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ :=
      α.toAlternatingMap.compLinearMap (Fintype.linearCombination ℝ τ) with hf
    have h1 : f (fun i j => B i j) = α (fun i => ∑ j, B i j • τ j) := by
      simp [hf, Fintype.linearCombination_apply]
    have h2 : f (Pi.basisFun ℝ (Fin n)) = α τ := by
      simp [hf, Fintype.linearCombination_apply_single]
    rw [← h1, AlternatingMap.eq_smul_basis_det (Pi.basisFun ℝ (Fin n)) f,
      AlternatingMap.smul_apply, h2, Pi.basisFun_det, smul_eq_mul, mul_comm]
    rfl
  refine ⟨fun P n v => ?_, hframe⟩
  by_cases hv : LinearIndependent ℝ v
  · set W := Submodule.span ℝ (Set.range v) with hW_def
    have hW : Module.finrank ℝ W = n := by rw [finrank_span_eq_card hv, Fintype.card_fin]
    set b : OrthonormalBasis (Fin n) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
    set τ : Fin n → EuclideanSpace ℝ (Fin P) := fun j => (b j : EuclideanSpace ℝ (Fin P)) with hτ_def
    have hτ : Orthonormal ℝ τ := b.orthonormal.comp_linearIsometry W.subtypeₗᵢ
    have hvW : ∀ i, v i ∈ W := fun i => Submodule.subset_span (Set.mem_range_self i)
    set B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => inner ℝ (v i) (τ j) with hB_def
    have hvB : (fun i => ∑ j, B i j • τ j) = v := by
      funext i
      have h := congrArg Subtype.val (b.sum_repr' ⟨v i, hvW i⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] at h
      simpa [hB_def, hτ_def, real_inner_comm] using h
    have hgram : (Matrix.of fun i j => inner ℝ (v i) (v j)) = B * B.transpose := by
      ext i k
      have h := b.sum_inner_mul_inner ⟨v i, hvW i⟩ ⟨v k, hvW k⟩
      simp only [Submodule.coe_inner] at h
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, hB_def]
      rw [← h]
      simp [hτ_def, real_inner_comm]
    have hsv : ∀ α : Covector (EuclideanSpace ℝ (Fin P)) n, simpleNVector v α = B.det * α τ := by
      intro α
      rw [← hvB, hframe]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, simpleNVector_apply]
    have hup : ∀ α : Covector (EuclideanSpace ℝ (Fin P)) n, |α τ| ≤ ‖α‖ := by
      intro α
      have h := α.le_opNorm τ
      simp only [hτ.1, Finset.prod_const_one, mul_one, Real.norm_eq_abs] at h
      exact h
    set α₀ : Covector (EuclideanSpace ℝ (Fin P)) n := wedgeCovectors n fun i => innerSL ℝ (τ i) with hα₀_def
    have hα₀τ : α₀ τ = 1 := by
      rw [hα₀_def, wedgeCovectors_apply_det]
      have h : (Matrix.of fun i j => innerSL ℝ (τ i) (τ j)) = 1 := by
        ext i j
        simp [Matrix.one_apply, orthonormal_iff_ite.mp hτ i j]
      rw [h, Matrix.det_one]
    have hα₀ : ‖α₀‖ ≤ 1 := by
      refine ContinuousAlternatingMap.opNorm_le_bound _ zero_le_one fun u => ?_
      rw [one_mul, hα₀_def, wedgeCovectors_apply_det, Real.norm_eq_abs]
      set c : Fin n → EuclideanSpace ℝ (Fin n) :=
        fun j => WithLp.toLp 2 fun i => inner ℝ (τ i) (u j) with hc
      set e := EuclideanSpace.basisFun (Fin n) ℝ
      have hdet : (Matrix.of fun i j => innerSL ℝ (τ i) (u j)).det = e.toBasis.det c := by
        rw [Module.Basis.det_apply]
        congr 1
      have hHad : |e.toBasis.det c| ≤ ∏ j, ‖c j‖ := by
        have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) :=
          ⟨finrank_euclideanSpace_fin⟩
        rw [← e.toBasis.orientation.volumeForm_robust' e c]
        exact e.toBasis.orientation.abs_volumeForm_apply_le c
      have hBessel : ∀ j, ‖c j‖ ≤ ‖u j‖ := by
        intro j
        rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg (u j))]
        apply Real.sqrt_le_sqrt
        simpa [hc] using hτ.sum_inner_products_le (u j) (s := Finset.univ)
      rw [hdet]
      calc |e.toBasis.det c| ≤ ∏ j, ‖c j‖ := hHad
        _ ≤ ∏ j, ‖u j‖ := by gcongr with j; exact hBessel j
    have hnorm : ‖simpleNVector v‖ = |B.det| := by
      apply le_antisymm
      · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun α => ?_
        rw [hsv, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hup α) (abs_nonneg _)
      · calc |B.det| = ‖simpleNVector v α₀‖ := by rw [hsv, hα₀τ, mul_one, Real.norm_eq_abs]
          _ ≤ ‖simpleNVector v‖ * ‖α₀‖ := (simpleNVector v).le_opNorm α₀
          _ ≤ ‖simpleNVector v‖ * 1 :=
            mul_le_mul_of_nonneg_left hα₀ (ContinuousLinearMap.opNorm_nonneg _)
          _ = ‖simpleNVector v‖ := mul_one _
    rw [hnorm, hgram, Matrix.det_mul, Matrix.det_transpose, sq_abs, sq]
  · have h0 : ‖simpleNVector v‖ = 0 := by
      refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun α => ?_)
        (ContinuousLinearMap.opNorm_nonneg _)
      have hα : α v = 0 := α.toAlternatingMap.map_linearDependent v hv
      rw [simpleNVector_apply, hα, norm_zero, zero_mul]
    obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hv
    have hdet : (Matrix.of fun i j => inner ℝ (v i) (v j)).det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨g, fun h => hi₀ (congrFun h i₀), ?_⟩
      funext i
      have h := congrArg (inner ℝ (v i)) hg
      simp only [inner_sum, inner_smul_right, inner_zero_right] at h
      simpa [Matrix.mulVec, dotProduct, mul_comm] using h
    rw [h0, hdet, sq, mul_zero]

open scoped CompactlySupported in
private theorem countably_lipschitz_cover : ∀ (P Q : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)), LocallyLipschitzOn U f → ∃ (O : ℕ → Set (EuclideanSpace ℝ (Fin P))) (K : ℕ → ℝ≥0), (∀ i, IsOpen (O i)) ∧ U ⊆ ⋃ i, O i ∧ ∀ i, LipschitzOnWith (K i) f (O i ∩ U) := by
  intro P Q U f hf
  have hloc : ∀ x ∈ U, ∃ (o : Set (EuclideanSpace ℝ (Fin P))) (k : ℝ≥0),
      IsOpen o ∧ x ∈ o ∧ LipschitzOnWith k f (o ∩ U) := by
    intro x hx
    obtain ⟨k, t, ht, hft⟩ := hf hx
    obtain ⟨o, ho, hxo, hot⟩ := mem_nhdsWithin.1 ht
    exact ⟨o, k, ho, hxo, hft.mono hot⟩
  choose! o k ho hxo hfo using hloc
  obtain ⟨T, hTc, hTU, hUT⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_nhds_subcover o
    fun x hx => (ho x hx).mem_nhds (hxo x hx)
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · refine ⟨fun _ => ∅, fun _ => 0, fun _ => isOpen_empty, fun x hx => ?_, fun _ => ?_⟩
    · simpa using hUT hx
    · simp
  · obtain ⟨g, rfl⟩ := hTc.exists_eq_range hTne
    refine ⟨fun i => o (g i), fun i => k (g i), fun i => ho _ (hTU _ (mem_range_self i)),
      fun x hx => ?_, fun i => hfo _ (hTU _ (mem_range_self i))⟩
    obtain ⟨y, ⟨i, rfl⟩, hxy⟩ := mem_iUnion₂.1 (hUT hx)
    exact mem_iUnion.2 ⟨i, hxy⟩

private theorem locally_lipschitz_image_null : ∀ (P Q n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)), LocallyLipschitzOn U f → (∀ Z ⊆ U, (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) Z = 0 → (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (f '' Z) = 0) ∧ ∀ A ⊆ U, NullMeasurableSet A (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) → SigmaFinite ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict A) → NullMeasurableSet (f '' A) (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) := by
  intro P Q n U f hf
  obtain ⟨O, K, -, hUO, hK⟩ := countably_lipschitz_cover P Q U f hf
  have hnull : ∀ Z ⊆ U, (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) Z = 0 →
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (f '' Z) = 0 := by
    intro Z hZU hZ
    have hcover : f '' Z ⊆ ⋃ i, f '' (Z ∩ O i) := by
      rintro _ ⟨x, hxZ, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hUO (hZU hxZ))
      exact mem_iUnion.2 ⟨i, x, ⟨hxZ, hi⟩, rfl⟩
    refine measure_mono_null hcover (measure_iUnion_null fun i => nonpos_iff_eq_zero.1 ?_)
    calc (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (f '' (Z ∩ O i))
        ≤ (K i : ℝ≥0∞) ^ n * (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (Z ∩ O i) :=
          ((hK i).mono fun x hx => ⟨hx.2, hZU hx.1⟩).euclideanHausdorffMeasure_image_le n
      _ = 0 := by rw [measure_mono_null inter_subset_left hZ, mul_zero]
  refine ⟨hnull, fun A hAU hA hσ => ?_⟩
  obtain ⟨C, hCc, hCA, hAC⟩ := locally_lipschitz_image_inner_compact_approx P _ A hA hσ
  have hB : MeasurableSet (⋃ k, f '' C k) := MeasurableSet.iUnion fun k =>
    ((hCc k).image_of_continuousOn (hf.continuousOn.mono ((hCA k).trans hAU))).isClosed
      |>.measurableSet
  have hsplit : f '' A = (⋃ k, f '' C k) ∪ f '' (A \ ⋃ k, C k) := by
    rw [← image_iUnion, ← image_union, union_sdiff_cancel (iUnion_subset hCA)]
  rw [hsplit]
  exact hB.nullMeasurableSet.union (.of_null (hnull _ (sdiff_subset.trans hAU) hAC))

private theorem disjoint_lipschitz_pieces : ∀ (n Q : ℕ) (Ω D : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q)), IsOpen Ω → LocallyLipschitzOn Ω u → D ⊆ Ω → NullMeasurableSet D (volume : Measure (EuclideanSpace ℝ (Fin n))) → ∃ (V B : ℕ → Set (EuclideanSpace ℝ (Fin n))) (K : ℕ → ℝ≥0), (∀ m, IsOpen (V m)) ∧ (∀ m, V m ⊆ Ω) ∧ (∀ m, LipschitzOnWith (K m) u (V m)) ∧ (∀ m, B m ⊆ D ∩ V m) ∧ Pairwise (Function.onFun Disjoint B) ∧ (∀ m, NullMeasurableSet (B m) (volume : Measure (EuclideanSpace ℝ (Fin n)))) ∧ D ⊆ ⋃ m, B m := by
  intro n Q Ω D u hΩ hu hDΩ hD
  obtain ⟨O, K, hO, hΩO, hK⟩ := countably_lipschitz_cover n Q Ω u hu
  have hVo : ∀ m, IsOpen (O m ∩ Ω) := fun m => (hO m).inter hΩ
  have hΩV : Ω ⊆ ⋃ m, O m ∩ Ω := fun x hx => by
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hΩO hx)
    exact mem_iUnion.2 ⟨m, hm, hx⟩
  refine ⟨fun m => O m ∩ Ω, fun m => D ∩ disjointed (fun m => O m ∩ Ω) m, K, hVo,
    fun m => inter_subset_right, hK,
    fun m => inter_subset_inter_right D (disjointed_subset (fun m => O m ∩ Ω) m),
    fun i j hij => Disjoint.mono inter_subset_right inter_subset_right
      (disjoint_disjointed (fun m => O m ∩ Ω) hij),
    fun m => hD.inter
      (MeasurableSet.disjointed (fun m => (hVo m).measurableSet) m).nullMeasurableSet,
    fun x hx => ?_⟩
  have hxW : x ∈ ⋃ m, disjointed (fun m => O m ∩ Ω) m := by
    rw [iUnion_disjointed]
    exact hΩV (hDΩ hx)
  obtain ⟨m, hm⟩ := mem_iUnion.1 hxW
  exact mem_iUnion.2 ⟨m, hx, hm⟩

theorem rectifiable_support_null : ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (T : CurrentOn U n) (M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n), IsRectifiableTriple U n M θ ξ → (∀ ω : TestFormOn U n, T ω = rectifiableCurrentIntegral n M θ ξ ω) → (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (M \ T.support) = 0 := by
  intro P n U T M θ ξ hM hT
  have hξ : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), ‖ξ x‖ = 1 := by
    filter_upwards [hM.orients] with x hx
    obtain ⟨τ, hτ, -, hξx⟩ := hx
    have hgram : (Matrix.of fun i j => inner ℝ (τ i) (τ j)) = 1 := by
      ext i j
      simp [Matrix.one_apply, orthonormal_iff_ite.mp hτ i j]
    have hτ1 : ‖simpleNVector τ‖ = 1 := by
      refine (pow_eq_one_iff_of_nonneg (ContinuousLinearMap.opNorm_nonneg _) two_ne_zero).mp ?_
      rw [simple_nvector_algebra.1, hgram, Matrix.det_one]
    rcases hξx with h | h
    · rw [h, hτ1]
    · rw [h, ContinuousLinearMap.opNorm_neg, hτ1]
  refine null_diff_support_of_local_null P n U T M _ hM.subset
    fun W hW hWc hWU hTW => ?_
  exact local_null P n U W T M θ ξ hW (subset_closure.trans hWU) hTW
    hM.nullMeasurableSet hM.pos
    ((hM.integrableOn _ hWc hWU).mono_set (Set.inter_subset_inter_right M subset_closure))
    hM.aestronglyMeasurable hξ hT

private theorem chart_preimage_null : ∀ (P n : ℕ) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)) (Ω : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ), 0 < c → (∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → ∀ Z : Set (EuclideanSpace ℝ (Fin P)), (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) Z = 0 → (volume : Measure (EuclideanSpace ℝ (Fin n))) (Ω ∩ Φ ⁻¹' Z) = 0 := by
  intro P n Φ Ω c hc hΦ Z hZ
  have hinj : InjOn Φ Ω := by
    intro w hw w' hw' h
    have h1 := hΦ w hw w' hw'
    rw [h, sub_self, norm_zero] at h1
    have h2 : ‖w - w'‖ ≤ 0 := by
      by_contra h3
      exact absurd h1 (not_le.mpr (mul_pos hc (lt_of_not_ge h3)))
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
  set Ψ := Function.invFunOn Φ Ω
  have hleft : LeftInvOn Ψ Φ Ω := hinj.leftInvOn_invFunOn
  have hlip : LipschitzOnWith (Real.toNNReal c⁻¹) Ψ (Φ '' Ω) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
    rw [hleft hw, hleft hw', dist_eq_norm, dist_eq_norm,
      Real.coe_toNNReal _ (inv_nonneg.mpr hc.le), inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact hΦ w hw w' hw'
  have hsub : Ω ∩ Φ ⁻¹' Z ⊆ Ψ '' (Φ '' Ω ∩ Z) := by
    rintro w ⟨hw, hwZ⟩
    exact ⟨Φ w, ⟨⟨w, hw, rfl⟩, hwZ⟩, hleft hw⟩
  have himg : (μHE[n] : Measure (EuclideanSpace ℝ (Fin n))) (Ψ '' (Φ '' Ω ∩ Z)) = 0 := by
    have h1 := (hlip.mono fun _ hy => hy.1).euclideanHausdorffMeasure_image_le (A := Φ '' Ω ∩ Z) n
    have h2 : (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (Φ '' Ω ∩ Z) = 0 :=
      measure_mono_null (fun _ hy => hy.2) hZ
    rw [h2, mul_zero] at h1
    exact nonpos_iff_eq_zero.mp h1
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact measure_mono_null hsub himg

private theorem jacobian_identity : ((∀ (P n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin P)), ‖simpleNVector v‖ ^ 2 = (Matrix.of fun i j => inner ℝ (v i) (v j)).det) ∧ ∀ (P n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → EuclideanSpace ℝ (Fin P)), simpleNVector (fun i => ∑ j, B i j • τ j) = B.det • simpleNVector τ) → ∀ (P Q n : ℕ) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin P)) (τ : Fin n → EuclideanSpace ℝ (Fin P)) (ξ : NVector (EuclideanSpace ℝ (Fin P)) n) (L : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q)), Orthonormal ℝ τ → (∀ v, A v ∈ Submodule.span ℝ (range τ)) → (ξ = simpleNVector τ ∨ ξ = -simpleNVector τ) → ‖nVectorPushforward n L ξ‖ * Real.sqrt (Matrix.of fun i j => inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single j 1))).det = Real.sqrt (Matrix.of fun i j => inner ℝ (L (A (EuclideanSpace.single i 1))) (L (A (EuclideanSpace.single j 1)))).det := by
  rintro ⟨hS1, hS2⟩ P Q n A τ ξ L hτ hA hξ
  let B : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i k => inner ℝ (τ k) (A (EuclideanSpace.single i 1))
  have hexp : ∀ i, A (EuclideanSpace.single i 1) = ∑ k, B i k • τ k := by
    intro i
    obtain ⟨c, hc⟩ :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hA (EuclideanSpace.single i 1))
    have hcoef : ∀ k, B i k = c k := fun k => by
      change inner ℝ (τ k) (A (EuclideanSpace.single i 1)) = c k
      rw [← hc]
      exact hτ.inner_right_fintype c k
    simp only [hcoef]
    exact hc.symm
  have h2 : simpleNVector (fun i => A (EuclideanSpace.single i 1)) =
      B.det • simpleNVector τ := by
    rw [← hS2 P n B τ]
    exact congrArg simpleNVector (funext hexp)
  have h3 : simpleNVector (fun i => L (A (EuclideanSpace.single i 1))) =
      B.det • nVectorPushforward n L (simpleNVector τ) := by
    have hpush : simpleNVector (fun i => L (A (EuclideanSpace.single i 1))) =
        nVectorPushforward n L (simpleNVector fun i => A (EuclideanSpace.single i 1)) :=
      (nVectorPushforward_simple L _).symm
    rw [hpush, h2]
    ext ω
    rfl
  have h4 : ‖nVectorPushforward n L ξ‖ = ‖nVectorPushforward n L (simpleNVector τ)‖ := by
    rcases hξ with rfl | rfl
    · rfl
    · have hneg : nVectorPushforward n L (-simpleNVector τ) =
          -nVectorPushforward n L (simpleNVector τ) := by
        ext ω
        rfl
      rw [hneg, ContinuousLinearMap.opNorm_neg]
  have h5 : ∀ (R : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin R)),
      Real.sqrt (Matrix.of fun i j => inner ℝ (v i) (v j)).det = ‖simpleNVector v‖ := by
    intro R v
    rw [← hS1 R n v, Real.sqrt_sq (ContinuousLinearMap.opNorm_nonneg _)]
  have h6 : ‖simpleNVector τ‖ = 1 := by
    have hG : (Matrix.of fun i j => inner ℝ (τ i) (τ j)) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      rw [Matrix.of_apply, orthonormal_iff_ite.mp hτ i j, Matrix.one_apply]
    rw [← h5 P τ, hG, Matrix.det_one, Real.sqrt_one]
  have h7 : ∀ (R : ℕ) (c : ℝ) (w : NVector (EuclideanSpace ℝ (Fin R)) n), ‖c • w‖ = |c| * ‖w‖ := by
    intro R c w
    have hle : ∀ (d : ℝ) (u : NVector (EuclideanSpace ℝ (Fin R)) n), ‖d • u‖ ≤ |d| * ‖u‖ := fun d u => by
      have := ContinuousLinearMap.opNorm_smul_le d u
      rwa [Real.norm_eq_abs] at this
    rcases eq_or_ne c 0 with rfl | hc
    · rw [zero_smul, abs_zero, zero_mul]
      exact ContinuousLinearMap.opNorm_zero
    · refine le_antisymm (hle c w) ?_
      have hinv := hle c⁻¹ (c • w)
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at hinv
      have hcpos : 0 < |c| := abs_pos.mpr hc
      calc |c| * ‖w‖ ≤ |c| * (|c|⁻¹ * ‖c • w‖) := mul_le_mul_of_nonneg_left hinv hcpos.le
        _ = ‖c • w‖ := by rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]
  rw [h5 P (fun i => A (EuclideanSpace.single i 1)),
    h5 Q (fun i => L (A (EuclideanSpace.single i 1))), h2, h3, h7, h7, h6, h4]
  ring

private theorem chart_jacobian_ae : ((∀ (P n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin P)), ‖simpleNVector v‖ ^ 2 = (Matrix.of fun i j => inner ℝ (v i) (v j)).det) ∧ ∀ (P n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → EuclideanSpace ℝ (Fin P)), simpleNVector (fun i => ∑ j, B i j • τ j) = B.det • simpleNVector τ) → ∀ (P Q n : ℕ) (U M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (L : EuclideanSpace ℝ (Fin P) → (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q))) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)) (Ω : Set (EuclideanSpace ℝ (Fin n))), IsRectifiableTriple U n M θ ξ → IsOpen Ω → ContDiff ℝ 1 Φ → (∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → (∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Ω ∩ Φ ⁻¹' M)), HasWeightedApproximateTangentSpaceAt n M θ (Φ w) (LinearMap.range (fderiv ℝ Φ w).toLinearMap) ∧ HasFDerivAt (f ∘ Φ) ((L (Φ w)).comp (fderiv ℝ Φ w)) w) → ∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Ω ∩ Φ ⁻¹' M)), ‖nVectorPushforward n (L (Φ w)) (ξ (Φ w))‖ₑ * ENNReal.ofReal (Real.sqrt (Matrix.of fun i j => inner ℝ (fderiv ℝ Φ w (EuclideanSpace.single i 1)) (fderiv ℝ Φ w (EuclideanSpace.single j 1))).det) = ENNReal.ofReal (Real.sqrt (Matrix.of fun i j => inner ℝ (fderiv ℝ (f ∘ Φ) w (EuclideanSpace.single i 1)) (fderiv ℝ (f ∘ Φ) w (EuclideanSpace.single j 1))).det) := by
  intro hS P Q n U M θ ξ f L Φ Ω hM hΩ hΦ hanti hae
  obtain ⟨c, hc, hΦc⟩ := hanti
  have hSnm : NullMeasurableSet (Ω ∩ Φ ⁻¹' M) (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    obtain ⟨B, hBM, hB, hBae⟩ := hM.nullMeasurableSet.exists_measurable_subset_ae_eq
    have hnull : (volume : Measure (EuclideanSpace ℝ (Fin n))) (Ω ∩ Φ ⁻¹' (M \ B)) = 0 :=
      chart_preimage_null P n Φ Ω c hc hΦc _ (ae_eq_set.mp hBae).2
    have heq : Ω ∩ Φ ⁻¹' M = (Ω ∩ Φ ⁻¹' B) ∪ (Ω ∩ Φ ⁻¹' (M \ B)) := by
      ext w
      by_cases hwB : Φ w ∈ B
      · simp [hwB, hBM hwB]
      · simp [hwB]
    rw [heq]
    exact (hΩ.measurableSet.inter (hB.preimage hΦ.continuous.measurable)).nullMeasurableSet.union
      (NullMeasurableSet.of_null hnull)
  have hor := ae_iff.mp ((ae_restrict_iff'₀ hM.nullMeasurableSet).mp hM.orients)
  have hpull := measure_eq_zero_iff_ae_notMem.mp
    (chart_preimage_null P n Φ Ω c hc hΦc _ hor)
  filter_upwards [hae, ae_restrict_of_ae hpull, ae_restrict_mem₀ hSnm] with w hw hwG hwS
  obtain ⟨htan, hder⟩ := hw
  obtain ⟨τ, hτ, hτtan, hξ⟩ : ∃ τ : Fin n → EuclideanSpace ℝ (Fin P), Orthonormal ℝ τ ∧
      HasWeightedApproximateTangentSpaceAt n M θ (Φ w) (Submodule.span ℝ (range τ)) ∧
      (ξ (Φ w) = simpleNVector τ ∨ ξ (Φ w) = -simpleNVector τ) := by
    by_contra hcon
    exact hwG ⟨hwS.1, fun himp => hcon (himp hwS.2)⟩
  have hrange := htan.unique (hM.pos _ hwS.2).ne' hτtan
  have hA : ∀ v, fderiv ℝ Φ w v ∈ Submodule.span ℝ (range τ) := fun v => by
    rw [← hrange]
    exact LinearMap.mem_range_self _ v
  have hJ := jacobian_identity hS P Q n (fderiv ℝ Φ w) τ (ξ (Φ w))
    (L (Φ w)) hτ hA hξ
  rw [hder.fderiv, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact congrArg ENNReal.ofReal hJ

private theorem fiber_sum_glue : ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) (f : X → Y) (h F : X → ℝ≥0∞) (A Z : Set X) (B : ℕ → Set X), (∀ m, B m ⊆ A) → Pairwise (Function.onFun Disjoint B) → (∀ m, NullMeasurableSet (B m) μ) → (A ⊆ Z ∪ ⋃ m, B m) → μ Z = 0 → ν (f '' Z) = 0 → (∀ m, AEMeasurable (fun y => ∑' x : {x : X // x ∈ B m ∧ f x = y}, h x) ν ∧ ∫⁻ x in B m, F x ∂μ = ∫⁻ y, ∑' x : {x : X // x ∈ B m ∧ f x = y}, h x ∂ν) → AEMeasurable (fun y => ∑' x : {x : X // x ∈ A ∧ f x = y}, h x) ν ∧ ∫⁻ x in A, F x ∂μ = ∫⁻ y, ∑' x : {x : X // x ∈ A ∧ f x = y}, h x ∂ν := by
  intro X Y _ _ μ ν f h F A Z B hBA hdisj hBm hcov hZ hfZ hg
  have hpt : ∀ y ∉ f '' Z, ∑' x : {x : X // x ∈ A ∧ f x = y}, h x =
      ∑' m, ∑' x : {x : X // x ∈ B m ∧ f x = y}, h x := by
    intro y hy
    have he : {x | x ∈ A ∧ f x = y} = ⋃ m, {x | x ∈ B m ∧ f x = y} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨hxA, rfl⟩
        rcases hcov hxA with hxZ | hxB
        · exact absurd ⟨x, hxZ, rfl⟩ hy
        · obtain ⟨m, hm⟩ := mem_iUnion.mp hxB
          exact ⟨m, hm, rfl⟩
      · rintro ⟨m, hm, rfl⟩
        exact ⟨hBA m hm, rfl⟩
    have hd : univ.PairwiseDisjoint fun m => {x | x ∈ B m ∧ f x = y} :=
      fun i _ j _ hij => (hdisj hij).mono (fun _ hx => hx.1) (fun _ hx => hx.1)
    change ∑' x : ({x | x ∈ A ∧ f x = y} : Set X), h x =
      ∑' m, ∑' x : ({x | x ∈ B m ∧ f x = y} : Set X), h x
    rw [he]
    exact ENNReal.tsum_biUnion hd
  have hae : (fun y => ∑' x : {x : X // x ∈ A ∧ f x = y}, h x) =ᵐ[ν]
      fun y => ∑' m, ∑' x : {x : X // x ∈ B m ∧ f x = y}, h x := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hfZ] with y hy using hpt y hy
  refine ⟨(AEMeasurable.tsum fun m => (hg m).1).congr hae.symm, ?_⟩
  have hAe : A =ᵐ[μ] ⋃ m, B m := by
    refine ae_eq_set.mpr ⟨measure_mono_null ?_ hZ, ?_⟩
    · rintro x ⟨hxA, hxB⟩
      exact (hcov hxA).resolve_right hxB
    · rw [sdiff_eq_empty.mpr (iUnion_subset hBA), measure_empty]
  rw [Measure.restrict_congr_set hAe, lintegral_iUnion₀ hBm hdisj.aedisjoint F,
    lintegral_congr_ae hae, lintegral_tsum fun m => (hg m).1]
  exact tsum_congr fun m => (hg m).2

private theorem ae_eq_of_hasFDerivWithinAt {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {s : Set E} (hs : MeasurableSet s) {f : E → F} {L Q : E → E →L[ℝ] F}
    (hL : ∀ x ∈ s, HasFDerivWithinAt f (L x) s x)
    (hQ : ∀ x ∈ s, HasFDerivWithinAt f (Q x) s x) :
    L =ᵐ[volume.restrict s] Q := by
  have ha : _root_.ApproximatesLinearOn (fun _ : E => (0 : F))
      (0 : E →L[ℝ] F) s 0 := by
    intro x hx y hy
    simp
  have hz := ha.norm_fderiv_sub_le_of_arbitrary_codomain volume hs (fun x => L x - Q x)
    (fun x hx => ((hL x hx).sub (hQ x hx)).congr
      (fun y _ => (sub_self (f y)).symm) (sub_self (f x)).symm)
  filter_upwards [hz] with x hx
  have hn : ‖L x - Q x‖₊ = 0 := le_antisymm (by simpa only [sub_zero] using hx) bot_le
  exact sub_eq_zero.mp (nnnorm_eq_zero.mp hn)

private theorem ae_fderivWithin_eq_of_lipschitz_extension {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {s : Set E} (hs : NullMeasurableSet s volume) {f g : E → F} {K : ℝ≥0}
    (hg : LipschitzWith K g) (hfg : EqOn f g s) :
    fderivWithin ℝ f s =ᵐ[volume.restrict s] fderiv ℝ g := by
  have hgood : NullMeasurableSet (s ∩ {x | DifferentiableAt ℝ g x}) volume :=
    hs.inter (measurableSet_of_differentiableAt ℝ g).nullMeasurableSet
  obtain ⟨t, hts, ht, htae⟩ := hgood.exists_measurable_subset_ae_eq
  have he : t =ᵐ[volume] s := htae.trans (by
    filter_upwards [hg.ae_differentiableAt (μ := volume)] with x hx
    simp only [mem_inter_iff, mem_ofPred_eq, hx, and_true])
  have hder (x : E) (hx : x ∈ t) :
      HasFDerivWithinAt f (fderiv ℝ g x) s x :=
    (hts hx).2.hasFDerivAt.hasFDerivWithinAt.congr hfg (hfg (hts hx).1)
  have hd₁ (x : E) (hx : x ∈ t) :
      HasFDerivWithinAt f (fderivWithin ℝ f s x) t x :=
    (hder x hx).differentiableWithinAt.hasFDerivWithinAt.mono
      (fun _ hy => (hts hy).1)
  have hd₂ (x : E) (hx : x ∈ t) :
      HasFDerivWithinAt f (fderiv ℝ g x) t x :=
    (hder x hx).mono (fun _ hy => (hts hy).1)
  have h := ae_eq_of_hasFDerivWithinAt ht hd₁ hd₂
  rwa [Measure.restrict_congr_set he] at h

theorem local_lipschitz_area : ∀ (n Q : ℕ) (Ω D : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q)) (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞), IsOpen Ω → LocallyLipschitzOn Ω u → D ⊆ Ω → NullMeasurableSet D (volume : Measure (EuclideanSpace ℝ (Fin n))) → AEMeasurable w ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict D) → AEMeasurable (fun y => ∑' x : {x : EuclideanSpace ℝ (Fin n) // x ∈ D ∧ u x = y}, w x) (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) ∧ ∫⁻ x in D, w x * ENNReal.ofReal (Real.sqrt (Matrix.of fun i j => inner ℝ (fderiv ℝ u x (EuclideanSpace.single i 1)) (fderiv ℝ u x (EuclideanSpace.single j 1))).det) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) = ∫⁻ y, ∑' x : {x : EuclideanSpace ℝ (Fin n) // x ∈ D ∧ u x = y}, w x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) := by
  intro n Q Ω D u w hΩ hu hDΩ hD hw
  have hJ : ∀ T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Q), (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin Q)).normDet =
      Real.sqrt (Matrix.of fun i j => inner ℝ (T (EuclideanSpace.single i 1))
        (T (EuclideanSpace.single j 1))).det := by
    intro T
    have h := (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin Q)).normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin n) ℝ)
    simp only [EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
      RCLike.ofReal_real_eq_id, id_eq] at h
    rw [← Real.sqrt_sq (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin Q)).normDet_nonneg, h]
    rfl
  obtain ⟨V, B, K, hVo, -, hK, hBDV, hBd, hBm, hDB⟩ :=
    disjoint_lipschitz_pieces n Q Ω D u hΩ hu hDΩ hD
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hpiece : ∀ m, AEMeasurable (fun y => ∑' x : {x : EuclideanSpace ℝ (Fin n) // x ∈ B m ∧ u x = y}, w x)
        (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) ∧
      ∫⁻ x in B m, w x * ENNReal.ofReal (Real.sqrt (Matrix.of fun i j =>
        inner ℝ (fderiv ℝ u x (EuclideanSpace.single i 1))
          (fderiv ℝ u x (EuclideanSpace.single j 1))).det) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) =
        ∫⁻ y, ∑' x : {x : EuclideanSpace ℝ (Fin n) // x ∈ B m ∧ u x = y}, w x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) := by
    intro m
    have hBV : B m ⊆ V m := fun x hx => (hBDV m hx).2
    have hL : LipschitzOnWith (K m) u (B m) := (hK m).mono hBV
    have hwm : AEMeasurable w ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (B m)) :=
      hw.mono_set fun x hx => (hBDV m hx).1
    have hmeas :=
      DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.aemeasurable_weightedFiberSum_lipschitzOn (hBm m) hL hwm
    have harea :=
      DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.weighted_area_formula_lipschitzOn_fiber_sum (hBm m) hL hwm
    rw [hdim] at hmeas harea
    refine ⟨hmeas, Eq.trans ?_ harea.symm⟩
    obtain ⟨g, L, hg, hug⟩ :=
      (hK m).exists_lipschitz_extension
    have hder := ae_fderivWithin_eq_of_lipschitz_extension (hBm m) hg
      (hug.mono hBV)
    refine lintegral_congr_ae ?_
    filter_upwards [hder, ae_restrict_mem₀ (hBm m)] with x hx hxB
    have hxg : fderiv ℝ u x = fderiv ℝ g x :=
      (Filter.eventuallyEq_of_mem ((hVo m).mem_nhds (hBV hxB)) hug).fderiv_eq
    rw [DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.areaJacobianWithin, hx, ← hxg, hJ, mul_comm]
  exact fiber_sum_glue (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin Q)) volume μHE[n] u w
    (fun x => w x * ENNReal.ofReal (Real.sqrt (Matrix.of fun i j =>
      inner ℝ (fderiv ℝ u x (EuclideanSpace.single i 1))
        (fderiv ℝ u x (EuclideanSpace.single j 1))).det))
    D ∅ B (fun m => (hBDV m).trans inter_subset_left) hBd hBm (hDB.trans subset_union_right)
    measure_empty (by rw [image_empty, measure_empty]) hpiece

theorem chart_change_of_variables : ∀ (P n : ℕ) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)) (Ω : Set (EuclideanSpace ℝ (Fin n))) (A : Set (EuclideanSpace ℝ (Fin P))) (g : EuclideanSpace ℝ (Fin P) → ℝ≥0∞), IsOpen Ω → (∃ K : ℝ≥0, LipschitzOnWith K Φ Ω) → (∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → A ⊆ Φ '' Ω → NullMeasurableSet A (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) → AEMeasurable g ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict A) → NullMeasurableSet (Ω ∩ Φ ⁻¹' A) (volume : Measure (EuclideanSpace ℝ (Fin n))) ∧ AEMeasurable (fun w => g (Φ w)) ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Ω ∩ Φ ⁻¹' A)) ∧ ∫⁻ x in A, g x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) = ∫⁻ w in Ω ∩ Φ ⁻¹' A, g (Φ w) * ENNReal.ofReal (Real.sqrt (Matrix.of fun i j => inner ℝ (fderiv ℝ Φ w (EuclideanSpace.single i 1)) (fderiv ℝ Φ w (EuclideanSpace.single j 1))).det) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  intro P n Φ Ω A g hΩ ⟨K, hK⟩ ⟨c, hc, hΦ⟩ hAΩ hA hg
  have hinj : InjOn Φ Ω := by
    intro w hw w' hw' h
    have h1 := hΦ w hw w' hw'
    rw [h, sub_self, norm_zero] at h1
    have h2 : ‖w - w'‖ ≤ 0 := by
      by_contra h3
      exact absurd h1 (not_le.mpr (mul_pos hc (lt_of_not_ge h3)))
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
  have hcont : ContinuousOn Φ Ω := hK.continuousOn
  classical
  have hborel : ∀ B : Set (EuclideanSpace ℝ (Fin P)), MeasurableSet B → MeasurableSet (Ω ∩ Φ ⁻¹' B) := by
    intro B hB
    have hm : Measurable (Ω.piecewise Φ (fun _ => (0 : EuclideanSpace ℝ (Fin P)))) :=
      hcont.measurable_piecewise continuousOn_const hΩ.measurableSet
    have heq : Ω ∩ Φ ⁻¹' B = Ω ∩ (Ω.piecewise Φ (fun _ => (0 : EuclideanSpace ℝ (Fin P)))) ⁻¹' B := by
      ext w
      simp only [mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨hw, hwB⟩
        exact ⟨hw, by rwa [Set.piecewise_eq_of_mem _ _ _ hw]⟩
      · rintro ⟨hw, hwB⟩
        exact ⟨hw, by rwa [Set.piecewise_eq_of_mem _ _ _ hw] at hwB⟩
    rw [heq]
    exact hΩ.measurableSet.inter (hm hB)
  obtain ⟨B, hBA, hBm, hBae⟩ := hA.exists_measurable_subset_ae_eq
  have hnull : (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (A \ B) = 0 := (ae_eq_set.mp hBae).2
  have hD : NullMeasurableSet (Ω ∩ Φ ⁻¹' A) (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    have hsplit : Ω ∩ Φ ⁻¹' A = (Ω ∩ Φ ⁻¹' B) ∪ (Ω ∩ Φ ⁻¹' (A \ B)) := by
      ext w
      simp only [mem_inter_iff, mem_preimage, mem_union, Set.mem_sdiff]
      constructor
      · rintro ⟨hw, hwA⟩
        by_cases hwB : Φ w ∈ B
        · exact Or.inl ⟨hw, hwB⟩
        · exact Or.inr ⟨hw, hwA, hwB⟩
      · rintro (⟨hw, hwB⟩ | ⟨hw, hwA, -⟩)
        · exact ⟨hw, hBA hwB⟩
        · exact ⟨hw, hwA⟩
    rw [hsplit]
    exact (hborel B hBm).nullMeasurableSet.union
      (NullMeasurableSet.of_null (chart_preimage_null P n Φ Ω c hc hΦ _ hnull))
  have hgae : AEMeasurable (fun w => g (Φ w))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Ω ∩ Φ ⁻¹' A)) := by
    have hZ : (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) ({x | g x ≠ hg.mk g x} ∩ A) = 0 := by
      rw [← Measure.restrict_apply₀' hA]
      exact hg.ae_eq_mk
    have hpre := chart_preimage_null P n Φ Ω c hc hΦ _ hZ
    have hΦae : AEMeasurable Φ ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Ω ∩ Φ ⁻¹' A)) :=
      (hcont.aemeasurable hΩ.measurableSet).mono_measure
        (Measure.restrict_mono inter_subset_left le_rfl)
    refine (hg.measurable_mk.comp_aemeasurable hΦae).congr ?_
    have h1 : ∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Ω ∩ Φ ⁻¹' A)),
        w ∈ Ω ∩ Φ ⁻¹' A := ae_restrict_mem₀ hD
    have h2 : ∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Ω ∩ Φ ⁻¹' A)),
        w ∉ Ω ∩ Φ ⁻¹' ({x | g x ≠ hg.mk g x} ∩ A) :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hpre)
    filter_upwards [h1, h2] with w hw1 hw2
    simp only [Function.comp_apply]
    by_contra hne
    exact hw2 ⟨hw1.1, Ne.symm hne, hw1.2⟩
  have hloc : LocallyLipschitzOn Ω Φ := fun _ _ => ⟨K, Ω, self_mem_nhdsWithin, hK⟩
  obtain ⟨-, harea⟩ := local_lipschitz_area n P Ω (Ω ∩ Φ ⁻¹' A) Φ
    (fun w => g (Φ w)) hΩ hloc inter_subset_left hD hgae
  have hfib : ∀ y, (∑' x : {x : EuclideanSpace ℝ (Fin n) // x ∈ Ω ∩ Φ ⁻¹' A ∧ Φ x = y}, g (Φ x)) =
      A.indicator g y := by
    intro y
    by_cases hy : y ∈ A
    · obtain ⟨w₀, hw₀, rfl⟩ := hAΩ hy
      rw [indicator_of_mem hy,
        tsum_eq_single (⟨w₀, ⟨hw₀, hy⟩, rfl⟩ : {x : EuclideanSpace ℝ (Fin n) // x ∈ Ω ∩ Φ ⁻¹' A ∧ Φ x = Φ w₀})]
      intro b hb
      exact absurd (Subtype.ext (hinj b.2.1.1 hw₀ b.2.2)) hb
    · rw [indicator_of_notMem hy]
      have : IsEmpty {x : EuclideanSpace ℝ (Fin n) // x ∈ Ω ∩ Φ ⁻¹' A ∧ Φ x = y} :=
        ⟨fun x => hy (x.2.2 ▸ x.2.1.2)⟩
      exact tsum_empty
  refine ⟨hD, hgae, ?_⟩
  rw [harea, ← lintegral_indicator₀ hA]
  exact lintegral_congr fun y => (hfib y).symm

private theorem chart_area_formula : ∀ (P Q n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)) (Ω : Set (EuclideanSpace ℝ (Fin n))) (J h : EuclideanSpace ℝ (Fin P) → ℝ≥0∞) (A : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → LocallyLipschitzOn U f → IsOpen Ω → (∃ K : ℝ≥0, LipschitzOnWith K Φ Ω) → (∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → A ⊆ U → A ⊆ Φ '' Ω → NullMeasurableSet A (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) → AEMeasurable h ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict A) → AEMeasurable J ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict A) → (∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Ω ∩ Φ ⁻¹' A)), J (Φ w) * ENNReal.ofReal (Real.sqrt (Matrix.of fun i j => inner ℝ (fderiv ℝ Φ w (EuclideanSpace.single i 1)) (fderiv ℝ Φ w (EuclideanSpace.single j 1))).det) = ENNReal.ofReal (Real.sqrt (Matrix.of fun i j => inner ℝ (fderiv ℝ (f ∘ Φ) w (EuclideanSpace.single i 1)) (fderiv ℝ (f ∘ Φ) w (EuclideanSpace.single j 1))).det)) → AEMeasurable (fun y => ∑' x : {x : EuclideanSpace ℝ (Fin P) // x ∈ A ∧ f x = y}, h x) (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) ∧ ∫⁻ x in A, h x * J x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) = ∫⁻ y, ∑' x : {x : EuclideanSpace ℝ (Fin P) // x ∈ A ∧ f x = y}, h x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) := by
  intro P Q n U f Φ Ω J h A hU hf hΩ hΦL hΦc hAU hAΦ hA hh hJ hJac
  obtain ⟨K, hK⟩ := hΦL
  obtain ⟨c, hc, hcΦ⟩ := hΦc
  have hinj : InjOn Φ Ω := by
    intro w hw w' hw' hww'
    have h1 := hcΦ w hw w' hw'
    rw [hww', sub_self, norm_zero] at h1
    have h2 : ‖w - w'‖ ≤ 0 := by nlinarith [norm_nonneg (w - w')]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
  have hΦcont : ContinuousOn Φ Ω := hK.continuousOn
  obtain ⟨hDm, -, hcov⟩ := chart_change_of_variables P n Φ Ω A
    (fun x => h x * J x) hΩ ⟨K, hK⟩ ⟨c, hc, hcΦ⟩ hAΦ hA (hh.mul hJ)
  obtain ⟨-, hhΦ, -⟩ := chart_change_of_variables P n Φ Ω A h hΩ ⟨K, hK⟩
    ⟨c, hc, hcΦ⟩ hAΦ hA hh
  have hsub : ∫⁻ x in A, h x * J x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) =
      ∫⁻ w in Ω ∩ Φ ⁻¹' A, h (Φ w) * ENNReal.ofReal (Real.sqrt (Matrix.of fun i j =>
        inner ℝ (fderiv ℝ (f ∘ Φ) w (EuclideanSpace.single i 1))
          (fderiv ℝ (f ∘ Φ) w (EuclideanSpace.single j 1))).det) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [hcov]
    refine lintegral_congr_ae ?_
    filter_upwards [hJac] with w hw
    exact (mul_assoc _ _ _).trans (congrArg (h (Φ w) * ·) hw)
  have hΩ' : IsOpen (Ω ∩ Φ ⁻¹' U) := hΦcont.isOpen_inter_preimage hΩ hU
  have hDΩ' : Ω ∩ Φ ⁻¹' A ⊆ Ω ∩ Φ ⁻¹' U := fun w hw => ⟨hw.1, hAU hw.2⟩
  have hfΦ : LocallyLipschitzOn (Ω ∩ Φ ⁻¹' U) (f ∘ Φ) := by
    intro w hw
    obtain ⟨K', t, ht, hft⟩ := hf (show Φ w ∈ U from hw.2)
    have htend : Tendsto Φ (𝓝[Ω ∩ Φ ⁻¹' U] w) (𝓝[U] (Φ w)) :=
      ((hΦcont w hw.1).mono inter_subset_left).tendsto_nhdsWithin fun v hv => hv.2
    refine ⟨K' * K, (Ω ∩ Φ ⁻¹' U) ∩ Φ ⁻¹' t, inter_mem self_mem_nhdsWithin (htend ht), ?_⟩
    exact hft.comp (hK.mono fun v hv => hv.1.1) fun v hv => hv.2
  obtain ⟨hmeas, harea⟩ := local_lipschitz_area n Q (Ω ∩ Φ ⁻¹' U)
    (Ω ∩ Φ ⁻¹' A) (f ∘ Φ) (fun w => h (Φ w)) hΩ' hfΦ hDΩ' hDm hhΦ
  have hfib : ∀ y : EuclideanSpace ℝ (Fin Q),
      ∑' w : {w : EuclideanSpace ℝ (Fin n) // w ∈ Ω ∩ Φ ⁻¹' A ∧ (f ∘ Φ) w = y}, h (Φ w) =
        ∑' x : {x : EuclideanSpace ℝ (Fin P) // x ∈ A ∧ f x = y}, h x := by
    intro y
    let e : {w : EuclideanSpace ℝ (Fin n) // w ∈ Ω ∩ Φ ⁻¹' A ∧ (f ∘ Φ) w = y} ≃
        {x : EuclideanSpace ℝ (Fin P) // x ∈ A ∧ f x = y} :=
      Equiv.ofBijective (fun w => ⟨Φ w, w.2.1.2, w.2.2⟩)
        ⟨fun w w' hww' => Subtype.ext (hinj w.2.1.1 w'.2.1.1 (congrArg Subtype.val hww')),
          fun x => by
            obtain ⟨w, hw, hwx⟩ := hAΦ x.2.1
            exact ⟨⟨w, ⟨hw, show Φ w ∈ A from hwx ▸ x.2.1⟩,
              show f (Φ w) = y from hwx ▸ x.2.2⟩, Subtype.ext hwx⟩⟩
    exact e.tsum_eq fun x => h x
  exact ⟨hmeas.congr (Eventually.of_forall hfib),
    hsub.trans (harea.trans (lintegral_congr hfib))⟩

private theorem hasDerivAt_line_of_comp : ∀ (n P Q : ℕ) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)) (w : EuclideanSpace ℝ (Fin n)), (∃ K : ℝ≥0, ∃ V ∈ 𝓝 (Φ w), LipschitzOnWith K f V) → DifferentiableAt ℝ Φ w → DifferentiableAt ℝ (f ∘ Φ) w → ∀ s : EuclideanSpace ℝ (Fin n), HasDerivAt (fun t : ℝ => f (Φ w + t • fderiv ℝ Φ w s)) (fderiv ℝ (f ∘ Φ) w s) 0 := by
  rintro n P Q f Φ w ⟨K, V, hV, hfV⟩ hΦ hfΦ s
  have hℓ : HasDerivAt (fun t : ℝ => w + t • s) s 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const s).const_add w
  have hℓ0 : w = w + (0 : ℝ) • s := by simp
  have hφ : HasDerivAt (fun t : ℝ => Φ (w + t • s)) (fderiv ℝ Φ w s) 0 :=
    hΦ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hℓ hℓ0
  have hg : HasDerivAt (fun t : ℝ => f (Φ (w + t • s))) (fderiv ℝ (f ∘ Φ) w s) 0 :=
    hfΦ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hℓ hℓ0
  have hrem : (fun t : ℝ => Φ (w + t • s) - Φ w - t • fderiv ℝ Φ w s) =o[𝓝 0] fun t : ℝ => t := by
    simpa using hφ.isLittleO
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, Φ w + t • fderiv ℝ Φ w s ∈ V := by
    have hc : Continuous fun t : ℝ => Φ w + t • fderiv ℝ Φ w s := by fun_prop
    have : Tendsto (fun t : ℝ => Φ w + t • fderiv ℝ Φ w s) (𝓝 0) (𝓝 (Φ w)) := by
      simpa using hc.tendsto 0
    exact this.eventually_mem hV
  have h₂ : ∀ᶠ t : ℝ in 𝓝 0, Φ (w + t • s) ∈ V := by
    have : Tendsto (fun t : ℝ => Φ (w + t • s)) (𝓝 0) (𝓝 (Φ w)) := by
      simpa using hφ.continuousAt.tendsto
    exact this.eventually_mem hV
  have hO : (fun t : ℝ => f (Φ w + t • fderiv ℝ Φ w s) - f (Φ (w + t • s))) =O[𝓝 0]
      fun t : ℝ => Φ (w + t • s) - Φ w - t • fderiv ℝ Φ w s := by
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [h₁, h₂] with t ht₁ ht₂
    have hK := hfV.dist_le_mul _ ht₁ _ ht₂
    rw [dist_eq_norm, dist_eq_norm] at hK
    rw [sub_sub, norm_sub_rev (Φ (w + t • s))]
    exact hK
  have hh : HasDerivAt (fun t : ℝ => f (Φ w + t • fderiv ℝ Φ w s) - f (Φ (w + t • s))) 0 0 := by
    rw [hasDerivAt_iff_isLittleO]
    simpa using hO.trans_isLittleO hrem
  have hsum := hg.add hh
  rw [add_zero] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp

private theorem pushforward_enorm_aemeasurable : ∀ (P Q n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin P))) (L : EuclideanSpace ℝ (Fin P) → (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q))) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n), AEStronglyMeasurable L μ → AEStronglyMeasurable ξ μ → AEMeasurable (fun x => ‖nVectorPushforward n (L x) (ξ x)‖ₑ) μ := by
  intro P Q n μ L ξ hL hξ
  have hc : Continuous fun p : (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q)) × NVector (EuclideanSpace ℝ (Fin P)) n =>
      nVectorPushforward n p.1 p.2 := by
    unfold nVectorPushforward
    exact continuous_snd.clm_comp
      (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp continuous_fst)
  have hm : AEStronglyMeasurable (fun x => nVectorPushforward n (L x) (ξ x)) μ :=
    hc.comp_aestronglyMeasurable (hL.prodMk hξ)
  have hn : Continuous fun v : NVector (EuclideanSpace ℝ (Fin Q)) n => ‖v‖ := continuous_norm (E := NVector (EuclideanSpace ℝ (Fin Q)) n)
  have hr : AEMeasurable (fun x => ENNReal.ofReal ‖nVectorPushforward n (L x) (ξ x)‖) μ :=
    (hn.comp_aestronglyMeasurable hm).aemeasurable.ennreal_ofReal
  exact hr.congr (Filter.Eventually.of_forall fun x => ofReal_norm (nVectorPushforward n (L x) (ξ x)))

private theorem local_finite_weight : (∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (T : CurrentOn U n) (M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n), IsRectifiableTriple U n M θ ξ → (∀ ω : TestFormOn U n, T ω = rectifiableCurrentIntegral n M θ ξ ω) → (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (M \ T.support) = 0) → ∀ (P Q n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (V : Set (EuclideanSpace ℝ (Fin Q))) (T : CurrentOn U n) (M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (L : EuclideanSpace ℝ (Fin P) → (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q))), IsOpen U → IsRectifiableTriple U n M θ ξ → (∀ ω : TestFormOn U n, T ω = rectifiableCurrentIntegral n M θ ξ ω) → LocallyLipschitzOn U f → (∀ K, IsCompact K → K ⊆ V → IsCompact (f ⁻¹' K ∩ T.support)) → (∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), ∀ Tx : Submodule ℝ (EuclideanSpace ℝ (Fin P)), HasWeightedApproximateTangentSpaceAt n M θ x Tx → ∀ v ∈ Tx, HasDerivAt (fun t : ℝ => f (x + t • v)) (L x v) 0) → ∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → K ⊆ V → ∫⁻ x in M ∩ f ⁻¹' K, ENNReal.ofReal (θ x) * ‖nVectorPushforward n (L x) (ξ x)‖ₑ ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) < ∞ := by
  intro hRSN P Q n U V T M θ ξ f L hU htri hT hf hprop hderiv K hK hKV
  have hK'c : IsCompact (f ⁻¹' K ∩ T.support) := hprop K hK hKV
  have hK'U : f ⁻¹' K ∩ T.support ⊆ U := fun x hx => T.support_subset_domain hx.2
  obtain ⟨C, hC⟩ :=
    jacobian_local_bound P Q n U M θ ξ f L hU htri hf hderiv _ hK'c hK'U
  have hnull : (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (M \ T.support) = 0 := hRSN P n U T M θ ξ htri hT
  have hK'meas : MeasurableSet (f ⁻¹' K ∩ T.support) := hK'c.isClosed.measurableSet
  have hsub : M ∩ f ⁻¹' K ⊆ (M ∩ (f ⁻¹' K ∩ T.support)) ∪ (M \ T.support) := by
    intro x hx
    by_cases hxT : x ∈ T.support
    · exact Or.inl ⟨hx.1, hx.2, hxT⟩
    · exact Or.inr ⟨hx.1, hxT⟩
  have hint : IntegrableOn θ (M ∩ (f ⁻¹' K ∩ T.support)) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) :=
    htri.integrableOn _ hK'c hK'U
  have hθfin : ∫⁻ x in M ∩ (f ⁻¹' K ∩ T.support), ENNReal.ofReal (θ x)
      ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) < ∞ :=
    hint.setLIntegral_lt_top
  have hbound : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M ∩ (f ⁻¹' K ∩ T.support))),
      ENNReal.ofReal (θ x) * ‖nVectorPushforward n (L x) (ξ x)‖ₑ ≤
        ENNReal.ofReal (θ x) * ENNReal.ofReal (max C 0) := by
    have h1 : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M ∩ (f ⁻¹' K ∩ T.support))),
        x ∈ f ⁻¹' K ∩ T.support → ‖nVectorPushforward n (L x) (ξ x)‖ ≤ C :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hC
    have h2 : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M ∩ (f ⁻¹' K ∩ T.support))),
        x ∈ M ∩ (f ⁻¹' K ∩ T.support) :=
      ae_restrict_mem₀ (htri.nullMeasurableSet.inter hK'meas.nullMeasurableSet)
    filter_upwards [h1, h2] with x hx1 hx2
    have h3 : ‖nVectorPushforward n (L x) (ξ x)‖ₑ ≤ ENNReal.ofReal (max C 0) := by
      rw [← ofReal_norm (nVectorPushforward n (L x) (ξ x))]
      exact ENNReal.ofReal_le_ofReal ((hx1 hx2.2).trans (le_max_left _ _))
    exact mul_le_mul' le_rfl h3
  calc ∫⁻ x in M ∩ f ⁻¹' K, ENNReal.ofReal (θ x) * ‖nVectorPushforward n (L x) (ξ x)‖ₑ
        ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))
      ≤ ∫⁻ x in (M ∩ (f ⁻¹' K ∩ T.support)) ∪ (M \ T.support),
          ENNReal.ofReal (θ x) * ‖nVectorPushforward n (L x) (ξ x)‖ₑ
          ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := lintegral_mono_set hsub
    _ ≤ ∫⁻ x in M ∩ (f ⁻¹' K ∩ T.support),
          ENNReal.ofReal (θ x) * ‖nVectorPushforward n (L x) (ξ x)‖ₑ
          ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) +
        ∫⁻ x in M \ T.support, ENNReal.ofReal (θ x) * ‖nVectorPushforward n (L x) (ξ x)‖ₑ
          ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := lintegral_union_le _ _ _
    _ = ∫⁻ x in M ∩ (f ⁻¹' K ∩ T.support),
          ENNReal.ofReal (θ x) * ‖nVectorPushforward n (L x) (ξ x)‖ₑ
          ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := by
        rw [setLIntegral_measure_zero _ _ hnull, add_zero]
    _ ≤ ∫⁻ x in M ∩ (f ⁻¹' K ∩ T.support), ENNReal.ofReal (θ x) * ENNReal.ofReal (max C 0)
          ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := lintegral_mono_ae hbound
    _ = (∫⁻ x in M ∩ (f ⁻¹' K ∩ T.support), ENNReal.ofReal (θ x)
          ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) * ENNReal.ofReal (max C 0) :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := ENNReal.mul_lt_top hθfin ENNReal.ofReal_lt_top

private theorem lipschitz_localization :
    ∀ (n Q : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q)), IsOpen Ω → LocallyLipschitzOn Ω u →
      ∃ (B : ℕ → Set (EuclideanSpace ℝ (Fin n))) (v : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q)), (∀ m, IsOpen (B m)) ∧
        (∀ m, B m ⊆ Ω) ∧ Ω ⊆ ⋃ m, B m ∧ (∀ m, ∃ K : ℝ≥0, LipschitzWith K (v m)) ∧
        ∀ m, EqOn u (v m) (B m) := by
  intro n Q Ω u hΩ hu
  have hV : ∀ w : Ω, ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ V ⊆ Ω ∧ (w : EuclideanSpace ℝ (Fin n)) ∈ V ∧
      ∃ K : ℝ≥0, LipschitzOnWith K u V := by
    rintro ⟨w, hw⟩
    obtain ⟨K, t, ht, hK⟩ := hu hw
    obtain ⟨o, ho, hwo, hot⟩ := mem_nhdsWithin.1 ht
    exact ⟨o ∩ Ω, ho.inter hΩ, inter_subset_right, ⟨hwo, hw⟩, K, hK.mono hot⟩
  choose V hVo hVΩ hwV hVK using hV
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  have hΩT : Ω ⊆ ⋃ w ∈ T, V w := fun x hx => hTU ▸ mem_iUnion.2 ⟨⟨x, hx⟩, hwV _⟩
  have hext : ∀ w : Ω, ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q), (∃ K : ℝ≥0, LipschitzWith K g) ∧
      EqOn u g (V w) := fun w => by
    obtain ⟨K, hK⟩ := hVK w
    obtain ⟨g, hg, hug⟩ := hK.extend_finite_dimension
    exact ⟨g, ⟨_, hg⟩, hug⟩
  choose g hg hug using hext
  rcases T.eq_empty_or_nonempty with hT | hT
  · refine ⟨fun _ => ∅, fun _ => 0, fun _ => isOpen_empty, fun _ => empty_subset _, ?_,
      fun _ => ⟨0, LipschitzWith.const 0⟩, fun _ => eqOn_empty _ _⟩
    simpa [hT] using hΩT
  · obtain ⟨f, rfl⟩ := hTc.exists_eq_range hT
    refine ⟨fun m => V (f m), fun m => g (f m), fun m => hVo _, fun m => hVΩ _, ?_,
      fun m => hg _, fun m => hug _⟩
    rwa [biUnion_range] at hΩT

private theorem lipschitz_c1_immersion_pieces :
    ∀ (n Q : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q)), IsOpen Ω → LocallyLipschitzOn Ω u →
      ∃ (G : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q)) (O E : ℕ → Set (EuclideanSpace ℝ (Fin n))), (∀ k, IsOpen (O k)) ∧
        (∀ k, ContDiff ℝ 1 (G k)) ∧
        (∀ k, ∃ c : ℝ, 0 < c ∧ ∀ w ∈ O k, ∀ w' ∈ O k, c * ‖w - w'‖ ≤ ‖G k w - G k w'‖) ∧
        (∀ k, MeasurableSet (E k)) ∧ (∀ k, E k ⊆ O k ∩ Ω) ∧
        Pairwise (Function.onFun Disjoint E) ∧
        (∀ k, ∀ w ∈ E k, u w = G k w ∧ HasFDerivAt u (fderiv ℝ (G k) w) w) ∧
        ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), w ∈ Ω →
          (∃ D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Q), HasFDerivAt u D w ∧ Function.Injective D) →
            w ∈ ⋃ k, E k := by
  intro n Q Ω u hΩ hu
  obtain ⟨B, v, hBo, hBΩ, hΩB, hv, huv⟩ := lipschitz_localization n Q Ω u hΩ hu
  choose K hK using hv
  have happrox : ∀ m i : ℕ, ∃ (A : Set (EuclideanSpace ℝ (Fin n))) (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q)), IsClosed A ∧
      (volume : Measure (EuclideanSpace ℝ (Fin n))) Aᶜ < (i : ℝ≥0∞)⁻¹ ∧ ContDiff ℝ 1 G ∧
      ∀ x ∈ A, v m x = G x ∧ HasFDerivAt (v m) (fderiv ℝ G x) x := fun m i =>
    c1_approximation_eucl n Q (v m) (K m) (hK m) _
      (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top i))
  choose A G hAc hA hG hAG using happrox
  have huG : ∀ m i, ∀ w ∈ B m ∩ A m i, u w = G m i w ∧ HasFDerivAt u (fderiv ℝ (G m i) w) w := by
    rintro m i w ⟨hwB, hwA⟩
    exact ⟨(huv m hwB).trans (hAG m i w hwA).1, (hAG m i w hwA).2.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem ((hBo m).mem_nhds hwB) (huv m))⟩
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_seq_basis (EuclideanSpace ℝ (Fin n))
  classical
  let good : ℕ × ℕ × ℕ → Prop := fun t => b t.2.2 ⊆ B t.1 ∧
    ∃ c : ℝ, 0 < c ∧ ∀ w ∈ b t.2.2, ∀ w' ∈ b t.2.2, c * ‖w - w'‖ ≤ ‖G t.1 t.2.1 w - G t.1 t.2.1 w'‖
  let idx : ℕ → ℕ × ℕ × ℕ := fun k => ((Nat.unpair k).1, Nat.unpair (Nat.unpair k).2)
  let O : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k => if good (idx k) then b (idx k).2.2 else ∅
  let E' : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k => O k ∩ (B (idx k).1 ∩ A (idx k).1 (idx k).2.1)
  have hOo : ∀ k, IsOpen (O k) := by
    intro k
    by_cases h : good (idx k)
    · simp only [O, ite_eq_left h]
      exact hb.isOpen ⟨_, rfl⟩
    · simp only [O, ite_eq_right h]
      exact isOpen_empty
  have hE' : ∀ k, MeasurableSet (E' k) := fun k =>
    (hOo k).measurableSet.inter ((hBo _).measurableSet.inter (hAc _ _).measurableSet)
  refine ⟨fun k => G (idx k).1 (idx k).2.1, O, disjointed E', hOo, fun k => hG _ _, ?_,
    MeasurableSet.disjointed hE', ?_, disjoint_disjointed E', ?_, ?_⟩
  · intro k
    by_cases h : good (idx k)
    · simp only [O, ite_eq_left h]
      exact h.2
    · simp only [O, ite_eq_right h]
      exact ⟨1, one_pos, fun w hw => absurd hw (notMem_empty w)⟩
  · intro k w hw
    have hw' : w ∈ E' k := disjointed_subset E' k hw
    exact ⟨hw'.1, hBΩ _ hw'.2.1⟩
  · intro k w hw
    have hw' : w ∈ E' k := disjointed_subset E' k hw
    exact huG _ _ w hw'.2
  · have hnull : ∀ m, (volume : Measure (EuclideanSpace ℝ (Fin n))) (⋂ i, (A m i)ᶜ) = 0 := by
      intro m
      by_contra h
      obtain ⟨i, hi⟩ := ENNReal.exists_inv_nat_lt h
      exact lt_asymm hi ((measure_mono (iInter_subset _ i)).trans_lt (hA m i))
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null hnull)]
      with w hwN hwΩ hDw
    obtain ⟨D, hD, hDinj⟩ := hDw
    obtain ⟨m, hwm⟩ := mem_iUnion.1 (hΩB hwΩ)
    obtain ⟨i, hwi⟩ : ∃ i, w ∈ A m i := by
      by_contra h
      exact hwN (mem_iUnion.2 ⟨m, mem_iInter.2 fun i => mem_compl (not_exists.1 h i)⟩)
    have hDG : D = fderiv ℝ (G m i) w := hD.unique (huG m i w ⟨hwm, hwi⟩).2
    rw [hDG] at hDinj
    obtain ⟨r, hr, c, hc, hcr⟩ :=
      c1_approximation_local_antilipschitz n Q (G m i) w (hG m i) hDinj
    obtain ⟨_, ⟨j, rfl⟩, hwj, hjs⟩ := hb.exists_subset_of_mem_open
      (show w ∈ ball w r ∩ B m from ⟨mem_ball_self hr, hwm⟩) (isOpen_ball.inter (hBo m))
    have hk : idx (Nat.pair m (Nat.pair i j)) = (m, i, j) := by
      simp only [idx, Nat.unpair_pair]
    have hgood : good (m, i, j) :=
      ⟨fun z hz => (hjs hz).2, c, hc, fun z hz z' hz' => hcr z (hjs hz).1 z' (hjs hz').1⟩
    rw [iUnion_disjointed]
    refine mem_iUnion.2 ⟨Nat.pair m (Nat.pair i j), ?_⟩
    simp only [E', O, hk, ite_eq_left hgood]
    exact ⟨hwj, hwm, hwi⟩

theorem countably_rectifiable_c1_cover : ∀ (P n : ℕ) (M : Set (EuclideanSpace ℝ (Fin P))), CountablyRectifiable n M → ∃ (Φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)) (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))), (∀ j, IsOpen (Ω j)) ∧ (∀ j, ContDiff ℝ 1 (Φ j)) ∧ (∀ j, ∃ K : ℝ≥0, LipschitzOnWith K (Φ j) (Ω j)) ∧ (∀ j, ∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω j, ∀ w' ∈ Ω j, c * ‖w - w'‖ ≤ ‖Φ j w - Φ j w'‖) ∧ (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (M \ ⋃ j, Φ j '' Ω j) = 0 := by
  intro P n M hM
  obtain ⟨M₀, hM₀, F, hF, hMsub⟩ := hM
  choose K hK using hF
  choose G O E hO hG hanti _ hEO _ hFG hae using fun j =>
    lipschitz_c1_immersion_pieces n P univ (F j) isOpen_univ
      (hK j).locallyLipschitz.locallyLipschitzOn
  have hpiece : ∀ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin P)) (S : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ≥0),
      0 < t → t ≤ 1 → ¬ Function.Injective A → ApproximatesLinearOn f A S (t ^ 2) →
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (f '' S) ≤
        ((‖A‖₊ + t : ℝ≥0) : ℝ≥0∞) ^ n * ((t : ℝ≥0∞) * volume S) := by
    intro f A S t ht0 ht1 hA happ
    obtain ⟨v, hv0, hAv⟩ : ∃ v, v ≠ 0 ∧ A v = 0 := by
      obtain ⟨x, y, hxy, hne⟩ : ∃ x y, A x = A y ∧ x ≠ y := by
        simpa [Function.Injective] using hA
      exact ⟨x - y, sub_ne_zero.mpr hne, by rw [map_sub, hxy, sub_self]⟩
    set e : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v with he_def
    have he : ‖e‖ = 1 := norm_smul_inv_norm hv0
    have hAe : A e = 0 := by rw [he_def, map_smul, hAv, smul_zero]
    have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    have ht0' : (0 : ℝ) < t := ht0
    have ht1' : (t : ℝ) ≤ 1 := ht1
    set T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + ((t : ℝ) - 1) • (innerSL ℝ e).smulRight e with hT_def
    set T' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + ((t : ℝ)⁻¹ - 1) • (innerSL ℝ e).smulRight e with hT'_def
    have hTx : ∀ x, T x = x + (((t : ℝ) - 1) * inner ℝ e x) • e := by
      intro x
      simp [T, smul_smul]
    have hT'x : ∀ x, T' x = x + (((t : ℝ)⁻¹ - 1) * inner ℝ e x) • e := by
      intro x
      simp [T', smul_smul]
    have hT'T : ∀ x, T' (T x) = x := by
      intro x
      rw [hT'x, hTx, inner_add_right, inner_smul_right, hee, add_assoc, ← add_smul]
      have h0 : ((t : ℝ) - 1) * inner ℝ e x +
          ((t : ℝ)⁻¹ - 1) * (inner ℝ e x + ((t : ℝ) - 1) * inner ℝ e x * 1) = 0 := by
        field_simp
        ring
      rw [h0, zero_smul, add_zero]
    have hdet : LinearMap.det (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = t := by
      set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      rw [← LinearMap.det_toMatrix b]
      have hmat : LinearMap.toMatrix b b (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
          1 + Matrix.replicateCol Unit (fun i => ((t : ℝ) - 1) * e i) *
            Matrix.replicateRow Unit (fun i => e i) := by
        ext i j
        simp [T, LinearMap.toMatrix_apply, b, Matrix.one_apply, Matrix.mul_apply,
          EuclideanSpace.inner_single_right]
        ring
      rw [hmat, Matrix.det_one_add_replicateCol_mul_replicateRow]
      have h2 := EuclideanSpace.real_norm_sq_eq e
      rw [he] at h2
      simp only [dotProduct]
      rw [show (∑ i, e i * (((t : ℝ) - 1) * e i)) = ((t : ℝ) - 1) * ∑ i, e i ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, ← h2]
      ring
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin n))) (T '' S) = (t : ℝ≥0∞) * volume S := by
      rw [Measure.addHaar_image_continuousLinearMap, hdet, abs_of_pos ht0',
        ENNReal.ofReal_coe_nnreal]
    have hlip : LipschitzOnWith (‖A‖₊ + t) (f ∘ T') (T '' S) := by
      apply LipschitzOnWith.of_dist_le_mul
      rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
      simp only [Function.comp_apply, hT'T, dist_eq_norm, NNReal.coe_add, coe_nnnorm]
      have h1 : ‖f x - f x' - A (x - x')‖ ≤ (t : ℝ) ^ 2 * ‖x - x'‖ := by
        simpa using happ x hx x' hx'
      have hxx : x - x' = T' (T x - T x') := by rw [map_sub, hT'T, hT'T]
      have h2 : A (x - x') = A (T x - T x') := by
        rw [hxx, hT'x, map_add, map_smul, hAe, smul_zero, add_zero]
      have h3 : ‖x - x'‖ ≤ (t : ℝ)⁻¹ * ‖T x - T x'‖ := by
        rw [hxx, hT'x]
        have hti : 0 ≤ (t : ℝ)⁻¹ - 1 := sub_nonneg.mpr (one_le_inv₀ ht0' |>.mpr ht1')
        calc ‖(T x - T x') + (((t : ℝ)⁻¹ - 1) * inner ℝ e (T x - T x')) • e‖
            ≤ ‖T x - T x'‖ + ‖(((t : ℝ)⁻¹ - 1) * inner ℝ e (T x - T x')) • e‖ :=
              norm_add_le _ _
          _ = ‖T x - T x'‖ + ((t : ℝ)⁻¹ - 1) * |inner ℝ e (T x - T x')| := by
              rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hti]
          _ ≤ ‖T x - T x'‖ + ((t : ℝ)⁻¹ - 1) * ‖T x - T x'‖ := by
              gcongr
              exact (abs_real_inner_le_norm e _).trans (by rw [he, one_mul])
          _ = (t : ℝ)⁻¹ * ‖T x - T x'‖ := by ring
      have h4 : ‖A (T x - T x')‖ ≤ ‖A‖ * ‖T x - T x'‖ := A.le_opNorm _
      calc ‖f x - f x'‖ ≤ ‖A (x - x')‖ + ‖f x - f x' - A (x - x')‖ := norm_le_insert' _ _
        _ ≤ ‖A‖ * ‖T x - T x'‖ + (t : ℝ) ^ 2 * ((t : ℝ)⁻¹ * ‖T x - T x'‖) :=
            add_le_add (by rw [h2]; exact h4) (h1.trans (by gcongr))
        _ = (‖A‖ + t) * ‖T x - T x'‖ := by field_simp
    have himg : f '' S = (f ∘ T') '' (T '' S) := by
      rw [image_image]
      exact image_congr fun x _ => by simp only [Function.comp_apply, hT'T]
    calc (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (f '' S)
        = (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) ((f ∘ T') '' (T '' S)) := by rw [himg]
      _ ≤ ((‖A‖₊ + t : ℝ≥0) : ℝ≥0∞) ^ n * (μHE[n] : Measure (EuclideanSpace ℝ (Fin n))) (T '' S) :=
          hlip.euclideanHausdorffMeasure_image_le n
      _ = ((‖A‖₊ + t : ℝ≥0) : ℝ≥0∞) ^ n * ((t : ℝ≥0∞) * volume S) := by
          rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hvol]
  have hcrit : ∀ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)) (L : ℝ≥0), LipschitzWith L f →
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))
        (f '' {w | DifferentiableAt ℝ f w ∧ ¬ Function.Injective (fderiv ℝ f w)}) = 0 := by
    intro f L hf
    set C := {w | DifferentiableAt ℝ f w ∧ ¬ Function.Injective (fderiv ℝ f w)}
    have hCm : ∀ m : ℕ, (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (f '' (C ∩ ball 0 m)) = 0 := by
      intro m
      set V := (volume : Measure (EuclideanSpace ℝ (Fin n))) (ball 0 m)
      have hV : V ≠ ∞ := measure_ball_lt_top.ne
      have hbound : ∀ t : ℝ≥0, 0 < t → t ≤ 1 →
          (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (f '' (C ∩ ball 0 m)) ≤
            ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ n * V * t := by
        intro t ht0 ht1
        rcases (C ∩ ball (0 : EuclideanSpace ℝ (Fin n)) m).eq_empty_or_nonempty with hs | hs
        · rw [hs, image_empty, measure_empty]
          exact bot_le
        obtain ⟨T, A, hTdisj, hTmeas, hsT, hTapprox, hTA⟩ :=
          exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f (C ∩ ball 0 m)
            (fderiv ℝ f) (fun x hx => hx.1.1.hasFDerivAt.hasFDerivWithinAt) (fun _ => t ^ 2)
            (fun _ => pow_ne_zero 2 ht0.ne')
        have hpi : ∀ i, (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (f '' (C ∩ ball 0 m ∩ T i)) ≤
            ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ n * t * volume (ball (0 : EuclideanSpace ℝ (Fin n)) m ∩ T i) := by
          intro i
          obtain ⟨y, hy, hAy⟩ := hTA hs i
          have hAinj : ¬ Function.Injective (A i) := by
            rw [hAy]
            exact hy.1.2
          have hAn : ‖A i‖₊ ≤ L := by
            rw [hAy, ← NNReal.coe_le_coe, coe_nnnorm]
            exact norm_fderiv_le_of_lipschitz ℝ hf
          calc (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (f '' (C ∩ ball 0 m ∩ T i))
              ≤ ((‖A i‖₊ + t : ℝ≥0) : ℝ≥0∞) ^ n *
                  ((t : ℝ≥0∞) * volume (C ∩ ball 0 m ∩ T i)) :=
                hpiece f (A i) _ t ht0 ht1 hAinj (hTapprox i)
            _ ≤ ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ n *
                  ((t : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) m ∩ T i)) := by
                gcongr
                exact inter_subset_right
            _ = ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ n * t * volume (ball (0 : EuclideanSpace ℝ (Fin n)) m ∩ T i) := by ring
        calc (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (f '' (C ∩ ball 0 m))
            ≤ (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (⋃ i, f '' (C ∩ ball 0 m ∩ T i)) := by
              refine measure_mono ?_
              rintro _ ⟨x, hx, rfl⟩
              obtain ⟨i, hi⟩ := mem_iUnion.mp (hsT hx)
              exact mem_iUnion.mpr ⟨i, x, ⟨hx, hi⟩, rfl⟩
          _ ≤ ∑' i, (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (f '' (C ∩ ball 0 m ∩ T i)) :=
              measure_iUnion_le _
          _ ≤ ∑' i, ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ n * t * volume (ball (0 : EuclideanSpace ℝ (Fin n)) m ∩ T i) :=
              ENNReal.tsum_le_tsum hpi
          _ = ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ n * t * volume (⋃ i, ball (0 : EuclideanSpace ℝ (Fin n)) m ∩ T i) := by
              rw [ENNReal.tsum_mul_left, measure_iUnion]
              · exact fun i j hij => (hTdisj hij).mono inter_subset_right inter_subset_right
              · exact fun i => measurableSet_ball.inter (hTmeas i)
          _ ≤ ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ n * t * V := by
              gcongr
              exact measure_mono (iUnion_subset fun i => inter_subset_left)
          _ = ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ n * V * t := by ring
      have hlim : Tendsto (fun k : ℕ => ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ n * V * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹)
          atTop (𝓝 0) := by
        have h := ENNReal.Tendsto.const_mul
          (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
          (Or.inr (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hV) :
            (0 : ℝ≥0∞) ≠ 0 ∨ ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ n * V ≠ ∞)
        rw [mul_zero] at h
        exact h
      refine le_antisymm (ge_of_tendsto' hlim fun k => ?_) bot_le
      have hk : ((k + 1 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr k.succ_ne_zero
      have h := hbound ((k + 1 : ℕ) : ℝ≥0)⁻¹ (inv_pos.mpr (pos_iff_ne_zero.mpr hk))
        (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr k.succ_pos))
      rwa [ENNReal.coe_inv hk, ENNReal.coe_natCast] at h
    refine measure_mono_null ?_ (measure_iUnion_null hCm)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.mpr ⟨m, x, ⟨hx, mem_ball_zero_iff.mpr hm⟩, rfl⟩
  have hnull : ∀ j, (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (range (F j) \ ⋃ k, G j k '' O j k) = 0 := by
    intro j
    set N := {w | ¬ (DifferentiableAt ℝ (F j) w ∧ ¬ Function.Injective (fderiv ℝ (F j) w)) ∧
      w ∉ ⋃ k, E j k}
    have hN : (volume : Measure (EuclideanSpace ℝ (Fin n))) N = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp ((hK j).ae_differentiableAt.and (hae j)))
      rintro w ⟨hwC, hwE⟩ ⟨hd, hw⟩
      exact hwE (hw (mem_univ w)
        ⟨fderiv ℝ (F j) w, hd.hasFDerivAt, not_not.mp fun h => hwC ⟨hd, h⟩⟩)
    have h₂ : (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (F j '' N) = 0 := by
      have h := ((hK j).lipschitzOnWith (s := N)).euclideanHausdorffMeasure_image_le n
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume n, hN, mul_zero] at h
      exact le_antisymm h bot_le
    refine measure_mono_null ?_ (measure_union_null (hcrit (F j) (K j) (hK j)) h₂)
    rintro _ ⟨⟨w, rfl⟩, hw⟩
    by_cases hE : w ∈ ⋃ k, E j k
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hE
      exact (hw (mem_iUnion.mpr ⟨k, w, (hEO j k hk).1, (hFG j k w hk).1.symm⟩)).elim
    · by_cases hC : DifferentiableAt ℝ (F j) w ∧ ¬ Function.Injective (fderiv ℝ (F j) w)
      · exact Or.inl ⟨w, hC, rfl⟩
      · exact Or.inr ⟨w, ⟨hC, hE⟩, rfl⟩
  have hball : ∀ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P), ContDiff ℝ 1 Ψ → ∀ r : ℝ,
      ∃ C : ℝ≥0, LipschitzOnWith C Ψ (ball 0 r) := by
    intro Ψ hΨ r
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r).exists_bound_of_continuousOn
      (hΨ.continuous_fderiv one_ne_zero).continuousOn
    refine ⟨C.toNNReal, (convex_ball (0 : EuclideanSpace ℝ (Fin n)) r).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      (fun x _ => hΨ.differentiable one_ne_zero x) fun x hx => ?_⟩
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (hC x (ball_subset_closedBall hx)).trans (Real.le_coe_toNNReal C)
  let e : ℕ ≃ ℕ × ℕ × ℕ := (Denumerable.eqv (ℕ × ℕ × ℕ)).symm
  refine ⟨fun l => G (e l).1 (e l).2.1, fun l => O (e l).1 (e l).2.1 ∩ ball 0 ((e l).2.2 : ℝ),
    fun l => (hO _ _).inter isOpen_ball, fun l => hG _ _, fun l => ?_, fun l => ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hball _ (hG (e l).1 (e l).2.1) ((e l).2.2 : ℝ)
    exact ⟨C, hC.mono inter_subset_right⟩
  · obtain ⟨c, hc, h⟩ := hanti (e l).1 (e l).2.1
    exact ⟨c, hc, fun w hw w' hw' => h w hw.1 w' hw'.1⟩
  · refine measure_mono_null ?_ (measure_union_null hM₀ (measure_iUnion_null hnull))
    rintro x ⟨hxM, hxΦ⟩
    refine (hMsub hxM).imp id fun hx => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨j, hj, fun hcov => hxΦ ?_⟩
    obtain ⟨k, w, hw, rfl⟩ := mem_iUnion.mp hcov
    obtain ⟨m, hm⟩ := exists_nat_gt ‖w‖
    refine mem_iUnion.mpr ⟨e.symm (j, k, m), w, ?_, ?_⟩ <;> simp only [Equiv.apply_symm_apply]
    exact ⟨hw, mem_ball_zero_iff.mpr hm⟩

theorem weighted_tangent_on_c1_chart :
    ∀ (Q n : ℕ) (V M : Set (EuclideanSpace ℝ (Fin Q))) (θ : EuclideanSpace ℝ (Fin Q) → ℝ) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q)) (Ω : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen V → M ⊆ V → NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) →
      (∀ y ∈ M, 0 < θ y) →
      (∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → K ⊆ V →
        IntegrableOn θ (M ∩ K) (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))) →
      IsOpen Ω → ContDiff ℝ 1 Φ →
      (∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) →
      ∀ᵐ y ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))).restrict (M ∩ Φ '' Ω)), ∀ w ∈ Ω, Φ w = y →
        HasWeightedApproximateTangentSpaceAt n M θ y
          (LinearMap.range (fderiv ℝ Φ w).toLinearMap) := by
  intro Q n V M θ Φ Ω hV hMV hM hθ hθK hΩ hΦ hanti
  obtain ⟨hN, hNK⟩ :=
    chart_image_measurable_locally_finite Q n Φ Ω hΩ hΦ hanti
  obtain ⟨C, hCc, hCM, hθC, hCfin, hMC⟩ :=
    lusin_compact_pieces Q n V M θ hV hMV hM hθ hθK
  have hCm : ∀ k, MeasurableSet (C k) := fun k => (hCc k).isClosed.measurableSet
  have h₁ := fun k => ae_zero_density_off_set Q n univ (C k \ Φ '' Ω)
    (fun _ => 1) isOpen_univ ((hCm k).diff hN).nullMeasurableSet fun K _ _ => by
      simp only [setLIntegral_one]
      exact (measure_mono (inter_subset_left.trans sdiff_subset)).trans_lt (hCfin k)
  have h₂ := fun k => ae_zero_density_off_set Q n univ (Φ '' Ω \ C k)
    (fun _ => 1) isOpen_univ (hN.diff (hCm k)).nullMeasurableSet fun K hK _ => by
      simp only [setLIntegral_one]
      exact (measure_mono (inter_subset_inter_left K sdiff_subset)).trans_lt (hNK K hK)
  have h₃ := fun k => ae_zero_density_off_set Q n V (M \ C k)
    (fun x => ENNReal.ofReal (θ x)) hV (hM.diff (hCm k).nullMeasurableSet) fun K hK hKV =>
      (lintegral_mono_set (inter_subset_inter_left K sdiff_subset)).trans_lt
        (hθK K hK hKV).setLIntegral_lt_top
  have hall := ae_all_iff.2 fun k => (h₁ k).and ((h₂ k).and (h₃ k))
  rw [ae_restrict_iff'₀ (hM.inter hN.nullMeasurableSet)]
  filter_upwards [hall, measure_eq_zero_iff_ae_notMem.1 hMC] with y hy hyC hyMN w hw hwy
  subst hwy
  obtain ⟨k, hyk⟩ : ∃ k, Φ w ∈ C k := by
    by_contra h
    exact hyC ⟨hyMN.1, fun h' => h (mem_iUnion.1 h')⟩
  obtain ⟨hy₁, hy₂, hy₃⟩ := hy k
  have hCT := tangent_transfer Q n (C k) (Φ '' Ω) (Φ w) _
    (hCm k).nullMeasurableSet hN.nullMeasurableSet
    (chart_approx_tangent Q n Φ Ω hΩ hΦ hanti w hw)
    ⟨1, one_pos, hNK _ (isCompact_closedBall _ _)⟩
    (by simpa only [setLIntegral_one] using hy₁ (mem_univ _) fun h => h.2 hyMN.2)
    (by simpa only [setLIntegral_one] using hy₂ (mem_univ _) fun h => h.2 hyk)
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV _ (hMV hyMN.1)
  exact weighted_tangent_transfer Q n M (C k) θ (Φ w) _ hM
    (hCm k).nullMeasurableSet (hCM k) hyk (fun x hx => (hθ x hx).le) hCT
    ⟨ε / 2, half_pos hε, (measure_mono inter_subset_left).trans_lt (hCfin k),
      hθK _ (isCompact_closedBall _ _) ((closedBall_subset_ball (half_lt_self hε)).trans hεV)⟩
    ((hθC k).continuousWithinAt hyk) (hy₃ (hMV hyMN.1) fun h => h.2 hyk)

private theorem ae_pullback : ∀ (P n : ℕ) (M : Set (EuclideanSpace ℝ (Fin P))) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)) (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin P) → Prop), MeasurableSet Ω → Measurable Φ → (∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) → (∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M ∩ Φ '' Ω)), p x) → NullMeasurableSet (Ω ∩ Φ ⁻¹' M) (volume : Measure (EuclideanSpace ℝ (Fin n))) ∧ ∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Ω ∩ Φ ⁻¹' M)), p (Φ w) := by
  intro P n M Φ Ω p hΩ hΦ ⟨c, hc, hanti⟩ hM hp
  have hnull := chart_preimage_null P n Φ Ω c hc hanti
  obtain ⟨B, hBM, hB, hBae⟩ := hM.exists_measurable_subset_ae_eq
  have hS : Ω ∩ Φ ⁻¹' M = (Ω ∩ Φ ⁻¹' B) ∪ (Ω ∩ Φ ⁻¹' (M \ B)) := by
    ext w
    by_cases hw : Φ w ∈ B
    · simp [hw, hBM hw]
    · simp [hw]
  have hSm : NullMeasurableSet (Ω ∩ Φ ⁻¹' M) (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [hS]
    exact (hΩ.inter (hΦ hB)).nullMeasurableSet.union_null (hnull _ (ae_eq_set.mp hBae).2)
  refine ⟨hSm, (ae_restrict_iff'₀ hSm).mpr ?_⟩
  have hZ : (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) ({x | ¬p x} ∩ (M ∩ Φ '' Ω)) = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.le_restrict_apply _ _).trans_eq (ae_iff.mp hp))
  rw [ae_iff]
  refine measure_mono_null (fun w hw => ?_) (hnull _ hZ)
  have hw' : ¬(w ∈ Ω ∩ Φ ⁻¹' M → p (Φ w)) := hw
  obtain ⟨⟨hwΩ, hwM⟩, hwp⟩ := not_imp.mp hw'
  exact ⟨hwΩ, hwp, hwM, mem_image_of_mem Φ hwΩ⟩

private theorem ae_differentiableAt_comp : ∀ (P Q n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)), IsOpen U → LocallyLipschitzOn U f → ContDiff ℝ 1 Φ → ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), Φ w ∈ U → DifferentiableAt ℝ (f ∘ Φ) w := by
  intro P Q n U f Φ hU hf hΦ
  have hO : IsOpen (Φ ⁻¹' U) := hU.preimage hΦ.continuous
  have hloc : LocallyLipschitzOn (Φ ⁻¹' U) (f ∘ Φ) := by
    intro w hw
    obtain ⟨K₁, t₁, ht₁, hft₁⟩ := hf hw
    rw [hU.nhdsWithin_eq hw] at ht₁
    obtain ⟨K₂, t₂, ht₂, hΦt₂⟩ := hΦ.locallyLipschitz w
    refine ⟨K₁ * K₂, t₂ ∩ Φ ⁻¹' t₁, mem_nhdsWithin_of_mem_nhds
      (inter_mem ht₂ (hΦ.continuous.continuousAt.preimage_mem_nhds ht₁)), ?_⟩
    exact hft₁.comp (hΦt₂.mono inter_subset_left) fun y hy => hy.2
  obtain ⟨O, K, hOo, hcov, hlip⟩ :=
    countably_lipschitz_cover n Q (Φ ⁻¹' U) (f ∘ Φ) hloc
  have hpiece : ∀ i, ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      w ∈ O i ∩ Φ ⁻¹' U → DifferentiableAt ℝ (f ∘ Φ) w := fun i => by
    filter_upwards [(hlip i).ae_differentiableWithinAt_of_mem
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))] with w hw hws
    exact (hw hws).differentiableAt (((hOo i).inter hO).mem_nhds hws)
  filter_upwards [ae_all_iff.2 hpiece] with w hw hwU
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hwU)
  exact hw i ⟨hi, hwU⟩

private theorem chart_chain_rule : ∀ (P Q n : ℕ) (U M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (L : EuclideanSpace ℝ (Fin P) → (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q))) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)) (Ω : Set (EuclideanSpace ℝ (Fin n))), IsOpen U → IsRectifiableTriple U n M θ ξ → LocallyLipschitzOn U f → (∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), ∀ Tx : Submodule ℝ (EuclideanSpace ℝ (Fin P)), HasWeightedApproximateTangentSpaceAt n M θ x Tx → ∀ v ∈ Tx, HasDerivAt (fun t : ℝ => f (x + t • v)) (L x v) 0) → IsOpen Ω → ContDiff ℝ 1 Φ → (∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → ∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Ω ∩ Φ ⁻¹' M)), HasWeightedApproximateTangentSpaceAt n M θ (Φ w) (LinearMap.range (fderiv ℝ Φ w).toLinearMap) ∧ HasFDerivAt (f ∘ Φ) ((L (Φ w)).comp (fderiv ℝ Φ w)) w := by
  intro P Q n U M θ ξ f L Φ Ω hU hT hf hL hΩ hΦ hanti
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  have hΦm : Measurable Φ := hΦ.continuous.measurable
  obtain ⟨hSm, h₁⟩ := ae_pullback P n M Φ Ω _ hΩm hΦm hanti
    hT.nullMeasurableSet
    (weighted_tangent_on_c1_chart P n U M θ Φ Ω hU hT.subset
      hT.nullMeasurableSet hT.pos hT.integrableOn hΩ hΦ hanti)
  have h₂ := (ae_pullback P n M Φ Ω _ hΩm hΦm hanti hT.nullMeasurableSet
    (ae_restrict_of_ae_restrict_of_subset inter_subset_left hL)).2
  have h₃ := ae_restrict_of_ae (s := Ω ∩ Φ ⁻¹' M)
    (ae_differentiableAt_comp P Q n U f Φ hU hf hΦ)
  filter_upwards [h₁, h₂, h₃, ae_restrict_mem₀ hSm] with w hw₁ hw₂ hw₃ hwS
  have hwU : Φ w ∈ U := hT.subset hwS.2
  have hTw := hw₁ w hwS.1 rfl
  refine ⟨hTw, ?_⟩
  have hdiff : DifferentiableAt ℝ (f ∘ Φ) w := hw₃ hwU
  have hlip : ∃ K : ℝ≥0, ∃ V ∈ 𝓝 (Φ w), LipschitzOnWith K f V := by
    obtain ⟨K, V, hV, hfV⟩ := hf hwU
    exact ⟨K, V, hU.nhdsWithin_eq hwU ▸ hV, hfV⟩
  have hline := hasDerivAt_line_of_comp n P Q f Φ w hlip
    (hΦ.differentiable one_ne_zero w) hdiff
  have heq : fderiv ℝ (f ∘ Φ) w = (L (Φ w)).comp (fderiv ℝ Φ w) := by
    ext1 s
    exact (hline s).unique (hw₂ _ hTw _ (LinearMap.mem_range_self _ s))
  exact heq ▸ hdiff.hasFDerivAt

private theorem rectifiable_area_formula :
    ∀ (P Q n : ℕ) (U M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n)
      (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (L : EuclideanSpace ℝ (Fin P) → (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q))),
      IsOpen U → IsRectifiableTriple U n M θ ξ → LocallyLipschitzOn U f →
      (∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), ∀ Tx : Submodule ℝ (EuclideanSpace ℝ (Fin P)),
        HasWeightedApproximateTangentSpaceAt n M θ x Tx →
          ∀ v ∈ Tx, HasDerivAt (fun t : ℝ => f (x + t • v)) (L x v) 0) →
      AEStronglyMeasurable L ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) →
      ∀ (A : Set (EuclideanSpace ℝ (Fin P))) (h : EuclideanSpace ℝ (Fin P) → ℝ≥0∞), A ⊆ M →
        NullMeasurableSet A (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) →
        AEMeasurable h ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict A) →
        AEMeasurable (fun y => ∑' x : {x : EuclideanSpace ℝ (Fin P) // x ∈ A ∧ f x = y}, h x)
            (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) ∧
          ∫⁻ x in A, h x * ‖nVectorPushforward n (L x) (ξ x)‖ₑ ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) =
            ∫⁻ y, ∑' x : {x : EuclideanSpace ℝ (Fin P) // x ∈ A ∧ f x = y}, h x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) := by
  intro P Q n U M θ ξ f L hU hM hf hderiv hL A h hAM hA hh
  obtain ⟨Φ, Ω, hΩ, hΦC1, hΦLip, hΦanti, hcover⟩ :=
    countably_rectifiable_c1_cover P n M hM.countablyRectifiable
  have hinj : ∀ j, InjOn (Φ j) (Ω j) := by
    intro j w hw w' hw' hww'
    obtain ⟨c, hc, hanti⟩ := hΦanti j
    have h1 := hanti w hw w' hw'
    rw [hww', sub_self, norm_zero] at h1
    have h2 : ‖w - w'‖ ≤ 0 := by nlinarith [norm_nonneg (w - w')]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
  have himage : ∀ j, MeasurableSet (Φ j '' Ω j) := fun j =>
    (hΩ j).measurableSet.image_of_continuousOn_injOn (hΦC1 j).continuous.continuousOn (hinj j)
  set S : ℕ → Set (EuclideanSpace ℝ (Fin P)) := fun j => Φ j '' Ω j
  set B : ℕ → Set (EuclideanSpace ℝ (Fin P)) := fun j => A ∩ disjointed S j
  set Z : Set (EuclideanSpace ℝ (Fin P)) := A \ ⋃ j, S j
  have hBA : ∀ j, B j ⊆ A := fun j => inter_subset_left
  have hBS : ∀ j, B j ⊆ Φ j '' Ω j := fun j => inter_subset_right.trans (disjointed_subset S j)
  have hBmeas : ∀ j, NullMeasurableSet (B j) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := fun j =>
    hA.inter (MeasurableSet.disjointed himage j).nullMeasurableSet
  have hBdisj : Pairwise (Function.onFun Disjoint B) := fun i j hij =>
    Disjoint.mono inter_subset_right inter_subset_right (disjoint_disjointed S hij)
  have hAcover : A ⊆ Z ∪ ⋃ j, B j := by
    intro x hx
    by_cases hxS : x ∈ ⋃ j, S j
    · right
      have hx' : x ∈ ⋃ j, disjointed S j := by rwa [iUnion_disjointed]
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx'
      exact mem_iUnion.mpr ⟨j, hx, hj⟩
    · exact Or.inl ⟨hx, hxS⟩
  have hZM : Z ⊆ M \ ⋃ j, S j := fun x hx => ⟨hAM hx.1, hx.2⟩
  have hZ0 : (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) Z = 0 := measure_mono_null hZM hcover
  have hfZ0 : (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (f '' Z) = 0 :=
    (locally_lipschitz_image_null P Q n U f hf).1 Z
      (fun x hx => hM.subset (hAM hx.1)) hZ0
  have hpiece : ∀ j, AEMeasurable (fun y => ∑' x : {x : EuclideanSpace ℝ (Fin P) // x ∈ B j ∧ f x = y}, h x)
        (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) ∧
      ∫⁻ x in B j, h x * ‖nVectorPushforward n (L x) (ξ x)‖ₑ ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) =
        ∫⁻ y, ∑' x : {x : EuclideanSpace ℝ (Fin P) // x ∈ B j ∧ f x = y}, h x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) := by
    intro j
    have hBM : B j ⊆ M := (hBA j).trans hAM
    have hle := Measure.restrict_mono_set (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) hBM
    have hJ : AEMeasurable (fun x => ‖nVectorPushforward n (L x) (ξ x)‖ₑ)
        ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict (B j)) :=
      pushforward_enorm_aemeasurable P Q n _ L ξ
        (hL.mono_measure hle) (hM.aestronglyMeasurable.mono_measure hle)
    have hchain := chart_chain_rule P Q n U M θ ξ f L (Φ j) (Ω j) hU hM hf
      hderiv (hΩ j) (hΦC1 j) (hΦanti j)
    have hjac := chart_jacobian_ae simple_nvector_algebra
      P Q n U M θ ξ f L (Φ j) (Ω j) hM (hΩ j) (hΦC1 j) (hΦanti j) hchain
    exact chart_area_formula P Q n U f (Φ j) (Ω j)
      (fun x => ‖nVectorPushforward n (L x) (ξ x)‖ₑ) h (B j) hU hf (hΩ j) (hΦLip j)
      (hΦanti j) (hBM.trans hM.subset) (hBS j) (hBmeas j)
      (hh.mono_measure (Measure.restrict_mono_set _ (hBA j))) hJ
      (ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_right _ (preimage_mono hBM)) hjac)
  exact fiber_sum_glue (EuclideanSpace ℝ (Fin P)) (EuclideanSpace ℝ (Fin Q)) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))
    (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) f h (fun x => h x * ‖nVectorPushforward n (L x) (ξ x)‖ₑ) A Z B
    hBA hBdisj hBmeas hAcover hZ0 hfZ0 hpiece

theorem pushforward_integrality : ∀ (P Q n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (V : Set (EuclideanSpace ℝ (Fin Q))), IsOpen U → IsOpen V → ∀ (T : CurrentOn U n) (M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (L : EuclideanSpace ℝ (Fin P) → (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q))) (S : CurrentOn V n), IsRectifiableTriple U n M θ ξ → (∀ x ∈ M, ∃ k : ℕ, θ x = k) → (∀ ω : TestFormOn U n, T ω = rectifiableCurrentIntegral n M θ ξ ω) → LocallyLipschitzOn U f → MapsTo f U V → (∀ K, IsCompact K → K ⊆ V → IsCompact (f ⁻¹' K ∩ T.support)) → (∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), ∀ Tx : Submodule ℝ (EuclideanSpace ℝ (Fin P)), HasWeightedApproximateTangentSpaceAt n M θ x Tx → ∀ v ∈ Tx, HasDerivAt (fun t : ℝ => f (x + t • v)) (L x v) 0) → AEStronglyMeasurable L ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) → (∀ ω : TestFormOn V n, S ω = ∫ x in M, θ x * nVectorPushforward n (L x) (ξ x) ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) (f x)) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) → IsIntegerMultiplicity S := by
  intro P Q n U V hU hV T M θ ξ f L S htri hθ hT hf hfUV hprop hderiv hL hS
  have hsna := simple_nvector_algebra
  obtain ⟨G, O, hO, hG, hanti, hchart⟩ := source_charts hsna
    countably_rectifiable_c1_cover chart_chain_rule
    lipschitz_c1_immersion_pieces P Q n U M θ ξ f L hU htri hf hderiv
  have hloc := local_finite_weight rectifiable_support_null
    P Q n U V T M θ ξ f L hU htri hT hf hprop hderiv
  obtain ⟨hθm, hΞm⟩ := pushforward_density_aestronglyMeasurable P Q n U M θ ξ L hU htri hL
  obtain ⟨Y, Ψ, hYV, hY, hYfin, hΨm, hΨint, hfam, hSY⟩ := image_density
    P Q n V M θ (fun x => nVectorPushforward n (L x) (ξ x)) f G O S hV htri.nullMeasurableSet
    htri.pos hθ hθm hΞm (hf.continuousOn.mono htri.subset) (hfUV.mono_left htri.subset)
    (fun Z hZ hZ0 => (locally_lipschitz_image_null P Q n U f hf).1 Z
      (hZ.trans htri.subset) hZ0)
    (fun A h hAM hA hh => rectifiable_area_formula P Q n U M θ ξ f L hU htri hf
      hderiv hL A h hAM hA hh)
    hloc hchart hS
  exact integer_multiplicity_of_chart_density weighted_tangent_on_c1_chart hsna
    Q n V Y Ψ G O S hV hO hG hanti hYV hY hYfin hΨm hΨint hfam hSY

end

end DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz
