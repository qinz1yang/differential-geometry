module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Rellich.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.LipschitzWitness
public import DifferentialGeometry.External.DeGiorgi.SobolevSpace.Approximation
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.GlobalMultiplier
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

section LipschitzCutoff

section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_memW01p_mul_norm_le
    {Ω : Set E} (hΩ : IsOpen Ω)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηΩ : tsupport η ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : E → ℝ}, DeGiorgi.MemW1p 2 f Ω →
      DeGiorgi.MemW01p 2 (fun x => η x * f x) Ω ∧
        eLpNorm (fun x => η x * f x) 2 (volume.restrict Ω) ≤
          ENNReal.ofReal C * iteratedWeakSobolevNorm 1 2 f Ω ∧
        ∀ hw : DeGiorgi.MemW1pWitness 2 (fun x => η x * f x) Ω, ∀ i : Fin d,
          eLpNorm (fun x => hw.weakGrad x i) 2 (volume.restrict Ω) ≤
            ENNReal.ofReal C * iteratedWeakSobolevNorm 1 2 f Ω := by
  classical
  obtain ⟨Cη, hCη, hηbound⟩ :=
    exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport hη hηc 1
  obtain ⟨K, hK0, hK⟩ :=
    exists_uniform_wkpNorm_smul_le (d := d) 1 (p := 2) (by norm_num) hη hCη
      (fun j hj x => hηbound x j hj)
  refine ⟨K, hK0, ?_⟩
  intro f hf
  by_cases hd : d = 0
  · subst d
    have hfW : MemWkp (d := 0) 1 2 f Ω := MemWkp.one_iff_memW1p.mpr hf
    have hηfW : MemWkp (d := 0) 1 2 (fun x => η x * f x) Ω := (hK hΩ hfW).1
    have hηf_norm : iteratedWeakSobolevNorm (d := 0) 1 2 (fun x => η x * f x) Ω ≤
        ENNReal.ofReal K * iteratedWeakSobolevNorm (d := 0) 1 2 f Ω := (hK hΩ hfW).2
    let g : EuclideanSpace ℝ (Fin 0) → ℝ := fun x => η x * f x
    let wη : DeGiorgi.MemW1pWitness 2 g Ω := DeGiorgi.MemW1p.someWitness hηfW.memW1p
    have hg_const : g = fun _ => g 0 := by
      funext x
      rw [Subsingleton.elim x 0]
    have hg_smooth : ContDiff ℝ ∞ g := by
      rw [hg_const]
      exact contDiff_const
    have hg_compact : HasCompactSupport g := hηc.mul_right
    have hg_sub : tsupport g ⊆ Ω := tsupport_mul_subset_left.trans hηΩ
    have hg01 : DeGiorgi.MemW01p 2 g Ω := by
      refine ⟨hηfW.memW1p, wη, fun _ => g, (fun _ => hg_smooth), (fun _ => hg_compact),
        (fun _ => hg_sub), ?_, ?_⟩
      · simp
      · intro i
        exact Fin.elim0 i
    have hgle : eLpNorm g 2 (volume.restrict Ω) ≤
        iteratedWeakSobolevNorm (d := 0) 1 2 g Ω := by
      rw [wkpNorm_succ_eq_eLpNorm_add_sum_partial (d := 0) 0 2 Ω g]
      simp only [wkpNorm_zero]
      simp
    refine ⟨hg01, hgle.trans hηf_norm, ?_⟩
    intro hw i
    exact Fin.elim0 i
  · let _ : NeZero d := ⟨hd⟩
    have hfW : MemWkp (d := d) 1 2 f Ω := MemWkp.one_iff_memW1p.mpr hf
    have hηfW : MemWkp (d := d) 1 2 (fun x => η x * f x) Ω := (hK hΩ hfW).1
    have hηf_norm : iteratedWeakSobolevNorm (d := d) 1 2 (fun x => η x * f x) Ω ≤
        ENNReal.ofReal K * iteratedWeakSobolevNorm (d := d) 1 2 f Ω := (hK hΩ hfW).2
    have hηf_support : tsupport (fun x => η x * f x) ⊆ Ω :=
      tsupport_mul_subset_left.trans hηΩ
    have hηf_compact : HasCompactSupport (fun x => η x * f x) := hηc.mul_right
    have hηf01 : DeGiorgi.MemW01p 2 (fun x => η x * f x) Ω := by
      simpa only [ENNReal.ofReal_ofNat] using
        DeGiorgi.memW01p_of_memW1p_of_tsupport_subset hΩ (p := 2) (by norm_num)
          (by simpa only [ENNReal.ofReal_ofNat] using hηfW.memW1p) hηf_compact hηf_support
    let wη : DeGiorgi.MemW1pWitness 2 (fun x => η x * f x) Ω :=
      DeGiorgi.MemW1p.someWitness hηfW.memW1p
    have hle_wkp (i : Fin d) :
        eLpNorm (fun x => wη.weakGrad x i) 2 (volume.restrict Ω) ≤
          iteratedWeakSobolevNorm (d := d) 1 2 (fun x => η x * f x) Ω := by
      have hae : (fun x => wη.weakGrad x i) =ᵐ[volume.restrict Ω]
          chosenWeakPartialOrZero (d := d) 2 i (fun x => η x * f x) Ω := by
        have hcomp := DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ
          (wη.isWeakGrad i)
          (chosenWeakPartialOrZero_isWeakPartial_of_mem hηfW.memW1p i)
          ((wη.weakGrad_component_memLp i).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
          ((chosenWeakPartialOrZero_memLp_of_mem hηfW.memW1p i).locallyIntegrable
            (by norm_num : (1 : ℝ≥0∞) ≤ 2))
        exact hcomp
      rw [eLpNorm_congr_ae hae]
      rw [wkpNorm_succ_eq_eLpNorm_add_sum_partial (d := d) 0 2 Ω (fun x => η x * f x)]
      simp only [wkpNorm_zero]
      exact (Finset.single_le_sum
        (f := fun i : Fin d =>
          eLpNorm (chosenWeakPartialOrZero (d := d) 2 i (fun x => η x * f x) Ω) 2
            (volume.restrict Ω))
        (fun i _ => zero_le) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le)
    have hηf_le : eLpNorm (fun x => η x * f x) 2 (volume.restrict Ω) ≤
        iteratedWeakSobolevNorm (d := d) 1 2 (fun x => η x * f x) Ω := by
      rw [wkpNorm_succ_eq_eLpNorm_add_sum_partial (d := d) 0 2 Ω (fun x => η x * f x)]
      simp only [wkpNorm_zero]
      exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => zero_le))
    refine ⟨hηf01, hηf_le.trans hηf_norm, ?_⟩
    intro hw i
    have hsame : hw.weakGrad =ᵐ[volume.restrict Ω] wη.weakGrad :=
      DeGiorgi.MemW1pWitness.ae_eq hΩ hw wη
    have hcomp : (fun x => hw.weakGrad x i) =ᵐ[volume.restrict Ω]
        (fun x => wη.weakGrad x i) :=
      hsame.mono (fun x hx => by simpa only using congrArg (fun v : E => v.ofLp i) hx)
    calc
      eLpNorm (fun x => hw.weakGrad x i) 2 (volume.restrict Ω) =
          eLpNorm (fun x => wη.weakGrad x i) 2 (volume.restrict Ω) :=
        eLpNorm_congr_ae hcomp
      _ ≤ iteratedWeakSobolevNorm (d := d) 1 2 (fun x => η x * f x) Ω := hle_wkp i
      _ ≤ ENNReal.ofReal K * iteratedWeakSobolevNorm (d := d) 1 2 f Ω := hηf_norm

theorem exists_memW01p_smooth_mul_bounds_of_lipschitz
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩbdd : Bornology.IsBounded Ω)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηΩ : tsupport η ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : E → ℝ} {K : ℝ≥0} {A B : ℝ},
      LipschitzWith K f → (∫ x in Ω, f x ^ 2) ≤ A →
      (∫ x in Ω, ‖fderiv ℝ f x‖ ^ 2) ≤ B →
        DeGiorgi.MemW01p 2 (fun x => η x * f x) Ω ∧
        eLpNorm (fun x => η x * f x) 2 (volume.restrict Ω) ≤
          ENNReal.ofReal (C * (Real.sqrt A + Real.sqrt B)) ∧
        ∀ hw : DeGiorgi.MemW1pWitness 2 (fun x => η x * f x) Ω, ∀ i : Fin d,
          eLpNorm (fun x => hw.weakGrad x i) 2 (volume.restrict Ω) ≤
            ENNReal.ofReal (C * (Real.sqrt A + Real.sqrt B)) := by
  obtain ⟨C₀, hC₀, hmul⟩ :=
    exists_memW01p_mul_norm_le (d := d) hΩ hη hηc hηΩ
  let D : ℝ := (d : ℝ) + 1
  have hD0 : 0 ≤ D := by positivity
  have hD1 : 1 ≤ D := by dsimp [D]; linarith [show (0 : ℝ) ≤ d by exact_mod_cast Nat.zero_le d]
  refine ⟨C₀ * D, mul_nonneg hC₀ hD0, ?_⟩
  intro f K A B hf hA hB
  let _ : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩbdd.measure_lt_top.ne
  obtain ⟨F, hF⟩ := hΩbdd.isCompact_closure.exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hfm : MemLp f 2 (volume.restrict Ω) := by
    refine MemLp.of_bound hf.continuous.aestronglyMeasurable F ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact hF x (subset_closure hx)
  have hdfm : MemLp (fderiv ℝ f) 2 (volume.restrict Ω) :=
    MemLp.of_bound
      ((measurable_fderiv ℝ f).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      K (Eventually.of_forall fun x => norm_fderiv_le_of_lipschitz ℝ hf)
  obtain ⟨hu, hrep, _⟩ := exists_memW1pWitness_fderiv_of_lipschitz hf hfm hdfm
  have hfun : eLpNorm f 2 (volume.restrict Ω) ≤ ENNReal.ofReal (Real.sqrt A) := by
    apply DifferentialGeometry.Analysis.Integration.eLpNorm_two_le_of_integral_norm_sq_le hfm
    simpa only [Real.norm_eq_abs, sq_abs] using hA
  have hderiv : eLpNorm (fderiv ℝ f) 2 (volume.restrict Ω) ≤
      ENNReal.ofReal (Real.sqrt B) :=
    DifferentialGeometry.Analysis.Integration.eLpNorm_two_le_of_integral_norm_sq_le hdfm hB
  have hpartial (i : Fin d) : eLpNorm (fun x => hu.weakGrad x i) 2
      (volume.restrict Ω) ≤ ENNReal.ofReal (Real.sqrt B) := by
    refine (eLpNorm_mono (hu.weakGrad_component_memLp i).aestronglyMeasurable
      fun x => ?_).trans hderiv
    rw [hrep x i]
    simpa using (fderiv ℝ f x).le_opNorm (EuclideanSpace.single i 1)
  have hchosen (i : Fin d) : chosenWeakPartialOrZero (d := d) 2 i f Ω =ᵐ[volume.restrict Ω]
      (fun x => hu.weakGrad x i) := by
    exact DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ
      (chosenWeakPartialOrZero_isWeakPartial_of_mem hu.memW1p i)
      (hu.isWeakGrad i)
      ((chosenWeakPartialOrZero_memLp_of_mem hu.memW1p i).locallyIntegrable
        (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      ((hu.weakGrad_component_memLp i).locallyIntegrable
        (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hsum : (∑ i : Fin d,
      eLpNorm (chosenWeakPartialOrZero (d := d) 2 i f Ω) 2 (volume.restrict Ω)) ≤
      ENNReal.ofReal ((d : ℝ) * Real.sqrt B) := by
    calc
      (∑ i : Fin d, eLpNorm (chosenWeakPartialOrZero (d := d) 2 i f Ω) 2
          (volume.restrict Ω)) =
          ∑ i : Fin d, eLpNorm (fun x => hu.weakGrad x i) 2 (volume.restrict Ω) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact eLpNorm_congr_ae (hchosen i)
      _ ≤ ∑ _i : Fin d, ENNReal.ofReal (Real.sqrt B) :=
        Finset.sum_le_sum (fun i _ => hpartial i)
      _ = (d : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt B) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal ((d : ℝ) * Real.sqrt B) := by
        rw [← ENNReal.ofReal_natCast d]
        exact (ENNReal.ofReal_mul (Nat.cast_nonneg d)).symm
  have hwkp : iteratedWeakSobolevNorm (d := d) 1 2 f Ω ≤
      ENNReal.ofReal (Real.sqrt A + (d : ℝ) * Real.sqrt B) := by
    calc
      iteratedWeakSobolevNorm (d := d) 1 2 f Ω =
          eLpNorm f 2 (volume.restrict Ω) +
            ∑ i : Fin d, eLpNorm (chosenWeakPartialOrZero (d := d) 2 i f Ω) 2
              (volume.restrict Ω) := by
        rw [wkpNorm_succ_eq_eLpNorm_add_sum_partial (d := d) 0 2 Ω f]
        simp only [wkpNorm_zero]
      _ ≤ ENNReal.ofReal (Real.sqrt A) + ENNReal.ofReal ((d : ℝ) * Real.sqrt B) :=
        add_le_add hfun hsum
      _ = ENNReal.ofReal (Real.sqrt A + (d : ℝ) * Real.sqrt B) := by
        rw [ENNReal.ofReal_add (Real.sqrt_nonneg _)
          (mul_nonneg (Nat.cast_nonneg d) (Real.sqrt_nonneg _))]
  have hwkpD : iteratedWeakSobolevNorm (d := d) 1 2 f Ω ≤
      ENNReal.ofReal (D * (Real.sqrt A + Real.sqrt B)) := by
    refine hwkp.trans (ENNReal.ofReal_le_ofReal ?_)
    have hA0 : 0 ≤ Real.sqrt A := Real.sqrt_nonneg _
    have hB0 : 0 ≤ Real.sqrt B := Real.sqrt_nonneg _
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith
  have hmain := hmul hu.memW1p
  have hfac : ENNReal.ofReal C₀ * ENNReal.ofReal (D * (Real.sqrt A + Real.sqrt B)) =
      ENNReal.ofReal ((C₀ * D) * (Real.sqrt A + Real.sqrt B)) := by
    rw [← ENNReal.ofReal_mul hC₀]
    congr 1
    ring
  refine ⟨hmain.1, ?_, ?_⟩
  · calc
      eLpNorm (fun x => η x * f x) 2 (volume.restrict Ω) ≤
          ENNReal.ofReal C₀ * iteratedWeakSobolevNorm (d := d) 1 2 f Ω := hmain.2.1
      _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal (D * (Real.sqrt A + Real.sqrt B)) := by
        gcongr
      _ = ENNReal.ofReal ((C₀ * D) * (Real.sqrt A + Real.sqrt B)) := hfac
  · intro hw i
    calc
      eLpNorm (fun x => hw.weakGrad x i) 2 (volume.restrict Ω) ≤
          ENNReal.ofReal C₀ * iteratedWeakSobolevNorm (d := d) 1 2 f Ω := hmain.2.2 hw i
      _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal (D * (Real.sqrt A + Real.sqrt B)) := by
        gcongr
      _ = ENNReal.ofReal ((C₀ * D) * (Real.sqrt A + Real.sqrt B)) := hfac

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end

section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

theorem exists_memW01p_complex_cutoff_bounds_of_lipschitz
    {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηball : tsupport η ⊆ ball (0 : ℂ) 1) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℂ → ℝ} {K : ℝ≥0} {A B : ℝ},
      LipschitzWith K f → (∫ z in ball (0 : ℂ) 1, f z ^ 2) ≤ A →
      (∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ f z‖ ^ 2) ≤ B →
        DeGiorgi.MemW01p 2 (fun x => η (e x) * f (e x)) (ball 0 1) ∧
        eLpNorm (fun x => η (e x) * f (e x)) 2 (volume.restrict (ball 0 1)) ≤
          ENNReal.ofReal (C * (Real.sqrt A + Real.sqrt B)) ∧
        ∀ hw : DeGiorgi.MemW1pWitness 2 (fun x => η (e x) * f (e x)) (ball 0 1),
          ∀ i : Fin 2, eLpNorm (fun x => hw.weakGrad x i) 2
            (volume.restrict (ball 0 1)) ≤
              ENNReal.ofReal (C * (Real.sqrt A + Real.sqrt B)) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hball : e ⁻¹' ball (0 : ℂ) 1 = ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x
    simp only [mem_preimage, mem_ball_zero_iff, e.norm_map]
  have hint (q : ℂ → ℝ) :
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, q (e x)) =
        ∫ z in ball (0 : ℂ) 1, q z := by
    simpa only [hball] using e.measurePreserving.setIntegral_preimage_emb
      e.toHomeomorph.measurableEmbedding q (ball (0 : ℂ) 1)
  have hηe : ContDiff ℝ ∞ (η ∘ e) := hη.comp e.toContinuousLinearEquiv.contDiff
  have hηec : HasCompactSupport (η ∘ e) := hηc.comp_homeomorph e.toHomeomorph
  have hηeb : tsupport (η ∘ e) ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [← hball]
    exact (tsupport_comp_subset_preimage η e.continuous).trans (preimage_mono hηball)
  obtain ⟨C, hC, hcut⟩ := Euclidean.exists_memW01p_smooth_mul_bounds_of_lipschitz
    isOpen_ball isBounded_ball hηe hηec hηeb
  refine ⟨C, hC, ?_⟩
  intro f K A B hf hA hB
  have hfe : LipschitzWith K (f ∘ e) := by
    simpa only [mul_one] using hf.comp e.lipschitzWith
  have hAe : (∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, (f ∘ e) x ^ 2) ≤ A := by
    change (∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, f (e x) ^ 2) ≤ A
    rw [hint (fun z => f z ^ 2)]
    exact hA
  have hnorm (x : EuclideanSpace ℝ (Fin 2)) :
      ‖fderiv ℝ (f ∘ e) x‖ = ‖fderiv ℝ f (e x)‖ := by
    change ‖fderiv ℝ (f ∘ (e.toContinuousLinearEquiv : _ → _)) x‖ = _
    rw [e.toContinuousLinearEquiv.comp_right_fderiv]
    exact (fderiv ℝ f (e x)).opNorm_comp_linearIsometryEquiv e
  have hBe : (∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖fderiv ℝ (f ∘ e) x‖ ^ 2) ≤ B := by
    simp_rw [hnorm]
    rw [hint (fun z => ‖fderiv ℝ f z‖ ^ 2)]
    exact hB
  exact hcut hfe hAe hBe

end DifferentialGeometry.Analysis.Sobolev

end

end

end LipschitzCutoff

section ComplexCutoff

section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

theorem rellich_kondrachov_seq_complex_cutoff_of_lipschitz
    {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηball : tsupport η ⊆ ball (0 : ℂ) 1)
    (f : ℕ → ℂ → ℝ) (hf : ∀ n, ∃ K : ℝ≥0, LipschitzWith K (f n))
    {A B : ℝ} (hA : ∀ n, (∫ z in ball (0 : ℂ) 1, f n z ^ 2) ≤ A)
    (hB : ∀ n, (∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ (f n) z‖ ^ 2) ≤ B) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin 2) → ℝ),
      StrictMono φ ∧ MemLp v 2 (volume.restrict (ball 0 1)) ∧
      Tendsto (fun n => eLpNorm (fun x => η (e x) * f (φ n) (e x) - v x)
        2 (volume.restrict (ball 0 1))) atTop (𝓝 0) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let u : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n x => η (e x) * f n (e x)
  obtain ⟨C, hC, hcut⟩ := exists_memW01p_complex_cutoff_bounds_of_lipschitz hη hηc hηball
  let D := C * (Real.sqrt A + Real.sqrt B)
  have hD : 0 ≤ D := mul_nonneg hC (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hu (n : ℕ) :
      DeGiorgi.MemW01p 2 (u n) (ball 0 1) ∧
      eLpNorm (u n) 2 (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal D ∧
      ∀ hw : DeGiorgi.MemW1pWitness 2 (u n) (ball 0 1), ∀ i : Fin 2,
        eLpNorm (fun x => hw.weakGrad x i) 2 (volume.restrict (ball 0 1)) ≤
          ENNReal.ofReal D := by
    obtain ⟨K, hK⟩ := hf n
    exact hcut hK (hA n) (hB n)
  have hmem (n : ℕ) : DeGiorgi.MemW01p 2 (u n) (ball 0 1) := (hu n).1
  have hfun (n : ℕ) :
      eLpNorm (u n) 2 (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal (2 * D) :=
    (hu n).2.1.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  have hgrad (n : ℕ) :
      ∑ i : Fin 2,
        eLpNorm (fun x => (Classical.choose (hmem n).2).weakGrad x i)
          2 (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal (2 * D) := by
    calc
      _ ≤ ∑ _i : Fin 2, ENNReal.ofReal D :=
        Finset.sum_le_sum fun i _ => (hu n).2.2 (Classical.choose (hmem n).2) i
      _ = _ := by
        simp only [Fin.sum_univ_two]
        rw [two_mul, ENNReal.ofReal_add hD hD]
  obtain ⟨φ, hφ, v, hv, hlim⟩ := rellich_kondrachov_W01p_seq
    isOpen_ball isBounded_ball (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hmem hfun hgrad
  exact ⟨φ, v, hφ, hv, hlim⟩

end DifferentialGeometry.Analysis.Sobolev

end

end

end ComplexCutoff
