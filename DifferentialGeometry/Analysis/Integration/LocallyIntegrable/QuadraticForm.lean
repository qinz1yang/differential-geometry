module

public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance covectorNormedAddCommGroup : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance covectorNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private local instance covectorDualNormedAddCommGroup : NormedAddCommGroup ((E →L[ℝ] ℝ) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance covectorDualNormedSpace : NormedSpace ℝ ((E →L[ℝ] ℝ) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private local instance covectorBilinNormedAddCommGroup :
    NormedAddCommGroup ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance covectorBilinNormedSpace :
    NormedSpace ℝ ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private local instance timeCovectorNormedAddCommGroup : NormedAddCommGroup ((ℝ × E) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance timeCovectorNormedSpace : NormedSpace ℝ ((ℝ × E) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private local instance projectionNormedAddCommGroup :
    NormedAddCommGroup (((ℝ × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance projectionNormedSpace :
    NormedSpace ℝ (((ℝ × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedSpace

theorem aestronglyMeasurable_mul_quadraticForm_fderiv
    {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    {f : ℝ × E → ℝ} (ρ R q : ℝ × E → ℝ)
    (B : ℝ × E → (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hρ : ContinuousOn ρ Ω) (hR : ContinuousOn R Ω) (hq : ContinuousOn q Ω)
    (hB : ContinuousOn B Ω)
    (π : ((ℝ × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
    (μ : Measure (ℝ × E)) :
    (∀ v : (ℝ × E) →L[ℝ] ℝ,
      AEStronglyMeasurable
        (fun z => (ρ z • ((B z (π (fderiv ℝ f z))).comp π)) v)
        (μ.restrict Ω)) ∧
    AEStronglyMeasurable
      (fun z => ρ z *
        ((1 / 2 : ℝ) * B z (π (fderiv ℝ f z)) (π (fderiv ℝ f z)) -
          (1 / 2 : ℝ) * R z + q z)) (μ.restrict Ω) := by
  let d := fun z => π (fderiv ℝ f z)
  let b := fun z => ρ z • ((B z (d z)).comp π)
  let c := fun z => ρ z *
    ((1 / 2 : ℝ) * B z (d z) (d z) - (1 / 2 : ℝ) * R z + q z)
  change (∀ v : (ℝ × E) →L[ℝ] ℝ,
      AEStronglyMeasurable (fun z => b z v) (μ.restrict Ω)) ∧
    AEStronglyMeasurable c (μ.restrict Ω)
  have hdm : AEStronglyMeasurable d (μ.restrict Ω) :=
    π.continuous.comp_aestronglyMeasurable (measurable_fderiv ℝ f).aestronglyMeasurable
  have hρm : AEStronglyMeasurable ρ (μ.restrict Ω) :=
    hρ.aestronglyMeasurable hΩ.measurableSet
  have hRm : AEStronglyMeasurable R (μ.restrict Ω) :=
    hR.aestronglyMeasurable hΩ.measurableSet
  have hqm : AEStronglyMeasurable q (μ.restrict Ω) :=
    hq.aestronglyMeasurable hΩ.measurableSet
  have hBm : AEStronglyMeasurable B (μ.restrict Ω) :=
    hB.aestronglyMeasurable hΩ.measurableSet
  have hBdm : AEStronglyMeasurable (fun z => B z (d z)) (μ.restrict Ω) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E →L[ℝ] ℝ)
      (F := (E →L[ℝ] ℝ) →L[ℝ] ℝ)).continuous.comp_aestronglyMeasurable
        (hBm.prodMk hdm)
  have hQm : AEStronglyMeasurable (fun z => B z (d z) (d z)) (μ.restrict Ω) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E →L[ℝ] ℝ)
      (F := ℝ)).continuous.comp_aestronglyMeasurable (hBdm.prodMk hdm)
  constructor
  · intro v
    exact (hρm.mul (hBdm.apply_continuousLinearMap (π v))).congr
      (Eventually.of_forall fun z => by
        simp only [b, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, Pi.mul_apply])
  · exact hρm.mul (((hQm.const_mul (1 / 2 : ℝ)).sub (hRm.const_mul (1 / 2 : ℝ))).add hqm)

theorem exists_boundOn_mul_quadraticForm_fderiv
    {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    {f : ℝ × E → ℝ} (hf : LocallyLipschitzOn Ω f) (ρ R q : ℝ × E → ℝ)
    (B : ℝ × E → (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hρ : ContinuousOn ρ Ω) (hR : ContinuousOn R Ω) (hq : ContinuousOn q Ω)
    (hB : ContinuousOn B Ω)
    (π : ((ℝ × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
    (μ : Measure (ℝ × E)) {K : Set (ℝ × E)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ M N : ℝ,
      (∀ᵐ z ∂μ.restrict K,
        ‖ρ z • ((B z (π (fderiv ℝ f z))).comp π)‖ ≤ M) ∧
      (∀ᵐ z ∂μ.restrict K,
        ‖ρ z * ((1 / 2 : ℝ) * B z (π (fderiv ℝ f z)) (π (fderiv ℝ f z)) -
          (1 / 2 : ℝ) * R z + q z)‖ ≤ N) := by
  let d := fun z => π (fderiv ℝ f z)
  let b := fun z => ρ z • ((B z (d z)).comp π)
  let c := fun z => ρ z *
    ((1 / 2 : ℝ) * B z (d z) (d z) - (1 / 2 : ℝ) * R z + q z)
  change ∃ M N : ℝ,
    (∀ᵐ z ∂μ.restrict K, ‖b z‖ ≤ M) ∧
    (∀ᵐ z ∂μ.restrict K, ‖c z‖ ≤ N)
  obtain ⟨L, hL, hKL, hLΩ⟩ := exists_compact_between hK hΩ hKΩ
  obtain ⟨C, hLip⟩ := (hf.mono hLΩ).exists_lipschitzOnWith_of_compact hL
  have hderiv (z : ℝ × E) (hz : z ∈ K) : ‖fderiv ℝ f z‖ ≤ (C : ℝ) :=
    norm_fderiv_le_of_lipschitzOn ℝ
      (mem_interior_iff_mem_nhds.mp (hKL hz)) hLip
  let D : ℝ := ‖π‖ * (C : ℝ)
  have hD : 0 ≤ D := mul_nonneg (norm_nonneg _) C.coe_nonneg
  have hd (z : ℝ × E) (hz : z ∈ K) : ‖d z‖ ≤ D :=
    π.le_opNorm_of_le (hderiv z hz)
  have hcoeff : ContinuousOn
      (fun z => ‖ρ z‖ + ‖B z‖ + ‖R z‖ + ‖q z‖) K :=
    ((((hρ.mono hKΩ).norm.add (hB.mono hKΩ).norm).add
      (hR.mono hKΩ).norm).add (hq.mono hKΩ).norm)
  obtain ⟨A₀, hA₀⟩ := hK.exists_bound_of_continuousOn hcoeff
  let A : ℝ := max A₀ 0
  have hA : 0 ≤ A := le_max_right _ _
  have hbounds (z : ℝ × E) (hz : z ∈ K) :
      ‖ρ z‖ ≤ A ∧ ‖B z‖ ≤ A ∧ ‖R z‖ ≤ A ∧ ‖q z‖ ≤ A := by
    have hsum : ‖‖ρ z‖ + ‖B z‖ + ‖R z‖ + ‖q z‖‖ ≤ A :=
      (hA₀ z hz).trans (le_max_left A₀ 0)
    have hnonneg : 0 ≤ ‖ρ z‖ + ‖B z‖ + ‖R z‖ + ‖q z‖ := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg] at hsum
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith only [hsum, norm_nonneg (ρ z), norm_nonneg (B z),
        norm_nonneg (R z), norm_nonneg (q z)]
  have hBd (z : ℝ × E) (hz : z ∈ K) : ‖B z (d z)‖ ≤ A * D := by
    calc
      ‖B z (d z)‖ ≤ ‖B z‖ * ‖d z‖ := (B z).le_opNorm (d z)
      _ ≤ A * D := mul_le_mul (hbounds z hz).2.1 (hd z hz) (norm_nonneg _) hA
  have hQ (z : ℝ × E) (hz : z ∈ K) : ‖B z (d z) (d z)‖ ≤ A * D * D := by
    calc
      ‖B z (d z) (d z)‖ ≤ ‖B z (d z)‖ * ‖d z‖ :=
        (B z (d z)).le_opNorm (d z)
      _ ≤ A * D * D := mul_le_mul (hBd z hz) (hd z hz)
        (norm_nonneg _) (mul_nonneg hA hD)
  refine ⟨A * (A * D * ‖π‖),
    A * ((1 / 2 : ℝ) * (A * D * D) + (1 / 2 : ℝ) * A + A), ?_, ?_⟩
  · filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    have hcomp : ‖(B z (d z)).comp π‖ ≤ A * D * ‖π‖ :=
      ((B z (d z)).opNorm_comp_le π).trans
        (mul_le_mul_of_nonneg_right (hBd z hz) (norm_nonneg _))
    change ‖ρ z • ((B z (d z)).comp π)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul (hbounds z hz).1 hcomp (norm_nonneg _) hA
  · filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    have hscalar :
        ‖(1 / 2 : ℝ) * B z (d z) (d z) - (1 / 2 : ℝ) * R z + q z‖ ≤
          (1 / 2 : ℝ) * (A * D * D) + (1 / 2 : ℝ) * A + A := by
      calc
        ‖(1 / 2 : ℝ) * B z (d z) (d z) - (1 / 2 : ℝ) * R z + q z‖ ≤
            ‖(1 / 2 : ℝ) * B z (d z) (d z) - (1 / 2 : ℝ) * R z‖ + ‖q z‖ :=
          norm_add_le _ _
        _ ≤ (‖(1 / 2 : ℝ) * B z (d z) (d z)‖ +
            ‖(1 / 2 : ℝ) * R z‖) + ‖q z‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
        _ = (1 / 2 : ℝ) * ‖B z (d z) (d z)‖ +
            (1 / 2 : ℝ) * ‖R z‖ + ‖q z‖ := by
          simp only [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        _ ≤ (1 / 2 : ℝ) * (A * D * D) + (1 / 2 : ℝ) * A + A :=
          add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left (hQ z hz) (by norm_num))
              (mul_le_mul_of_nonneg_left (hbounds z hz).2.2.1 (by norm_num)))
            (hbounds z hz).2.2.2
    change ‖ρ z * ((1 / 2 : ℝ) * B z (d z) (d z) -
      (1 / 2 : ℝ) * R z + q z)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hbounds z hz).1 hscalar (norm_nonneg _) hA

theorem locallyIntegrableOn_mul_quadraticForm_fderiv
    {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    {f : ℝ × E → ℝ} (hf : LocallyLipschitzOn Ω f) (ρ R q : ℝ × E → ℝ)
    (B : ℝ × E → (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hρ : ContinuousOn ρ Ω) (hR : ContinuousOn R Ω) (hq : ContinuousOn q Ω)
    (hB : ContinuousOn B Ω)
    (π : ((ℝ × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
    (μ : Measure (ℝ × E)) [IsFiniteMeasureOnCompacts μ] :
    LocallyIntegrableOn
      (fun z => ρ z *
        ((1 / 2 : ℝ) * B z (π (fderiv ℝ f z)) (π (fderiv ℝ f z)) -
          (1 / 2 : ℝ) * R z + q z)) Ω μ := by
  let c := fun z => ρ z *
    ((1 / 2 : ℝ) * B z (π (fderiv ℝ f z)) (π (fderiv ℝ f z)) -
      (1 / 2 : ℝ) * R z + q z)
  change LocallyIntegrableOn c Ω μ
  obtain ⟨_, hcm⟩ := aestronglyMeasurable_mul_quadraticForm_fderiv
    hΩ ρ R q B hρ hR hq hB π μ
  apply (locallyIntegrableOn_iff hΩ.isLocallyClosed).mpr
  intro K hKΩ hK
  obtain ⟨_, N, _, hN⟩ := exists_boundOn_mul_quadraticForm_fderiv
    hΩ hf ρ R q B hρ hR hq hB π μ hK hKΩ
  exact IntegrableOn.of_bound hK.measure_lt_top
    (hcm.mono_measure (Measure.restrict_mono hKΩ le_rfl)) N hN

end DifferentialGeometry.Analysis
