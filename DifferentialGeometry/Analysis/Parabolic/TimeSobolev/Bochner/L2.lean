module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import DifferentialGeometry.Analysis.Integration.Lp.Bilinear
public import DifferentialGeometry.Analysis.Integration.Lp.DualRepresentative
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2.Defs
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2.Basic

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TimeSobolev

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {T : ℝ}

section Hilbert

variable [InnerProductSpace ℝ X]

omit [NormedSpace ℝ X] [CompleteSpace X] in
theorem abs_intervalIntegral_inner_le_norm
    (f g : timeL2 X T) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) T) (hb : b ∈ Set.Icc (0 : ℝ) T) :
    |∫ t in a..b, inner ℝ (f t) (g t)| ≤ ‖f‖ * ‖g‖ := by
  let ν : Measure ℝ := volume.restrict (Set.uIoc a b)
  have hsub : Set.uIoc a b ⊆ Set.Icc (0 : ℝ) T :=
    Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ha hb)
  have hν : ν ≤ timeMeasure T := by
    exact Measure.restrict_mono hsub le_rfl
  have hf : MemLp (fun t => f t) 2 ν :=
    (Lp.memLp f).mono_measure hν
  have hg : MemLp (fun t => g t) 2 ν :=
    (Lp.memLp g).mono_measure hν
  have hprod : Integrable (fun t => ‖f t‖ * ‖g t‖) ν := by
    change Integrable ((fun t => ‖f t‖) * fun t => ‖g t‖) ν
    exact hf.norm.integrable_mul hg.norm
  have hinner : Integrable (fun t => inner ℝ (f t) (g t)) ν := by
    refine hprod.mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
    filter_upwards [] with t
    exact norm_inner_le_norm _ _
  have hholder :
      (∫ t, ‖f t‖ * ‖g t‖ ∂ν) ≤
        Real.sqrt (∫ t, ‖f t‖ ^ 2 ∂ν) *
          Real.sqrt (∫ t, ‖g t‖ ^ 2 ∂ν) := by
    have hf' : MemLp (fun t => f t) (ENNReal.ofReal (2 : ℝ)) ν := by
      simpa using hf
    have hg' : MemLp (fun t => g t) (ENNReal.ofReal (2 : ℝ)) ν := by
      simpa using hg
    have h := integral_mul_norm_le_Lp_mul_Lq
      (μ := ν) Real.HolderConjugate.two_two hf' hg'
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h
  have hfint : Integrable (fun t => ‖f t‖ ^ 2) (timeMeasure T) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp
      (Lp.memLp f)
  have hgint : Integrable (fun t => ‖g t‖ ^ 2) (timeMeasure T) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp
      (Lp.memLp g)
  have hfmono : (∫ t, ‖f t‖ ^ 2 ∂ν) ≤
      ∫ t, ‖f t‖ ^ 2 ∂(timeMeasure T) :=
    integral_mono_measure hν (Eventually.of_forall fun t => sq_nonneg ‖f t‖) hfint
  have hgmono : (∫ t, ‖g t‖ ^ 2 ∂ν) ≤
      ∫ t, ‖g t‖ ^ 2 ∂(timeMeasure T) :=
    integral_mono_measure hν (Eventually.of_forall fun t => sq_nonneg ‖g t‖) hgint
  calc
    |∫ t in a..b, inner ℝ (f t) (g t)| =
        ‖∫ t, inner ℝ (f t) (g t) ∂ν‖ := by
      rw [intervalIntegral.abs_intervalIntegral_eq]
      rfl
    _ ≤ ∫ t, ‖inner ℝ (f t) (g t)‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ t, ‖f t‖ * ‖g t‖ ∂ν := by
      exact integral_mono_ae hinner.norm hprod
        (Eventually.of_forall fun t => norm_inner_le_norm _ _)
    _ ≤ Real.sqrt (∫ t, ‖f t‖ ^ 2 ∂ν) *
        Real.sqrt (∫ t, ‖g t‖ ^ 2 ∂ν) := hholder
    _ ≤ Real.sqrt (∫ t, ‖f t‖ ^ 2 ∂(timeMeasure T)) *
        Real.sqrt (∫ t, ‖g t‖ ^ 2 ∂(timeMeasure T)) := by
      gcongr
    _ = ‖f‖ * ‖g‖ := by
      have hfnorm : (∫ t, ‖f t‖ ^ 2 ∂(timeMeasure T)) = ‖f‖ ^ 2 := by
        simpa only [timeMeasure] using (norm_sq_eq_integral f).symm
      have hgnorm : (∫ t, ‖g t‖ ^ 2 ∂(timeMeasure T)) = ‖g‖ ^ 2 := by
        simpa only [timeMeasure] using (norm_sq_eq_integral g).symm
      rw [hfnorm, hgnorm,
        Real.sqrt_sq (norm_nonneg f), Real.sqrt_sq (norm_nonneg g)]

end Hilbert

section HilbertDuality

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

private theorem dualRepresentative_aestronglyMeasurable_of_hilbertBasis
    {ι : Type*} [Encodable ι] (b : HilbertBasis ι ℝ Y)
    (F : ℝ → Y →L[ℝ] ℝ)
    (hF : ∀ y, AEStronglyMeasurable (fun t => F t y) (timeMeasure T)) :
    AEStronglyMeasurable (fun t => (InnerProductSpace.toDual ℝ Y).symm (F t))
      (timeMeasure T) := by
  exact DifferentialGeometry.Analysis.dualRepresentative_aestronglyMeasurable_of_hilbertBasis
    b (timeMeasure T) F hF

theorem dualRepresentative_aestronglyMeasurable_of_apply_aestronglyMeasurable
    [TopologicalSpace.SeparableSpace Y]
    (F : ℝ → Y →L[ℝ] ℝ)
    (hF : ∀ y, AEStronglyMeasurable (fun t => F t y) (timeMeasure T)) :
    AEStronglyMeasurable (fun t => (InnerProductSpace.toDual ℝ Y).symm (F t))
      (timeMeasure T) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℝ Y
  let _ : Countable ι := hilbertBasisIndex_countable b
  let _ : Encodable ι := Encodable.ofCountable ι
  exact dualRepresentative_aestronglyMeasurable_of_hilbertBasis b F hF

theorem dualRepresentative_aestronglyMeasurable_of_apply_continuousOn
    [TopologicalSpace.SeparableSpace Y]
    (F : ℝ → Y →L[ℝ] ℝ)
    (hF : ∀ y, ContinuousOn (fun t => F t y) (Set.Icc (0 : ℝ) T)) :
    AEStronglyMeasurable (fun t => (InnerProductSpace.toDual ℝ Y).symm (F t))
      (timeMeasure T) := by
  apply dualRepresentative_aestronglyMeasurable_of_apply_aestronglyMeasurable F
  intro y
  unfold timeMeasure
  exact (hF y).aestronglyMeasurable measurableSet_Icc

theorem dualRepresentative_memLp_of_apply_continuousOn_of_bound
    [TopologicalSpace.SeparableSpace Y]
    (F : ℝ → Y →L[ℝ] ℝ)
    (hF : ∀ y, ContinuousOn (fun t => F t y) (Set.Icc (0 : ℝ) T))
    {C : ℝ} (hC : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖F t‖ ≤ C) :
    MemLp (fun t => (InnerProductSpace.toDual ℝ Y).symm (F t)) 2
      (timeMeasure T) := by
  apply DifferentialGeometry.Analysis.dualRepresentative_memLp_of_apply_aestronglyMeasurable_of_bound F
  · intro y
    unfold timeMeasure
    exact (hF y).aestronglyMeasurable measurableSet_Icc
  · unfold timeMeasure
    refine (ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun t ht => ?_)
    exact hC t ht

theorem bilinear_left_representative_memLp
    {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [TopologicalSpace.SeparableSpace Y]
    (u : timeL2 X T)
    (B : ℝ → X →L[ℝ] Y →L[ℝ] ℝ)
    (hB : ∀ x y, AEStronglyMeasurable (fun t => B t x y) (timeMeasure T))
    {C : ℝ} (hC : ∀ᵐ t ∂(timeMeasure T), ‖B t‖ ≤ C) :
    MemLp (fun t => (InnerProductSpace.toDual ℝ Y).symm (B t (u t))) 2
      (timeMeasure T) := by
  let A : ℝ → X →L[ℝ] Y := fun t =>
    (InnerProductSpace.toDual ℝ Y).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (B t)
  have hA : ∀ x, AEStronglyMeasurable (fun t => A t x) (timeMeasure T) := by
    intro x
    have hCx : ∀ᵐ t ∂(timeMeasure T), ‖B t x‖ ≤ max 0 C * ‖x‖ := by
      filter_upwards [hC] with t ht
      exact ((B t).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (ht.trans (le_max_right 0 C)) (norm_nonneg x))
    exact (DifferentialGeometry.Analysis.dualRepresentative_memLp_of_apply_aestronglyMeasurable_of_bound
      (fun t => B t x) (hB x) hCx).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun t => A t (u t)) (timeMeasure T) :=
    AEStronglyMeasurable.clm_apply_of_apply_aestronglyMeasurable
      A hA u (Lp.aestronglyMeasurable u)
  refine MemLp.of_le_mul (c := max 0 C) (Lp.memLp u) ?_ ?_
  · refine hmeas.congr (Eventually.of_forall fun t => ?_)
    rfl
  · filter_upwards [hC] with t ht
    change ‖(InnerProductSpace.toDual ℝ Y).symm (B t (u t))‖ ≤
      max 0 C * ‖u t‖
    calc
      ‖(InnerProductSpace.toDual ℝ Y).symm (B t (u t))‖ = ‖B t (u t)‖ := by
        exact (InnerProductSpace.toDual ℝ Y).symm.norm_map _
      _ ≤ ‖B t‖ * ‖u t‖ := (B t).le_opNorm (u t)
      _ ≤ max 0 C * ‖u t‖ := by
        gcongr
        exact ht.trans (le_max_right 0 C)

theorem inner_ofContinuousOn_dualRepresentative
    (F : ℝ → Y →L[ℝ] ℝ) (hF : ContinuousOn F (Set.Icc (0 : ℝ) T))
    (u : timeL2 Y T) :
    inner ℝ u (ofContinuousOn
      (((InnerProductSpace.toDual ℝ Y).symm.continuous.comp_continuousOn hF))) =
      ∫ t in Set.Icc (0 : ℝ) T, F t (u t) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ofContinuousOn
    (((InnerProductSpace.toDual ℝ Y).symm.continuous.comp_continuousOn hF))] with t ht
  rw [ht, real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

theorem tendsto_integral_apply_of_weakly_tendsto
    {U : ℕ → timeL2 Y T} {u : timeL2 Y T}
    (hU : ∀ z, Tendsto (fun m => inner ℝ (U m) z) atTop
      (𝓝 (inner ℝ u z)))
    (F : ℝ → Y →L[ℝ] ℝ) (hF : ContinuousOn F (Set.Icc (0 : ℝ) T)) :
    Tendsto (fun m => ∫ t in Set.Icc (0 : ℝ) T, F t (U m t)) atTop
      (𝓝 (∫ t in Set.Icc (0 : ℝ) T, F t (u t))) := by
  let z : timeL2 Y T := ofContinuousOn
    (((InnerProductSpace.toDual ℝ Y).symm.continuous.comp_continuousOn hF))
  simpa only [z, inner_ofContinuousOn_dualRepresentative F hF] using hU z

theorem tendsto_integral_apply_of_weakly_tendsto_of_apply_aestronglyMeasurable
    [TopologicalSpace.SeparableSpace Y]
    {U : ℕ → timeL2 Y T} {u : timeL2 Y T}
    (hU : ∀ z, Tendsto (fun m => inner ℝ (U m) z) atTop
      (𝓝 (inner ℝ u z)))
    (F : ℝ → Y →L[ℝ] ℝ)
    (hF : ∀ y, AEStronglyMeasurable (fun t => F t y) (timeMeasure T))
    {C : ℝ} (hC : ∀ᵐ t ∂(timeMeasure T), ‖F t‖ ≤ C) :
    Tendsto (fun m => ∫ t in Set.Icc (0 : ℝ) T, F t (U m t)) atTop
      (𝓝 (∫ t in Set.Icc (0 : ℝ) T, F t (u t))) := by
  let hz := DifferentialGeometry.Analysis.dualRepresentative_memLp_of_apply_aestronglyMeasurable_of_bound F hF hC
  let z : timeL2 Y T := hz.toLp
    (fun t => (InnerProductSpace.toDual ℝ Y).symm (F t))
  have hinner : ∀ v : timeL2 Y T,
      inner ℝ v z = ∫ t in Set.Icc (0 : ℝ) T, F t (v t) := by
    intro v
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hz.coeFn_toLp] with t ht
    rw [show z t = (InnerProductSpace.toDual ℝ Y).symm (F t) from ht,
      real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  simpa only [hinner] using hU z

theorem integrable_weighted_bilinear_of_apply_aestronglyMeasurable
    [TopologicalSpace.SeparableSpace Y]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (u : timeL2 Y T)
    (B : ℝ → Y →L[ℝ] Z →L[ℝ] ℝ)
    (hB : ∀ y z, AEStronglyMeasurable (fun t ↦ B t y z) (timeMeasure T))
    {C : ℝ} (hC : ∀ᵐ t ∂(timeMeasure T), ‖B t‖ ≤ C)
    (c : ℝ → ℝ) (hc : AEStronglyMeasurable c (timeMeasure T))
    {K : ℝ} (hK : ∀ᵐ t ∂(timeMeasure T), ‖c t‖ ≤ K)
    (z : Z) :
    Integrable (fun t ↦ c t * B t (u t) z) (timeMeasure T) := by
  let F : ℝ → Y →L[ℝ] ℝ := fun t ↦ c t • (B t).flip z
  have hF : ∀ y, AEStronglyMeasurable (fun t ↦ F t y) (timeMeasure T) := by
    intro y
    refine (hc.mul (hB y z)).congr (Eventually.of_forall fun t ↦ ?_)
    change c t * B t y z = (c t • (B t).flip z) y
    simp only [smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  have hFbound : ∀ᵐ t ∂(timeMeasure T),
      ‖F t‖ ≤ max 0 K * (max 0 C * ‖z‖) := by
    filter_upwards [hC, hK] with t hBt hct
    calc
      ‖F t‖ ≤ ‖c t‖ * (‖B t‖ * ‖z‖) := by
        dsimp only [F]
        rw [norm_smul]
        gcongr
        simpa only [ContinuousLinearMap.opNorm_flip] using (B t).flip.le_opNorm z
      _ ≤ max 0 K * (max 0 C * ‖z‖) := by
        gcongr
        · exact hct.trans (le_max_right 0 K)
        · exact hBt.trans (le_max_right 0 C)
  let hv := DifferentialGeometry.Analysis.dualRepresentative_memLp_of_apply_aestronglyMeasurable_of_bound
    F hF hFbound
  let v : timeL2 Y T := hv.toLp
    (fun t ↦ (InnerProductSpace.toDual ℝ Y).symm (F t))
  refine (MeasureTheory.L2.integrable_inner u v).congr ?_
  filter_upwards [hv.coeFn_toLp] with t ht
  rw [show v t = (InnerProductSpace.toDual ℝ Y).symm (F t) from ht]
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  simp only [F, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]

theorem tendsto_integral_weighted_bilinear_of_weakly_tendsto_of_apply_aestronglyMeasurable
    [TopologicalSpace.SeparableSpace Y]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : ℕ → timeL2 Y T} {u : timeL2 Y T}
    (hU : ∀ z, Tendsto (fun m ↦ inner ℝ (U m) z) atTop
      (𝓝 (inner ℝ u z)))
    (B : ℝ → Y →L[ℝ] Z →L[ℝ] ℝ)
    (hB : ∀ y z, AEStronglyMeasurable (fun t ↦ B t y z) (timeMeasure T))
    {C : ℝ} (hC : ∀ᵐ t ∂(timeMeasure T), ‖B t‖ ≤ C)
    (c : ℝ → ℝ) (hc : AEStronglyMeasurable c (timeMeasure T))
    {K : ℝ} (hK : ∀ᵐ t ∂(timeMeasure T), ‖c t‖ ≤ K)
    (z : Z) :
    Tendsto (fun m ↦ ∫ t in Set.Icc (0 : ℝ) T, c t * B t (U m t) z) atTop
      (𝓝 (∫ t in Set.Icc (0 : ℝ) T, c t * B t (u t) z)) := by
  let F : ℝ → Y →L[ℝ] ℝ := fun t ↦ c t • (B t).flip z
  apply tendsto_integral_apply_of_weakly_tendsto_of_apply_aestronglyMeasurable hU F
  · intro y
    refine (hc.mul (hB y z)).congr (Eventually.of_forall fun t ↦ ?_)
    change c t * B t y z = (c t • (B t).flip z) y
    simp only [smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  · filter_upwards [hC, hK] with t hBt hct
    calc
      ‖F t‖ ≤ ‖c t‖ * (‖B t‖ * ‖z‖) := by
        dsimp only [F]
        rw [norm_smul]
        gcongr
        simpa only [ContinuousLinearMap.opNorm_flip] using (B t).flip.le_opNorm z
      _ ≤ max 0 K * (max 0 C * ‖z‖) := by
        gcongr
        · exact hct.trans (le_max_right 0 K)
        · exact hBt.trans (le_max_right 0 C)

theorem tendsto_integral_apply_of_weakly_tendsto_of_apply_continuousOn
    [TopologicalSpace.SeparableSpace Y]
    {U : ℕ → timeL2 Y T} {u : timeL2 Y T}
    (hU : ∀ z, Tendsto (fun m => inner ℝ (U m) z) atTop
      (nhds (inner ℝ u z)))
    (F : ℝ → Y →L[ℝ] ℝ)
    (hF : ∀ y, ContinuousOn (fun t => F t y) (Set.Icc (0 : ℝ) T))
    {C : ℝ} (hC : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖F t‖ ≤ C) :
    Tendsto (fun m => ∫ t in Set.Icc (0 : ℝ) T, F t (U m t)) atTop
      (nhds (∫ t in Set.Icc (0 : ℝ) T, F t (u t))) := by
  apply tendsto_integral_apply_of_weakly_tendsto_of_apply_aestronglyMeasurable hU F
  · intro y
    unfold timeMeasure
    exact (hF y).aestronglyMeasurable measurableSet_Icc
  · unfold timeMeasure
    exact (ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun t ht => hC t ht)

end HilbertDuality

end TimeSobolev
end Parabolic
end Analysis
end DifferentialGeometry

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem integrable_bilinear_clm_apply_right
    {T : ℝ} (F : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hF : ∀ x y, AEStronglyMeasurable (fun t => F t x y) (timeMeasure T))
    {C : ℝ} (hC : ∀ᵐ t ∂timeMeasure T, ‖F t‖ ≤ C)
    (S : ℝ → X →L[ℝ] X) (hS : ContinuousOn S (Icc (0 : ℝ) T))
    (L : X →L[ℝ] X) (u v : timeL2 X T) :
    Integrable (fun t => F t (u t) (S t (L (v t)))) (timeMeasure T) := by
  let A : ℝ → X →L[ℝ] X →L[ℝ] ℝ := fun t =>
    (F t).bilinearComp (ContinuousLinearMap.id ℝ X) ((S t).comp L)
  have hA : ∀ x y, AEStronglyMeasurable (fun t => A t x y) (timeMeasure T) := by
    intro x y
    apply AEStronglyMeasurable.clm_apply_of_apply_aestronglyMeasurable
      (fun t => F t x) (hF x) (fun t => S t (L y))
    exact (memLp_of_continuousOn (hS.clm_apply continuousOn_const)).aestronglyMeasurable
  obtain ⟨CS, hCS⟩ := isCompact_Icc.exists_bound_of_continuousOn hS
  have hb : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ max C 0 * (max CS 0 * ‖L‖) := by
    filter_upwards [hC, ae_restrict_mem measurableSet_Icc] with t hFt ht
    dsimp only [A]
    rw [ContinuousLinearMap.bilinearComp, ContinuousLinearMap.comp_id, ContinuousLinearMap.opNorm_flip]
    calc
      _ ≤ ‖(F t).flip‖ * ‖(S t).comp L‖ := ((F t).flip).opNorm_comp_le _
      _ = ‖F t‖ * ‖(S t).comp L‖ := by rw [ContinuousLinearMap.opNorm_flip]
      _ ≤ max C 0 * (max CS 0 * ‖L‖) := by
        apply mul_le_mul (hFt.trans (le_max_left _ _)) _ (norm_nonneg _) (le_max_right _ _)
        exact ((S t).opNorm_comp_le L).trans
          (mul_le_mul_of_nonneg_right ((hCS t ht).trans (le_max_left _ _)) (norm_nonneg _))
  exact MeasureTheory.integrable_bilinear_of_apply_aestronglyMeasurable A hA hb (Lp.memLp u) (Lp.memLp v)

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
