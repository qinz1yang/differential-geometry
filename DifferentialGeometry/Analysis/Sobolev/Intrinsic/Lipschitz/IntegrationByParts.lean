module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Algebra.Support
public import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
public import DifferentialGeometry.Analysis.Multilinear.Coordinates.PartialDerivative

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis

def divergenceDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Module.Finite ℝ E] (ρ : E → ℝ) (X : E → E) : E → ℝ :=
  fun x => (∑ i : Fin (Module.finrank ℝ E),
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
      (fun y => ρ y * (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord i (X y)) x) /
        ρ x

private lemma setIntegral_withDensity_ofReal_eq_setIntegral_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    {U : Set E} (hU : IsOpen U)
    {ρ : E → ℝ} (hρ : ∀ x ∈ U, 0 < ρ x) (hρ' : ContDiffOn ℝ 1 ρ U)
    (g : E → ℝ) :
    ∫ x in U, g x ∂(μ.withDensity (ENNReal.ofReal ∘ ρ)) =
      ∫ x in U, ρ x * g x ∂μ := by
  have hUmeas : MeasurableSet U := hU.measurableSet
  rw [show ∫ x in U, g x ∂(μ.withDensity (ENNReal.ofReal ∘ ρ)) =
      ∫ x, g x ∂((μ.withDensity (ENNReal.ofReal ∘ ρ)).restrict U) by rfl]
  rw [MeasureTheory.restrict_withDensity hUmeas]
  rw [integral_withDensity_eq_integral_toReal_smul₀]
  · apply MeasureTheory.setIntegral_congr_fun hUmeas
    intro x hx
    simp only [Function.comp_apply, ENNReal.toReal_ofReal (le_of_lt (hρ x hx)), smul_eq_mul]
  · exact ENNReal.measurable_ofReal.comp_aemeasurable (hρ'.continuousOn.aemeasurable hUmeas)
  · exact Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)

theorem integral_divergence_density_mul_eq_neg_integral_lineDeriv_of_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U)
    {ρ : E → ℝ} (hρ : ∀ x ∈ U, 0 < ρ x) (hρ' : ContDiffOn ℝ 1 ρ U)
    {φ : E → ℝ} {Cφ : ℝ≥0} (hφ : LipschitzWith Cφ φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) :
    ∫ x in U, divergenceDensity ρ X x * φ x
        ∂(μ.withDensity (ENNReal.ofReal ∘ ρ)) =
      -∫ x in U, lineDeriv ℝ φ x (X x)
        ∂(μ.withDensity (ENNReal.ofReal ∘ ρ)) := by
  classical
  let b := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E
  let K : Set E := tsupport φ
  have hK : IsCompact K := hφc
  obtain ⟨χ, hχ_smooth, hχ_compact, hχ_one, hχ_support, hχ_range⟩ :=
    DifferentialGeometry.Analysis.exists_bump_compact hK hU hφs
  let q : Fin (Module.finrank ℝ E) → E → ℝ := fun i y =>
    χ y * (ρ y * b.coord i (X y))
  have hproj : ∀ i : Fin (Module.finrank ℝ E),
      ContDiff ℝ 1 (fun y : E => b.coord i y) := by
    intro i
    exact (LinearMap.toContinuousLinearMap (b.coord i)).contDiff
  have hq_smooth : ∀ i : Fin (Module.finrank ℝ E), ContDiff ℝ 1 (q i) := by
    intro i
    have hXi : ContDiffOn ℝ 1 (fun y : E => b.coord i (X y)) U :=
      (hproj i).comp_contDiffOn hX
    have hρXi : ContDiffOn ℝ 1 (fun y : E => ρ y * b.coord i (X y)) U :=
      hρ'.mul hXi
    have hχ1 : ContDiff ℝ 1 χ := hχ_smooth.of_le (by simp)
    have h := DifferentialGeometry.Analysis.contDiffOn_cutoff_smul
      (S := univ) hU hχ1 hχ_support (by simpa only [univ_inter] using hρXi)
    simpa [q, smul_eq_mul, mul_assoc] using contDiffOn_univ.mp h
  have hq_compact : ∀ i : Fin (Module.finrank ℝ E), HasCompactSupport (q i) := by
    intro i
    refine HasCompactSupport.intro hχ_compact ?_
    intro y hy
    simp [q, image_eq_zero_of_notMem_tsupport hy]
  have hq_lip : ∀ i : Fin (Module.finrank ℝ E), ∃ D, LipschitzWith D (q i) := by
    intro i
    exact ContDiff.lipschitzWith_of_hasCompactSupport (hq_compact i) (hq_smooth i) (by norm_num)
  have hq_near : ∀ i : Fin (Module.finrank ℝ E), ∀ {y : E}, y ∈ K →
      q i =ᶠ[𝓝 y] (fun z => ρ z * b.coord i (X z)) := by
    intro i y hy
    have hχ_y : χ =ᶠ[𝓝 y] (1 : E → ℝ) :=
      hχ_one.filter_mono (nhds_le_nhdsSet hy)
    filter_upwards [hχ_y] with z hz
    simp [q, hz]
  have hρXi_diff : ∀ i : Fin (Module.finrank ℝ E), ∀ {y : E}, y ∈ U →
      DifferentiableAt ℝ (fun z => ρ z * b.coord i (X z)) y := by
    intro i y hy
    have hρ_at : ContDiffAt ℝ 1 ρ y := hρ'.contDiffAt (hU.mem_nhds hy)
    have hX_at : ContDiffAt ℝ 1 X y := hX.contDiffAt (hU.mem_nhds hy)
    have hcoord_at : ContDiffAt ℝ 1 (fun z : E => b.coord i (X z)) y :=
      (hproj i).contDiffAt.comp y hX_at
    exact (hρ_at.mul hcoord_at).differentiableAt (by norm_num)
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      (∫ y, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
          (fun z => ρ z * b.coord i (X z)) y * φ y ∂μ =
        -∫ y, (ρ y * b.coord i (X y)) * lineDeriv ℝ φ y (b i) ∂μ) ∧
      Integrable (fun y => (ρ y * b.coord i (X y)) * lineDeriv ℝ φ y (b i)) μ := by
    intro i
    obtain ⟨D, hq_lip_i⟩ := hq_lip i
    have hleft_ae :
        (fun y => lineDeriv ℝ (q i) y (b i) * φ y) =ᵐ[μ]
          (fun y => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
            (fun z => ρ z * b.coord i (X z)) y * φ y) := by
      refine Filter.Eventually.of_forall (fun y => ?_)
      by_cases hy : y ∈ K
      · have hline : lineDeriv ℝ (q i) y (b i) =
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
              (fun z => ρ z * b.coord i (X z)) y := by
          rw [(hq_near i hy).lineDeriv_eq, (hρXi_diff i (hφs hy)).lineDeriv_eq_fderiv]
          rfl
        change lineDeriv ℝ (q i) y (b i) * φ y =
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
            (fun z => ρ z * b.coord i (X z)) y * φ y
        rw [hline]
      · have hφ0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
        change lineDeriv ℝ (q i) y (b i) * φ y =
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
            (fun z => ρ z * b.coord i (X z)) y * φ y
        simp [hφ0]
    have hright_ae :
        (fun y => lineDeriv ℝ φ y (-(b i)) * q i y) =ᵐ[μ]
          (fun y => -((ρ y * b.coord i (X y)) * lineDeriv ℝ φ y (b i))) := by
      refine Filter.Eventually.of_forall (fun y => ?_)
      by_cases hy : y ∈ K
      · have hq_eq : q i y = ρ y * b.coord i (X y) := (hq_near i hy).self_of_nhds
        change lineDeriv ℝ φ y (-(b i)) * q i y =
          -((ρ y * b.coord i (X y)) * lineDeriv ℝ φ y (b i))
        rw [hq_eq, lineDeriv_neg]
        ring
      · have hline :=
          ((HasFDerivAt.of_notMem_tsupport ℝ hy).hasLineDerivAt (-(b i))).lineDeriv
        have hline_pos :=
          ((HasFDerivAt.of_notMem_tsupport ℝ hy).hasLineDerivAt (b i)).lineDeriv
        simp only [zero_apply] at hline hline_pos
        change lineDeriv ℝ φ y (-(b i)) * q i y =
          -((ρ y * b.coord i (X y)) * lineDeriv ℝ φ y (b i))
        rw [hline, hline_pos]
        simp
    have hibp := LipschitzWith.integral_lineDeriv_mul_eq
      (μ := (μ : Measure E)) hq_lip_i hφ (hφc) (b i)
    have hleft := integral_congr_ae hleft_ae
    have hright := integral_congr_ae hright_ae
    rw [hleft, hright] at hibp
    rw [integral_neg] at hibp
    have hq_int : Integrable (q i) μ :=
      (hq_smooth i).continuous.integrable_of_hasCompactSupport (hq_compact i)
    have hleft_int : Integrable (fun y => lineDeriv ℝ φ y (-(b i)) * q i y) μ := by
      refine (hq_int.smul_of_top_left (hφ.memLp_lineDeriv (μ := (μ : Measure E)) (-(b i)))).congr ?_
      exact Filter.Eventually.of_forall (fun y => by
        change q i y * lineDeriv ℝ φ y (-(b i)) = lineDeriv ℝ φ y (-(b i)) * q i y
        rw [mul_comm])
    have hright_int : Integrable
        (fun y => -((ρ y * b.coord i (X y)) * lineDeriv ℝ φ y (b i))) μ :=
      hleft_int.congr hright_ae
    exact ⟨hibp, integrable_neg_iff.mp hright_int⟩
  have hweighted_left :
      ∫ x in U, divergenceDensity ρ X x * φ x
          ∂(μ.withDensity (ENNReal.ofReal ∘ ρ)) =
        ∫ x, (∑ i : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
            (fun z => ρ z * b.coord i (X z)) x) * φ x ∂μ := by
    rw [setIntegral_withDensity_ofReal_eq_setIntegral_mul hU hρ hρ' (fun x => divergenceDensity ρ X x * φ x)]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ) (s := U)]
    · apply integral_congr_ae
      refine Filter.Eventually.of_forall (fun x => ?_)
      by_cases hx : x ∈ U
      · simp only [divergenceDensity, b]
        have hρne : ρ x ≠ 0 := (hρ x hx).ne'
        field_simp [hρne]
      · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hφs h))
        simp [hφ0]
    · intro x hx
      have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hφs h))
      simp [hφ0]
  have hweighted_right :
      ∫ x in U, lineDeriv ℝ φ x (X x)
          ∂(μ.withDensity (ENNReal.ofReal ∘ ρ)) =
        ∫ x, (∑ i : Fin (Module.finrank ℝ E),
          (ρ x * b.coord i (X x)) * lineDeriv ℝ φ x (b i)) ∂μ := by
    rw [setIntegral_withDensity_ofReal_eq_setIntegral_mul hU hρ hρ' (fun x => lineDeriv ℝ φ x (X x))]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ) (s := U)]
    · apply integral_congr_ae
      filter_upwards [hφ.ae_differentiableAt (μ := (μ : Measure E))] with x hxdiff
      by_cases hx : x ∈ U
      · have hXexp : X x = ∑ i : Fin (Module.finrank ℝ E),
            b.coord i (X x) • b i := by
          simpa only [b, Module.Basis.coord_apply] using (Module.Basis.sum_repr (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (X x)).symm
        calc
          ρ x * lineDeriv ℝ φ x (X x) =
              ρ x * fderiv ℝ φ x (X x) := by rw [hxdiff.lineDeriv_eq_fderiv]
          _ = ρ x * fderiv ℝ φ x (∑ i : Fin (Module.finrank ℝ E),
                b.coord i (X x) • b i) := by
            congr 1
            exact congrArg (fun z => fderiv ℝ φ x z) hXexp
          _ = ρ x * ∑ i : Fin (Module.finrank ℝ E),
                b.coord i (X x) * fderiv ℝ φ x (b i) := by
            simp only [map_sum, ContinuousLinearMap.map_smul, smul_eq_mul]
          _ = ∑ i : Fin (Module.finrank ℝ E),
                (ρ x * b.coord i (X x)) * lineDeriv ℝ φ x (b i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [hxdiff.lineDeriv_eq_fderiv]
            ring
      · have hxnot : x ∉ tsupport φ := fun h => hx (hφs h)
        have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hxnot
        have hlineX : lineDeriv ℝ φ x (X x) = 0 := by
          have h := ((HasFDerivAt.of_notMem_tsupport ℝ hxnot).hasLineDerivAt (X x)).lineDeriv
          simpa using h
        have hlineb : ∀ i : Fin (Module.finrank ℝ E), lineDeriv ℝ φ x (b i) = 0 := by
          intro i
          have h := ((HasFDerivAt.of_notMem_tsupport ℝ hxnot).hasLineDerivAt (b i)).lineDeriv
          simpa using h
        rw [hlineX]
        simp [hlineb]
    · intro x hx
      have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hφs h))
      have hline : lineDeriv ℝ φ x (X x) = 0 := by
        have h := ((HasFDerivAt.of_notMem_tsupport ℝ (show x ∉ tsupport φ from fun h => hx (hφs h))).hasLineDerivAt (X x)).lineDeriv
        simpa using h
      simp [hline]
  rw [hweighted_left, hweighted_right]
  have hsum_left :
      ∫ x, (∑ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
          (fun z => ρ z * b.coord i (X z)) x) * φ x ∂μ =
        ∑ i : Fin (Module.finrank ℝ E),
          ∫ x, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
            (fun z => ρ z * b.coord i (X z)) x * φ x ∂μ := by
    rw [show (fun x => (∑ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
          (fun z => ρ z * b.coord i (X z)) x) * φ x) =
        (fun x => ∑ i : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
            (fun z => ρ z * b.coord i (X z)) x * φ x) by
      funext x
      rw [Finset.sum_mul]]
    rw [integral_finsetSum]
    intro i _
    have hleft_ae :
        (fun y => lineDeriv ℝ (q i) y (b i) * φ y) =ᵐ[μ]
          (fun y => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
            (fun z => ρ z * b.coord i (X z)) y * φ y) := by
      refine Filter.Eventually.of_forall (fun y => ?_)
      by_cases hy : y ∈ K
      · have hline : lineDeriv ℝ (q i) y (b i) =
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
              (fun z => ρ z * b.coord i (X z)) y := by
          rw [(hq_near i hy).lineDeriv_eq, (hρXi_diff i (hφs hy)).lineDeriv_eq_fderiv]
          rfl
        change lineDeriv ℝ (q i) y (b i) * φ y =
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
            (fun z => ρ z * b.coord i (X z)) y * φ y
        rw [hline]
      · have hφ0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
        change lineDeriv ℝ (q i) y (b i) * φ y =
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
            (fun z => ρ z * b.coord i (X z)) y * φ y
        simp [hφ0]
    have hq_deriv_cont : Continuous (fun y => lineDeriv ℝ (q i) y (b i)) := by
      have hfd : (fun y => lineDeriv ℝ (q i) y (b i)) =
          (fun y => fderiv ℝ (q i) y (b i)) := by
        funext y
        exact (hq_smooth i).differentiable (by simp) y |>.lineDeriv_eq_fderiv
      rw [hfd]
      exact ((hq_smooth i).continuous_fderiv (by simp)).clm_apply continuous_const
    have hq_deriv_compact : HasCompactSupport (fun y => lineDeriv ℝ (q i) y (b i)) := by
      rw [show (fun y => lineDeriv ℝ (q i) y (b i)) =
          (fun y => fderiv ℝ (q i) y (b i)) by
        funext y
        exact (hq_smooth i).differentiable (by simp) y |>.lineDeriv_eq_fderiv]
      exact (hq_compact i).fderiv_apply ℝ (b i)
    have hcompact : HasCompactSupport
        (fun y => lineDeriv ℝ (q i) y (b i) * φ y) :=
      hq_deriv_compact.mul_right
    have hint : Integrable (fun y => lineDeriv ℝ (q i) y (b i) * φ y) μ :=
      (hq_deriv_cont.mul hφ.continuous).integrable_of_hasCompactSupport hcompact
    exact hint.congr hleft_ae
  rw [hsum_left]
  rw [show (∑ i : Fin (Module.finrank ℝ E),
      ∫ x, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
        (fun z => ρ z * b.coord i (X z)) x * φ x ∂μ) =
      ∑ i : Fin (Module.finrank ℝ E),
        -∫ x, (ρ x * b.coord i (X x)) * lineDeriv ℝ φ x (b i) ∂μ by
    exact Finset.sum_congr rfl (fun i _ => (hterm i).1)]
  rw [Finset.sum_neg_distrib]
  congr 1
  rw [← integral_finsetSum]
  intro i _
  exact (hterm i).2

theorem integrable_sum_density_coord_mul_lineDeriv_of_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U)
    {ρ : E → ℝ} (hρ' : ContDiffOn ℝ 1 ρ U)
    {φ : E → ℝ} {Cφ : ℝ≥0} (hφ : LipschitzWith Cφ φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) :
    Integrable (fun x => ∑ i : Fin (Module.finrank ℝ E),
      (ρ x * (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord i (X x)) *
        lineDeriv ℝ φ x (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i)) μ := by
  classical
  let b := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E
  let K : Set E := tsupport φ
  have hK : IsCompact K := hφc
  obtain ⟨χ, hχ_smooth, hχ_compact, hχ_one, hχ_support, hχ_range⟩ :=
    DifferentialGeometry.Analysis.exists_bump_compact hK hU hφs
  let q : Fin (Module.finrank ℝ E) → E → ℝ := fun i y =>
    χ y * (ρ y * b.coord i (X y))
  have hproj : ∀ i : Fin (Module.finrank ℝ E),
      ContDiff ℝ 1 (fun y : E => b.coord i y) := by
    intro i
    exact (LinearMap.toContinuousLinearMap (b.coord i)).contDiff
  have hq_smooth : ∀ i : Fin (Module.finrank ℝ E), ContDiff ℝ 1 (q i) := by
    intro i
    have hXi : ContDiffOn ℝ 1 (fun y : E => b.coord i (X y)) U :=
      (hproj i).comp_contDiffOn hX
    have hρXi : ContDiffOn ℝ 1 (fun y : E => ρ y * b.coord i (X y)) U :=
      hρ'.mul hXi
    have hχ1 : ContDiff ℝ 1 χ := hχ_smooth.of_le (by simp)
    have h := DifferentialGeometry.Analysis.contDiffOn_cutoff_smul
      (S := univ) hU hχ1 hχ_support (by simpa only [univ_inter] using hρXi)
    simpa [q, smul_eq_mul, mul_assoc] using contDiffOn_univ.mp h
  have hq_compact : ∀ i : Fin (Module.finrank ℝ E), HasCompactSupport (q i) := by
    intro i
    refine HasCompactSupport.intro hχ_compact ?_
    intro y hy
    simp [q, image_eq_zero_of_notMem_tsupport hy]
  have hq_lip : ∀ i : Fin (Module.finrank ℝ E), ∃ D, LipschitzWith D (q i) := by
    intro i
    exact ContDiff.lipschitzWith_of_hasCompactSupport (hq_compact i) (hq_smooth i) (by norm_num)
  have hq_near : ∀ i : Fin (Module.finrank ℝ E), ∀ {y : E}, y ∈ K →
      q i =ᶠ[𝓝 y] (fun z => ρ z * b.coord i (X z)) := by
    intro i y hy
    have hχ_y : χ =ᶠ[𝓝 y] (1 : E → ℝ) :=
      hχ_one.filter_mono (nhds_le_nhdsSet hy)
    filter_upwards [hχ_y] with z hz
    simp [q, hz]
  have hρXi_diff : ∀ i : Fin (Module.finrank ℝ E), ∀ {y : E}, y ∈ U →
      DifferentiableAt ℝ (fun z => ρ z * b.coord i (X z)) y := by
    intro i y hy
    have hρ_at : ContDiffAt ℝ 1 ρ y := hρ'.contDiffAt (hU.mem_nhds hy)
    have hX_at : ContDiffAt ℝ 1 X y := hX.contDiffAt (hU.mem_nhds hy)
    have hcoord_at : ContDiffAt ℝ 1 (fun z : E => b.coord i (X z)) y :=
      (hproj i).contDiffAt.comp y hX_at
    exact (hρ_at.mul hcoord_at).differentiableAt (by norm_num)
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      (∫ y, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
          (fun z => ρ z * b.coord i (X z)) y * φ y ∂μ =
        -∫ y, (ρ y * b.coord i (X y)) * lineDeriv ℝ φ y (b i) ∂μ) ∧
      Integrable (fun y => (ρ y * b.coord i (X y)) * lineDeriv ℝ φ y (b i)) μ := by
    intro i
    obtain ⟨D, hq_lip_i⟩ := hq_lip i
    have hleft_ae :
        (fun y => lineDeriv ℝ (q i) y (b i) * φ y) =ᵐ[μ]
          (fun y => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
            (fun z => ρ z * b.coord i (X z)) y * φ y) := by
      refine Filter.Eventually.of_forall (fun y => ?_)
      by_cases hy : y ∈ K
      · have hline : lineDeriv ℝ (q i) y (b i) =
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
              (fun z => ρ z * b.coord i (X z)) y := by
          rw [(hq_near i hy).lineDeriv_eq, (hρXi_diff i (hφs hy)).lineDeriv_eq_fderiv]
          rfl
        change lineDeriv ℝ (q i) y (b i) * φ y =
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
            (fun z => ρ z * b.coord i (X z)) y * φ y
        rw [hline]
      · have hφ0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
        change lineDeriv ℝ (q i) y (b i) * φ y =
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
            (fun z => ρ z * b.coord i (X z)) y * φ y
        simp [hφ0]
    have hright_ae :
        (fun y => lineDeriv ℝ φ y (-(b i)) * q i y) =ᵐ[μ]
          (fun y => -((ρ y * b.coord i (X y)) * lineDeriv ℝ φ y (b i))) := by
      refine Filter.Eventually.of_forall (fun y => ?_)
      by_cases hy : y ∈ K
      · have hq_eq : q i y = ρ y * b.coord i (X y) := (hq_near i hy).self_of_nhds
        change lineDeriv ℝ φ y (-(b i)) * q i y =
          -((ρ y * b.coord i (X y)) * lineDeriv ℝ φ y (b i))
        rw [hq_eq, lineDeriv_neg]
        ring
      · have hline :=
          ((HasFDerivAt.of_notMem_tsupport ℝ hy).hasLineDerivAt (-(b i))).lineDeriv
        have hline_pos :=
          ((HasFDerivAt.of_notMem_tsupport ℝ hy).hasLineDerivAt (b i)).lineDeriv
        simp only [zero_apply] at hline hline_pos
        change lineDeriv ℝ φ y (-(b i)) * q i y =
          -((ρ y * b.coord i (X y)) * lineDeriv ℝ φ y (b i))
        rw [hline, hline_pos]
        simp
    have hibp := LipschitzWith.integral_lineDeriv_mul_eq
      (μ := (μ : Measure E)) hq_lip_i hφ (hφc) (b i)
    have hleft := integral_congr_ae hleft_ae
    have hright := integral_congr_ae hright_ae
    rw [hleft, hright] at hibp
    rw [integral_neg] at hibp
    have hq_int : Integrable (q i) μ :=
      (hq_smooth i).continuous.integrable_of_hasCompactSupport (hq_compact i)
    have hleft_int : Integrable (fun y => lineDeriv ℝ φ y (-(b i)) * q i y) μ := by
      refine (hq_int.smul_of_top_left (hφ.memLp_lineDeriv (μ := (μ : Measure E)) (-(b i)))).congr ?_
      exact Filter.Eventually.of_forall (fun y => by
        change q i y * lineDeriv ℝ φ y (-(b i)) = lineDeriv ℝ φ y (-(b i)) * q i y
        rw [mul_comm])
    have hright_int : Integrable
        (fun y => -((ρ y * b.coord i (X y)) * lineDeriv ℝ φ y (b i))) μ :=
      hleft_int.congr hright_ae
    exact ⟨hibp, integrable_neg_iff.mp hright_int⟩
  exact integrable_finsetSum Finset.univ (fun i _ => (hterm i).2)

theorem integral_sum_partialDeriv_mul_eq_neg_integral_density_mul_lineDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U)
    {ρ : E → ℝ} (hρ : ∀ x ∈ U, 0 < ρ x) (hρ' : ContDiffOn ℝ 1 ρ U)
    {φ : E → ℝ} {Cφ : ℝ≥0} (hφ : LipschitzWith Cφ φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) :
    ∫ x in U, (∑ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
          (fun y => ρ y * (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord i (X y)) x) *
        φ x ∂μ =
      -∫ x in U, ρ x * lineDeriv ℝ φ x (X x) ∂μ := by
  classical
  have hmain := integral_divergence_density_mul_eq_neg_integral_lineDeriv_of_lipschitz
    (μ := μ) hU hρ hρ' hφ hφc hφs hX
  rw [setIntegral_withDensity_ofReal_eq_setIntegral_mul hU hρ hρ'
    (fun x => divergenceDensity ρ X x * φ x)] at hmain
  rw [setIntegral_withDensity_ofReal_eq_setIntegral_mul hU hρ hρ'
    (fun x => lineDeriv ℝ φ x (X x))] at hmain
  have hleft :
      ∫ x in U, ρ x * (divergenceDensity ρ X x * φ x) ∂μ =
        ∫ x in U, (∑ i : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
            (fun y => ρ y * (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord i (X y)) x) *
          φ x ∂μ := by
    apply MeasureTheory.setIntegral_congr_fun hU.measurableSet
    intro x hx
    have hρne : ρ x ≠ 0 := (hρ x hx).ne'
    simp only [divergenceDensity]
    field_simp [hρne]
  rw [hleft] at hmain
  exact hmain

end Analysis
end DifferentialGeometry
