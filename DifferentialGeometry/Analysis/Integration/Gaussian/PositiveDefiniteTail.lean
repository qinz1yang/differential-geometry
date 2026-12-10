module

public import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Convolution.Lp
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.PositiveDefinite.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Integration.Gaussian

open Filter Matrix MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

private def standardGauss (y : (EuclideanSpace Real n)) : Real :=
  ((Real.pi : Real) ^ ((Fintype.card n : Real) / 2))⁻¹ *
    Real.exp (-‖y‖ ^ 2)

omit [DecidableEq n] in
private theorem standardGauss_int :
    Integrable (standardGauss (n := n)) := by
  change Integrable (fun y : (EuclideanSpace Real n) ↦
    ((Real.pi : Real) ^ ((Fintype.card n : Real) / 2))⁻¹ *
      Real.exp (-‖y‖ ^ 2))
  simpa only [neg_one_mul] using
    (Parabolic.Euclidean.gauss_integrable (V := (EuclideanSpace Real n)) (a := 1) zero_lt_one).const_mul
      (((Real.pi : Real) ^ ((Fintype.card n : Real) / 2))⁻¹)

omit [DecidableEq n] in
private theorem standardGauss_tail :
    Tendsto
      (fun R : Real ↦
        ∫⁻ y : (EuclideanSpace Real n) in {y | R < ‖y‖},
          ENNReal.ofReal (standardGauss y) ∂volume)
      atTop (nhds 0) := by
  let s : Real → Set ((EuclideanSpace Real n)) := fun R ↦ {y | R < ‖y‖}
  let ν : Measure ((EuclideanSpace Real n)) :=
    volume.withDensity (fun y ↦ ENNReal.ofReal (standardGauss y))
  have hs : ∀ R, MeasurableSet (s R) := by
    intro R
    exact measurableSet_lt measurable_const continuous_norm.measurable
  have hanti : Antitone s := by
    intro R R' hRR' y hy
    exact lt_of_le_of_lt hRR' hy
  have hinter : ⋂ R, s R = ∅ := by
    apply le_antisymm
    · intro y hy
      exact False.elim ((lt_irrefl ‖y‖) (mem_iInter.mp hy ‖y‖))
    · exact empty_subset _
  have hstd_nonneg : ∀ y : (EuclideanSpace Real n), 0 ≤ standardGauss y := by
    intro y
    exact mul_nonneg
      (inv_nonneg.mpr (Real.rpow_nonneg Real.pi_pos.le _))
      (Real.exp_pos _).le
  have hνfin : ν Set.univ ≠ (⊤ : ENNReal) := by
    simp only [ν, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact (lintegral_ofReal_ne_top_iff_integrable
      standardGauss_int.aestronglyMeasurable
      (ae_of_all _ hstd_nonneg)).2 standardGauss_int
  have hfin : ∃ R, ν (s R) ≠ (⊤ : ENNReal) := by
    refine ⟨0, ne_of_lt ((measure_mono (subset_univ (s 0))).trans_lt ?_)⟩
    exact lt_top_iff_ne_top.mpr hνfin
  have ht := tendsto_measure_iInter_atTop
    (μ := ν) (s := s) (fun R ↦ (hs R).nullMeasurableSet) hanti hfin
  have ht' : Tendsto (ν ∘ s) atTop (nhds 0) := by
    simpa only [hinter, measure_empty] using ht
  have heq :
      (ν ∘ s) =
        (fun R : Real ↦
          ∫⁻ y : (EuclideanSpace Real n) in {y | R < ‖y‖},
            ENNReal.ofReal (standardGauss y) ∂volume) := by
    funext R
    simp only [Function.comp_apply, ν, withDensity_apply _ (hs R), s]
  rw [heq] at ht'
  exact ht'

omit [Nonempty n] in
theorem gaussianTail_posDef_eq_standard_gaussian
    (A : Matrix n n Real) (hA : A.PosDef) (R : Real) :
    (∫⁻ x : (EuclideanSpace Real n) in
        {x | R < Real.sqrt
          (inner Real x (Matrix.toEuclideanCLM (n := n) (𝕜 := Real) A x))},
        ENNReal.ofReal
          (((Real.pi : Real) ^ ((Fintype.card n : Real) / 2))⁻¹ *
            Real.sqrt A.det *
            Real.exp (-inner Real x
              (Matrix.toEuclideanCLM (n := n) (𝕜 := Real) A x))) ∂volume) =
      ∫⁻ y : (EuclideanSpace Real n) in {y | R < ‖y‖},
        ENNReal.ofReal
          (((Real.pi : Real) ^ ((Fintype.card n : Real) / 2))⁻¹ *
            Real.exp (-‖y‖ ^ 2)) ∂volume := by
  let L := Parabolic.Euclidean.spdSqrtEquiv A hA
  let d : Real := LinearMap.det
    (L : (EuclideanSpace Real n) →ₗ[Real] (EuclideanSpace Real n))
  let f : (EuclideanSpace Real n) → ENNReal :=
    fun y ↦ ENNReal.ofReal (standardGauss y)
  let s : Set ((EuclideanSpace Real n)) := {y | R < ‖y‖}
  have hd : d = Real.sqrt A.det := Parabolic.Euclidean.spdSqrt_det A hA
  have hdpos : 0 < d := hd ▸ Real.sqrt_pos.2 hA.det_pos
  have hdetpos : 0 < LinearMap.det
      (L : (EuclideanSpace Real n) →ₗ[Real] (EuclideanSpace Real n)) := by
    simpa only [d] using hdpos
  have hmap : Measure.map
      (L : (EuclideanSpace Real n) →ₗ[Real] (EuclideanSpace Real n))
      (volume : Measure ((EuclideanSpace Real n))) =
        ENNReal.ofReal (d⁻¹) • volume := by
    dsimp only [d]
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure ((EuclideanSpace Real n))) hdetpos.ne']
    rw [abs_of_pos (inv_pos.mpr hdetpos)]
  have hset :
      {x : (EuclideanSpace Real n) | R < Real.sqrt
        (inner Real x (Matrix.toEuclideanCLM (n := n) (𝕜 := Real) A x))} =
        L ⁻¹' s := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, s]
    rw [← Parabolic.Euclidean.spdSqrt_norm_sq A hA]
    rw [Real.sqrt_sq (norm_nonneg (L x))]
  have hf : Measurable f := by
    dsimp only [f, standardGauss]
    fun_prop
  have hs : MeasurableSet s := by
    exact measurableSet_lt measurable_const continuous_norm.measurable
  let g : (EuclideanSpace Real n) → ENNReal := s.indicator f
  have hg : Measurable g := hf.indicator hs
  have hdens : ∀ x : (EuclideanSpace Real n),
      ENNReal.ofReal
          (((Real.pi : Real) ^ ((Fintype.card n : Real) / 2))⁻¹ *
            Real.sqrt A.det *
            Real.exp (-inner Real x
              (Matrix.toEuclideanCLM (n := n) (𝕜 := Real) A x))) =
        ENNReal.ofReal d * f (L x) := by
    intro x
    rw [← hd, ← Parabolic.Euclidean.spdSqrt_norm_sq A hA]
    dsimp only [f, standardGauss]
    let c : Real :=
      ((Real.pi : Real) ^ ((Fintype.card n : Real) / 2))⁻¹
    have hc : 0 ≤ c :=
      inv_nonneg.mpr (Real.rpow_nonneg Real.pi_pos.le _)
    have he : 0 ≤ Real.exp (-‖L x‖ ^ 2) := (Real.exp_pos _).le
    change ENNReal.ofReal (c * d * Real.exp (-‖L x‖ ^ 2)) =
      ENNReal.ofReal d * ENNReal.ofReal (c * Real.exp (-‖L x‖ ^ 2))
    calc
      ENNReal.ofReal (c * d * Real.exp (-‖L x‖ ^ 2)) =
          ENNReal.ofReal c * ENNReal.ofReal d *
            ENNReal.ofReal (Real.exp (-‖L x‖ ^ 2)) := by
        rw [ENNReal.ofReal_mul (mul_nonneg hc hdpos.le),
          ENNReal.ofReal_mul hc]
      _ = ENNReal.ofReal d *
          ENNReal.ofReal (c * Real.exp (-‖L x‖ ^ 2)) := by
        rw [ENNReal.ofReal_mul hc]
        ring
  have hcancel : ENNReal.ofReal d * ENNReal.ofReal (d⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul hdpos.le, mul_inv_cancel₀ hdpos.ne']
    norm_num
  rw [hset]
  calc
    (∫⁻ x : (EuclideanSpace Real n) in L ⁻¹' s,
        ENNReal.ofReal
          (((Real.pi : Real) ^ ((Fintype.card n : Real) / 2))⁻¹ *
            Real.sqrt A.det *
            Real.exp (-inner Real x
              (Matrix.toEuclideanCLM (n := n) (𝕜 := Real) A x))) ∂volume) =
        ∫⁻ x : (EuclideanSpace Real n), ENNReal.ofReal d * g (L x) ∂volume := by
      rw [← lintegral_indicator (hs.preimage L.continuous.measurable)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : L x ∈ s
      · have hx' : x ∈ L ⁻¹' s := hx
        simp only [Set.indicator_of_mem hx', g, Set.indicator_of_mem hx]
        exact hdens x
      · have hx' : x ∉ L ⁻¹' s := hx
        simp only [Set.indicator_of_notMem hx', g,
          Set.indicator_of_notMem hx, mul_zero]
    _ = ENNReal.ofReal d * ∫⁻ x : (EuclideanSpace Real n), g (L x) ∂volume := by
      simpa only [Function.comp_apply] using
        (lintegral_const_mul (ENNReal.ofReal d)
          (hg.comp L.continuous.measurable))
    _ = ENNReal.ofReal d * ∫⁻ y : (EuclideanSpace Real n), g y
          ∂(Measure.map (L : (EuclideanSpace Real n) →ₗ[Real] (EuclideanSpace Real n)) volume) := by
      congr 1
      exact (lintegral_map hg L.continuous.measurable).symm
    _ = ENNReal.ofReal d *
          (ENNReal.ofReal (d⁻¹) * ∫⁻ y : (EuclideanSpace Real n), g y ∂volume) := by
      rw [hmap, lintegral_smul_measure]
      rfl
    _ = ∫⁻ y : (EuclideanSpace Real n), g y ∂volume := by
      rw [← mul_assoc, hcancel, one_mul]
    _ = ∫⁻ y : (EuclideanSpace Real n) in {y | R < ‖y‖},
          ENNReal.ofReal
            (((Real.pi : Real) ^ ((Fintype.card n : Real) / 2))⁻¹ *
              Real.exp (-‖y‖ ^ 2)) ∂volume := by
      rw [← lintegral_indicator hs]
      exact lintegral_congr fun _ ↦ rfl

theorem gaussianPosDef_uniform_tail (eps : ENNReal) (heps : 0 < eps) :
    ∃ R : Real, 0 ≤ R ∧ ∀ (A : Matrix n n Real), A.PosDef →
      (∫⁻ x : (EuclideanSpace Real n) in
          {x | R < Real.sqrt
            (inner Real x (Matrix.toEuclideanCLM (n := n) (𝕜 := Real) A x))},
          ENNReal.ofReal
            (((Real.pi : Real) ^ ((Fintype.card n : Real) / 2))⁻¹ *
              Real.sqrt A.det *
              Real.exp (-inner Real x
                (Matrix.toEuclideanCLM (n := n) (𝕜 := Real) A x))) ∂volume) ≤ eps := by
  have hevent := (tendsto_order.1 (standardGauss_tail (n := n))).2 eps heps
  obtain ⟨R₀, hR₀⟩ := hevent.exists_forall_of_atTop
  let R := max 0 R₀
  refine ⟨R, le_max_left _ _, ?_⟩
  intro A hA
  rw [gaussianTail_posDef_eq_standard_gaussian A hA R]
  exact (hR₀ R (le_max_right 0 R₀)).le

end DifferentialGeometry.Analysis.Integration.Gaussian
