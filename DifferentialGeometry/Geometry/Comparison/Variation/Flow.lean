module

public import DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation.Minimizer

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.AlongCurve

open DifferentialGeometry.Geometry.Riemannian.Variation

namespace DifferentialGeometry.Analysis

noncomputable def smoothTruncation (t δ w : ℝ) (s : ℝ) : ℝ :=
  t + (s - t) * (1 - Real.smoothTransition ((s - t - δ) / w))
    * (1 - Real.smoothTransition ((t - δ - s) / w))

lemma contDiff_smoothTruncation (t δ w : ℝ) :
    ContDiff ℝ ∞ (smoothTruncation t δ w) := by
  unfold smoothTruncation
  have h1 : ContDiff ℝ ∞ (fun s : ℝ => (1 : ℝ) - Real.smoothTransition ((s - t - δ) / w)) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
  have h2 : ContDiff ℝ ∞ (fun s : ℝ => (1 : ℝ) - Real.smoothTransition ((t - δ - s) / w)) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
  exact contDiff_const.add (((contDiff_id.sub contDiff_const).mul h1).mul h2)

lemma smoothTruncation_eq_self (t δ w : ℝ) (hw : 0 < w) {s : ℝ}
    (hs : s ∈ Set.Icc (t - δ) (t + δ)) :
    smoothTruncation t δ w s = s := by
  obtain ⟨hs1, hs2⟩ := hs
  unfold smoothTruncation
  have hL : Real.smoothTransition ((s - t - δ) / w) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hw)
  have hR : Real.smoothTransition ((t - δ - s) / w) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hw)
  rw [hL, hR]; ring

lemma abs_smoothTruncation_sub_le (t δ w : ℝ) (hδ : 0 ≤ δ) (hw : 0 < w) (s : ℝ) :
    |smoothTruncation t δ w s - t| ≤ δ + w := by
  unfold smoothTruncation
  rw [add_sub_cancel_left]
  by_cases hin : s ∈ Set.Icc (t - δ - w) (t + δ + w)
  · obtain ⟨hin1, hin2⟩ := hin
    have hf1 : (1 : ℝ) - Real.smoothTransition ((s - t - δ) / w) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by linarith [Real.smoothTransition.le_one ((s - t - δ) / w)],
        by linarith [Real.smoothTransition.nonneg ((s - t - δ) / w)]⟩
    have hf2 : (1 : ℝ) - Real.smoothTransition ((t - δ - s) / w) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by linarith [Real.smoothTransition.le_one ((t - δ - s) / w)],
        by linarith [Real.smoothTransition.nonneg ((t - δ - s) / w)]⟩
    rw [abs_mul, abs_mul]
    have hb1 : |(1 : ℝ) - Real.smoothTransition ((s - t - δ) / w)| ≤ 1 := by
      rw [abs_of_nonneg hf1.1]; exact hf1.2
    have hb2 : |(1 : ℝ) - Real.smoothTransition ((t - δ - s) / w)| ≤ 1 := by
      rw [abs_of_nonneg hf2.1]; exact hf2.2
    have hsdt : |s - t| ≤ δ + w := by rw [abs_le]; constructor <;> linarith
    calc |s - t| * |(1 : ℝ) - Real.smoothTransition ((s - t - δ) / w)|
            * |(1 : ℝ) - Real.smoothTransition ((t - δ - s) / w)|
        ≤ (δ + w) * 1 * 1 := by
          apply mul_le_mul (mul_le_mul hsdt hb1 (abs_nonneg _) (by linarith)) hb2 (abs_nonneg _)
          positivity
      _ = δ + w := by ring
  · rw [Set.mem_Icc, not_and_or] at hin
    have hzero : (s - t) * (1 - Real.smoothTransition ((s - t - δ) / w))
        * (1 - Real.smoothTransition ((t - δ - s) / w)) = 0 := by
      rcases hin with h | h
      · have hlt : s < t - δ - w := lt_of_not_ge h
        have : Real.smoothTransition ((t - δ - s) / w) = 1 := by
          apply Real.smoothTransition.one_of_one_le
          rw [le_div_iff₀ hw]; linarith
        rw [this]; ring
      · have hlt : t + δ + w < s := lt_of_not_ge h
        have : Real.smoothTransition ((s - t - δ) / w) = 1 := by
          apply Real.smoothTransition.one_of_one_le
          rw [le_div_iff₀ hw]; linarith
        rw [this]; ring
    rw [hzero, abs_zero]; linarith

lemma smoothTruncation_mem_Ioo (t T δ w : ℝ) (hδ : 0 ≤ δ) (hw : 0 < w)
    (hlo : 0 < t - (δ + w)) (hhi : t + (δ + w) < T) (s : ℝ) :
    smoothTruncation t δ w s ∈ Set.Ioo (0 : ℝ) T := by
  have h := abs_smoothTruncation_sub_le t δ w hδ hw s
  rw [abs_le] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Manifold

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def chartLineCurve (x : M) (v : TangentSpace I x) (δ : ℝ) : ℝ → M :=
  fun r => (extChartAt I x).symm
    (extChartAt I x x + (reparam δ r) • tangentSpaceModelContinuousLinearEquiv (I := I) x v)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma exists_contMDiff_chartLineCurve_with_velocity
    (x : M) (v : TangentSpace I x) :
    ∃ δ : ℝ, 0 < δ ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (chartLineCurve (I := I) x v δ) ∧
      chartLineCurve (I := I) x v δ 0 = x ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) I (chartLineCurve (I := I) x v δ) 0
        (tangentLinearMapOfModel (I := 𝓘(ℝ, ℝ)) (I' := I)
          (x := 0) (y := chartLineCurve (I := I) x v δ 0)
          ((1 : ℝ →L[ℝ] ℝ).smulRight
            (tangentSpaceModelContinuousLinearEquiv (I := I) x v))) := by
  classical
  set φ : E := extChartAt I x x with hφ
  set vE : E := tangentSpaceModelContinuousLinearEquiv (I := I) x v with hvE
  set L : ℝ → E := fun t : ℝ => φ + t • vE with hL
  have hLcont : Continuous L := by fun_prop
  have hL0 : L 0 = φ := by simp [hL]
  have htgt : (extChartAt I x).target ∈ 𝓝 φ := by
    rw [hφ]; exact extChartAt_target_mem_nhds x
  have hpre : L ⁻¹' (extChartAt I x).target ∈ 𝓝 (0 : ℝ) := by
    have := hLcont.continuousAt (x := (0 : ℝ))
    rw [ContinuousAt, hL0] at this
    exact this htgt
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have hcurve : chartLineCurve (I := I) x v ε =
      fun r : ℝ => (extChartAt I x).symm (φ + (reparam ε r) • vE) := by
    funext r
    simp only [chartLineCurve, hφ, hvE]
  refine ⟨ε, hε, ?_, ?_, ?_⟩
  · have hreparam : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun r : ℝ => φ + (reparam ε r) • vE) := by
      rw [contMDiff_iff_contDiff]
      have : ContDiff ℝ ∞ (fun r : ℝ => φ + (reparam ε r) • vE) :=
        contDiff_const.add ((contDiff_reparam ε).smul contDiff_const)
      simpa using this
    have hmaps : ∀ r : ℝ, (fun r : ℝ => φ + (reparam ε r) • vE) r ∈ (extChartAt I x).target := by
      intro r
      have hin : (reparam ε r) ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact abs_reparam_lt ε hε r
      have := hball hin
      simpa [hL] using this
    have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I x).symm (extChartAt I x).target :=
      contMDiffOn_extChartAt_symm (n := (∞ : WithTop ℕ∞)) x
    have hcomp := hsymm.comp_contMDiff hreparam hmaps
    rw [hcurve]
    exact hcomp
  · simp [chartLineCurve, reparam_zero]
  · have hLine : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r : ℝ => φ + (reparam ε r) • vE) 0
        (modelLinearMapToTangent
          (A := (1 : ℝ →L[ℝ] ℝ).smulRight vE)) := by
      have hrd : HasDerivAt (reparam ε) 1 0 := hasDerivAt_reparam_zero ε hε
      have hsmul : HasDerivAt (fun r : ℝ => (reparam ε r) • vE) ((1 : ℝ) • vE) 0 := by
        have := hrd.smul_const vE
        simpa using this
      have hadd0 : HasDerivAt (fun r : ℝ => φ + (reparam ε r) • vE) (0 + (1 : ℝ) • vE) 0 :=
        (hasDerivAt_const (0 : ℝ) φ).add hsmul
      rw [zero_add, one_smul] at hadd0
      exact HasFDerivAt.hasMFDerivAt_model hadd0.hasFDerivAt
    have hsymmD : HasMFDerivAt 𝓘(ℝ, E) I (extChartAt I x).symm φ
        (tangentLinearMapOfModel (I := 𝓘(ℝ, E)) (I' := I)
          (x := φ) (y := (extChartAt I x).symm φ) (ContinuousLinearMap.id ℝ E)) := by
      have hmem : φ ∈ (extChartAt I x).target := by rw [hφ]; exact mem_extChartAt_target x
      have hdiff : MDifferentiableWithinAt 𝓘(ℝ, E) I (extChartAt I x).symm univ φ := by
        have := mdifferentiableWithinAt_extChartAt_symm (I := I) (x := x) hmem
        rwa [I.range_eq_univ] at this
      have heq : tangentLinearMapToModel
          (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm univ φ) =
          ContinuousLinearMap.id ℝ E := by
        rw [hφ, ← I.range_eq_univ]
        have hraw := mfderivWithin_range_extChartAt_symm (I := I) (x := x)
        exact congrArg tangentLinearMapToModel hraw
      have heqNative : mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm univ φ =
          tangentLinearMapOfModel (I := 𝓘(ℝ, E)) (I' := I)
            (x := φ) (y := (extChartAt I x).symm φ) (ContinuousLinearMap.id ℝ E) := by
        apply tangentLinearMapToModel_injective
        rw [heq, tangentLinearMapToModel_ofModel]
      rw [← hasMFDerivWithinAt_univ]
      exact heqNative ▸ hdiff.hasMFDerivWithinAt
    have hLine0 : (fun r : ℝ => φ + (reparam ε r) • vE) 0 = φ := by
      simp [reparam_zero]
    have hcomp := (hLine0.symm ▸ hsymmD).comp 0 hLine
    rw [Function.comp_def] at hcomp
    have hmap :
        (tangentLinearMapOfModel (I := 𝓘(ℝ, E)) (I' := I)
          (x := (fun r : ℝ => φ + (reparam ε r) • vE) 0)
          (y := (extChartAt I x).symm ((fun r : ℝ => φ + (reparam ε r) • vE) 0))
          (ContinuousLinearMap.id ℝ E)).comp
            (modelLinearMapToTangent
              (A := (1 : ℝ →L[ℝ] ℝ).smulRight vE)) =
          tangentLinearMapOfModel (I := 𝓘(ℝ, ℝ)) (I' := I)
            (x := 0)
            (y := (extChartAt I x).symm ((fun r : ℝ => φ + (reparam ε r) • vE) 0))
            ((1 : ℝ →L[ℝ] ℝ).smulRight vE) := by
      apply tangentLinearMapToModel_injective
      rw [tangentLinearMapToModel_comp, tangentLinearMapToModel_ofModel,
        tangentLinearMapToModel_modelLinearMapToTangent, ContinuousLinearMap.id_comp,
        tangentLinearMapToModel_ofModel]
    rw [hmap] at hcomp
    rw [hcurve]
    simpa [hLine0, hvE] using hcomp

end DifferentialGeometry.Manifold

end
