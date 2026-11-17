module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nonautonomous.L2.Lifting
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nonautonomous.L2.Realization

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
theorem exists_compatible_cross_scale_solution
    {g : SmoothRiemannianMetric I M} {T aLo aHi : ℝ}
    (hlo : aLo = aHi - 1) (hOrd : aLo ≤ aHi)
    (hOrdA1 : aLo + 1 ≤ aHi + 1) (hOrdSt : aLo + 2 ≤ aHi + 2)
    (hT : 0 < T) (hT1 : T ≤ 1)
    (A2Hi : ℝ → TensorHs (I := I) (M := M) g 0 2 (aHi + 2) →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 aHi)
    (hA2Hi : AEStronglyMeasurable A2Hi (timeMeasure T))
    (C2Hi : NNReal) (hC2Hi : ∀ᵐ t ∂timeMeasure T, ‖A2Hi t‖ ≤ (C2Hi : ℝ))
    (A1Hi : ℝ → TensorHs (I := I) (M := M) g 0 2 (aHi + 1) →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 aHi)
    (hA1Hi : MemLp A1Hi 2 (timeMeasure T))
    (f0Hi : timeL2 (TensorHs (I := I) (M := M) g 0 2 aHi) T)
    (hsmallHi : (C2Hi : ℝ) * (1 + T) +
      2 * Real.sqrt (1 + T) * ‖hA1Hi.toLp A1Hi‖ < 1)
    (A2Lo : ℝ → TensorHs (I := I) (M := M) g 0 2 (aLo + 2) →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 aLo)
    (hA2Lo : AEStronglyMeasurable A2Lo (timeMeasure T))
    (C2Lo : NNReal) (hC2Lo : ∀ᵐ t ∂timeMeasure T, ‖A2Lo t‖ ≤ (C2Lo : ℝ))
    (A1Lo : ℝ → TensorHs (I := I) (M := M) g 0 2 (aLo + 1) →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 aLo)
    (hA1Lo : MemLp A1Lo 2 (timeMeasure T))
    (f0Lo : timeL2 (TensorHs (I := I) (M := M) g 0 2 aLo) T)
    (hsmallLo : (C2Lo : ℝ) * (1 + T) +
      2 * Real.sqrt (1 + T) * ‖hA1Lo.toLp A1Lo‖ < 1)
    (hA2compat : ∀ᵐ t ∂timeMeasure T,
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          hOrd).comp (A2Hi t) =
        (A2Lo t).comp
          (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            hOrdSt))
    (hA1compat : ∀ᵐ t ∂timeMeasure T,
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          hOrd).comp (A1Hi t) =
        (A1Lo t).comp
          (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            hOrdA1))
    (hf0 : timeL2Inclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
        hOrd f0Hi = f0Lo)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g 0 2 aLo) T)
    (hfLo : fLo =
      nonautL2Map (I := I) (M := M) hT hT1
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
          A2Lo hA2Lo C2Lo hC2Lo A1Lo hA1Lo fLo + f0Lo) :
    ∃ (uHi : MaximalRegularitySolutionSpace (I := I) (M := M)
        (g := g) (r := 0) (s := 2) aHi T)
      (fHi : timeL2 (TensorHs (I := I) (M := M) g 0 2 aHi) T),
      uHi = maximalRegularityDuhamelMap (I := I) (M := M) aHi hT 0 fHi ∧
        fHi =
          nonautL2Map (I := I) (M := M) hT hT1
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
              A2Hi hA2Hi C2Hi hC2Hi A1Hi hA1Hi fHi +
            f0Hi ∧
        timeH1.trace0 _ T uHi = 0 ∧
        timeH1.timeDeriv _ T uHi =
          timeScaleLaplacian (I := I) (M := M) aHi
              (maximalRegularityDuhamelSolutionField (I := I) (M := M) aHi hT 0 fHi) +
            (timeOp A2Hi hA2Hi C2Hi hC2Hi
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) aHi hT 0 fHi) +
              a1L2Term (I := I) (M := M) hT hT1
                (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
                A1Hi hA1Hi fHi +
              f0Hi) ∧
        timeL2Inclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            hOrd fHi = fLo ∧
        timeL2Inclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            hOrdSt
            (maximalRegularityDuhamelSolutionField (I := I) (M := M) aHi hT 0 fHi) =
          maximalRegularityDuhamelSolutionField (I := I) (M := M) aLo hT 0 fLo ∧
        (∀ᵐ t ∂timeMeasure T,
          tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              hOrd (fHi t) = fLo t) ∧
        (∀ᵐ t ∂timeMeasure T,
          tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              hOrdSt
              (maximalRegularityDuhamelSolutionField (I := I) (M := M)
                aHi hT 0 fHi t) =
            maximalRegularityDuhamelSolutionField (I := I) (M := M) aLo hT 0 fLo t) := by
  subst hlo
  obtain ⟨uHi, fHi, huHi, hfHi, htrace, hderiv, hforce, hfield⟩ :=
    nonautL2_lift (I := I) (M := M) hT hT1
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
      A2Hi hA2Hi C2Hi hC2Hi A1Hi hA1Hi f0Hi hsmallHi
      A2Lo hA2Lo C2Lo hC2Lo A1Lo hA1Lo f0Lo hsmallLo
      hA2compat hA1compat hf0 fLo hfLo
  refine ⟨uHi, fHi, huHi, hfHi, htrace, hderiv, hforce, hfield, ?_, ?_⟩
  · have hcoe :
        timeL2Inclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            hOrd fHi =ᵐ[timeMeasure T]
          fun t =>
            tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              hOrd (fHi t) :=
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
        hOrd).coeFn_compLpL (p := 2) (μ := timeMeasure T) fHi
    have hcoe2 :
        fLo =ᵐ[timeMeasure T]
          fun t =>
            tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              hOrd (fHi t) := by
      rw [← hforce]
      exact hcoe
    filter_upwards [hcoe2] with t ht
    exact ht.symm
  · have hcoe :
        timeL2Inclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            hOrdSt
            (maximalRegularityDuhamelSolutionField (I := I) (M := M)
              aHi hT 0 fHi) =ᵐ[timeMeasure T]
          fun t =>
            tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              hOrdSt
              (maximalRegularityDuhamelSolutionField (I := I) (M := M)
                aHi hT 0 fHi t) :=
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
        hOrdSt).coeFn_compLpL (p := 2) (μ := timeMeasure T)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) aHi hT 0 fHi)
    have hcoe2 :
        maximalRegularityDuhamelSolutionField (I := I) (M := M)
            (aHi - 1) hT 0 fLo =ᵐ[timeMeasure T]
          fun t =>
            tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              hOrdSt
              (maximalRegularityDuhamelSolutionField (I := I) (M := M)
                aHi hT 0 fHi t) := by
      rw [← hfield]
      exact hcoe
    filter_upwards [hcoe2] with t ht
    exact ht.symm

omit [BoundarylessManifold I M] in
theorem exists_compatible_cross_scale_field_realization
    {g : SmoothRiemannianMetric I M} {T aLo aHi : ℝ}
    (hlo : aLo = aHi - 1) (hOrd : aLo ≤ aHi)
    (hOrdA1 : aLo + 1 ≤ aHi + 1) (hOrdSt : aLo + 2 ≤ aHi + 2)
    (hOrdUp : aHi ≤ aHi + 1) (hOrdRp : aLo + 2 ≤ aHi + 1)
    (hT : 0 < T) (hT1 : T ≤ 1)
    (A2Hi : ℝ → TensorHs (I := I) (M := M) g 0 2 (aHi + 2) →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 aHi)
    (hA2Hi : AEStronglyMeasurable A2Hi (timeMeasure T))
    (C2Hi : NNReal) (hC2Hi : ∀ᵐ t ∂timeMeasure T, ‖A2Hi t‖ ≤ (C2Hi : ℝ))
    (A1Hi : ℝ → TensorHs (I := I) (M := M) g 0 2 (aHi + 1) →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 aHi)
    (hA1Hi : MemLp A1Hi 2 (timeMeasure T))
    (f0Hi : timeL2 (TensorHs (I := I) (M := M) g 0 2 aHi) T)
    (hsmallHi : (C2Hi : ℝ) * (1 + T) +
      2 * Real.sqrt (1 + T) * ‖hA1Hi.toLp A1Hi‖ < 1)
    (A2Lo : ℝ → TensorHs (I := I) (M := M) g 0 2 (aLo + 2) →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 aLo)
    (hA2Lo : AEStronglyMeasurable A2Lo (timeMeasure T))
    (C2Lo : NNReal) (hC2Lo : ∀ᵐ t ∂timeMeasure T, ‖A2Lo t‖ ≤ (C2Lo : ℝ))
    (A1Lo : ℝ → TensorHs (I := I) (M := M) g 0 2 (aLo + 1) →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 aLo)
    (hA1Lo : MemLp A1Lo 2 (timeMeasure T))
    (f0Lo : timeL2 (TensorHs (I := I) (M := M) g 0 2 aLo) T)
    (hsmallLo : (C2Lo : ℝ) * (1 + T) +
      2 * Real.sqrt (1 + T) * ‖hA1Lo.toLp A1Lo‖ < 1)
    (hA2compat : ∀ᵐ t ∂timeMeasure T,
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          hOrd).comp (A2Hi t) =
        (A2Lo t).comp
          (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            hOrdSt))
    (hA1compat : ∀ᵐ t ∂timeMeasure T,
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          hOrd).comp (A1Hi t) =
        (A1Lo t).comp
          (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            hOrdA1))
    (hf0 : timeL2Inclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
        hOrd f0Hi = f0Lo)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g 0 2 aLo) T)
    (hfLo : fLo =
      nonautL2Map (I := I) (M := M) hT hT1
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
          A2Lo hA2Lo C2Lo hC2Lo A1Lo hA1Lo fLo + f0Lo) :
    ∃ (uHi : MaximalRegularitySolutionSpace (I := I) (M := M)
        (g := g) (r := 0) (s := 2) aHi T)
      (fHi : timeL2 (TensorHs (I := I) (M := M) g 0 2 aHi) T)
      (u : CrossScaleField (I := I) (M := M) g 0 2 aHi T),
      u.lowRegularity = uHi ∧
        u.highRegularity = maximalRegularityDuhamelSolutionField (I := I) (M := M) aHi hT 0 fHi ∧
        fHi =
          nonautL2Map (I := I) (M := M) hT hT1
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
              A2Hi hA2Hi C2Hi hC2Hi A1Hi hA1Hi fHi +
            f0Hi ∧
        timeH1.trace0 _ T u.lowRegularity =
          (0 : TensorHs (I := I) (M := M) g 0 2 aHi) ∧
        timeH1.timeDeriv _ T u.lowRegularity =
          timeScaleLaplacian (I := I) (M := M) aHi u.highRegularity + fHi ∧
        timeL2Inclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            hOrd fHi = fLo ∧
        (∀ᵐ t ∂timeMeasure T,
          tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              hOrd (fHi t) = fLo t) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              hOrd (u.lowRegularity.toFun t) =
            (maximalRegularityDuhamelMap (I := I) (M := M) aLo hT 0 fLo).toFun t) ∧
        u.repr 0 = (0 : TensorHs (I := I) (M := M) g 0 2 (aHi + 1)) ∧
        ContinuousOn (fun t => ‖u.repr t‖ ^ 2) (Icc (0 : ℝ) T) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              hOrdUp (u.repr t) = u.lowRegularity.toFun t) ∧
        (fun t => tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          hOrdRp (u.repr t)) =ᵐ[timeMeasure T]
            fun t => maximalRegularityDuhamelSolutionField (I := I) (M := M)
              aLo hT 0 fLo t := by
  subst hlo
  obtain ⟨uHi, fHi, huHi, hfHi, htrace, hderiv, hforce, hfield, hforce_ae, -⟩ :=
    exists_compatible_cross_scale_solution (I := I) (M := M) (g := g)
      rfl hOrd hOrdA1 hOrdSt hT hT1
      A2Hi hA2Hi C2Hi hC2Hi A1Hi hA1Hi f0Hi hsmallHi
      A2Lo hA2Lo C2Lo hC2Lo A1Lo hA1Lo f0Lo hsmallLo
      hA2compat hA1compat hf0 fLo hfLo
  obtain ⟨u, hulo, huhi, htrace', hpde', -, hcarrier, hzero, hcontsq,
      hreprlo, hreprlow⟩ :=
    nonautL2_realize (I := I) (M := M) hT hT1
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
      A2Hi hA2Hi C2Hi hC2Hi A1Hi hA1Hi f0Hi fLo uHi fHi huHi hfHi htrace
      hderiv hforce hfield
  exact ⟨uHi, fHi, u, hulo, huhi, hfHi, htrace', hpde', hforce, hforce_ae,
    hcarrier, hzero, hcontsq, hreprlo, hreprlow⟩


end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

end
