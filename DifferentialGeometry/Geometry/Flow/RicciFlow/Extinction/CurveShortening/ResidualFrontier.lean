module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.ResidualFrontier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.AreaEvolutionReduction
public import DifferentialGeometry.Geometry.Submanifold.CalculusGeometryFrontier
public import DifferentialGeometry.Geometry.Flow.CurveShortening.ContinuationReduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.GenericCurves
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.WindowGluing

public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [hBoundary : I.Boundaryless] [hT2 : T2Space M] [hCompact : CompactSpace M]
  [hNonempty : Nonempty M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

omit [SigmaCompactSpace M] in
theorem rfs_csf_embedded_area_iff_window (B : RicciBackground (I := I) (M := M) D a b)
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hctr : ∀ t ∈ Icc a b, IsContractibleLoop (γ t)) :
    LoopFamilyLeastAreaSlopeBound (I := I) (M := M) B γ ↔
      LoopFamilyWindowComparison (I := I) (M := M) B γ := by
  constructor
  · intro hbound
    exact (rfs_csf_immersed_area_of_slope B γ hγ hi hctr hbound).2.1
  · intro hwindow
    exact rfs_csf_slope_le_of_window_comparison B γ
      (continuousOn_loopFamilyLeastArea_of_contractible B γ hγ hctr)
      (continuousOn_loopFamily_areaError B γ hγ hi)
      (fun s hs u hu => by
        have h := hwindow s hs u hu
        simpa only [DifferentialGeometry.Geometry.Flow.CurveShortening.areaIntegratingFactor_eq_exp_integral_div] using h)

omit hBoundary hCompact hNonempty [SigmaCompactSpace M] in
theorem loopFamilyWindowComparison_of_leastArea_eq_zero
    (B : RicciBackground (I := I) (M := M) D a b) (γ : ℝ → ContinuousFreeLoop M)
    (hzero : ∀ t ∈ Icc a b, DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t = 0)
    (hF : ∀ v ∈ Icc a b, 0 ≤ -2 * Real.pi +
      (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v) :
    LoopFamilyWindowComparison (I := I) (M := M) B γ := by
  intro s hs u hu
  have hsu : s ≤ u := hu.1
  have huab : u ∈ Icc a b := ⟨le_trans hs.1 hsu, hu.2⟩
  rw [hzero u huab, hzero s hs, mul_zero, zero_add]
  refine intervalIntegral.integral_nonneg hsu fun v hv => mul_nonneg (le_of_lt (Real.exp_pos _)) ?_
  exact hF v ⟨le_trans hs.1 hv.1, le_trans hv.2 hu.2⟩

omit hBoundary hCompact hNonempty [SigmaCompactSpace M] in
theorem rfs_csf_immersed_area_of_leastArea_eq_zero
    (B : RicciBackground (I := I) (M := M) D a b) (γ : ℝ → ContinuousFreeLoop M)
    (hzero : ∀ t ∈ Icc a b, DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t = 0)
    (hF : ∀ v ∈ Icc a b, 0 ≤ -2 * Real.pi +
      (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v) :
    ContinuousOn (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ) (Icc a b) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
        DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor B.family s t * DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t ≤
          DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ s +
            ∫ v in s..t, DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor B.family s v *
              (-2 * Real.pi + (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v)) ∧
      (∀ t ∈ Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
        (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ (t + h) -
            DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t) / h ≤
          -2 * Real.pi - DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.scalarMinimum B.family t * DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t / 2 +
            (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t + ε) := by
  have hcont : ContinuousOn (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ) (Icc a b) :=
    continuousOn_const.congr fun t ht => hzero t ht
  refine ⟨hcont, loopFamilyWindowComparison_of_leastArea_eq_zero B γ hzero hF, ?_⟩
  intro t ht ε hε
  refine ⟨1, one_pos, fun h hh hb => ?_⟩
  have htmem : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
  have hthmem : t + h ∈ Icc a b := ⟨by linarith [ht.1, hh.1], hb⟩
  rw [hzero (t + h) hthmem, hzero t htmem]
  have ht' := hF t htmem
  have h0 : (0 : ℝ) ≤ -2 * Real.pi +
      (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t + ε := by linarith
  simpa using h0

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
