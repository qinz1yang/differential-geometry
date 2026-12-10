module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.SlopeEstimateReduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Projection
public import DifferentialGeometry.Analysis.ODE.Gronwall.IntegralComparison
public import DifferentialGeometry.Analysis.ODE.Gronwall

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
variable {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

def curveShorteningTotalCurvatureSlope (B : RicciBackground (I := I) (M := M) D a b) : Prop :=
  ∀ (lambda : ℝ), 0 < lambda → lambda ≤ 1 → ∀ c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M,
    c.IsSolutionOn B.family.metric lambda (Icc a b) →
    ContinuousOn (fun t => c.totalCurvature B.family.metric lambda t +
      c.length B.family.metric lambda t) (Icc a b) ∧
    ∀ t ∈ Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      ((c.totalCurvature B.family.metric lambda (t + h) +
          c.length B.family.metric lambda (t + h)) -
        (c.totalCurvature B.family.metric lambda t +
          c.length B.family.metric lambda t)) / h ≤
        (B.C + B.B₀) * (c.totalCurvature B.family.metric lambda t +
          c.length B.family.metric lambda t) + ε

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem curveShorteningTotalCurvatureBound_of_slope
    (B : RicciBackground (I := I) (M := M) D a b)
    (h : curveShorteningTotalCurvatureSlope (I := I) (M := M) B) :
    curveShorteningTotalCurvatureBound (I := I) (M := M) B := by
  intro lambda hlambda hlambda_one c hc t ht
  obtain ⟨hcont, hslope⟩ := h lambda hlambda hlambda_one c hc
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hmain := DifferentialGeometry.Analysis.ODE.le_exp_mul_of_right_slope_bound
    (fun u => c.totalCurvature B.family.metric lambda u + c.length B.family.metric lambda u)
    (k := B.C + B.B₀) ht.1 (hcont.mono hsub) ?_
  · exact hmain
  · intro v hv ε hε
    obtain ⟨δ, hδpos, hδ⟩ := hslope v ⟨hv.1, lt_of_lt_of_le hv.2 ht.2⟩ ε hε
    exact ⟨δ, hδpos, fun h hh hb => hδ h hh (le_trans hb ht.2)⟩

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem totalCurvature_add_length_le_exp_at_left_endpoint
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) :
    c.totalCurvature B.family.metric lambda a + c.length B.family.metric lambda a ≤
      Real.exp ((B.C + B.B₀) * (a - a)) *
        (c.totalCurvature B.family.metric lambda a + c.length B.family.metric lambda a) := by
  rw [sub_self, mul_zero, Real.exp_zero, one_mul]

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem totalCurvature_add_length_le_of_curvature_zero
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M)
    (hlength : ∀ t ∈ Icc a b, c.length B.family.metric lambda t ≤
      Real.exp (B.B₀ * (t - a)) * c.length B.family.metric lambda a)
    (hcurv : ∀ t ∈ Icc a b, c.totalCurvature B.family.metric lambda t = 0) :
    ∀ t ∈ Icc a b,
      c.totalCurvature B.family.metric lambda t + c.length B.family.metric lambda t ≤
      Real.exp ((B.C + B.B₀) * (t - a)) *
        (c.totalCurvature B.family.metric lambda a + c.length B.family.metric lambda a) := by
  have hC : 0 ≤ B.C := by
    rw [RicciBackground.C]
    nlinarith [B.B₀_nonneg, B.B₁_nonneg, B.B₂_nonneg]
  have hLnn : ∀ t, 0 ≤ c.length B.family.metric lambda t :=
    fun t => DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.length_nonneg B.family.metric lambda t c
  intro t ht
  have hexp : Real.exp (B.B₀ * (t - a)) ≤ Real.exp ((B.C + B.B₀) * (t - a)) := by
    rw [Real.exp_le_exp]
    nlinarith [ht.1, hC]
  have h1 : c.length B.family.metric lambda t ≤
      Real.exp (B.B₀ * (t - a)) * c.length B.family.metric lambda a := hlength t ht
  have h2 : Real.exp (B.B₀ * (t - a)) * c.length B.family.metric lambda a ≤
      Real.exp ((B.C + B.B₀) * (t - a)) * c.length B.family.metric lambda a :=
    mul_le_mul_of_nonneg_right hexp (hLnn a)
  have h3 : c.totalCurvature B.family.metric lambda t + c.length B.family.metric lambda t =
      c.length B.family.metric lambda t := by
    rw [hcurv t ht, zero_add]
  have h4 : c.totalCurvature B.family.metric lambda a + c.length B.family.metric lambda a =
      c.length B.family.metric lambda a := by
    rw [hcurv a ⟨le_rfl, B.lt.le⟩, zero_add]
  rw [h3, h4]
  exact h1.trans h2

def curveShorteningLeastAreaIntegratedBound
    (B : RicciBackground (I := I) (M := M) D a b) : Prop :=
  ∀ (γ : ℝ → ContinuousFreeLoop M),
    (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b) →
    ContinuousOn (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ) (Icc a b) →
    ∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
      DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t ≤
        Real.exp (2 * B.B₀ * (t - s)) *
          (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ s +
            ∫ v in s..t, (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v)

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem curveShorteningLeastAreaIntegratedBound_of_slope
    (B : RicciBackground (I := I) (M := M) D a b)
    (h : curveShorteningLeastAreaSlope (I := I) (M := M) B) :
    curveShorteningLeastAreaIntegratedBound (I := I) (M := M) B :=
  fun γ hγ hcont s hs t ht => rfs_csf_swept_annulus B h γ hγ hcont s t hs ht

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem curveShorteningLeastAreaSlope_of_integratedBound
    (B : RicciBackground (I := I) (M := M) D a b)
    (h : curveShorteningLeastAreaIntegratedBound (I := I) (M := M) B) :
    curveShorteningLeastAreaSlope (I := I) (M := M) B := by
  intro γ hγ hcont t ht ε hε
  have hJnn : ∀ v ∈ Icc a b,
      0 ≤ (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v :=
    fun v _ => DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.sweptDensity_nonneg (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ) B.family.metric (Icc a b) v
  have hint : ∀ s ∈ Icc a b, ∀ u ∈ Icc s b,
      DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ u ≤
        Real.exp (2 * B.B₀ * (u - s)) *
          (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ s +
            ∫ v in s..u, (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v) :=
    fun s hs u hu => h γ hγ hcont s hs u hu
  exact DifferentialGeometry.Analysis.right_slope_le_of_exp_integral_bound
    (fun u => DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ u)
    (fun v => (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v)
    (k := 2 * B.B₀) (mul_nonneg (by norm_num) B.B₀_nonneg) hJnn
    (continuousOn_sweptDensity B γ hγ) hint ht hε

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem curveShorteningLeastAreaSlope_iff_integratedBound
    (B : RicciBackground (I := I) (M := M) D a b) :
    curveShorteningLeastAreaSlope (I := I) (M := M) B ↔
      curveShorteningLeastAreaIntegratedBound (I := I) (M := M) B :=
  ⟨curveShorteningLeastAreaIntegratedBound_of_slope B,
    curveShorteningLeastAreaSlope_of_integratedBound B⟩

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem curveShorteningLeastAreaSlope_of_subsingleton [Subsingleton M]
    (B : RicciBackground (I := I) (M := M) D a b) :
    curveShorteningLeastAreaSlope (I := I) (M := M) B := by
  intro γ hγ hcont t ht ε hε
  refine ⟨1, one_pos, fun h hh hb => ?_⟩
  rw [DifferentialGeometry.Geometry.Flow.CurveShortening.loopFamilyLeastArea_eq_zero_of_subsingleton B.family.metric γ (t + h),
    DifferentialGeometry.Geometry.Flow.CurveShortening.loopFamilyLeastArea_eq_zero_of_subsingleton B.family.metric γ t,
    DifferentialGeometry.Geometry.Flow.CurveShortening.sweptDensity_eq_zero_of_subsingleton B.family.metric γ (Icc a b) t]
  simp only [sub_self, zero_div, mul_zero, zero_add]
  linarith [hε]

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
