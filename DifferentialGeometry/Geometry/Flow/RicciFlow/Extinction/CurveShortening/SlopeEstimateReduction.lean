module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Projection
public import DifferentialGeometry.Analysis.ODE.Gronwall.IntegralComparison
public import DifferentialGeometry.Analysis.ODE.Gronwall

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
variable {D : RealTimeInterval} {a b : ℝ}

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
  [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem ProductCurve.length_nonneg (g : ℝ → SmoothRiemannianMetric I M) (lambda t : ℝ)
    (c : ProductCurve M) : 0 ≤ c.length g lambda t := by
  rw [ProductCurve.length, ProductCurve.integral]
  exact intervalIntegral.integral_nonneg zero_le_one
    (fun x _ => mul_nonneg zero_le_one (c.speed_nonneg g lambda x t))

def curveShorteningTotalCurvatureSlope (B : RicciBackground (I := I) (M := M) D a b) : Prop :=
  ∀ (lambda : ℝ), 0 < lambda → lambda ≤ 1 → ∀ c : ProductCurve M,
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
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) (c : ProductCurve M) :
    c.totalCurvature B.family.metric lambda a + c.length B.family.metric lambda a ≤
      Real.exp ((B.C + B.B₀) * (a - a)) *
        (c.totalCurvature B.family.metric lambda a + c.length B.family.metric lambda a) := by
  rw [sub_self, mul_zero, Real.exp_zero, one_mul]

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem totalCurvature_add_length_le_of_curvature_zero
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) (c : ProductCurve M)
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
    fun t => ProductCurve.length_nonneg B.family.metric lambda t c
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
    (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b) →
    ContinuousOn (loopFamilyLeastArea B.family.metric γ) (Icc a b) →
    ∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
      loopFamilyLeastArea B.family.metric γ t ≤
        Real.exp (2 * B.B₀ * (t - s)) *
          (loopFamilyLeastArea B.family.metric γ s +
            ∫ v in s..t, (curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v)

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
      0 ≤ (curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v :=
    fun v _ => CurveMap.sweptDensity_nonneg (curveOfLoopFamily γ) B.family.metric (Icc a b) v
  have hint : ∀ s ∈ Icc a b, ∀ u ∈ Icc s b,
      loopFamilyLeastArea B.family.metric γ u ≤
        Real.exp (2 * B.B₀ * (u - s)) *
          (loopFamilyLeastArea B.family.metric γ s +
            ∫ v in s..u, (curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v) :=
    fun s hs u hu => h γ hγ hcont s hs u hu
  exact DifferentialGeometry.Analysis.right_slope_le_of_exp_integral_bound
    (fun u => loopFamilyLeastArea B.family.metric γ u)
    (fun v => (curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v)
    (k := 2 * B.B₀) (mul_nonneg (by norm_num) B.B₀_nonneg) hJnn
    (continuousOn_sweptDensity B γ hγ) hint ht hε

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem curveShorteningLeastAreaSlope_iff_integratedBound
    (B : RicciBackground (I := I) (M := M) D a b) :
    curveShorteningLeastAreaSlope (I := I) (M := M) B ↔
      curveShorteningLeastAreaIntegratedBound (I := I) (M := M) B :=
  ⟨curveShorteningLeastAreaIntegratedBound_of_slope B,
    curveShorteningLeastAreaSlope_of_integratedBound B⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
  [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem loopFamilyLeastArea_eq_zero_of_subsingleton [Subsingleton M]
    (g : ℝ → SmoothRiemannianMetric I M) (γ : ℝ → ContinuousFreeLoop M) (t : ℝ) :
    loopFamilyLeastArea g γ t = 0 := by
  have hmem : DifferentialGeometry.Geometry.Measure.diskArea (g t) (fun _ : DifferentialGeometry.Geometry.Measure.Disk => γ t 0) ∈
      Geometry.Measure.Area.FreeLoop.competitorAreas (g t) (γ t) := by
    refine ⟨⟨DifferentialGeometry.Geometry.Measure.constantLipschitzDisk (g t) (γ t 0), fun θ => ?_⟩, rfl⟩
    exact Subsingleton.elim _ _
  have h0 : DifferentialGeometry.Geometry.Measure.diskArea (g t) (fun _ : DifferentialGeometry.Geometry.Measure.Disk => γ t 0) = 0 :=
    DifferentialGeometry.Geometry.Measure.diskArea_const (g t) (γ t 0)
  rw [h0] at hmem
  refine le_antisymm ?_ ?_
  · exact csInf_le (Geometry.Measure.Area.FreeLoop.competitorAreas_bddBelow (g t) (γ t)) hmem
  · rw [loopFamilyLeastArea]
    exact le_csInf ⟨_, hmem⟩ (fun u hu => by
      rcases hu with ⟨v, rfl⟩
      exact DifferentialGeometry.Geometry.Measure.diskArea_nonneg (g t) v.1.map)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
  [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem sweptDensity_eq_zero_of_subsingleton [Subsingleton M]
    (g : ℝ → SmoothRiemannianMetric I M) (γ : ℝ → ContinuousFreeLoop M)
    (J : Set ℝ) (t : ℝ) :
    (curveOfLoopFamily γ).sweptDensity g J t = 0 := by
  have hvel : ∀ x, (curveOfLoopFamily γ).velocity (I := I) J x t = 0 := by
    intro x
    unfold CurveMap.velocity
    have hlift : (curveOfLoopFamily γ).lift x =
        fun _ : ℝ => (curveOfLoopFamily γ).lift x t := by
      funext u
      exact Subsingleton.elim _ _
    rw [hlift]
    rw [mfderivWithin_const (𝕜 := ℝ) (E := ℝ) (H := ℝ) (I := 𝓘(ℝ, ℝ)) (M := ℝ)
      (E' := E) (H' := H) (I' := I) (M' := M) (s := J) (x := t)
      (c := (curveOfLoopFamily γ).lift x t)]
    exact zero_apply 1
  have hpt : (fun x : ℝ => Real.sqrt (((curveOfLoopFamily γ).normSq g
        ((curveOfLoopFamily γ).velocity (I := I) J) x t)) * (curveOfLoopFamily γ).speed g x t) =
      fun _ : ℝ => 0 := by
    funext x
    have hns : (curveOfLoopFamily γ).normSq g
        ((curveOfLoopFamily γ).velocity (I := I) J) x t = 0 := by
      rw [CurveMap.normSq, hvel x]
      simp
    rw [hns]
    simp
  rw [CurveMap.sweptDensity, hpt, intervalIntegral.integral_zero]

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem curveShorteningLeastAreaSlope_of_subsingleton [Subsingleton M]
    (B : RicciBackground (I := I) (M := M) D a b) :
    curveShorteningLeastAreaSlope (I := I) (M := M) B := by
  intro γ hγ hcont t ht ε hε
  refine ⟨1, one_pos, fun h hh hb => ?_⟩
  rw [loopFamilyLeastArea_eq_zero_of_subsingleton B.family.metric γ (t + h),
    loopFamilyLeastArea_eq_zero_of_subsingleton B.family.metric γ t,
    sweptDensity_eq_zero_of_subsingleton B.family.metric γ (Icc a b) t]
  simp only [sub_self, zero_div, mul_zero, zero_add]
  linarith [hε]

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem curveShorteningLeastAreaIntegratedBound_of_subsingleton [Subsingleton M]
    (B : RicciBackground (I := I) (M := M) D a b) :
    curveShorteningLeastAreaIntegratedBound (I := I) (M := M) B :=
  curveShorteningLeastAreaIntegratedBound_of_slope B
    (curveShorteningLeastAreaSlope_of_subsingleton B)

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
