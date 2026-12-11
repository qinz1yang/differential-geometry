module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductLengthEvolution
public import DifferentialGeometry.Analysis.ODE.Gronwall.IntegralComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.SlopeEstimateReduction

public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

private theorem exp_sub_one_div_mul_le (k L ε : ℝ) (hk : 0 ≤ k) (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ,
      (Real.exp (k * h) - 1) / h * L ≤ k * L + ε := by
  have hC : 0 ≤ k ^ 2 * Real.exp k * L := by positivity
  have hpos : 0 < k ^ 2 * Real.exp k * L + 1 := by positivity
  refine ⟨min 1 (ε / (k ^ 2 * Real.exp k * L + 1)),
    lt_min one_pos (div_pos hε hpos), fun h hh => ?_⟩
  have hh1 : h < 1 := lt_of_lt_of_le hh.2 (min_le_left _ _)
  have hh2 : h < ε / (k ^ 2 * Real.exp k * L + 1) :=
    lt_of_lt_of_le hh.2 (min_le_right _ _)
  have hh0 : 0 < h := hh.1
  have hinc : Real.exp (k * h) - 1 ≤ k * Real.exp (k * h) * h :=
    DifferentialGeometry.Analysis.exp_increment_le k h h hk hh0.le le_rfl
  have hexp : Real.exp (k * h) ≤ Real.exp k :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right hk hh1.le)
  have h1 : (Real.exp (k * h) - 1) / h * L ≤ k * Real.exp (k * h) * L := by
    have h2 : (Real.exp (k * h) - 1) / h ≤ k * Real.exp (k * h) := by
      rw [div_le_iff₀ hh0]
      exact hinc
    calc (Real.exp (k * h) - 1) / h * L ≤ (k * Real.exp (k * h)) * L :=
          mul_le_mul_of_nonneg_right h2 hL
      _ = k * Real.exp (k * h) * L := by ring
  have hsmall : k ^ 2 * Real.exp k * L * (ε / (k ^ 2 * Real.exp k * L + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ hpos]
    calc k ^ 2 * Real.exp k * L * ε
        ≤ (k ^ 2 * Real.exp k * L + 1) * ε :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le
      _ = ε * (k ^ 2 * Real.exp k * L + 1) := by ring
  have h3 : k * Real.exp (k * h) * L ≤ k * L + ε := by
    have hA : k * (Real.exp (k * h) - 1) * L ≤ k ^ 2 * Real.exp k * L * h :=
      calc k * (Real.exp (k * h) - 1) * L
          ≤ k * (k * Real.exp (k * h) * h) * L :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinc hk) hL
        _ = k ^ 2 * Real.exp (k * h) * h * L := by ring
        _ = (k ^ 2 * h * L) * Real.exp (k * h) := by ring
        _ ≤ (k ^ 2 * h * L) * Real.exp k :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = k ^ 2 * Real.exp k * L * h := by ring
    have he : k ^ 2 * Real.exp k * L * h ≤ ε :=
      (mul_le_mul_of_nonneg_left hh2.le hC).trans hsmall
    calc k * Real.exp (k * h) * L = k * L + k * (Real.exp (k * h) - 1) * L := by ring
      _ ≤ k * L + ε := add_le_add le_rfl (hA.trans he)
  exact h1.trans h3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

omit [CompactSpace M] [Nonempty M] in
theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.length_upper_right_slope
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) (lambda : ℝ) (hlambda : 0 < lambda)
    (hc : c.IsSolutionOn B.family.metric lambda (Icc a b))
    (t : ℝ) (ht : t ∈ Ico a b) :
    ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      (c.length B.family.metric lambda (t + h) - c.length B.family.metric lambda t) / h ≤
        B.B₀ * c.length B.family.metric lambda t + ε := by
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := exp_sub_one_div_mul_le B.B₀
    (c.length B.family.metric lambda t) ε B.B₀_nonneg
    (DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.length_nonneg B.family.metric lambda t c) hε
  refine ⟨δ, hδ, fun h hh htb => ?_⟩
  have hgrowth := (DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.length_energy_bounds B c lambda hlambda (uniqueDiffOn_Icc B.lt) hc
      (J := Icc a b) (s := a) (u := b) B.lt Subset.rfl Subset.rfl).2.2
    t ⟨ht.1, ht.2.le⟩ (t + h) ⟨le_add_of_nonneg_right hh.1.le, htb⟩
  have h1 : c.length B.family.metric lambda (t + h) ≤
      Real.exp (B.B₀ * h) * c.length B.family.metric lambda t := by
    simpa only [add_sub_cancel_left] using hgrowth.1
  have h2 : c.length B.family.metric lambda (t + h) - c.length B.family.metric lambda t ≤
      (Real.exp (B.B₀ * h) - 1) * c.length B.family.metric lambda t := by
    calc c.length B.family.metric lambda (t + h) - c.length B.family.metric lambda t
        ≤ Real.exp (B.B₀ * h) * c.length B.family.metric lambda t -
            c.length B.family.metric lambda t := sub_le_sub_right h1 _
      _ = (Real.exp (B.B₀ * h) - 1) * c.length B.family.metric lambda t := by ring
  have h3 : (Real.exp (B.B₀ * h) - 1) * c.length B.family.metric lambda t ≤
      (B.B₀ * c.length B.family.metric lambda t + ε) * h := by
    have h4 := hbound h hh
    have h5 : (Real.exp (B.B₀ * h) - 1) / h * c.length B.family.metric lambda t * h ≤
        (B.B₀ * c.length B.family.metric lambda t + ε) * h :=
      mul_le_mul_of_nonneg_right h4 hh.1.le
    have h6 : (Real.exp (B.B₀ * h) - 1) / h * c.length B.family.metric lambda t * h =
        (Real.exp (B.B₀ * h) - 1) * c.length B.family.metric lambda t := by
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (ne_of_gt hh.1)]
    exact h6 ▸ h5
  rw [div_le_iff₀ hh.1]
  exact h2.trans h3

omit [CompactSpace M] [Nonempty M] in
theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.totalCurvature_upper_right_slope
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) (lambda : ℝ) (hlambda : 0 < lambda)
    (hc : c.IsSolutionOn B.family.metric lambda (Icc a b))
    (t : ℝ) (ht : t ∈ Ico a b) :
    ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      (c.totalCurvature B.family.metric lambda (t + h) -
          c.totalCurvature B.family.metric lambda t) / h ≤
        (B.C + B.B₀) * c.totalCurvature B.family.metric lambda t +
          B.C * c.length B.family.metric lambda t + ε := by
  let A : DifferentialGeometry.Geometry.Flow.CurveShortening.QuotientProductAtlas I M := DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductAtlas
  let _ := A.charts
  let _ := A.smoothManifold
  obtain ⟨D', _, _, hB⟩ := exists_quotientProduct_ricciBackground_on_regular A B
  obtain ⟨Bhat, hf, h0, _, _, hC⟩ := hB lambda hlambda
  have hm : Bhat.family.metric =
      fun τ => DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric A (B.family.metric τ) lambda hlambda :=
    congrArg DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.metric hf
  have hsol : c.map.IsSolutionOn Bhat.family.metric (Icc a b) := by
    rw [hm]
    exact c.isSolutionOn_map A B.family.metric lambda hlambda (uniqueDiffOn_Icc B.lt) hc
  have hΘ : ∀ v ∈ Icc a b,
      c.map.totalCurvature Bhat.family.metric v = c.totalCurvature B.family.metric lambda v := by
    intro v hv
    rw [hm]
    exact c.map_totalCurvature_eq A B.family.metric lambda hlambda hc.smooth hc.immersed v hv
  have hLen : ∀ v ∈ Icc a b,
      c.map.length Bhat.family.metric v = c.length B.family.metric lambda v := by
    intro v hv
    rw [hm]
    simp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.length, DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.integral, DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.length, DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.integral,
      one_mul]
    exact intervalIntegral.integral_congr
      (fun x _ => c.map_speed_eq A B.family.metric lambda hlambda hc.smooth x v hv)
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ :=
    DifferentialGeometry.RicciFlow.Extinction.CurveShortening.totalCurvature_upper_right_slope
      (D := D') Bhat B.lt (Subset.rfl) c.map hsol t ht ε hε
  refine ⟨δ, hδ, fun h hh htb => ?_⟩
  have h1 := hb h hh htb
  rw [hΘ (t + h) ⟨ht.1.trans (le_add_of_nonneg_right hh.1.le), htb⟩, hΘ t ⟨ht.1, ht.2.le⟩,
    hLen t ⟨ht.1, ht.2.le⟩, hC, h0] at h1
  exact h1

omit [CompactSpace M] [Nonempty M] in
private theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.continuousOn_totalCurvature_add_length
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) (lambda : ℝ) (hlambda : 0 < lambda)
    (hc : c.IsSolutionOn B.family.metric lambda (Icc a b)) :
    ContinuousOn (fun v => c.totalCurvature B.family.metric lambda v +
      c.length B.family.metric lambda v) (Icc a b) := by
  let A : DifferentialGeometry.Geometry.Flow.CurveShortening.QuotientProductAtlas I M := DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductAtlas
  let _ := A.charts
  let _ := A.smoothManifold
  obtain ⟨D', _, _, hB⟩ := exists_quotientProduct_ricciBackground_on_regular A B
  obtain ⟨Bhat, hf, _, _, _, _⟩ := hB lambda hlambda
  have hm : Bhat.family.metric =
      fun τ => DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric A (B.family.metric τ) lambda hlambda :=
    congrArg DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.metric hf
  have hsol : c.map.IsSolutionOn Bhat.family.metric (Icc a b) := by
    rw [hm]
    exact c.isSolutionOn_map A B.family.metric lambda hlambda (uniqueDiffOn_Icc B.lt) hc
  have hΘ : ∀ v ∈ Icc a b,
      c.map.totalCurvature Bhat.family.metric v = c.totalCurvature B.family.metric lambda v := by
    intro v hv
    rw [hm]
    exact c.map_totalCurvature_eq A B.family.metric lambda hlambda hc.smooth hc.immersed v hv
  have hLen : ∀ v ∈ Icc a b,
      c.map.length Bhat.family.metric v = c.length B.family.metric lambda v := by
    intro v hv
    rw [hm]
    simp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.length, DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.integral, DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.length, DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.integral,
      one_mul]
    exact intervalIntegral.integral_congr
      (fun x _ => c.map_speed_eq A B.family.metric lambda hlambda hc.smooth x v hv)
  obtain ⟨hLcont, hΘcont, -, -, -⟩ := rfs_csf_integral_bounds Bhat B.lt Subset.rfl c.map hsol
  exact (hΘcont.add hLcont.continuousOn).congr
    (fun v hv => by
      change c.totalCurvature B.family.metric lambda v + c.length B.family.metric lambda v =
        c.map.totalCurvature Bhat.family.metric v + c.map.length Bhat.family.metric v
      rw [hΘ v hv, hLen v hv])

omit [CompactSpace M] [Nonempty M] in
theorem rfs_csf_total_curvature_slope
    (B : RicciBackground (I := I) (M := M) D a b) :
    curveShorteningTotalCurvatureSlope (I := I) (M := M) B := by
  intro lambda hlambda _ c hc
  refine ⟨DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.continuousOn_totalCurvature_add_length B c lambda hlambda hc, ?_⟩
  intro t ht ε hε
  obtain ⟨δΘ, hδΘ, hΘ⟩ :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.totalCurvature_upper_right_slope B c lambda hlambda hc t ht (ε / 2)
      (half_pos hε)
  obtain ⟨δL, hδL, hL⟩ :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.length_upper_right_slope B c lambda hlambda hc t ht (ε / 2) (half_pos hε)
  refine ⟨min δΘ δL, lt_min hδΘ hδL, fun h hh htb => ?_⟩
  have hh1 : h < δΘ := lt_of_lt_of_le hh.2 (min_le_left _ _)
  have hh2 : h < δL := lt_of_lt_of_le hh.2 (min_le_right _ _)
  have h1 := hΘ h ⟨hh.1, hh1⟩ htb
  have h2 := hL h ⟨hh.1, hh2⟩ htb
  have hsplit : (c.totalCurvature B.family.metric lambda (t + h) +
        c.length B.family.metric lambda (t + h)) -
        (c.totalCurvature B.family.metric lambda t + c.length B.family.metric lambda t) =
      (c.totalCurvature B.family.metric lambda (t + h) -
        c.totalCurvature B.family.metric lambda t) +
      (c.length B.family.metric lambda (t + h) - c.length B.family.metric lambda t) := by
    ring
  have hkey : (B.C + B.B₀) * c.totalCurvature B.family.metric lambda t +
        B.C * c.length B.family.metric lambda t + ε / 2 +
        (B.B₀ * c.length B.family.metric lambda t + ε / 2) =
      (B.C + B.B₀) * (c.totalCurvature B.family.metric lambda t +
        c.length B.family.metric lambda t) + ε := by
    ring
  rw [hsplit, add_div]
  exact (add_le_add h1 h2).trans hkey.le

omit [CompactSpace M] [Nonempty M] in
theorem rfs_csf_total_curvature_bound
    (B : RicciBackground (I := I) (M := M) D a b) :
    curveShorteningTotalCurvatureBound (I := I) (M := M) B :=
  curveShorteningTotalCurvatureBound_of_slope (I := I) (M := M) B
    (rfs_csf_total_curvature_slope B)

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
