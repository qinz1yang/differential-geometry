module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureConcentration
public import DifferentialGeometry.Analysis.Calculus.Displacement
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Bernstein
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.LocalRegularity.Defs

public section

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [CompleteSpace E] [T2Space M] [SigmaCompactSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b s u : ℝ}

theorem exists_arcTotalCurvature_ge_of_curvatureSq_le_div
    (B : RicciFlow.Extinction.CurveShortening.RicciBackground (I := I) (M := M) D a b) (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc s u))
    (C K : ℝ) (hC : B.C ≤ C) (hK : 1 ≤ K) (hlen : u - s ≤ 1)
    (hk : ∀ x t, t ∈ Ioc s u → c.curvatureSq B.family.metric x t ≤ K / (t - s))
    (hDR : ∀ x t, t ∈ Icc s u → normSq0S (B.family.metric t) (c.lift x t) 5
      (Connection.TensorNabla.Iterated.totalNabla0SFun 4 (B.family.connection t) (B.family.rm04 t) (c.lift x t)) ≤ C ^ 2)
    (hDDRic : ∀ x t, t ∈ Icc s u → normSq0S (B.family.metric t) (c.lift x t) 4
      (Connection.TensorNabla.Iterated.totalNabla0SFun 3 (B.family.connection t)
        (covStep (B.family.metric t) 2 (B.family.ricci t)) (c.lift x t)) ≤ C ^ 2)
    {p q : ℝ} (hpq : p ≤ q)
    (harc : 1 / (64 * (1 + 64 * (1 + C)) * Real.sqrt (K / (u - s))) ≤ c.arcLength B.family.metric p q u)
    (hpeak : K / (2 * (u - s)) ≤ c.curvatureSq B.family.metric p u) :
    ∃ v ∈ Icc p q,
      c.arcLength B.family.metric p v u = 1 / (64 * (1 + 64 * (1 + C)) * Real.sqrt (K / (u - s))) ∧
      1 / (128 * (1 + 64 * (1 + C))) ≤ c.arcTotalCurvature B.family.metric p v u := by
  let b := 1 + 64 * (1 + C)
  let Λ := K / (u - s)
  let β := 4 * b ^ 2
  have hC0 : 0 ≤ C := by
    dsimp only [RicciFlow.Extinction.CurveShortening.RicciBackground.C] at hC
    linarith [B.B₀_nonneg, B.B₁_nonneg, B.B₂_nonneg]
  have hb : 0 < b := by dsimp only [b]; positivity
  have hΛ : 0 < Λ := div_pos (lt_of_lt_of_le zero_lt_one hK) (sub_pos.mpr hsu)
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hsβ : Real.sqrt β = 2 * b := by
    dsimp only [β]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_sq hb.le]
    norm_num
  have hlength : 1 / (32 * Real.sqrt β * Real.sqrt Λ) ≤ c.arcLength B.family.metric p q u := by
    rw [hsβ]
    convert harc using 1
    ring
  have hD := c.curvatureDerivative_bernstein_bound_of_curvatureSq_le_div B hsu hwindow hc C K hC hK hlen hk hDR hDDRic
  have hDbound (z : ℝ) : c.normSq B.family.metric (c.Ds B.family.metric (c.curvatureVector B.family.metric)) z u ≤
      4 * β * Λ ^ 2 := by
    refine (hD z).trans_eq ?_
    dsimp only [β, b, Λ]
    ring
  have hpeak' : Λ / 2 ≤ c.curvatureSq B.family.metric p u := by
    change K / (u - s) / 2 ≤ c.curvatureSq B.family.metric p u
    rwa [div_div, mul_comm (u - s) 2]
  obtain ⟨v, hv, heq, htc⟩ := c.exists_arcTotalCurvature_ge_of_curvatureSq_peak B.family.metric
    hc.smooth hc.immersed ⟨hsu.le, le_rfl⟩ hpq hΛ hβ hlength
    (fun z _ => hk z u ⟨hsu, le_rfl⟩) (fun z _ => hDbound z) hpeak'
  refine ⟨v, hv, ?_, ?_⟩
  · rw [heq, hsβ]
    dsimp only [b, Λ]
    congr 1
    ring
  · rw [hsβ] at htc
    convert htc using 1
    dsimp only [b]
    ring

end DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap
