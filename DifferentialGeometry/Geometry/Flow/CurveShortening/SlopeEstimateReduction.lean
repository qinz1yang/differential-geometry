module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.Projection
public import DifferentialGeometry.Analysis.ODE.Gronwall.IntegralComparison
public import DifferentialGeometry.Analysis.ODE.Gronwall

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.CurveShortening

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
variable {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
  [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem ProductCurve.length_nonneg (g : ℝ → SmoothRiemannianMetric I M) (lambda t : ℝ)
    (c : ProductCurve M) : 0 ≤ c.length g lambda t := by
  rw [ProductCurve.length, ProductCurve.integral]
  exact intervalIntegral.integral_nonneg zero_le_one
    (fun x _ => mul_nonneg zero_le_one (c.speed_nonneg g lambda x t))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
  [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem loopFamilyLeastArea_eq_zero_of_subsingleton [Subsingleton M]
    (g : ℝ → SmoothRiemannianMetric I M) (γ : ℝ → ContinuousFreeLoop M) (t : ℝ) :
    AreaEvolution.Basic.loopFamilyLeastArea g γ t = 0 := by
  have hmem : DifferentialGeometry.Geometry.Measure.diskArea (g t) (fun _ : DifferentialGeometry.Geometry.Measure.Disk => γ t 0) ∈
      DifferentialGeometry.Geometry.Measure.Area.competitorAreas (g t) (γ t) := by
    refine ⟨⟨DifferentialGeometry.Geometry.Measure.constantLipschitzDisk (g t) (γ t 0), fun θ => ?_⟩, rfl⟩
    exact Subsingleton.elim _ _
  have h0 : DifferentialGeometry.Geometry.Measure.diskArea (g t) (fun _ : DifferentialGeometry.Geometry.Measure.Disk => γ t 0) = 0 :=
    DifferentialGeometry.Geometry.Measure.diskArea_const (g t) (γ t 0)
  rw [h0] at hmem
  refine le_antisymm ?_ ?_
  · exact csInf_le (DifferentialGeometry.Geometry.Measure.Area.competitorAreas_bddBelow (g t) (γ t)) hmem
  · rw [AreaEvolution.Basic.loopFamilyLeastArea]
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

end DifferentialGeometry.Geometry.Flow.CurveShortening
