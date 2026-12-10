module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic
public import DifferentialGeometry.Analysis.Calculus.LocalExtrema
public import DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolutionFrontier
public import DifferentialGeometry.Analysis.Integration.Comparison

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
  [hBoundary : I.Boundaryless] [hT2 : T2Space M] [hCompact : CompactSpace M]
  [hNonempty : Nonempty M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

omit hBoundary hT2 hCompact hNonempty [SigmaCompactSpace M] in
theorem areaIntegratingFactor_eq_exp_integral_div (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (s v : ℝ) :
    AreaEvolution.Basic.areaIntegratingFactor G s v = Real.exp (∫ w in s..v, AreaEvolution.Basic.scalarMinimum G w / 2) := by
  rw [AreaEvolution.Basic.areaIntegratingFactor, intervalIntegral.integral_div]
  congr 1
  ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] hBoundary hT2 hCompact
  hNonempty [SigmaCompactSpace M] in
theorem rfs_csf_boundary_isotopy_of_constantLoopFamily_identity
    (γ : ℝ → ContinuousFreeLoop M) (hconst : ∀ t t' : ℝ, γ t = γ t') (t₀ : ℝ) :
    ∃ ε > 0, ∃ Φ : ℝ → Diffeomorph I I M M ∞,
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : M × ℝ => Φ p.2 p.1)
        (univ ×ˢ (Icc a b ∩ Ioo (t₀ - ε) (t₀ + ε))) ∧
      (∀ p, Φ t₀ p = p) ∧
      ∀ t ∈ Icc a b ∩ Ioo (t₀ - ε) (t₀ + ε), ∀ z, Φ t (γ t₀ z) = γ t z := by
  refine ⟨1, one_pos, fun _ => Diffeomorph.refl I M ∞, ?_, ?_, ?_⟩
  · simpa only [Diffeomorph.coe_refl, id_eq] using
      (contMDiffOn_fst (I := I) (J := 𝓘(ℝ, ℝ)) (n := ∞)
        (s := univ ×ˢ (Icc a b ∩ Ioo (t₀ - 1) (t₀ + 1))))
  · intro p
    rfl
  · intro t _ z
    exact congrArg (fun f : ContinuousFreeLoop M => f z) (hconst t₀ t)

end DifferentialGeometry.Geometry.Flow.CurveShortening
