module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.GenericCurves
public import Mathlib.Analysis.SpecificLimits.Basic
public import DifferentialGeometry.Geometry.Flow.CurveShortening.AreaError.Convergence
public import DifferentialGeometry.Topology.LoopSpace.ContractibleLoopPerturbation
public import DifferentialGeometry.Geometry.Flow.CurveShortening.LeastAreaConvergence
public import DifferentialGeometry.Geometry.Flow.CurveShortening.LoopFamilyExtension
public import DifferentialGeometry.Topology.LoopSpace.GenericApproximation
public import DifferentialGeometry.Topology.Homotopy.LoopModel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.LoopFamilyContinuity

@[expose] public section

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace LoopFamilyEmbeddedOffFinset

variable {γ : ℝ → ContinuousFreeLoop M} {J J' : Set ℝ}

end LoopFamilyEmbeddedOffFinset

variable [hBoundary : I.Boundaryless] [hT2 : T2Space M]
    [hCompact : CompactSpace M] [hNonempty : Nonempty M]
variable [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

include hBoundary hT2 hCompact hNonempty

omit hBoundary hCompact hNonempty [SigmaCompactSpace M] in
theorem rfs_csf_generic_curves_of_slicewiseEmbedding
    (B : RicciBackground (I := I) (M := M) D a b) {N : ℕ}
    (e : DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := I) (Q := M) N)
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (γ t)) :
    ∃ approximants : ℕ → ℝ → ContinuousFreeLoop M,
      (∀ j, (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (approximants j)).SmoothOn (I := I) (Icc a b) ∧
        (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (approximants j)).ImmersedOn (I := I) (Icc a b) ∧
        ∃ exceptional : Finset ℝ, ∀ t ∈ Icc a b,
          t ∉ exceptional → Topology.IsEmbedding (approximants j t)) ∧
      (∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ m : ℕ, m ≤ 2 →
        ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
          ‖iteratedFDerivWithin ℝ m
              (fun q : ℝ × ℝ => e.map (approximants j q.2 (q.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
              (univ ×ˢ Icc a b) p -
            iteratedFDerivWithin ℝ m
              (fun q : ℝ × ℝ => e.map (γ q.2 (q.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
              (univ ×ˢ Icc a b) p‖ < ε) ∧
      (∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t ∈ Icc a b,
        |(DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (approximants j)).areaError B.family.metric (Icc a b) t -
          (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t| < ε) ∧
      ((∀ t ∈ Icc a b, IsContractibleLoop (γ t)) →
        (∀ j t, t ∈ Icc a b → IsContractibleLoop (approximants j t)) ∧
        ∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t ∈ Icc a b,
          |DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric (approximants j) t -
            DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t| < ε) := by
  refine ⟨fun _ => γ, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨hγ, hi, ⟨∅, fun t ht _ => hemb t ht⟩⟩
  · intro ε hε
    refine ⟨0, ?_⟩
    intro j _ m _ p _
    rw [sub_self, norm_zero]
    exact hε
  · intro ε hε
    refine ⟨0, ?_⟩
    intro j _ t _
    rw [sub_self, abs_zero]
    exact hε
  · intro hctr
    refine ⟨fun j t ht => hctr t ht, ?_⟩
    intro ε hε
    refine ⟨0, ?_⟩
    intro j _ t _
    rw [sub_self, abs_zero]
    exact hε

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

end

noncomputable section

open Set Filter Metric Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

end

noncomputable section

open Set Filter Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

end
