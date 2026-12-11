module

public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.CubicBarrier

public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.RicciFlow

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic

open _root_.Bundle
open scoped _root_.Manifold ContDiff BigOperators

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

omit [I.Boundaryless] [IsManifold I 2 M] [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
theorem isHeatPotSubsolutionOn_timeShift_flowG
    {Dsub Dsub' : TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (V u : Real -> M -> Real) (tau : Real)
    (hsub : IsHeatPotSubsolutionOn Dsub (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) V u)
    (hcar : ∀ s : Real, s ∈ Dsub'.carrier -> s + tau ∈ Dsub.carrier)
    (hreg : ∀ s : Real, s ∈ Dsub'.regular -> s + tau ∈ Dsub.regular) :
    IsHeatPotSubsolutionOn Dsub' (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) (S.timeShift tau))
      (fun s x => V (s + tau) x) (fun s x => u (s + tau) x) where
  jointSmooth := by
    have hshift : ContMDiff (𝓘(Real, Real).prod I) (𝓘(Real, Real).prod I)
        (∞ : WithTop ℕ∞) (fun q : Real × M => (q.1 + tau, q.2)) :=
      ContMDiff.prodMk (contMDiff_fst.add contMDiff_const) contMDiff_snd
    have hmaps : Dsub'.regular ×ˢ (Set.univ : Set M) ⊆
        (fun q : Real × M => (q.1 + tau, q.2)) ⁻¹'
          (Dsub.regular ×ˢ (Set.univ : Set M)) := by
      intro q hq
      exact ⟨hreg q.1 hq.1, trivial⟩
    exact hsub.jointSmooth.comp hshift.contMDiffOn hmaps
  jointCont := by
    have hcont : Continuous (fun q : Real × M => (q.1 + tau, q.2)) := by
      fun_prop
    have hmaps : Dsub'.carrier ×ˢ (Set.univ : Set M) ⊆
        (fun q : Real × M => (q.1 + tau, q.2)) ⁻¹'
          (Dsub.carrier ×ˢ (Set.univ : Set M)) := by
      intro q hq
      exact ⟨hcar q.1 hq.1, trivial⟩
    exact hsub.jointCont.comp hcont.continuousOn hmaps
  sliceSmooth := fun s hs => hsub.sliceSmooth (s + tau) (hcar s hs)
  timeDiff := by
    intro t ht x
    have h2 := (hsub.timeDiff (t + tau) (hreg t ht) x).hasDerivAt
    exact (HasDerivAt.comp_add_const t tau h2).differentiableAt
  equation_le := by
    intro t ht x
    have h2 := (hsub.timeDiff (t + tau) (hreg t ht) x).hasDerivAt
    have h3 : HasDerivAt (fun r : Real => u (r + tau) x)
        (deriv (fun s : Real => u s x) (t + tau)) t :=
      HasDerivAt.comp_add_const t tau h2
    have hgoal : deriv (fun r : Real => u (r + tau) x) t ≤
        DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) (t + tau) (u (t + tau)) x +
          V (t + tau) x * u (t + tau) x := by
      rw [h3.deriv]
      exact hsub.equation_le (t + tau) (hreg t ht) x
    exact hgoal

end Geometry
end DifferentialGeometry.Analysis.Parabolic
