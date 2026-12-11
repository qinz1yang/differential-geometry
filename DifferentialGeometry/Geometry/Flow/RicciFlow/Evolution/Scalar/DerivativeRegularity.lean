module

public import Mathlib.Topology.Order.Lattice
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity
public import DifferentialGeometry.Geometry.Metric.Family.Regularity.DifferentialOperator
public import DifferentialGeometry.Geometry.Operator.Gradient.NormSquaredTime

public section

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {D : Analysis.TimeInterval.RealTimeInterval}

theorem scalar_time_deriv_contMDiffOn (S : SolutionFamily (I := I) (M := M))
    (hS : RicciFlow.IsSolutionOn S D) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => deriv (fun t => S.scalar t z.2) z.1)
      (D.regular ×ˢ (univ : Set M)) := by
  intro z hz
  exact (timeDeriv_smoothAt
    ((RicciFlow.scalar_joint S hS).contMDiffAt
      ((D.regular_isOpen.prod isOpen_univ).mem_nhds hz)) (by simp)).contMDiffWithinAt

theorem scalar_time_derivWithin_Iic_continuousOn
    (S : SolutionFamily (I := I) (M := M)) (hS : RicciFlow.IsSolutionOn S D) :
    ContinuousOn
      (fun z : ℝ × M => derivWithin (fun t => S.scalar t z.2) (Iic z.1) z.1)
      (D.regular ×ˢ (univ : Set M)) := by
  apply (S.scalar_time_deriv_contMDiffOn hS).continuousOn.congr
  intro z hz
  exact ((hS.scalarTime (D.regular_subset hz.1) Subset.rfl z.2).differentiableAt
    (D.regular_mem_nhds hz.1)).derivWithin (uniqueDiffWithinAt_Iic z.1)

theorem scalar_time_derivWithin_Iic_residual_continuousOn
    (S : SolutionFamily (I := I) (M := M)) (hS : RicciFlow.IsSolutionOn S D) (C q : ℝ) :
    ContinuousOn
      (fun z : ℝ × M => |derivWithin (fun t => S.scalar t z.2) (Iic z.1) z.1| -
        C * (max q (S.scalar z.1 z.2)) ^ 2)
      (D.regular ×ˢ (univ : Set M)) := by
  exact (S.scalar_time_derivWithin_Iic_continuousOn hS).abs.sub
    (continuousOn_const.mul ((continuousOn_const.sup (RicciFlow.scalar_joint S hS).continuousOn).pow 2))

theorem scalar_gradient_norm_sq_contMDiffOn
    (S : SolutionFamily (I := I) (M := M))
    (hS : RicciFlow.IsSolutionOn S D) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => (S.metric p.1).inner p.2
        (gradientFun (S.metric p.1) (S.scalar p.1) p.2)
        (gradientFun (S.metric p.1) (S.scalar p.1) p.2))
      (D.regular ×ˢ (univ : Set M)) := by
  exact gradSq_joint S.metric D.regular_isOpen
    (fun α i j => hS.smoothMetric.chartGramMatrix_contDiffOn
      (G := (S.family D)) Subset.rfl α i j)
    S.scalar (RicciFlow.scalar_joint S hS)

theorem scalar_gradient_norm_sq_residual_continuousOn
    (S : SolutionFamily (I := I) (M := M)) (hS : RicciFlow.IsSolutionOn S D) (C q : ℝ) :
    ContinuousOn
      (fun z : ℝ × M => (S.metric z.1).inner z.2
        (gradientFun (S.metric z.1) (S.scalar z.1) z.2)
        (gradientFun (S.metric z.1) (S.scalar z.1) z.2) -
          C ^ 2 * (max q (S.scalar z.1 z.2)) ^ 3)
      (D.regular ×ˢ (univ : Set M)) := by
  exact (S.scalar_gradient_norm_sq_contMDiffOn hS).continuousOn.sub
    (continuousOn_const.mul ((continuousOn_const.sup (RicciFlow.scalar_joint S hS).continuousOn).pow 3))

theorem scalar_derivative_residual_continuousOn
    (S : SolutionFamily (I := I) (M := M)) (hS : RicciFlow.IsSolutionOn S D) (C q : ℝ) :
    ContinuousOn
      (fun z : ℝ × M => max
        ((S.metric z.1).inner z.2
          (gradientFun (S.metric z.1) (S.scalar z.1) z.2)
          (gradientFun (S.metric z.1) (S.scalar z.1) z.2) -
            C ^ 2 * (max q (S.scalar z.1 z.2)) ^ 3)
        (|derivWithin (fun t => S.scalar t z.2) (Iic z.1) z.1| -
          C * (max q (S.scalar z.1 z.2)) ^ 2))
      (D.regular ×ˢ (univ : Set M)) :=
  (S.scalar_gradient_norm_sq_residual_continuousOn hS C q).sup
    (S.scalar_time_derivWithin_Iic_residual_continuousOn hS C q)

end DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily

end
