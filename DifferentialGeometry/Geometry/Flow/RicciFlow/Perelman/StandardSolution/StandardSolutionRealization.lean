module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MetricFamilyRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ScalarFamilyRegularity
public import DifferentialGeometry.Geometry.Curvature.Coordinates.ChartGramRegularity
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem PartialStandardSolution.rm04FamilyContinuous (S : PartialStandardSolution) :
    tensor0SFamilyContinuousOnSet (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3)) 4 S.domain
      (fun t x => metricRm04 (S.metric t) x) :=
  tensor0SFamilyContinuousOn_metricRm04 S.metric S.domain
    (uniqueDiffOn_lifetimeInterval S.lifetime S.lifetime_pos) S.smooth

def PartialStandardSolution.toSolutionOn (S : PartialStandardSolution) :
    SolutionOn (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3))
      (lifetimeInterval S.lifetime S.lifetime_pos) where
  base := { metric := S.metric }

@[simp] theorem PartialStandardSolution.toSolutionOn_metric (S : PartialStandardSolution) (t : ℝ) :
    S.toSolutionOn.base.metric t = S.metric t := rfl

private theorem actualRicciNorm_smooth (S : PartialStandardSolution) (t : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ricciNorm S.toSolutionOn t) := by
  have h := DifferentialGeometry.Tensor.RSTensor.contMDiff_normSq_twoTensor (S.metric t)
    (metricRicci (S.metric t))
  exact h.congr (fun _ => rfl)

theorem PartialStandardSolution.isSolutionOn (S : PartialStandardSolution) :
    IsSolutionOn S.toSolutionOn := by
  refine
    { smoothMetric := S.metricFamilySmoothOn
      smoothConnection := ?_
      equation := ?_
      scalarCont := S.scalar_contDiffOn.continuousOn
      scalarTime := ?_
      ricciCont := ?_
      rm04Cont := S.rm04FamilyContinuous
      ricciNormSpace := ?_
      ricciNormGrad := ?_ }
  · intro t
    exact leviCivitaConnection_contMDiffCovariantDerivative (S.metric t.val)
  · intro t x v w
    have ht : t.val ∈ S.domain :=
      (lifetimeInterval S.lifetime S.lifetime_pos).regular_subset t.property
    have heq := (S.equation t.val ht x v w).mono
      (fun s hs => ((mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos s).mp hs).1)
    simpa only [MetricVariationEquationOn, MetricConnectionFamilyVariationEquationOn,
      PartialStandardSolution.toSolutionOn, SolutionOn.family, RicciAtFamily.toTensorField,
      SolutionOn.ricciAt, SolutionFamily.ricciAt, metricRicciAt_apply_eq_ricciTensor] using heq
  · intro K t ht hK x
    exact S.scalarTime ht hK x
  · exact S.ricciFamilyContinuous.congr (fun _ _ _ => rfl)
  · intro t _ x
    exact (actualRicciNorm_smooth S t).mdifferentiableAt (by simp)
  · intro t _ x
    exact gradientFun_mdiffAt (S.metric t) (actualRicciNorm_smooth S t) x
end DifferentialGeometry.RicciFlow
