module

public import Mathlib.Analysis.Calculus.TangentCone.Real
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardSolution
public import DifferentialGeometry.Geometry.Curvature.Family.RicciScalarRegularity
public import DifferentialGeometry.Geometry.Curvature.Coordinates.ChartGramRegularity
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow

theorem uniqueDiffOn_lifetimeInterval (T : ℝ≥0∞) (hT : 0 < T) :
    UniqueDiffOn ℝ (lifetimeInterval T hT).carrier := by
  by_cases htop : T = ⊤
  · simpa only [lifetimeInterval, htop, dite_true, Analysis.TimeInterval.RealTimeInterval.closedInfinite] using
      uniqueDiffOn_Ici (0 : ℝ)
  · simpa only [lifetimeInterval, htop, dite_false, Analysis.TimeInterval.RealTimeInterval.closedOpen] using
      uniqueDiffOn_Ico (0 : ℝ) T.toReal

theorem PartialStandardSolution.metricFamilySmoothOn (S : PartialStandardSolution) :
    DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (lifetimeInterval S.lifetime S.lifetime_pos) S.metric :=
  Geometry.Metric.Family.metricFamilySmoothOn_of_cartesian_smooth _ S.metric S.smooth

theorem PartialStandardSolution.ricci_contDiffOn (S : PartialStandardSolution) :
    ContDiffOn ℝ ∞ (Family.cartesianRicciFamily S.metric)
      (S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 3)))) := by
  apply Family.cartesianRicciFamily_contDiffOn S.metric S.domain
    (uniqueDiffOn_lifetimeInterval S.lifetime S.lifetime_pos) S.smooth
  intro t ht x v w
  exact (S.equation t ht x v w).mono
    (fun s hs => ((mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos s).mp hs).1)

theorem PartialStandardSolution.ricciFamilyContinuous (S : PartialStandardSolution) :
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3)) 2 S.domain
      (fun t x => metricRicci (S.metric t) x) :=
  Family.ricciFamilyContinuous_of_cartesian S.metric S.domain S.ricci_contDiffOn.continuousOn

theorem PartialStandardSolution.scalar_contDiffOn (S : PartialStandardSolution) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      metricScalarAt (S.metric p.1) p.2) (S.domain ×ˢ univ) :=
  Family.scalarFamily_contDiffOn S.metric S.domain S.smooth S.ricci_contDiffOn

private theorem timeSlice_differentiableWithinAt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ × V → ℝ) (D : Set ℝ)
    (hf : ContDiffOn ℝ ∞ f (D ×ˢ univ))
    {K : Set ℝ} {t : ℝ} (ht : t ∈ K) (hK : K ⊆ D) (x : V) :
    DifferentiableWithinAt ℝ (fun s => f (s, x)) K t := by
  have hcurve : ContDiffOn ℝ ∞ (fun s : ℝ => (s, x)) D :=
    contDiffOn_id.prodMk contDiffOn_const
  have hcomp : ContDiffOn ℝ ∞ (fun s => f (s, x)) D :=
    hf.comp hcurve (fun _ hs => ⟨hs, mem_univ x⟩)
  exact ((hcomp.differentiableOn (by simp)) t (hK ht)).mono hK

theorem PartialStandardSolution.scalarTime (S : PartialStandardSolution)
    {K : Set ℝ} {t : ℝ} (ht : t ∈ K) (hK : K ⊆ S.domain)
    (x : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableWithinAt ℝ (fun s => metricScalarAt (S.metric s) x) K t :=
  timeSlice_differentiableWithinAt (fun p => metricScalarAt (S.metric p.1) p.2)
    S.domain S.scalar_contDiffOn ht hK x

theorem PartialStandardSolution.rm04FamilyContinuous (S : PartialStandardSolution) :
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3)) 4 S.domain
      (fun t x => metricRm04 (S.metric t) x) :=
  tensor0SFamilyContinuousOn_metricRm04 S.metric S.domain
    (uniqueDiffOn_lifetimeInterval S.lifetime S.lifetime_pos) S.smooth

def PartialStandardSolution.toSolutionOn (S : PartialStandardSolution) :
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3)) :=
  { metric := S.metric }

@[simp] theorem PartialStandardSolution.toSolutionOn_metric (S : PartialStandardSolution) (t : ℝ) :
    S.toSolutionOn.metric t = S.metric t := rfl

private theorem actualRicciNorm_smooth (S : PartialStandardSolution) (t : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (DifferentialGeometry.Geometry.Metric.Family.ricciNorm S.toSolutionOn t) := by
  have h := DifferentialGeometry.Geometry.Connection.MetricTrace.contMDiff_normSq_twoTensor (S.metric t)
    (metricRicci (S.metric t))
  exact h.congr (fun _ => rfl)

theorem PartialStandardSolution.isSolutionOn (S : PartialStandardSolution) :
    IsSolutionOn S.toSolutionOn (lifetimeInterval S.lifetime S.lifetime_pos) := by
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
    simpa only [MetricVariationEquationOn, DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyVariationEquationOn,
      PartialStandardSolution.toSolutionOn, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, metricRicciAt_apply_eq_ricciTensor] using heq
  · intro K t ht hK x
    exact S.scalarTime ht hK x
  · exact S.ricciFamilyContinuous.congr (fun _ _ _ => rfl)
  · intro t _ x
    exact (actualRicciNorm_smooth S t).mdifferentiableAt (by simp)
  · intro t _ x
    exact gradientFun_mdiffAt (S.metric t) (actualRicciNorm_smooth S t) x
end DifferentialGeometry.RicciFlow
