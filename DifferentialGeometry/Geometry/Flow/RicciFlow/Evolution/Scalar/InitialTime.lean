module

public import DifferentialGeometry.Analysis.Calculus.SmoothExtension.BoundaryDerivLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.IntrinsicDerivation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabJointSmoothness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTensorContinuity
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.Scalar

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.ClosedSlab

universe u
variable {P : OrientedThreeStage.{u}} {a b : ℝ} (G : P.ClosedSlab a b)

theorem scalar_evolution_rhs_continuousOn :
    ContinuousOn (fun p : ℝ × P.Carrier =>
      laplacianAt (flowG G.flow) p.1 (G.flow.scalar p.1) p.2 +
        2 * normSq0S (G.flow.base.metric p.1) p.2 2 (G.flow.ricci p.1 p.2))
      (Icc a b ×ˢ univ) := by
  have hlap := scalar_laplacian_continuousOn_of_joint_metric G.flow.base.metric
    G.smoothUpTo.jointContMDiffOn
  have hric := P.tensorFamily_normSq_continuousOn
    G.equation.smoothMetric.metricTensor_cont G.equation.ricciCont
  exact hlap.add (continuousOn_const.mul hric)

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.ClosedSlab


namespace DifferentialGeometry.PDE.RicciFlow

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage

theorem scalar_hasDerivWithinAt_Ici
    {P : OrientedThreeStage.{u}} {a b : ℝ} (G : P.ClosedSlab a b)
    {t : ℝ} (ht : t ∈ Ico a b) (x : P.Carrier) :
    HasDerivWithinAt (fun r => G.flow.scalar r x)
      (laplacianAt (flowG G.flow) t (G.flow.scalar t) x +
        2 * normSq0S (G.flow.base.metric t) x 2 (G.flow.ricci t x)) (Ici t) t := by
  have hf : ContinuousOn (fun r => G.flow.scalar r x) (Icc a b) := by
    have hc : ContinuousOn (fun p : ℝ × P.Carrier => G.flow.scalar p.1 p.2)
        (Icc a b ×ˢ (univ : Set P.Carrier)) := G.equation.scalarCont
    exact hc.comp (f := fun r : ℝ => (r,x))
      (continuousOn_id.prodMk continuousOn_const) (fun r hr => ⟨hr,mem_univ x⟩)
  have hj : ContinuousOn (fun r => laplacianAt (flowG G.flow) r (G.flow.scalar r) x +
      2 * normSq0S (G.flow.base.metric r) x 2 (G.flow.ricci r x)) (Icc a b) :=
    G.scalar_evolution_rhs_continuousOn.comp (f := fun r : ℝ => (r,x))
      (continuousOn_id.prodMk continuousOn_const) (fun r hr => ⟨hr,mem_univ x⟩)
  have hd (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt (fun v => G.flow.scalar v x)
      (laplacianAt (flowG G.flow) r (G.flow.scalar r) x +
        2 * normSq0S (G.flow.base.metric r) x 2 (G.flow.ricci r x)) r := by
    exact (scalarEvolution_of_isSolution G.flow G.equation (flowG G.flow)
      (fun _ => rfl) (fun _ => rfl) ⟨r,hr⟩ x).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  exact (DifferentialGeometry.Analysis.Calculus.SmoothExtension.hasDerivWithinAt_Icc_of_hasDerivAt_Ioo
    hf hj hd ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)


end DifferentialGeometry.PDE.RicciFlow
