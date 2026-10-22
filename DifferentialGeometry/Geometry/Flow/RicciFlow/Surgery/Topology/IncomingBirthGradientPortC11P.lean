import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabScalarDerivatives
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Operator.Gradient.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.DerivativeBoundExtension

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u

theorem abs_scalarDifferential_le_at_birth_of_gradientBoundBefore
    {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)
    {Cgrad : ℝ≥0} {q : ℝ} (hq : 0 < q)
    (hgrad : G.GradientBoundBefore Cgrad q s)
    (y : P.Carrier) (hRy : q < G.flow.scalar a y) (v : TangentSpace ThreeModel y) :
    |Perelman.CanonicalNeighborhood.scalarDifferential G.flow a y v| ≤
      Cgrad * G.flow.scalar a y * Real.sqrt (G.flow.scalar a y) *
        Real.sqrt ((G.flow.base.metric a).inner y v v) := by
  obtain ⟨c, hac, hcs⟩ := exists_between G.lt
  let S := G.closedPrefix c hac hcs
  have hRcont : ContinuousOn (fun u : ℝ => G.flow.scalar u y) (Icc a c) :=
    S.equation.scalarCont.comp (f := fun u : ℝ => (u, y))
      (continuousOn_id.prodMk continuousOn_const) (fun u hu => ⟨hu, mem_univ y⟩)
  have hNcont : ContinuousOn (fun u : ℝ => (G.flow.base.metric u).inner y
      (gradientFun (G.flow.base.metric u) (G.flow.scalar u) y)
      (gradientFun (G.flow.base.metric u) (G.flow.scalar u) y)) (Icc a c) :=
    S.scalar_gradient_norm_sq_continuousOn.comp (f := fun u : ℝ => (u, y))
      (continuousOn_id.prodMk continuousOn_const) (fun u hu => ⟨hu, mem_univ y⟩)
  have hRci : ContinuousWithinAt (fun u : ℝ => G.flow.scalar u y) (Ici a) a :=
    (hRcont a ⟨le_rfl, hac.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨le_rfl, hac⟩)
  have hNci : ContinuousWithinAt (fun u : ℝ => (G.flow.base.metric u).inner y
      (gradientFun (G.flow.base.metric u) (G.flow.scalar u) y)
      (gradientFun (G.flow.base.metric u) (G.flow.scalar u) y)) (Ici a) a :=
    (hNcont a ⟨le_rfl, hac.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨le_rfl, hac⟩)
  have hRright : ContinuousWithinAt (fun u : ℝ => G.flow.scalar u y) (Ioi a) a :=
    hRci.mono Ioi_subset_Ici_self
  have hf : ContinuousWithinAt (fun u : ℝ => (G.flow.base.metric u).inner y
      (gradientFun (G.flow.base.metric u) (G.flow.scalar u) y)
      (gradientFun (G.flow.base.metric u) (G.flow.scalar u) y) -
      (Cgrad * G.flow.scalar u y * Real.sqrt (G.flow.scalar u y)) ^ 2) (Ioi a) a :=
    (hNci.mono Ioi_subset_Ici_self).sub
      (((continuousWithinAt_const.mul hRright).mul hRright.sqrt).pow 2)
  have hev : ∀ᶠ u in 𝓝[>] a, (G.flow.base.metric u).inner y
      (gradientFun (G.flow.base.metric u) (G.flow.scalar u) y)
      (gradientFun (G.flow.base.metric u) (G.flow.scalar u) y) -
      (Cgrad * G.flow.scalar u y * Real.sqrt (G.flow.scalar u y)) ^ 2 ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT G.lt, hRright.eventually (lt_mem_nhds hRy)]
      with u hu hqu
    have hRu : 0 < G.flow.scalar u y := hq.trans hqu
    exact sub_nonpos.mpr (G.inner_gradientFun_scalar_le_sq_of_abs_scalarDifferential_le y
      (by positivity) (hgrad y u hu hqu))
  have hle := le_of_tendsto hf.tendsto hev
  have hRa : 0 < G.flow.scalar a y := hq.trans hRy
  exact G.abs_scalarDifferential_le_of_inner_gradientFun_le_sq y (by positivity)
    (sub_nonpos.mp hle) v

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab
