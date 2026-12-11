module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.DerivativeBoundExtension
public import DifferentialGeometry.Analysis.Calculus.SmoothExtension.BoundaryDerivLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.IntrinsicDerivation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabJointSmoothness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTensorContinuity
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.Scalar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ShortTimeScalarGeometry

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal

noncomputable section
open Set Filter Bundle Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a b : ℝ} (G : P.ClosedSlab a b)

theorem scalar_gradient_norm_sq_continuousOn :
    ContinuousOn (fun p : ℝ × P.Carrier => (G.flow.metric p.1).inner p.2
      (gradientFun (G.flow.metric p.1) (G.flow.scalar p.1) p.2)
      (gradientFun (G.flow.metric p.1) (G.flow.scalar p.1) p.2))
      (Icc a b ×ˢ univ) :=
  DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.scalar_gradient_norm_sq_continuousOn_of_joint_metric G.flow.metric
    G.smoothUpTo.jointContMDiffOn

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a b : ℝ}

theorem ClosedSlab.scalar_derivWithin_Ici_eq
    (G : P.ClosedSlab a b) {t : ℝ} (ht : t ∈ Ico a b) (x : P.Carrier) :
    derivWithin (fun r => G.flow.scalar r x) (Ici t) t =
      Family.laplacianAt (DifferentialGeometry.Geometry.Metric.Family.flowG G.flow) t (G.flow.scalar t) x +
        2 * normSq0S (G.flow.metric t) x 2 (G.flow.ricci t x) :=
  (DifferentialGeometry.RicciFlow.scalar_hasDerivWithinAt_Ici G ht x).derivWithin
    (uniqueDiffWithinAt_Ici t)

theorem ClosedSlab.scalar_derivWithin_Ici_continuousOn
    (G : P.ClosedSlab a b) {c : ℝ} (hc : c < b) :
    ContinuousOn (fun p : ℝ × P.Carrier =>
      derivWithin (fun t => G.flow.scalar t p.2) (Ici p.1) p.1) (Icc a c ×ˢ univ) := by
  apply (G.scalar_evolution_rhs_continuousOn.mono
    (prod_mono (Icc_subset_Icc le_rfl hc.le) Subset.rfl)).congr
  intro p hp
  exact (DifferentialGeometry.RicciFlow.scalar_hasDerivWithinAt_Ici G
    ⟨hp.1.1, hp.1.2.trans_lt hc⟩ p.2).derivWithin (uniqueDiffWithinAt_Ici p.1)

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a b : ℝ}

theorem eventually_birth_scalar_derivative_bounds
    (G : P.ClosedSlab a b) (x : P.Carrier) {C : ℝ}
    (hQ : 0 < G.flow.scalar a x)
    (hgrad : (G.flow.metric a).inner x
      (gradientFun (G.flow.metric a) (G.flow.scalar a) x)
      (gradientFun (G.flow.metric a) (G.flow.scalar a) x) < C ^ 2 * G.flow.scalar a x ^ 3)
    (hJ : |Family.laplacianAt (DifferentialGeometry.Geometry.Metric.Family.flowG G.flow) a (G.flow.scalar a) x +
        2 * normSq0S (G.flow.metric a) x 2 (G.flow.ricci a x)| < C * G.flow.scalar a x ^ 2) :
    ∃ (c : ℝ) (hac : a < c), c < b ∧
      ∀ᶠ p : Icc a c × P.Carrier in 𝓝 (⟨a,le_rfl,hac.le⟩,x),
      0 < G.flow.scalar p.1.val p.2 ∧
      (G.flow.metric p.1.val).inner p.2
        (gradientFun (G.flow.metric p.1.val) (G.flow.scalar p.1.val) p.2)
        (gradientFun (G.flow.metric p.1.val) (G.flow.scalar p.1.val) p.2) <
          C ^ 2 * G.flow.scalar p.1.val p.2 ^ 3 ∧
      |derivWithin (fun t => G.flow.scalar t p.2) (Ici p.1.val) p.1.val| <
        C * G.flow.scalar p.1.val p.2 ^ 2 := by
  let c := (a+b)/2
  have hac : a < c := by dsimp only [c]; linarith [G.lt]
  have hcb : c < b := by dsimp only [c]; linarith [G.lt]
  refine ⟨c,hac,hcb,?_⟩
  have hmap : Continuous (fun p : Icc a c × P.Carrier => (p.1.val,p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hmaps : MapsTo (fun p : Icc a c × P.Carrier => (p.1.val,p.2)) univ (Icc a b ×ˢ univ) :=
    fun p _ => ⟨⟨p.1.property.1,p.1.property.2.trans hcb.le⟩,mem_univ _⟩
  have hscont : ContinuousOn (fun p : ℝ × P.Carrier => G.flow.scalar p.1 p.2)
      (Icc a b ×ˢ (univ : Set P.Carrier)) := G.equation.scalarCont
  have hsc : Continuous (fun p : Icc a c × P.Carrier => G.flow.scalar p.1.val p.2) :=
    hscont.comp_continuous (f := fun p : Icc a c × P.Carrier => (p.1.val,p.2)) hmap
      (fun p => hmaps (mem_univ p))
  have hgr : Continuous (fun p : Icc a c × P.Carrier =>
      (G.flow.metric p.1.val).inner p.2
        (gradientFun (G.flow.metric p.1.val) (G.flow.scalar p.1.val) p.2)
        (gradientFun (G.flow.metric p.1.val) (G.flow.scalar p.1.val) p.2)) :=
    G.scalar_gradient_norm_sq_continuousOn.comp_continuous
      (f := fun p : Icc a c × P.Carrier => (p.1.val,p.2)) hmap (fun p => hmaps (mem_univ p))
  have hder : Continuous (fun p : Icc a c × P.Carrier =>
      derivWithin (fun t => G.flow.scalar t p.2) (Ici p.1.val) p.1.val) :=
    (G.scalar_derivWithin_Ici_continuousOn hcb).comp_continuous
      (f := fun p : Icc a c × P.Carrier => (p.1.val,p.2)) hmap
      (fun p => ⟨p.1.property,mem_univ _⟩)
  have hd₀ : |derivWithin (fun t => G.flow.scalar t x) (Ici a) a| < C * G.flow.scalar a x ^ 2 := by
    rw [G.scalar_derivWithin_Ici_eq ⟨le_rfl,G.lt⟩ x]
    exact hJ
  filter_upwards [hsc.continuousAt.eventually (Ioi_mem_nhds hQ),
    hgr.continuousAt.eventually_lt (continuousAt_const.mul (hsc.continuousAt.pow 3)) hgrad,
    hder.continuousAt.abs.eventually_lt (continuousAt_const.mul (hsc.continuousAt.pow 2)) hd₀]
    with p hp hg hd
  exact ⟨hp,hg,hd⟩

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab
end

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem abs_scalarDifferential_le_at_birth_of_gradientBoundBefore
    {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)
    {Cgrad : ℝ≥0} {q : ℝ} (hq : 0 < q)
    (hgrad : G.GradientBoundBefore Cgrad q s)
    (y : P.Carrier) (hRy : q < G.flow.scalar a y) (v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y) :
    |RicciFlow.Evolution.Curvature.scalarDifferential G.flow a y v| ≤
      Cgrad * G.flow.scalar a y * Real.sqrt (G.flow.scalar a y) *
        Real.sqrt ((G.flow.metric a).inner y v v) := by
  obtain ⟨c, hac, hcs⟩ := exists_between G.lt
  let S := G.closedPrefix c hac hcs
  let N : ℝ → ℝ := fun u => (G.flow.metric u).inner y
    (gradientFun (G.flow.metric u) (G.flow.scalar u) y)
    (gradientFun (G.flow.metric u) (G.flow.scalar u) y)
  let R : ℝ → ℝ := fun u => G.flow.scalar u y
  have hRcont : ContinuousOn R (Icc a c) :=
    S.equation.scalarCont.comp (f := fun u : ℝ => (u, y))
      (continuousOn_id.prodMk continuousOn_const) (fun u hu => ⟨hu, mem_univ y⟩)
  have hNcont : ContinuousOn N (Icc a c) :=
    S.scalar_gradient_norm_sq_continuousOn.comp (f := fun u : ℝ => (u, y))
      (continuousOn_id.prodMk continuousOn_const) (fun u hu => ⟨hu, mem_univ y⟩)
  have hRci : ContinuousWithinAt R (Ici a) a :=
    (hRcont a ⟨le_rfl, hac.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨le_rfl, hac⟩)
  have hNci : ContinuousWithinAt N (Ici a) a :=
    (hNcont a ⟨le_rfl, hac.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨le_rfl, hac⟩)
  have hRright : ContinuousWithinAt R (Ioi a) a :=
    hRci.mono Ioi_subset_Ici_self
  have hf : ContinuousWithinAt (fun u : ℝ => N u -
      (Cgrad * R u * Real.sqrt (R u)) ^ 2) (Ioi a) a :=
    (hNci.mono Ioi_subset_Ici_self).sub
      (((continuousWithinAt_const.mul hRright).mul hRright.sqrt).pow 2)
  have hev : ∀ᶠ u in 𝓝[>] a, N u -
      (Cgrad * R u * Real.sqrt (R u)) ^ 2 ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT G.lt, hRright.eventually (lt_mem_nhds hRy)]
      with u hu hqu
    have hRu : 0 < R u := hq.trans hqu
    exact sub_nonpos.mpr (G.inner_gradientFun_scalar_le_sq_of_abs_scalarDifferential_le y
      (by positivity) (hgrad y u hu hqu))
  have hle := le_of_tendsto hf.tendsto hev
  have hRa : 0 < R a := hq.trans hRy
  exact G.abs_scalarDifferential_le_of_inner_gradientFun_le_sq y (by positivity)
    (sub_nonpos.mp hle) v

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
