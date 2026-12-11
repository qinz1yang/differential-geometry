module

public import DifferentialGeometry.Geometry.Curvature.ScalarLaplacianRicciTerms
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabStartSliceBounds
public import DifferentialGeometry.Analysis.Calculus.DerivRight
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.NormRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.CurvatureDerivativeNormIdentity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingScalar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalScalarCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalTimeExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Curvature.Regularity
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.OrderClosed

public section

section RetainedCrossingJetsMerge

set_option autoImplicit false

noncomputable section

open Set Filter Manifold TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem TerminalLimitMetric.tendsto_curvDerivNormSq (L : G.TerminalLimitMetric) (k : ℕ)
    (x : G.terminalRegularOpen) :
    Tendsto (fun t => curvDerivNormSq k (G.flow.metric t) x.val) (𝓝[<] s)
      (𝓝 (curvDerivNormSq k L.metric x)) := by
  have hgram := DifferentialGeometry.Geometry.Metric.Family.chartGramMatrix_joint_contMDiffOn L.extendedMetric (Icc a s)
    (L.extendedMetric_jointContMDiffOn le_rfl G.lt)
  have h := DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_jointContMDiffOn L.extendedMetric
    (fun t z => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field
      (RicciFlow.solutionOfMetric L.extendedMetric) t k z)
    hgram (fun x₀ K _ ht => RicciFlow.nablaKRmChartJoint L.extendedMetric x₀ (hgram x₀) k K ht)
  have hc : ContinuousOn (fun z : ℝ × G.terminalRegularOpen =>
      curvDerivNormSq k (L.extendedMetric z.1) z.2) (Icc a s ×ˢ univ) :=
    h.continuousOn.congr fun z _ =>
      DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.curvNormSq_eq (RicciFlow.solutionOfMetric L.extendedMetric) k z.1 z.2
  have hpath : ContinuousWithinAt (fun t : ℝ => (t, x)) (Icc a s) s :=
    (continuous_id.prodMk continuous_const).continuousWithinAt
  have hlim : Tendsto (fun t => curvDerivNormSq k (L.extendedMetric t) x) (𝓝[<] s)
      (𝓝 (curvDerivNormSq k (L.extendedMetric s) x)) :=
    (ContinuousWithinAt.comp (f := fun t : ℝ => (t, x)) (hc (s, x) ⟨⟨G.lt.le, le_rfl⟩,
      mem_univ x⟩) hpath fun t ht => ⟨ht, mem_univ x⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsLT G.lt) Ioo_subset_Icc_self)
  rw [L.extendedMetric_terminal] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < s)
  rw [L.extendedMetric_before ht, curvDerivNormSq_restrictOpen]

theorem TerminalLimitMetric.tendsto_scalar (L : G.TerminalLimitMetric)
    (x : G.terminalRegularOpen) :
    Tendsto (fun t => G.flow.scalar t x.val) (𝓝[<] s) (𝓝 (metricScalarAt L.metric x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [L.eventually_scalar_close_on_compact isCompact_singleton hε] with t ht
  rw [Real.dist_eq]
  exact ht x rfl

theorem TerminalLimitMetric.curvDerivNormSq_le_of_eventually (L : G.TerminalLimitMetric)
    {K q : ℝ} {k : ℕ} (x : G.terminalRegularOpen) (hx : q < metricScalarAt L.metric x)
    (hold : ∀ᶠ t in 𝓝[<] s, q < G.flow.scalar t x.val →
      curvDerivNormSq k (G.flow.metric t) x.val ≤ K * G.flow.scalar t x.val ^ (k + 2)) :
    curvDerivNormSq k L.metric x ≤ K * metricScalarAt L.metric x ^ (k + 2) := by
  have hR := L.tendsto_scalar x
  refine le_of_tendsto_of_tendsto (L.tendsto_curvDerivNormSq k x)
    ((hR.pow (k + 2)).const_mul K) ?_
  filter_upwards [hold, hR.eventually (lt_mem_nhds hx)] with t ht hq
  exact ht hq

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab

namespace DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)

theorem RegularCrossing.curvDerivNormSq_eq
    {p : E.incoming.terminalRegularOpen} {q : Q.Carrier}
    (h : E.RegularCrossing p.val q) (k : ℕ) :
    curvDerivNormSq k E.terminal.metric p = curvDerivNormSq k E.outputMetric q := by
  obtain ⟨F, _, hp, heq, _, _, hmetric⟩ := h.exists_survivor_partialDiffeomorph E
  let U : Opens E.incoming.terminalRegularOpen := ⟨F.source, F.open_source⟩
  let V : Opens Q.Carrier :=
    ⟨(F : E.incoming.terminalRegularOpen → Q.Carrier) ''
      (U : Set E.incoming.terminalRegularOpen),
      DifferentialGeometry.image_opens_isOpen F Subset.rfl⟩
  let e : U ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ V :=
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo F Subset.rfl
  have hiso : ∀ (x : U) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
      (E.terminal.metric.restrictOpen U).inner x v w =
        1 * (E.outputMetric.restrictOpen V).inner (e x)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e x w) := by
    intro x v w
    rw [one_mul, SmoothRiemannianMetric.restrictOpen_inner,
      SmoothRiemannianMetric.restrictOpen_inner]
    have hd := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo
      F (show (U : Set E.incoming.terminalRegularOpen) ⊆ F.source from Subset.rfl) x
    change _ = E.outputMetric.inner (F x.val) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e x v)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e x w)
    rw [hd v, hd w]
    exact (hmetric x.val x.property v w).symm
  have hk := curvDerivNormSq_eq_of_scaled_local_isometry _ _ e e.isLocalDiffeomorph one_pos
    hiso k ⟨p, hp⟩
  rw [one_pow, one_mul, curvDerivNormSq_restrictOpen, curvDerivNormSq_restrictOpen] at hk
  change curvDerivNormSq k E.outputMetric (F p) = curvDerivNormSq k E.terminal.metric p at hk
  rw [← heq, hk]

theorem curvDerivNormSq_output_le_of_regularCrossing {K q : ℝ} {k : ℕ}
    {p : E.incoming.terminalRegularOpen} {y : Q.Carrier} (h : E.RegularCrossing p.val y)
    (hy : q < metricScalarAt E.outputMetric y)
    (hold : ∀ᶠ t in 𝓝[<] s, q < E.incoming.flow.scalar t p.val →
      curvDerivNormSq k (E.incoming.flow.metric t) p.val ≤
        K * E.incoming.flow.scalar t p.val ^ (k + 2)) :
    curvDerivNormSq k E.outputMetric y ≤ K * metricScalarAt E.outputMetric y ^ (k + 2) := by
  rw [← h.curvDerivNormSq_eq E k, ← h.scalar_eq E] at *
  exact E.terminal.curvDerivNormSq_le_of_eventually p hy hold

theorem curvDerivNormSq_le_at_slab_start_of_regularCrossing {s' K q : ℝ} {k : ℕ}
    (G : Q.IncomingSlab s s') (hG : G.flow.metric s = E.outputMetric)
    {p : E.incoming.terminalRegularOpen} {y : Q.Carrier} (h : E.RegularCrossing p.val y)
    (hy : q < G.flow.scalar s y)
    (hold : ∀ᶠ t in 𝓝[<] s, q < E.incoming.flow.scalar t p.val →
      curvDerivNormSq k (E.incoming.flow.metric t) p.val ≤
        K * E.incoming.flow.scalar t p.val ^ (k + 2)) :
    curvDerivNormSq k (G.flow.metric s) y ≤ K * G.flow.scalar s y ^ (k + 2) := by
  change q < metricScalarAt (G.flow.metric s) y at hy
  change _ ≤ K * metricScalarAt (G.flow.metric s) y ^ (k + 2)
  rw [hG] at hy ⊢
  exact E.curvDerivNormSq_output_le_of_regularCrossing h hy hold

end DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent

end

end RetainedCrossingJetsMerge

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

theorem hasDerivAt_scalar_scalarEvolutionRate {t : ℝ} (ht : t ∈ Ioo a s) (y : P.Carrier) :
    HasDerivAt (fun v => G.flow.scalar v y) (scalarEvolutionRate (G.flow.metric t) y) t := by
  have h := RicciFlow.scalar_curvature_evolution G.flow G.equation ⟨t, ht⟩ y
  have hnhds : (Analysis.TimeInterval.RealTimeInterval.closedOpen a s G.lt).carrier ∈ 𝓝 t :=
    mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Ico_self
  refine (h.hasDerivAt hnhds).congr_deriv ?_
  rw [scalarEvolutionRate_def]
  simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt
    ]
  rfl

theorem derivWithin_Ici_scalar_at_start_eq_scalarEvolutionRate (y : P.Carrier) :
    derivWithin (fun v => G.flow.scalar v y) (Ici a) a =
      scalarEvolutionRate (G.flow.metric a) y := by
  have hcontIco : ContinuousWithinAt (fun t => G.flow.scalar t y) (Ico a s) a := by
    have hjoint : ContinuousWithinAt (fun q : ℝ × P.Carrier => G.flow.scalar q.1 q.2)
        (Ico a s ×ˢ (univ : Set P.Carrier)) (a, y) :=
      G.equation.scalarCont.continuousWithinAt ⟨⟨le_rfl, G.lt⟩, mem_univ y⟩
    have hpath : ContinuousWithinAt (fun t : ℝ => (t, y)) (Ico a s) a :=
      (continuous_id.prodMk continuous_const).continuousWithinAt
    exact hjoint.comp (f := fun t : ℝ => (t, y)) hpath (fun t ht => ⟨ht, mem_univ y⟩)
  have hcont : ContinuousWithinAt (fun t => G.flow.scalar t y) (Ioo a s) a :=
    hcontIco.mono Ioo_subset_Ico_self
  have hgIco : ContinuousWithinAt (fun t => scalarEvolutionRate (G.flow.metric t) y)
      (Ico a s) a :=
    continuousWithinAt_scalarEvolutionRate_of_chartGramFamilySmoothWithinOn
      G.flow.metric y (G.chartGramFamilySmoothWithinOn_Ico y) ⟨le_rfl, G.lt⟩
  have hg : ContinuousWithinAt (fun t => scalarEvolutionRate (G.flow.metric t) y)
      (Ioo a s) a :=
    hgIco.mono Ioo_subset_Ico_self
  exact DifferentialGeometry.Analysis.derivWithin_Ici_eq_of_tendsto_deriv G.lt
    (fun t ht => G.hasDerivAt_scalar_scalarEvolutionRate ht y) hcont hg

theorem TerminalLimitMetric.abs_scalarEvolutionRate_le (L : G.TerminalLimitMetric) {C : ℝ≥0}
    {q : ℝ} (hder : G.DerivativeBoundBefore C q s) (x : G.terminalRegularOpen)
    (hx : q < metricScalarAt L.metric x) :
    |scalarEvolutionRate L.metric x| ≤ C * metricScalarAt L.metric x ^ 2 := by
  have hG : DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.chartGramFamilySmoothWithinOn (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) L.extendedMetric x (Icc a s) :=
    DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.chartGramFamilySmoothWithinOn_of_contMDiffOn L.extendedMetric x fun i j =>
      DifferentialGeometry.Geometry.Metric.Family.chartGramMatrix_joint_contMDiffOn L.extendedMetric (Icc a s)
        (L.extendedMetric_jointContMDiffOn le_rfl G.lt) x i j
  have hlim : Tendsto (fun t => scalarEvolutionRate (L.extendedMetric t) x) (𝓝[<] s)
      (𝓝 (scalarEvolutionRate L.metric x)) := by
    have h := continuousWithinAt_scalarEvolutionRate_of_chartGramFamilySmoothWithinOn
      L.extendedMetric x hG ⟨G.lt.le, le_rfl⟩
    have h2 : Tendsto (fun t => scalarEvolutionRate (L.extendedMetric t) x) (𝓝[<] s)
        (𝓝 (scalarEvolutionRate (L.extendedMetric s) x)) :=
      h.mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsLT G.lt) Ioo_subset_Icc_self)
    rwa [L.extendedMetric_terminal] at h2
  have hR := L.tendsto_scalar x
  refine le_of_tendsto_of_tendsto hlim.abs ((hR.pow 2).const_mul (C : ℝ)) ?_
  filter_upwards [Ioo_mem_nhdsLT G.lt, hR.eventually (lt_mem_nhds hx)] with t ht hq
  rw [L.extendedMetric_before ht.2, scalarEvolutionRate_restrictOpen,
    ← ((G.hasDerivAt_scalar_scalarEvolutionRate ht x.val).hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_Iic t))]
  exact hder x.val t ht hq

end Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab

namespace RicciFlow.EventData.MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)

theorem RegularCrossing.scalarEvolutionRate_eq {p : E.incoming.terminalRegularOpen}
    {y : Q.Carrier} (h : E.RegularCrossing p.val y) :
    scalarEvolutionRate E.terminal.metric p = scalarEvolutionRate E.outputMetric y := by
  obtain ⟨F, _, hp, heq, _, _, hmetric⟩ := h.exists_survivor_partialDiffeomorph E
  let U : Opens E.incoming.terminalRegularOpen := ⟨F.source, F.open_source⟩
  let V : Opens Q.Carrier :=
    ⟨(F : E.incoming.terminalRegularOpen → Q.Carrier) ''
      (U : Set E.incoming.terminalRegularOpen),
      DifferentialGeometry.image_opens_isOpen F Subset.rfl⟩
  let e : U ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ V :=
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo F Subset.rfl
  have hiso : ∀ (x : U) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
      (E.terminal.metric.restrictOpen U).inner x v w =
        (E.outputMetric.restrictOpen V).inner (e x)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e x w) := by
    intro x v w
    change E.terminal.metric.inner x.val v w =
      E.outputMetric.inner (F x.val) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e x v)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e x w)
    have hd := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo
      F (show (U : Set E.incoming.terminalRegularOpen) ⊆ F.source from Subset.rfl) x
    rw [hd v, hd w]
    exact (hmetric x.val x.property v w).symm
  have hk := scalarEvolutionRate_eq_of_local_isometry _ _ e e.isLocalDiffeomorph hiso ⟨p, hp⟩
  rw [scalarEvolutionRate_restrictOpen, scalarEvolutionRate_restrictOpen] at hk
  change scalarEvolutionRate E.terminal.metric p = scalarEvolutionRate E.outputMetric (F p) at hk
  rw [hk, heq]

theorem abs_derivWithin_Ici_scalar_le_at_slab_start_of_regularCrossing {s' : ℝ} {C : ℝ≥0}
    {q : ℝ} (G : Q.IncomingSlab s s') (hG : G.flow.metric s = E.outputMetric)
    {p : E.incoming.terminalRegularOpen} {y : Q.Carrier} (h : E.RegularCrossing p.val y)
    (hder : E.incoming.DerivativeBoundBefore C q s) (hy : q < G.flow.scalar s y) :
    |derivWithin (fun v => G.flow.scalar v y) (Ici s) s| ≤ C * G.flow.scalar s y ^ 2 := by
  have hR : G.flow.scalar s y = metricScalarAt E.terminal.metric p := by
    change metricScalarAt (G.flow.metric s) y = _
    rw [hG, h.scalar_eq E]
  rw [G.derivWithin_Ici_scalar_at_start_eq_scalarEvolutionRate y, hG,
    ← h.scalarEvolutionRate_eq E, hR]
  exact DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.abs_scalarEvolutionRate_le
    E.incoming E.terminal hder p (hR ▸ hy)

end RicciFlow.EventData.MetricCutCapEvent

end DifferentialGeometry
