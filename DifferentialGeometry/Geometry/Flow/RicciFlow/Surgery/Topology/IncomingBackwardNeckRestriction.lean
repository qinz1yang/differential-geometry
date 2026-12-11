module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoffRemainingFields
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.OpenTensorRestriction
public import DifferentialGeometry.Geometry.Metric.Family.CoefficientExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData

@[expose] public section

noncomputable section


open Bundle Manifold Set
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {δ δ' : ℝ} {k : ℕ}
    {N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ k} {r : ℝ}

theorem restricted_timeDifferenceJet_eq (B : IncomingBackwardNeck H i N r)
    (h : δ ≤ δ') (b : ℕ) (v : Icc (-1 : ℝ) 0) (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ') :
    restrictOpenTensor02FieldOfSubset (DifferentialGeometry.Geometry.Neck.neckBuffer_le_of_le N.delta_pos h)
      (B.timeDifferenceJet b v) x =
      iteratedDerivWithin b (fun t =>
        metricTensorField ((B.metric t).restrictOpenOfSubset
          (DifferentialGeometry.Geometry.Neck.neckBuffer_le_of_le N.delta_pos h)) x -
        metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
          ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen
            (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ')) x) (Icc (-1 : ℝ) 0) v.1 := by
  let hle := DifferentialGeometry.Geometry.Neck.neckBuffer_le_of_le N.delta_pos h
  let A := fun t => metricTensorField (B.metric t) -
    metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
      ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
  have hA : (fun t => metricTensorField ((B.metric t).restrictOpenOfSubset hle) x -
      metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
        ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ')) x) =
      fun t => restrictOpenTensor02FieldOfSubset hle (A t) x := by
    funext t
    rw [restrictOpenTensor02FieldOfSubset_eq]
    rfl
  rw [restrictOpenTensor02FieldOfSubset_eq, hA,
    iteratedDerivWithin_restrictOpenTensor02FieldOfSubset hle A b x
      (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0)) v.2]
  exact B.timeDifferenceJet_eq b v (TopologicalSpace.Opens.inclusion hle x)

theorem restricted_parabolic_closeness (B : IncomingBackwardNeck H i N r)
    (h : δ ≤ δ') :
    ∃ η : ℝ, η < δ' ∧ ∀ a b : ℕ, a + 2*b ≤ k →
      ∀ v : Icc (-1 : ℝ) 0, ∀ x ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ',
      let g := (DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen
        (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ')
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g x (a + 2)
        (cylinderTensorCovDeriv g
          (restrictOpenTensor02FieldOfSubset (DifferentialGeometry.Geometry.Neck.neckBuffer_le_of_le N.delta_pos h)
            (B.timeDifferenceJet b v)) a x)) ≤ η := by
  obtain ⟨η, hη, hbound⟩ := B.parabolic_closeness
  refine ⟨η, hη.trans_le h, ?_⟩
  intro a b hab v x hx
  let hle := DifferentialGeometry.Geometry.Neck.neckBuffer_le_of_le N.delta_pos h
  let : SigmaCompactSpace (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ).isOpen)
  have hx' : TopologicalSpace.Opens.inclusion hle x ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ := by
    have hinv : δ'⁻¹ ≤ δ⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le N.delta_pos h
    exact ⟨(neg_le_neg hinv).trans hx.1, hx.2.trans hinv⟩
  let g := (DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen
    (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
  let A := B.timeDifferenceJet b v
  have hh : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a A g g
      (TopologicalSpace.Opens.inclusion hle x) ≤ η := by
    have hh := hbound a b hab v (TopologicalSpace.Opens.inclusion hle x) hx'
    simpa only [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith, A, g,
      cylinderTensorCovDeriv_eq_tensor02CovDeriv] using hh
  have hnorm : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (restrictOpenTensor02FieldOfSubset hle A)
      (g.restrictOpenOfSubset hle) (g.restrictOpenOfSubset hle) x =
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a A g g (TopologicalSpace.Opens.inclusion hle x) := by
    apply tensor02CovDerivNormWith_restrictOpenOfSubset hle
  have hrestricted := hnorm.le.trans hh
  simpa only [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith, A, g, SmoothRiemannianMetric.restrictOpen_flat,
    cylinderTensorCovDeriv_eq_tensor02CovDeriv] using hrestricted

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

def IncomingBackwardNeck.monoDelta (B : IncomingBackwardNeck H i N r)
    (h : δ ≤ δ') (h' : δ' < 1) : IncomingBackwardNeck H i (N.monoDelta h h') r := by
  let hle := DifferentialGeometry.Geometry.Neck.neckBuffer_le_of_le N.delta_pos h
  let incl := TopologicalSpace.Opens.inclusion hle
  have hincl : IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ incl :=
    Geometry.Neck.isSmoothEmbedding_opens_inclusion hle
  refine {
    radius_pos := B.radius_pos
    left_nonneg := B.left_nonneg
    stageChart := fun j hj ha => ⟨(B.stageChart j hj ha) ∘ incl,
      (B.stageChart j hj ha).continuous.comp hincl.contMDiff.continuous⟩
    stageChart_smooth := by
      intro j hj ha
      change IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
        ((B.stageChart j hj ha) ∘ incl)
      exact IsSmoothEmbedding.comp (B.stageChart_smooth j hj ha) hincl (by decide)
    terminal_chart := fun ha x => B.terminal_chart ha (incl x)
    crossing := fun j hj ha hn x => B.crossing j hj ha hn (incl x)
    metric := fun t => (B.metric t).restrictOpenOfSubset hle
    terminal_metric := congrArg (fun g => g.restrictOpenOfSubset hle) B.terminal_metric
    metric_on_slab := ?_
    timeDifferenceJet := fun b v => restrictOpenTensor02FieldOfSubset hle (B.timeDifferenceJet b v)
    timeDifferenceJet_eq := restricted_timeDifferenceJet_eq B h
    parabolic_closeness := restricted_parabolic_closeness B h
    metric_smooth := ?_ }
  · intro j hj ha v hv htlo hthi x V W
    rw [SmoothRiemannianMetric.restrictSubset_inner,
      B.metric_on_slab j hj ha v hv htlo hthi (incl x) V W]
    have hmd := (B.stageChart_smooth j hj ha).contMDiff.mdifferentiableAt
      (by decide : (∞ : WithTop ℕ∞) ≠ 0) (x := incl x)
    have hmd' := hincl.contMDiff.mdifferentiableAt
      (by decide : (∞ : WithTop ℕ∞) ≠ 0) (x := x)
    change _ = _ * ((H.event j).incoming.flow.metric _).inner _
      (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((B.stageChart j hj ha) ∘ incl) x V)
      (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((B.stageChart j hj ha) ∘ incl) x W)
    rw [mfderiv_comp_apply x hmd hmd' V, mfderiv_comp_apply x hmd hmd' W]
    rw [show mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel incl x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) from
        mfderiv_opens_incl (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) hle x]
    rfl
  · intro p t ht
    have hg := DifferentialGeometry.Geometry.Metric.Family.metricCLMSection_jointContMDiffOn_of_local_coefficients B.metric
      (Icc (-1 : ℝ) 0) B.metric_smooth
    have hg' := DifferentialGeometry.Geometry.Metric.Family.metricCLMSection_jointContMDiffOn_restrictOpenOfSubset hle B.metric
      (Icc (-1 : ℝ) 0) hg
    obtain ⟨U, hU, hp, hUb, A, hA, heq⟩ :=
      Geometry.Metric.exists_local_metric_coefficient_extension
        (fun t => (B.metric t).restrictOpenOfSubset hle)
        (by norm_num : (-1 : ℝ) < 0) hg' p
    exact ⟨U, hU, hp, hUb, univ, isOpen_univ, mem_univ t, A, hA,
      fun u hu x hx v w => heq u hu.2 x hx v w⟩

@[simp] theorem IncomingBackwardNeck.monoDelta_stageChart
    (B : IncomingBackwardNeck H i N r) (h : δ ≤ δ') (h' : δ' < 1)
    (j : Fin H.eventCount) (hj : j.val ≤ i.val)
    (ha : H.time i.succ - r ^ 2 < H.time j.succ) (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ') :
    (B.monoDelta h h').stageChart j hj ha x = B.stageChart j hj ha
      (TopologicalSpace.Opens.inclusion (DifferentialGeometry.Geometry.Neck.neckBuffer_le_of_le N.delta_pos h) x) := rfl

@[simp] theorem IncomingBackwardNeck.monoDelta_metric
    (B : IncomingBackwardNeck H i N r) (h : δ ≤ δ') (h' : δ' < 1) (t : ℝ) :
    (B.monoDelta h h').metric t =
      (B.metric t).restrictOpenOfSubset (DifferentialGeometry.Geometry.Neck.neckBuffer_le_of_le N.delta_pos h) := rfl

@[simp] theorem IncomingBackwardNeck.monoDelta_timeDifferenceJet
    (B : IncomingBackwardNeck H i N r) (h : δ ≤ δ') (h' : δ' < 1)
    (b : ℕ) (v : Icc (-1 : ℝ) 0) :
    (B.monoDelta h h').timeDifferenceJet b v =
      restrictOpenTensor02FieldOfSubset (DifferentialGeometry.Geometry.Neck.neckBuffer_le_of_le N.delta_pos h)
        (B.timeDifferenceJet b v) := rfl

variable {j : ℕ}

def IncomingBackwardNeck.lowerOrder (B : IncomingBackwardNeck H i N r) (hjk : j ≤ k) :
    IncomingBackwardNeck H i (N.lowerOrder hjk) r where
  radius_pos := B.radius_pos
  left_nonneg := B.left_nonneg
  stageChart := B.stageChart
  stageChart_smooth := B.stageChart_smooth
  terminal_chart := B.terminal_chart
  crossing := B.crossing
  metric := B.metric
  terminal_metric := B.terminal_metric
  metric_on_slab := B.metric_on_slab
  timeDifferenceJet := B.timeDifferenceJet
  timeDifferenceJet_eq := B.timeDifferenceJet_eq
  parabolic_closeness := by
    obtain ⟨η, hη, hbound⟩ := B.parabolic_closeness
    exact ⟨η, hη, fun a b hab => hbound a b (hab.trans hjk)⟩
  metric_smooth := B.metric_smooth

@[simp] theorem IncomingBackwardNeck.lowerOrder_stageChart
    (B : IncomingBackwardNeck H i N r) (hjk : j ≤ k)
    (l : Fin H.eventCount) (hl : l.val ≤ i.val)
    (ha : H.time i.succ - r ^ 2 < H.time l.succ) :
    (B.lowerOrder hjk).stageChart l hl ha = B.stageChart l hl ha := rfl

@[simp] theorem IncomingBackwardNeck.lowerOrder_metric
    (B : IncomingBackwardNeck H i N r) (hjk : j ≤ k) (t : ℝ) :
    (B.lowerOrder hjk).metric t = B.metric t := rfl

@[simp] theorem IncomingBackwardNeck.lowerOrder_timeDifferenceJet
    (B : IncomingBackwardNeck H i N r) (hjk : j ≤ k) (b : ℕ) (v : Icc (-1 : ℝ) 0) :
    (B.lowerOrder hjk).timeDifferenceJet b v = B.timeDifferenceJet b v := rfl

end DifferentialGeometry.RicciFlow.Surgery.Topology
