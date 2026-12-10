module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
public import DifferentialGeometry.Geometry.Neck.NormalizedNeckDatum
public import DifferentialGeometry.Geometry.Neck.BufferedRotation
public import DifferentialGeometry.Geometry.Neck.Orientation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ShrinkingCylinderGauge
public import DifferentialGeometry.Geometry.Neck.StaticCap
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceScalar
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.TensorTimeJets
public import DifferentialGeometry.Geometry.Metric.Family.CoefficientExtension

@[expose] public section

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {δ : ℝ} {k : ℕ}
    {N N' : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ k} {r : ℝ}

theorem pullback_metric_smooth (B : IncomingBackwardNeck H i N r)
    (Φ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ ≃ₘ⟮DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel, DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel⟯ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) :
    ∀ p : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, ∀ t,
      ∃ U : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ), IsOpen U ∧ p ∈ U ∧
        U ⊆ (trivializationAt (EuclideanSpace ℝ (Fin 2) × ℝ)
          (TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) p).baseSet ∧
        ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧
        ∃ A : ℝ × DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → (EuclideanSpace ℝ (Fin 2) × ℝ) →
          (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ,
          (∀ v w, ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) 𝓘(ℝ) ∞
            (fun q => A q v w) (V ×ˢ U)) ∧
          ∀ s ∈ V ∩ Icc (-1 : ℝ) 0, ∀ x ∈ U, ∀ v w,
            A (s, x) v w = (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (B.metric s) Φ).inner x
              ((trivializationAt (EuclideanSpace ℝ (Fin 2) × ℝ)
                (TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) p).symmL ℝ x v)
              ((trivializationAt (EuclideanSpace ℝ (Fin 2) × ℝ)
                (TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) p).symmL ℝ x w) := by
  intro p t
  have hg := DifferentialGeometry.Geometry.Metric.Family.metricCLMSection_jointContMDiffOn_of_local_coefficients B.metric
    (Icc (-1 : ℝ) 0) B.metric_smooth
  have hg' := DifferentialGeometry.Geometry.Metric.Family.metricCLMSection_jointContMDiffOn_of_chartGram_on
    (fun t => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (B.metric t) Φ) (Icc (-1 : ℝ) 0)
    (DifferentialGeometry.Geometry.Metric.Family.chartGramMatrix_pullback_joint_contMDiffOn B.metric (Icc (-1 : ℝ) 0) hg
      (fun _ => Φ) (Φ.contMDiff.comp contMDiff_snd))
  obtain ⟨U, hU, hp, hUb, A, hA, heq⟩ :=
    Geometry.Metric.exists_local_metric_coefficient_extension
      (fun t => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (B.metric t) Φ)
      (by norm_num : (-1 : ℝ) < 0) hg' p
  exact ⟨U, hU, hp, hUb, univ, isOpen_univ, mem_univ t, A, hA,
    fun u hu x hx v w => heq u hu.2 x hx v w⟩

theorem pullback_metric_on_slab (B : IncomingBackwardNeck H i N r)
    (Φ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ ≃ₘ⟮DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel, DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel⟯ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
    (j : Fin H.eventCount) (hj : j.val ≤ i.val)
    (ha : H.time i.succ - r ^ 2 < H.time j.succ) (v : ℝ) (hv : v ∈ Ico (-1 : ℝ) 0)
    (htlo : H.time j.castSucc ≤ H.time i.succ + r ^ 2 * v)
    (hthi : H.time i.succ + r ^ 2 * v < H.time j.succ)
    (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) (V W : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel x) :
    (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (B.metric v) Φ).inner x V W = (r ^ 2)⁻¹ *
      ((H.event j).incoming.flow.metric (H.time i.succ + r ^ 2 * v)).inner
        (B.stageChart j hj ha (Φ x))
        (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((B.stageChart j hj ha) ∘ Φ) x V)
        (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((B.stageChart j hj ha) ∘ Φ) x W) := by
  have hmd : MDifferentiableAt DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (B.stageChart j hj ha) (Φ x) :=
    (B.stageChart_smooth j hj ha).contMDiff.mdifferentiableAt
      (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  have hmd' : MDifferentiableAt DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel Φ x :=
    Φ.contMDiff.mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  have hV := mfderiv_comp_apply x hmd hmd' V
  have hW := mfderiv_comp_apply x hmd hmd' W
  have hpb : (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (B.metric v) Φ).inner x V W =
      (B.metric v).inner (Φ x)
        (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel Φ x V)
        (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel Φ x W) := rfl
  exact hpb.trans ((B.metric_on_slab j hj ha v hv htlo hthi (Φ x)
    (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel Φ x V)
    (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel Φ x W)).trans
      (congrArg (fun z : ℝ => (r ^ 2)⁻¹ * z)
        (congrArg₂
          (fun a b : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (B.stageChart j hj ha (Φ x)) =>
            ((H.event j).incoming.flow.metric (H.time i.succ + r ^ 2 * v)).inner
              (B.stageChart j hj ha (Φ x)) a b) hV.symm hW.symm)))

def IncomingBackwardNeck.pullback (B : IncomingBackwardNeck H i N r)
    (Φ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ ≃ₘ⟮DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel, DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel⟯ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
    (hchart : ∀ x, N'.chart x = N.chart (Φ x))
    (hmetric : N'.normalizedMetric = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross N.normalizedMetric Φ)
    (hmodel : ∀ t : Iio (1 : ℝ), DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric t).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) Φ =
      (DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric t).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
    (htest : MapsTo Φ (DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ) (DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ)) :
    IncomingBackwardNeck H i N' r := by
  let : SigmaCompactSpace (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ).isOpen)
  let A : ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) ∞ 2 :=
    fun t => metricTensorField (B.metric t) -
    metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
      ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
  have hA (t : ℝ) (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) :
      Geometry.Metric.Convergence.pullbackTensor02FieldCross Φ (A t) x =
      metricTensorField (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (B.metric t) Φ) x -
        metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
          ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) x := by
    have hbg := congrArg (fun g : SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) =>
      metricTensorField g x) (hmodel ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩)
    rw [← hbg]
    ext v
    rw [Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply]
    rfl
  refine {
    radius_pos := B.radius_pos
    left_nonneg := B.left_nonneg
    stageChart := fun j hj ha => ⟨(B.stageChart j hj ha) ∘ Φ,
      (B.stageChart j hj ha).continuous.comp Φ.continuous⟩
    stageChart_smooth := ?_
    terminal_chart := fun ha x => (B.terminal_chart ha (Φ x)).trans (congrArg Subtype.val (hchart x)).symm
    crossing := fun j hj ha hn x => B.crossing j hj ha hn (Φ x)
    metric := fun t => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (B.metric t) Φ
    terminal_metric := (congrArg (fun g => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ)
      B.terminal_metric).trans hmetric.symm
    metric_on_slab := pullback_metric_on_slab B Φ
    timeDifferenceJet := fun b v => Geometry.Metric.Convergence.pullbackTensor02FieldCross Φ (B.timeDifferenceJet b v)
    timeDifferenceJet_eq := ?_
    parabolic_closeness := ?_
    metric_smooth := fun p t _ => pullback_metric_smooth B Φ p t }
  · intro j hj ha
    change IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ ((B.stageChart j hj ha) ∘ Φ)
    exact DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_diffeomorph_precomp
      (B.stageChart j hj ha) (B.stageChart_smooth j hj ha) Φ
  · intro b v x
    have hh := pullbackTensor02FieldCross_eq_iteratedDerivWithin Φ A
      (B.timeDifferenceJet b v) b (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0)) v.2
      (B.timeDifferenceJet_eq b v) x
    simp only [hA] at hh
    exact hh
  · obtain ⟨η, hη, hbound⟩ := B.parabolic_closeness
    refine ⟨η, hη, ?_⟩
    intro a b hab v x hx
    have hh := hbound a b hab v (Φ x) (htest hx)
    simp only [cylinderTensorCovDeriv_eq_tensor02CovDeriv] at hh ⊢
    change DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (Geometry.Metric.Convergence.pullbackTensor02FieldCross Φ (B.timeDifferenceJet b v))
      ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
      ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) x ≤ η
    rw [← hmodel ⟨v.1, v.2.2.trans_lt zero_lt_one⟩,
      Geometry.Metric.Convergence.tensor02CovDerivNormWith_pullbackTensor02FieldCross]
    exact hh

section PullbackProjections

variable (B : IncomingBackwardNeck H i N r)
    (Φ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ ≃ₘ⟮DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel, DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel⟯ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
    (hchart : ∀ x, N'.chart x = N.chart (Φ x))
    (hmetric : N'.normalizedMetric = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross N.normalizedMetric Φ)
    (hmodel : ∀ t : Iio (1 : ℝ), DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric t).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) Φ =
      (DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric t).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
    (htest : MapsTo Φ (DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ) (DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ))

@[simp] theorem IncomingBackwardNeck.pullback_stageChart
    (j : Fin H.eventCount) (hj : j.val ≤ i.val)
    (ha : H.time i.succ - r ^ 2 < H.time j.succ) (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) :
    (B.pullback Φ hchart hmetric hmodel htest).stageChart j hj ha x =
      B.stageChart j hj ha (Φ x) := rfl

@[simp] theorem IncomingBackwardNeck.pullback_metric (t : ℝ) :
    (B.pullback Φ hchart hmetric hmodel htest).metric t =
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (B.metric t) Φ := rfl

@[simp] theorem IncomingBackwardNeck.pullback_timeDifferenceJet
    (b : ℕ) (v : Icc (-1 : ℝ) 0) :
    (B.pullback Φ hchart hmetric hmodel htest).timeDifferenceJet b v =
      Geometry.Metric.Convergence.pullbackTensor02FieldCross Φ (B.timeDifferenceJet b v) := rfl

end PullbackProjections

open DifferentialGeometry.Geometry.Neck

def IncomingBackwardNeck.rotatedDatum (B : IncomingBackwardNeck H i N r)
    (e : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
    (he : DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) e spherePoint = N.sphereMark) (side : Bool) :
    IncomingBackwardNeck H i (N.rotatedDatum e he side).toNormalizedNeck r := by
  apply B.pullback (bufferedCylinderRotation δ e) (fun _ => rfl)
  · have hh := N.rotatedDatum_normalizedMetric e he side
    dsimp only at hh
    exact hh.trans (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric
      N.normalizedMetric (show StaticCap.neckBuffer δ ≃ₘ⟮StaticCap.NeckCylinderModel, StaticCap.NeckCylinderModel⟯ StaticCap.neckBuffer δ
        from bufferedCylinderRotation δ e)).symm
  · exact pullbackMetricCross_shrinkingCylinderMetric_bufferedCylinderRotation δ e
  · intro x hx
    rw [← image_bufferedCylinderRotation_neckClosedTest δ e]
    exact mem_image_of_mem _ hx

def IncomingBackwardNeck.oriented
    {x : (H.event i).incoming.terminalRegularOpen}
    (d : normalizedDatum (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (H.event i).terminal.metric x δ k)
    (B : IncomingBackwardNeck H i d.toNormalizedNeck r) :
    IncomingBackwardNeck H i
      (normalizedDatum.toNormalizedNeck (normalizedDatum.oriented (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) d)) r := by
  apply B.pullback (bufferedCylinderOrientation δ d.retainedSign d.retainedSign_sq)
    (fun _ => rfl)
  · exact d.oriented_normalizedMetric.trans
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric d.normalizedMetric
        (bufferedCylinderOrientation δ d.retainedSign d.retainedSign_sq)).symm
  · exact pullbackMetricCross_shrinkingCylinderMetric_bufferedCylinderOrientation
      δ d.retainedSign d.retainedSign_sq
  · intro x hx
    rw [← image_bufferedCylinderOrientation_neckClosedTest δ d.retainedSign d.retainedSign_sq]
    exact mem_image_of_mem _ hx

end DifferentialGeometry.RicciFlow.Surgery.Topology
