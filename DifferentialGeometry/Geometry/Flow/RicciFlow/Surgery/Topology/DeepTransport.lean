module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StrongWindowDeep
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingBackwardNeckIsometries
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingBackwardNeckRestriction
public import DifferentialGeometry.Geometry.Neck.BufferedRotation
public import DifferentialGeometry.Geometry.Neck.Orientation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

section Pullback

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {δ : ℝ} {k : ℕ}
    {N N' : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ k} {r θ : ℝ}

theorem deep_pullback_metric_smooth (D : IncomingBackwardNeckDeep H i N r θ)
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
          ∀ s ∈ V ∩ Icc (-θ) 0, ∀ x ∈ U, ∀ v w,
            A (s, x) v w = (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (D.metric s) Φ).inner x
              ((trivializationAt (EuclideanSpace ℝ (Fin 2) × ℝ)
                (TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) p).symmL ℝ x v)
              ((trivializationAt (EuclideanSpace ℝ (Fin 2) × ℝ)
                (TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) p).symmL ℝ x w) := by
  intro p t
  have hθ : -θ < (0 : ℝ) := by linarith [D.one_le_depth]
  have hg' := DifferentialGeometry.Geometry.Metric.Family.metricCLMSection_jointContMDiffOn_of_chartGram_on
    (fun t => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (D.metric t) Φ) (Icc (-θ) 0)
    (DifferentialGeometry.Geometry.Metric.Family.chartGramMatrix_pullback_joint_contMDiffOn D.metric (Icc (-θ) 0)
      (DifferentialGeometry.Geometry.Metric.Family.metricCLMSection_jointContMDiffOn_of_local_coefficients D.metric
        (Icc (-θ) 0) D.deep_metric_smooth)
      (fun _ => Φ) (Φ.contMDiff.comp contMDiff_snd))
  obtain ⟨U, hU, hp, hUb, A, hA, heq⟩ :=
    Geometry.Metric.exists_local_metric_coefficient_extension
      (fun t => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (D.metric t) Φ) hθ hg' p
  exact ⟨U, hU, hp, hUb, univ, isOpen_univ, mem_univ t, A, hA,
    fun u hu x hx v w => heq u hu.2 x hx v w⟩

theorem deep_pullback_metric_on_slab (D : IncomingBackwardNeckDeep H i N r θ)
    (Φ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ ≃ₘ⟮DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel, DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel⟯ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
    (j : Fin H.eventCount) (hj : j.val ≤ i.val)
    (ha : H.time i.succ - θ * r ^ 2 < H.time j.succ) (v : ℝ) (hv : v ∈ Ico (-θ) 0)
    (htlo : H.time j.castSucc ≤ H.time i.succ + r ^ 2 * v)
    (hthi : H.time i.succ + r ^ 2 * v < H.time j.succ)
    (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) (V W : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel x) :
    (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (D.metric v) Φ).inner x V W = (r ^ 2)⁻¹ *
      ((H.event j).incoming.flow.metric (H.time i.succ + r ^ 2 * v)).inner
        (D.deepChart j hj ha (Φ x))
        (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((D.deepChart j hj ha) ∘ Φ) x V)
        (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((D.deepChart j hj ha) ∘ Φ) x W) := by
  have hmd : MDifferentiableAt DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (D.deepChart j hj ha) (Φ x) :=
    (D.deepChart_smooth j hj ha).contMDiff.mdifferentiableAt
      (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  have hmd' : MDifferentiableAt DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel Φ x :=
    Φ.contMDiff.mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  have hV := mfderiv_comp_apply x hmd hmd' V
  have hW := mfderiv_comp_apply x hmd hmd' W
  exact (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner (D.metric v) Φ x V W).trans
    ((D.deep_metric_on_slab j hj ha v hv htlo hthi (Φ x)
      (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel Φ x V)
      (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel Φ x W)).trans
      (congrArg₂ (fun V' W' => (r ^ 2)⁻¹ *
        ((H.event j).incoming.flow.metric (H.time i.succ + r ^ 2 * v)).inner
          (D.deepChart j hj ha (Φ x)) V' W') hV.symm hW.symm))

def IncomingBackwardNeckDeep.pullback (D : IncomingBackwardNeckDeep H i N r θ)
    (Φ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ ≃ₘ⟮DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel, DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel⟯ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
    (hchart : ∀ x, N'.chart x = N.chart (Φ x))
    (hmetric : N'.normalizedMetric = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross N.normalizedMetric Φ)
    (hmodel : ∀ t : Iio (1 : ℝ), DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric t).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) Φ =
      (DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric t).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
    (htest : MapsTo Φ (DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ) (DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ)) :
    IncomingBackwardNeckDeep H i N' r θ := by
  let : SigmaCompactSpace (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ).isOpen)
  have hθ : -θ < (0 : ℝ) := by linarith [D.one_le_depth]
  let A : ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) ∞ 2 :=
    fun t => metricTensorField (D.metric t) -
    metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
      ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
  have hA (t : ℝ) (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) :
      Geometry.Metric.Convergence.pullbackTensor02FieldCross Φ (A t) x =
      metricTensorField (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (D.metric t) Φ) x -
        metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
          ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen
            (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) x := by
    have hbg := congrArg (fun g : SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) =>
      metricTensorField g x) (hmodel ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩)
    rw [← hbg]
    ext v
    rw [Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply]
    rfl
  refine {
    toIncomingBackwardNeck := D.toIncomingBackwardNeck.pullback Φ hchart hmetric hmodel htest
    one_le_depth := D.one_le_depth
    deep_left_nonneg := D.deep_left_nonneg
    deepChart := fun j hj ha => ⟨(D.deepChart j hj ha) ∘ Φ,
      (D.deepChart j hj ha).continuous.comp Φ.continuous⟩
    deepChart_smooth := ?_
    deepChart_eq := ?_
    deep_crossing := fun j hj ha hn x => D.deep_crossing j hj ha hn (Φ x)
    deep_metric_on_slab := deep_pullback_metric_on_slab D Φ
    deepJet := fun b v => Geometry.Metric.Convergence.pullbackTensor02FieldCross Φ (D.deepJet b v)
    deepJet_eq := ?_
    deep_closeness := ?_
    deep_metric_smooth := fun p t _ => deep_pullback_metric_smooth D Φ p t }
  · intro j hj ha
    change IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ ((D.deepChart j hj ha) ∘ Φ)
    exact DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_diffeomorph_precomp
      (D.deepChart j hj ha) (D.deepChart_smooth j hj ha) Φ
  · intro j hj ha ha'
    ext x
    change D.deepChart j hj ha' (Φ x) = D.stageChart j hj ha (Φ x)
    rw [D.deepChart_eq j hj ha ha']
  · intro b v x
    have hh := pullbackTensor02FieldCross_eq_iteratedDerivWithin Φ A
      (D.deepJet b v) b (uniqueDiffOn_Icc hθ) v.2 (D.deepJet_eq b v) x
    simp only [hA] at hh
    exact hh
  · obtain ⟨η, hη, hbound⟩ := D.deep_closeness
    refine ⟨η, hη, ?_⟩
    intro a b hab v x hx
    have hh := hbound a b hab v (Φ x) (htest hx)
    simp only [cylinderTensorCovDeriv_eq_tensor02CovDeriv] at hh ⊢
    change DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (Geometry.Metric.Convergence.pullbackTensor02FieldCross Φ (D.deepJet b v))
      ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
      ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen
        (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) x ≤ η
    rw [← hmodel ⟨v.1, v.2.2.trans_lt zero_lt_one⟩,
      Geometry.Metric.Convergence.tensor02CovDerivNormWith_pullbackTensor02FieldCross]
    exact hh

open DifferentialGeometry.Geometry.Neck

def IncomingBackwardNeckDeep.rotatedDatum
    (D : IncomingBackwardNeckDeep H i N r θ)
    (e : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
    (he : DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) e spherePoint = N.sphereMark) (side : Bool) :
    IncomingBackwardNeckDeep H i (N.rotatedDatum e he side).toNormalizedNeck r θ := by
  apply D.pullback (bufferedCylinderRotation δ e) (fun _ => rfl)
  · have hh := N.rotatedDatum_normalizedMetric e he side
    dsimp only at hh
    exact hh.trans (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric
      N.normalizedMetric (show StaticCap.neckBuffer δ ≃ₘ⟮StaticCap.NeckCylinderModel, StaticCap.NeckCylinderModel⟯ StaticCap.neckBuffer δ
        from bufferedCylinderRotation δ e)).symm
  · exact pullbackMetricCross_shrinkingCylinderMetric_bufferedCylinderRotation δ e
  · intro x hx
    rw [← image_bufferedCylinderRotation_neckClosedTest δ e]
    exact mem_image_of_mem _ hx

def IncomingBackwardNeckDeep.oriented
    {x : (H.event i).incoming.terminalRegularOpen}
    (d : normalizedDatum (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (H.event i).terminal.metric x δ k)
    (D : IncomingBackwardNeckDeep H i d.toNormalizedNeck r θ) :
    IncomingBackwardNeckDeep H i
      (normalizedDatum.toNormalizedNeck (normalizedDatum.oriented (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) d)) r θ := by
  apply D.pullback (bufferedCylinderOrientation δ d.retainedSign d.retainedSign_sq)
    (fun _ => rfl)
  · exact d.oriented_normalizedMetric.trans
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric d.normalizedMetric
        (bufferedCylinderOrientation δ d.retainedSign d.retainedSign_sq)).symm
  · exact pullbackMetricCross_shrinkingCylinderMetric_bufferedCylinderOrientation
      δ d.retainedSign d.retainedSign_sq
  · intro x hx
    rw [← image_bufferedCylinderOrientation_neckClosedTest δ d.retainedSign d.retainedSign_sq]
    exact mem_image_of_mem _ hx

end Pullback

section Restriction

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {δ δ' : ℝ} {k : ℕ}
    {N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ k} {r θ : ℝ}

theorem deep_restricted_jet_eq (D : IncomingBackwardNeckDeep H i N r θ)
    (h : δ ≤ δ') (b : ℕ) (v : Icc (-θ) 0) (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ') :
    restrictOpenTensor02FieldOfSubset (DifferentialGeometry.Geometry.Neck.neckBuffer_le_of_le N.delta_pos h)
      (D.deepJet b v) x =
      iteratedDerivWithin b (fun t =>
        metricTensorField ((D.metric t).restrictOpenOfSubset
          (DifferentialGeometry.Geometry.Neck.neckBuffer_le_of_le N.delta_pos h)) x -
        metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
          ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen
            (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ')) x) (Icc (-θ) 0) v.1 := by
  have hθ : -θ < (0 : ℝ) := by linarith [D.one_le_depth]
  let hle := DifferentialGeometry.Geometry.Neck.neckBuffer_le_of_le N.delta_pos h
  let A := fun t => metricTensorField (D.metric t) -
    metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
      ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
  have hA : (fun t => metricTensorField ((D.metric t).restrictOpenOfSubset hle) x -
      metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
        ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ')) x) =
      fun t => restrictOpenTensor02FieldOfSubset hle (A t) x := by
    funext t
    rw [restrictOpenTensor02FieldOfSubset_eq]
    rfl
  rw [restrictOpenTensor02FieldOfSubset_eq, hA,
    iteratedDerivWithin_restrictOpenTensor02FieldOfSubset hle A b x
      (uniqueDiffOn_Icc hθ) v.2]
  exact D.deepJet_eq b v (TopologicalSpace.Opens.inclusion hle x)

theorem deep_restricted_closeness (D : IncomingBackwardNeckDeep H i N r θ)
    (h : δ ≤ δ') :
    ∃ η : ℝ, η < δ' ∧ ∀ a b : ℕ, a + 2 * b ≤ k →
      ∀ v : Icc (-θ) 0, ∀ x ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ',
      let g := (DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen
        (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ')
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g x (a + 2)
        (cylinderTensorCovDeriv g
          (restrictOpenTensor02FieldOfSubset (DifferentialGeometry.Geometry.Neck.neckBuffer_le_of_le N.delta_pos h)
            (D.deepJet b v)) a x)) ≤ η := by
  obtain ⟨η, hη, hbound⟩ := D.deep_closeness
  refine ⟨η, hη.trans_le h, ?_⟩
  intro a b hab v x hx
  let hle := DifferentialGeometry.Geometry.Neck.neckBuffer_le_of_le N.delta_pos h
  let : SigmaCompactSpace (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ).isOpen)
  have hx' : TopologicalSpace.Opens.inclusion hle x ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ := by
    have hinv : δ'⁻¹ ≤ δ⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le N.delta_pos h
    exact ⟨(neg_le_neg hinv).trans hx.1, hx.2.trans hinv⟩
  have hh := hbound a b hab v (TopologicalSpace.Opens.inclusion hle x) hx'
  simp only [cylinderTensorCovDeriv_eq_tensor02CovDeriv] at hh ⊢
  change DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (restrictOpenTensor02FieldOfSubset hle
    (D.deepJet b v))
      ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ'))
      ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen
        (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ')) x ≤ η
  rw [← SmoothRiemannianMetric.restrictOpen_flat _ hle,
    tensor02CovDerivNormWith_restrictOpenOfSubset hle]
  exact hh

def IncomingBackwardNeckDeep.monoDelta (D : IncomingBackwardNeckDeep H i N r θ)
    (h : δ ≤ δ') (h' : δ' < 1) : IncomingBackwardNeckDeep H i (N.monoDelta h h') r θ := by
  have hθ : -θ < (0 : ℝ) := by linarith [D.one_le_depth]
  let hle := DifferentialGeometry.Geometry.Neck.neckBuffer_le_of_le N.delta_pos h
  let incl := TopologicalSpace.Opens.inclusion hle
  have hincl : IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ incl :=
    Geometry.Neck.isSmoothEmbedding_opens_inclusion hle
  refine {
    toIncomingBackwardNeck := D.toIncomingBackwardNeck.monoDelta h h'
    one_le_depth := D.one_le_depth
    deep_left_nonneg := D.deep_left_nonneg
    deepChart := fun j hj ha => ⟨(D.deepChart j hj ha) ∘ incl,
      (D.deepChart j hj ha).continuous.comp hincl.contMDiff.continuous⟩
    deepChart_smooth := by
      intro j hj ha
      change IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
        ((D.deepChart j hj ha) ∘ incl)
      exact IsSmoothEmbedding.comp (D.deepChart_smooth j hj ha) hincl (by decide)
    deepChart_eq := ?_
    deep_crossing := fun j hj ha hn x => D.deep_crossing j hj ha hn (incl x)
    deep_metric_on_slab := ?_
    deepJet := fun b v => restrictOpenTensor02FieldOfSubset hle (D.deepJet b v)
    deepJet_eq := deep_restricted_jet_eq D h
    deep_closeness := deep_restricted_closeness D h
    deep_metric_smooth := ?_ }
  · intro j hj ha ha'
    ext x
    change D.deepChart j hj ha' (incl x) = D.stageChart j hj ha (incl x)
    rw [D.deepChart_eq j hj ha ha']
  · intro j hj ha v hv htlo hthi x V W
    rw [IncomingBackwardNeck.monoDelta_metric, SmoothRiemannianMetric.restrictSubset_inner,
      D.deep_metric_on_slab j hj ha v hv htlo hthi (incl x) V W]
    have hmd : MDifferentiableAt DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (D.deepChart j hj ha) (incl x) :=
      (D.deepChart_smooth j hj ha).contMDiff.mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have hmd' : MDifferentiableAt DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel incl x :=
      hincl.contMDiff.mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    change _ = _ * ((H.event j).incoming.flow.metric _).inner _
      (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((D.deepChart j hj ha) ∘ incl) x V)
      (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((D.deepChart j hj ha) ∘ incl) x W)
    rw [mfderiv_comp_apply x hmd hmd' V, mfderiv_comp_apply x hmd hmd' W]
    rw [show mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel incl x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) from
        mfderiv_opens_incl (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) hle x]
    rfl
  · intro p t _
    have hg' := DifferentialGeometry.Geometry.Metric.Family.metricCLMSection_jointContMDiffOn_restrictOpenOfSubset hle D.metric
      (Icc (-θ) 0)
      (DifferentialGeometry.Geometry.Metric.Family.metricCLMSection_jointContMDiffOn_of_local_coefficients D.metric
        (Icc (-θ) 0) D.deep_metric_smooth)
    obtain ⟨U, hU, hp, hUb, A, hA, heq⟩ :=
      Geometry.Metric.exists_local_metric_coefficient_extension
        (fun t => (D.metric t).restrictOpenOfSubset hle) hθ hg' p
    exact ⟨U, hU, hp, hUb, univ, isOpen_univ, mem_univ t, A, hA,
      fun u hu x hx v w => heq u hu.2 x hx v w⟩

variable {j : ℕ}

def IncomingBackwardNeckDeep.lowerOrder (D : IncomingBackwardNeckDeep H i N r θ)
    (hjk : j ≤ k) : IncomingBackwardNeckDeep H i (N.lowerOrder hjk) r θ where
  toIncomingBackwardNeck := D.toIncomingBackwardNeck.lowerOrder hjk
  one_le_depth := D.one_le_depth
  deep_left_nonneg := D.deep_left_nonneg
  deepChart := D.deepChart
  deepChart_smooth := D.deepChart_smooth
  deepChart_eq := D.deepChart_eq
  deep_crossing := D.deep_crossing
  deep_metric_on_slab := D.deep_metric_on_slab
  deepJet := D.deepJet
  deepJet_eq := D.deepJet_eq
  deep_closeness := by
    obtain ⟨η, hη, hbound⟩ := D.deep_closeness
    exact ⟨η, hη, fun a b hab => hbound a b (hab.trans hjk)⟩
  deep_metric_smooth := D.deep_metric_smooth

end Restriction

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
