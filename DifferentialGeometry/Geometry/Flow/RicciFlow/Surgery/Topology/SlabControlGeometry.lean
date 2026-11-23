module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabUniqueness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ClosedSlabExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabJointSmoothness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
public import DifferentialGeometry.Geometry.Operator.GradientEstimate
public import DifferentialGeometry.Analysis.Calculus.SqrtComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabPointPicking

@[expose] public section

section SlabCompatibilitySource

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem singular_time_gt_closed_end {P : OrientedThreeStage.{u}} {a b s : ℝ}
    (F : P.ClosedSlab a b) (G : P.IncomingSlab a s)
    (hi : G.flow.base.metric a = F.flow.base.metric a)
    (hs : G.SingularEndpoint) : b < s := by
  by_contra hn
  have hsb : s ≤ b := le_of_not_gt hn
  let A := F.restrictIncoming le_rfl F.lt le_rfl
  have heq := G.metric_eq_on_Ico_of_initial A hi
  obtain ⟨K,hK,hbound⟩ := F.curvature_bound P
  obtain ⟨t,ht,x,hx⟩ := hs (K+1) (by linarith) a ⟨le_rfl,G.lt⟩
  have hmetric : G.flow.base.metric t = F.flow.base.metric t :=
    heq t ⟨ht.1.le, lt_min ht.2 (ht.2.trans_le hsb)⟩
  have hnorm : G.riemannNorm t x =
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S
        (F.flow.base.metric t) x 4 (F.flow.base.rm04 t x)) := by
    change Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S
      (G.flow.base.metric t) x 4 (metricRm04 (G.flow.base.metric t) x)) = _
    rw [hmetric]
    rfl
  rw [hnorm] at hx
  have hb := hbound t ⟨ht.1.le,ht.2.le.trans hsb⟩ x
  linarith

theorem closed_slabs_agree {P : OrientedThreeStage.{u}} {a b c : ℝ}
    (F : P.ClosedSlab a b) (G : P.ClosedSlab a c)
    (hi : F.flow.base.metric a = G.flow.base.metric a) :
    ∀ t ∈ Icc a (min b c), F.flow.base.metric t = G.flow.base.metric t := by
  have hab : a < min b c := lt_min F.lt G.lt
  have heq := (F.restrictIncoming le_rfl F.lt le_rfl).metric_eq_on_Ico_of_initial
    (G.restrictIncoming le_rfl G.lt le_rfl) hi
  intro t ht
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hF := (F.equation.smoothMetric.coeff_cont x v w).mono
    (show Icc a (min b c) ⊆ Icc a b from fun _ hz => ⟨hz.1,hz.2.trans (min_le_left _ _)⟩)
  have hG := (G.equation.smoothMetric.coeff_cont x v w).mono
    (show Icc a (min b c) ⊆ Icc a c from fun _ hz => ⟨hz.1,hz.2.trans (min_le_right _ _)⟩)
  have hcoeff : Set.EqOn (fun r => (F.flow.base.metric r).inner x v w)
      (fun r => (G.flow.base.metric r).inner x v w) (Ico a (min b c)) := by
    intro r hr
    exact congrArg (fun g : P.Metric => g.inner x v w) (heq r hr)
  exact hcoeff.of_subset_closure hF hG Ico_subset_Icc_self
    (by rw [closure_Ico hab.ne]) ht

theorem incoming_agrees_with_closed_tail {P : OrientedThreeStage.{u}} {a b s : ℝ}
    (F : P.ClosedSlab a b) (G : P.IncomingSlab a s)
    (hi : G.flow.base.metric a = F.flow.base.metric a) (hbs : b < s) :
    ∀ t ∈ Icc a b, G.flow.base.metric t = F.flow.base.metric t := by
  intro t ht
  exact closed_slabs_agree (G.closedPrefix b F.lt hbs) F hi t
    ⟨ht.1,le_min ht.2 ht.2⟩

theorem singular_event_after_horizon {Q : OrientedThreeStage.{u}}
    (H : RetainedCoreHistory.{u}) {s : ℝ}
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hi : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (hs : E.incoming.SingularEndpoint) : H.horizon < s := by
  rcases H.time_le_horizon.lt_or_eq with ht | ht
  · exact singular_time_gt_closed_end (H.finalSlab ht) E.incoming
      (hi.trans (H.horizon_slab_initial_metric ht).symm) hs
  · exact ht ▸ E.incoming.lt

theorem singular_event_compatible {Q : OrientedThreeStage.{u}}
    (H : RetainedCoreHistory.{u}) {s : ℝ}
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hi : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (hs : E.incoming.SingularEndpoint) : H.appendEventCompatible E := by
  intro ht t htime
  exact incoming_agrees_with_closed_tail (H.finalSlab ht) E.incoming
    (hi.trans (H.horizon_slab_initial_metric ht).symm)
    (singular_event_after_horizon H E hi hs) t htime

theorem singular_event_preserves_prefix {Q : OrientedThreeStage.{u}}
    (H : RetainedCoreHistory.{u}) {s : ℝ}
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hi : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (hs : E.incoming.SingularEndpoint) :
    H.toHistory.IsPrefixOf (H.appendEvent E.incoming.lt E hi).toHistory :=
  H.appendEvent_isPrefixOf E.incoming.lt E hi
    (singular_event_after_horizon H E hi hs)
    (singular_event_compatible H E hi hs)

theorem closed_extension_compatible
    (H : RetainedCoreHistory.{u}) {T : ℝ} (hT : H.horizon ≤ T)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab
      (H.time (Fin.last H.eventCount)) T)
    (hi : S.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) : H.extendHorizonCompatible T S := by
  rcases H.time_le_horizon.lt_or_eq with ht | ht
  · intro t htime
    rw [ObservedHistory.stageMetric_last_of_lt (H := H.toHistory) (h := ht)]
    exact closed_slabs_agree S (H.finalSlab ht)
      (hi.trans (H.horizon_slab_initial_metric ht).symm) t
      ⟨htime.1,le_min (htime.2.trans hT) htime.2⟩
  · exact H.extendHorizonCompatible_of_time_eq_horizon T S hi ht

theorem closed_extension_preserves_prefix
    (H : RetainedCoreHistory.{u}) {T : ℝ} (hT : H.horizon ≤ T)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab
      (H.time (Fin.last H.eventCount)) T)
    (hi : S.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    H.toHistory.IsPrefixOf (H.extendHorizon T hT S hi).toHistory :=
  H.extendHorizon_isPrefixOf T hT S hi (closed_extension_compatible H hT S hi)

end DifferentialGeometry.RicciFlow.Surgery
end
end SlabCompatibilitySource

section SlabPullbackSource

noncomputable section

open Bundle Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage

universe u v

variable {P : OrientedThreeStage.{u}} {Q : OrientedThreeStage.{v}} {a s : ℝ}

theorem pullback_smoothUpTo
    (G : Q.IncomingSlab a s)
    (φ : P.Carrier ≃ₘ⟮ThreeModel, ThreeModel⟯ Q.Carrier) :
    P.MetricSmoothUpTo
      (fun t => Diffeomorph.pullbackMetricCross (G.flow.base.metric t) φ) (Ico a s) := by
  let h : ℝ → SmoothRiemannianMetric ThreeModel P.Carrier :=
    fun t => Diffeomorph.pullbackMetricCross (G.flow.base.metric t) φ
  have hj : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
      (ThreeModel.prod 𝓘(ℝ, ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)) ∞
      (fun q : ℝ × Q.Carrier => (⟨q.2, (G.flow.base.metric q.1).inner q.2⟩ :
        TotalSpace (ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel x →L[ℝ] ℝ)))
      (Ico a s ×ˢ (Set.univ : Set Q.Carrier)) := G.smoothUpTo.jointContMDiffOn
  have hgram : ∀ (x₀ : P.Carrier) (i j : Fin (Module.finrank ℝ ThreeSpace)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ) ∞
        (fun q : ℝ × P.Carrier =>
          chartGramMatrix (I := ThreeModel) (h q.1) x₀ q.2 i j)
        (Ico a s ×ˢ (trivializationAt ThreeSpace
          (TangentSpace ThreeModel) x₀).baseSet) := by
    intro x₀ i j
    exact chartGramMatrix_joint_contMDiffOn_of_pullback
      G.flow.base.metric (Ico a s) hj h (fun x => φ x) φ.contMDiff
      (fun t _ x v w => Diffeomorph.pullbackMetricCross_inner
        (G.flow.base.metric t) φ x v w) x₀ i j
  have hjoint := metricCLMSection_jointContMDiffOn_of_chartGram_on h (Ico a s) hgram
  intro p t ht
  obtain ⟨b, htb, hbs⟩ := exists_between ht.2
  have hab : a < b := ht.1.trans_lt htb
  obtain ⟨U, hU, hpU, hUbase, V, hV, htV, A, hA, hEq⟩ :=
    MetricSmoothUpTo.of_contMDiffOn_Ico P h hab hbs hjoint p t ⟨ht.1, htb.le⟩
  refine ⟨U, hU, hpU, hUbase, V ∩ Iio b, hV.inter isOpen_Iio,
    ⟨htV, htb⟩, A, ?_, ?_⟩
  · intro i j
    exact (hA i j).mono (Set.prod_mono inter_subset_left subset_rfl)
  · intro r hr x hx i j
    exact hEq r ⟨hr.1.1, hr.2.1, hr.1.2.le⟩ x hx i j

def IncomingSlab.pullback
    (G : Q.IncomingSlab a s)
    (φ : P.Carrier ≃ₘ⟮ThreeModel, ThreeModel⟯ Q.Carrier) :
    P.IncomingSlab a s where
  lt := G.lt
  flow := G.flow.pullback φ
  equation := G.equation.pullback G.flow φ
  smoothUpTo := pullback_smoothUpTo G φ

@[simp] theorem IncomingSlab.pullback_flow
    (G : Q.IncomingSlab a s)
    (φ : P.Carrier ≃ₘ⟮ThreeModel, ThreeModel⟯ Q.Carrier) :
    (G.pullback φ).flow = G.flow.pullback φ := rfl

theorem IncomingSlab.pullback_metric
    (G : Q.IncomingSlab a s)
    (φ : P.Carrier ≃ₘ⟮ThreeModel, ThreeModel⟯ Q.Carrier) (t : ℝ) :
    (G.pullback φ).flow.base.metric t =
      Diffeomorph.pullbackMetricCross (G.flow.base.metric t) φ := rfl

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage
end
end SlabPullbackSource

section SlabGradientScalarControlSource

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [T2Space M] {D : RealTimeInterval}

theorem scalar_le_four_mul_max_of_gradient_bound (S : SolutionOn (I := I) (M := M) D)
    {Cgrad : ℝ≥0} {qcan t r : ℝ} {x y : M}
    (hgrad : ∀ w, qcan < S.scalar t w → ∀ v : TangentSpace I w,
      |scalarDifferential (I := I) S t w v| ≤
        Cgrad * S.scalar t w * Real.sqrt (S.scalar t w) *
          Real.sqrt ((S.base.metric t).inner w v v))
    (hx : 0 < S.scalar t x)
    (hr : (Cgrad : ℝ) * r * Real.sqrt (max (S.scalar t x) qcan) ≤ 1 / 4)
    (hy : y ∈ riemannianClosedBallOf (I := I) (S.base.metric t) x r) :
    S.scalar t y ≤ 4 * max (S.scalar t x) qcan := by
  refine DifferentialGeometry.Geometry.Operator.le_four_mul_max_of_gradient_bound
    (S.base.metric t) (fun w => S.scalar t w)
    (scalarSmoothOfSolution (I := I) S t) Cgrad.coe_nonneg ?_ ?_ hr hy
  · intro w hw v
    exact hgrad w hw v
  · exact hx.trans_le (le_max_left _ _)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u

namespace OrientedThreeStage.IncomingSlab

variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

theorem scalar_le_four_mul_max_of_gradient_bound_at_time
    {Cgrad : ℝ≥0} {qcan t r : ℝ} {x y : P.Carrier}
    (hgrad : ∀ w, qcan < G.flow.scalar t w → ∀ v : TangentSpace Topology.Manifold.ThreeSpaceModel w,
      |scalarDifferential G.flow t w v| ≤
        Cgrad * G.flow.scalar t w * Real.sqrt (G.flow.scalar t w) *
          Real.sqrt ((G.flow.base.metric t).inner w v v))
    (hx : 0 < G.flow.scalar t x)
    (hr : (Cgrad : ℝ) * r * Real.sqrt (max (G.flow.scalar t x) qcan) ≤ 1 / 4)
    (hy : y ∈ riemannianClosedBallOf (I := Topology.Manifold.ThreeSpaceModel) (G.flow.base.metric t) x r) :
    G.flow.scalar t y ≤ 4 * max (G.flow.scalar t x) qcan := by
  have : IsManifold Topology.Manifold.ThreeSpaceModel 1 P.Carrier := IsManifold.of_le (n := ∞) (by decide)
  exact scalar_le_four_mul_max_of_gradient_bound G.flow hgrad hx hr hy

theorem scalar_le_four_mul_max_of_gradientBoundBefore
    {Cgrad : ℝ≥0} {qcan t₀ t r : ℝ} {x y : P.Carrier}
    (hG : G.GradientBoundBefore Cgrad qcan t₀) (ht : t ∈ Ioo a t₀)
    (hx : 0 < G.flow.scalar t x)
    (hr : (Cgrad : ℝ) * r * Real.sqrt (max (G.flow.scalar t x) qcan) ≤ 1 / 4)
    (hy : y ∈ riemannianClosedBallOf (I := Topology.Manifold.ThreeSpaceModel) (G.flow.base.metric t) x r) :
    G.flow.scalar t y ≤ 4 * max (G.flow.scalar t x) qcan :=
  G.scalar_le_four_mul_max_of_gradient_bound_at_time (fun w hw => hG w t ht hw) hx hr hy

theorem scalar_le_four_mul_max_of_gradientBoundOn
    {Cgrad : ℝ≥0} {qcan t₀ η t r : ℝ} {x y : P.Carrier}
    (hG : G.GradientBoundOn Cgrad qcan t₀ η) (hat : a < t) (ht₀ : t₀ ≤ t)
    (htη : t < t₀ + η) (hts : t < s)
    (hx : 0 < G.flow.scalar t x)
    (hr : (Cgrad : ℝ) * r * Real.sqrt (max (G.flow.scalar t x) qcan) ≤ 1 / 4)
    (hy : y ∈ riemannianClosedBallOf (I := Topology.Manifold.ThreeSpaceModel) (G.flow.base.metric t) x r) :
    G.flow.scalar t y ≤ 4 * max (G.flow.scalar t x) qcan :=
  G.scalar_le_four_mul_max_of_gradient_bound_at_time
    (fun w hw => hG w t hat ht₀ htη hts hw) hx hr hy

private theorem scalar_le_two_mul_of_derivativeBoundBefore_at
    {Ctime : ℝ≥0} {qcan K t v : ℝ} (y : P.Carrier)
    (hG : G.DerivativeBoundBefore Ctime qcan t) (hts : t < s)
    (hav : a ≤ v) (hvt : v ≤ t) (hK : 0 < K) (hqcan : qcan ≤ K)
    (hscalar : G.flow.scalar t y ≤ K) (htime : Ctime * K * (t - v) ≤ 1 / 2) :
    G.flow.scalar v y ≤ 2 * K := by
  have hsub : Icc a t ⊆ (RealTimeInterval.closedOpen a s G.lt).carrier :=
    fun _ hw => ⟨hw.1, hw.2.trans_lt hts⟩
  have hlip : LipschitzOnWith Ctime (fun w => (max K (G.flow.scalar w y))⁻¹) (Icc a t) := by
    apply DifferentialGeometry.Analysis.lipschitzOnWith_inv_max_of_quadratic_deriv_bound_Icc
      (r' := fun w => derivWithin (fun z => G.flow.scalar z y) (Iic w) w) hK
    · intro w hw
      exact (G.equation.scalarTime hw hsub y).continuousWithinAt
    · intro w hw _
      have hd : DifferentiableAt ℝ (fun z => G.flow.scalar z y) w :=
        (G.equation.scalarTime (K := Ioo a t) hw (Ioo_subset_Icc_self.trans hsub)
          y).differentiableAt (Ioo_mem_nhds hw.1 hw.2)
      rw [hd.derivWithin (uniqueDiffWithinAt_Iic w)]
      exact hd.hasDerivAt
    · exact fun w hw hR => hG y w hw (hqcan.trans_lt hR)
  have hd := hlip.dist_le_mul v ⟨hav, hvt⟩ t ⟨hav.trans hvt, le_rfl⟩
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm v t, abs_of_nonneg (sub_nonneg.mpr hvt),
    max_eq_left hscalar] at hd
  have hlow := (abs_le.mp hd).1
  have hhalf : (Ctime : ℝ) * (t - v) ≤ (2 * K)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (by positivity : 0 < 2 * K)]
    nlinarith
  have htwo : K⁻¹ = 2 * (2 * K)⁻¹ := by field_simp
  have hinv : (2 * K)⁻¹ ≤ (max K (G.flow.scalar v y))⁻¹ := by linarith
  exact (le_max_right K _).trans
    ((inv_le_inv₀ (by positivity : 0 < 2 * K) (hK.trans_le (le_max_left K _))).mp hinv)

theorem scalar_le_eight_mul_max_of_gradient_bound_of_derivativeBoundBefore
    {Cgrad Ctime : ℝ≥0} {qcan t r v : ℝ} {x y : P.Carrier}
    (hgrad : ∀ w, qcan < G.flow.scalar t w → ∀ e : TangentSpace Topology.Manifold.ThreeSpaceModel w,
      |scalarDifferential G.flow t w e| ≤
        Cgrad * G.flow.scalar t w * Real.sqrt (G.flow.scalar t w) *
          Real.sqrt ((G.flow.base.metric t).inner w e e))
    (hderiv : G.DerivativeBoundBefore Ctime qcan t) (hts : t < s)
    (hx : 0 < G.flow.scalar t x)
    (hr : (Cgrad : ℝ) * r * Real.sqrt (max (G.flow.scalar t x) qcan) ≤ 1 / 4)
    (hy : y ∈ riemannianClosedBallOf (I := Topology.Manifold.ThreeSpaceModel) (G.flow.base.metric t) x r)
    (hav : a ≤ v) (hvt : v ≤ t)
    (htime : Ctime * max (G.flow.scalar t x) qcan * (t - v) ≤ 1 / 8) :
    G.flow.scalar v y ≤ 8 * max (G.flow.scalar t x) qcan := by
  have hN : 0 < max (G.flow.scalar t x) qcan := hx.trans_le (le_max_left _ _)
  have hspace := G.scalar_le_four_mul_max_of_gradient_bound_at_time hgrad hx hr hy
  have h := scalar_le_two_mul_of_derivativeBoundBefore_at G y hderiv hts hav hvt
    (by positivity : 0 < 4 * max (G.flow.scalar t x) qcan)
    (by linarith [le_max_right (G.flow.scalar t x) qcan]) hspace (by nlinarith)
  linarith

theorem scalar_le_eight_mul_max_of_gradientBoundBefore_of_derivativeBoundBefore
    {Cgrad Ctime : ℝ≥0} {qcan t₀ t r v : ℝ} {x y : P.Carrier}
    (hG : G.GradientBoundBefore Cgrad qcan t₀) (hD : G.DerivativeBoundBefore Ctime qcan t₀)
    (ht : t ∈ Ioo a t₀) (hts : t < s)
    (hx : 0 < G.flow.scalar t x)
    (hr : (Cgrad : ℝ) * r * Real.sqrt (max (G.flow.scalar t x) qcan) ≤ 1 / 4)
    (hy : y ∈ riemannianClosedBallOf (I := Topology.Manifold.ThreeSpaceModel) (G.flow.base.metric t) x r)
    (hav : a ≤ v) (hvt : v ≤ t)
    (htime : Ctime * max (G.flow.scalar t x) qcan * (t - v) ≤ 1 / 8) :
    G.flow.scalar v y ≤ 8 * max (G.flow.scalar t x) qcan :=
  G.scalar_le_eight_mul_max_of_gradient_bound_of_derivativeBoundBefore
    (fun w hw => hG w t ht hw) (G.derivativeBoundBefore_mono ht.2.le hD) hts hx hr hy hav hvt
    htime

end OrientedThreeStage.IncomingSlab

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end SlabGradientScalarControlSource

section SlabSpatialNoncollapsingBridgeSource

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u

variable {P : OrientedThreeStage.{u}} {a s : ℝ}

theorem continuousWithinAt_scalar_time (G : P.IncomingSlab a s) (y : P.Carrier)
    {t : ℝ} (ht : t ∈ Ico a s) :
    ContinuousWithinAt (fun v => G.flow.scalar v y) (Ico a s) t :=
  (G.equation.scalarTime (K := Ico a s) ht (fun _ h => h) y).continuousWithinAt

private theorem hasDerivAt_scalar_time (G : P.IncomingSlab a s) (y : P.Carrier) {t : ℝ}
    (ht : t ∈ Ioo a s) :
    HasDerivAt (fun v => G.flow.scalar v y)
      (derivWithin (fun v => G.flow.scalar v y) (Iic t) t) t := by
  have hd : DifferentiableAt ℝ (fun v => G.flow.scalar v y) t :=
    (G.equation.scalarTime (K := Ioo a s) ht (fun _ h => Ioo_subset_Ico_self h)
      y).differentiableAt (Ioo_mem_nhds ht.1 ht.2)
  rw [hd.derivWithin (uniqueDiffWithinAt_Iic t)]
  exact hd.hasDerivAt

private theorem scalar_le_on_backward_window_of_derivativeBoundBefore
    (G : P.IncomingSlab a s) {Ctime : ℝ≥0} {qcan t' δ r τ : ℝ}
    (hder : G.DerivativeBoundBefore Ctime qcan t') (y : P.Carrier)
    (hr : 0 < r) (hδ1 : δ < 1) (hδC : (Ctime : ℝ) * δ < 1 / 18)
    (hτs : τ < s) (ha : a ≤ τ - r ^ 2) (hτt : τ ≤ t') (hq : qcan < 9 / r ^ 2)
    (hy : G.flow.scalar τ y ≤ 9 / r ^ 2) :
    ∀ u ∈ Icc (τ - δ * r ^ 2) τ, G.flow.scalar u y ≤ 18 / r ^ 2 := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hh : δ * r ^ 2 < r ^ 2 := by nlinarith
  have hwin : Icc (τ - δ * r ^ 2) τ ⊆ Ico a s := fun t ht =>
    ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hτs⟩
  have hcont : ContinuousOn (fun σ => G.flow.scalar (τ - σ) y) (Icc 0 (δ * r ^ 2)) := by
    have hc : ContinuousOn (fun v => G.flow.scalar v y) (Icc (τ - δ * r ^ 2) τ) :=
      fun t ht => (continuousWithinAt_scalar_time G y (hwin ht)).mono hwin
    refine hc.comp (continuous_const.sub continuous_id).continuousOn ?_
    intro σ hσ
    exact ⟨show τ - δ * r ^ 2 ≤ τ - σ by linarith [hσ.2],
      show τ - σ ≤ τ by linarith [hσ.1]⟩
  have hBpos : 0 < 9 / r ^ 2 := by positivity
  have hBC : 9 / r ^ 2 < 18 / r ^ 2 := div_lt_div_of_pos_right (by norm_num) hr2
  have hkey := DifferentialGeometry.Analysis.le_of_no_crossing (a := 0)
    (b := δ * r ^ 2) (B := 9 / r ^ 2) (C := 18 / r ^ 2)
    (f := fun σ => G.flow.scalar (τ - σ) y) hBC hcont ?_
  · intro u hu
    have h := hkey (τ - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    simpa only [sub_sub_cancel] using h
  intro u v h0u huv hvh hge hstart hend
  have hq' : G.flow.scalar (τ - u) y ≤ 9 / r ^ 2 := by
    refine le_trans hstart (max_le le_rfl ?_)
    simpa only [sub_zero] using hy
  have hp' : 18 / r ^ 2 ≤ G.flow.scalar (τ - v) y := hend
  have hge' : ∀ t ∈ Icc (τ - v) (τ - u), 9 / r ^ 2 ≤ G.flow.scalar t y := by
    intro t ht
    have h := hge (τ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa only [sub_sub_cancel] using h
  have hpq : τ - v ≤ τ - u := by linarith
  have hsub : Icc (τ - v) (τ - u) ⊆ Ico a s := fun t ht =>
    hwin ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpos : ∀ t ∈ Icc (τ - v) (τ - u), 0 < G.flow.scalar t y := fun t ht =>
    hBpos.trans_le (hge' t ht)
  have hFc : ContinuousOn (fun t => (G.flow.scalar t y)⁻¹) (Icc (τ - v) (τ - u)) := by
    refine ContinuousOn.inv₀ ?_ (fun t ht => (hpos t ht).ne')
    exact fun t ht => (continuousWithinAt_scalar_time G y (hsub ht)).mono hsub
  have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f := fun t => (G.flow.scalar t y)⁻¹)
    (f' := fun t => -(derivWithin (fun v => G.flow.scalar v y) (Iic t) t) /
      G.flow.scalar t y ^ 2)
    (C := (Ctime : ℝ)) hFc ?_ ?_ (τ - u) (right_mem_Icc.2 hpq)
  · have hA : (9 / r ^ 2)⁻¹ ≤ (G.flow.scalar (τ - u) y)⁻¹ :=
      inv_anti₀ (hpos (τ - u) (right_mem_Icc.2 hpq)) hq'
    have hB : (G.flow.scalar (τ - v) y)⁻¹ ≤ (18 / r ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hp'
    rw [inv_div] at hA hB
    rw [Real.norm_eq_abs] at hmvt
    have habs := le_abs_self ((G.flow.scalar (τ - u) y)⁻¹ - (G.flow.scalar (τ - v) y)⁻¹)
    have hC0 : (0 : ℝ) ≤ Ctime := Ctime.2
    have hlen : τ - u - (τ - v) ≤ δ * r ^ 2 := by linarith
    have hCl : (Ctime : ℝ) * (τ - u - (τ - v)) ≤ (Ctime : ℝ) * δ * r ^ 2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hlen hC0
    have hfin : (Ctime : ℝ) * δ * r ^ 2 < r ^ 2 / 18 := by nlinarith
    have h9 : r ^ 2 / 9 - r ^ 2 / 18 = r ^ 2 / 18 := by ring
    linarith
  · intro x hx
    have hxs : x ∈ Ioo a s := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ((hasDerivAt_scalar_time G y hxs).inv
      (hpos x ⟨hx.1, hx.2.le⟩).ne').hasDerivWithinAt
  · intro x hx
    rw [Real.norm_eq_abs]
    refine DifferentialGeometry.Analysis.Calculus.abs_deriv_inv_le (hpos x ⟨hx.1, hx.2.le⟩) ?_
    exact hder y x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      (lt_of_lt_of_le hq (hge' x ⟨hx.1, hx.2.le⟩))

theorem exists_spatial_noncollapsing_of_parabolic_of_derivative_bound
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) (Ctime : ℝ≥0) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)
        {qcan t' κ ρ₀ : ℝ},
        Perelman.PhiAlmostNonnegative G.flow (Ico a s) Phi →
        G.DerivativeBoundBefore Ctime qcan t' →
        (∀ (τ : (RealTimeInterval.closedOpen a s G.lt).FlowTime)
          (B : Perelman.FlowMetricBall G.flow τ), (τ : ℝ) ≤ t' → B.radius ≤ ρ₀ →
            B.IsParabolicallyRmControlled → B.IsKappaNoncollapsed κ) →
        ∀ (τ : (RealTimeInterval.closedOpen a s G.lt).FlowTime)
          (B : Perelman.FlowMetricBall G.flow τ),
          a ≤ (τ : ℝ) - B.radius ^ 2 → (τ : ℝ) ≤ t' → c * B.radius ≤ ρ₀ →
          B.radius ≤ 1 → qcan * B.radius ^ 2 < 9 →
          B.IsSpatiallyKappaNoncollapsed (κ * c ^ 3) := by
  set Cp : ℝ := 4 * Real.sqrt 3 * (1 + Phi 1 + Phi 0) with hCp
  have hCp0 : 0 < Cp := by
    have h1 := hPhi.pos 1
    have h0 := hPhi.pos 0
    have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    positivity
  set δ : ℝ := 1 / (36 * ((Ctime : ℝ) + 1)) with hδ
  have hC0 : (0 : ℝ) ≤ Ctime := Ctime.2
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    rw [hδ, div_lt_one (by positivity)]
    linarith only [hC0]
  have hδC : (Ctime : ℝ) * δ < 1 / 18 := by
    rw [hδ, mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hC0]
  set c : ℝ := min (1 / 2) (min δ (1 / (18 * Cp))) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hcδ : c ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hcCp : c ≤ 1 / (18 * Cp) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc0, hc1, ?_⟩
  intro P a s G qcan t' κ ρ₀ hpinch hder hpar τ B ha hτt hcρ hr1 hq hRm
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hr := B.radius_pos
  have hr2 : 0 < B.radius ^ 2 := by positivity
  have hτs : (τ : ℝ) < s := τ.2.2
  have hcr : (c * B.radius) ^ 2 ≤ δ * B.radius ^ 2 := by
    rw [mul_pow]
    have : c ^ 2 ≤ δ := by
      calc
        c ^ 2 = c * c := pow_two c
        _ ≤ c * 1 := mul_le_mul_of_nonneg_left hc1 hc0.le
        _ = c := mul_one c
        _ ≤ δ := hcδ
    exact mul_le_mul_of_nonneg_right this hr2.le
  have hcr1 : (c * B.radius) ^ 2 ≤ B.radius ^ 2 := hcr.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hδ1.le hr2.le)
  have hpar' : (B.shrink c hc0).IsParabolicallyRmControlled := by
    refine ⟨fun t ht => ⟨?_, lt_of_le_of_lt ht.2 hτs⟩, ?_⟩
    · have h := ht.1
      change (τ : ℝ) - (c * B.radius) ^ 2 ≤ t at h
      linarith only [h, ha, hcr1]
    intro u hu x hx
    change (τ : ℝ) - (c * B.radius) ^ 2 ≤ u ∧ u ≤ (τ : ℝ) at hu
    change (c * B.radius) ^ 4 * Perelman.FlowMetricBall.rmNormSq G.flow u x ≤ 1
    have hxB : x ∈ B.set := Perelman.FlowMetricBall.shrink_setAt B hc0 hc1 τ hx
    have hsp := Perelman.scalar_le_of_spatial_rm B hRm hxB
    have h9 : ((3 : ℕ) : ℝ) ^ 2 = 9 := by norm_num
    rw [hdim, h9] at hsp
    have hy : G.flow.scalar (τ : ℝ) x ≤ 9 / B.radius ^ 2 := by
      rw [le_div_iff₀ hr2, mul_comm]
      exact hsp
    have hq' : qcan < 9 / B.radius ^ 2 := by
      rw [lt_div_iff₀ hr2]
      exact hq
    have hsc := scalar_le_on_backward_window_of_derivativeBoundBefore G hder x hr hδ1 hδC
      hτs ha hτt hq' hy u ⟨by linarith only [hu.1, hcr], hu.2⟩
    have hut : u ∈ Ico a s :=
      ⟨by linarith only [hu.1, ha, hcr1], lt_of_le_of_lt hu.2 hτs⟩
    have hpin :=
      Perelman.CanonicalNeighborhood.sqrt_rmNormSq_le_mul_max_scalar_one_of_phiAlmostNonnegative
        hPhi hpinch hdim hut x
    rw [← hCp] at hpin
    have h18 : 1 ≤ 18 / B.radius ^ 2 := by
      rw [le_div_iff₀ hr2]
      nlinarith only [hr, hr1]
    have hmax : max (G.flow.scalar u x) 1 ≤ 18 / B.radius ^ 2 := max_le hsc h18
    have hsq : Real.sqrt (Perelman.FlowMetricBall.rmNormSq G.flow u x) ≤
        Cp * (18 / B.radius ^ 2) :=
      hpin.trans (mul_le_mul_of_nonneg_left hmax hCp0.le)
    have hkey : (c * B.radius) ^ 2 *
        Real.sqrt (Perelman.FlowMetricBall.rmNormSq G.flow u x) ≤ 1 := by
      have h1 : (c * B.radius) ^ 2 * (Cp * (18 / B.radius ^ 2)) = 18 * Cp * c ^ 2 := by
        field_simp
      have h2 : 18 * Cp * c ≤ 1 := by
        rw [le_div_iff₀ (by positivity)] at hcCp
        linarith only [hcCp]
      have h3 : 18 * Cp * c ^ 2 ≤ 1 := by
        calc
          18 * Cp * c ^ 2 = (18 * Cp * c) * c := by ring
          _ ≤ 1 * c := mul_le_mul_of_nonneg_right h2 hc0.le
          _ = c := one_mul c
          _ ≤ 1 := hc1
      calc (c * B.radius) ^ 2 * Real.sqrt (Perelman.FlowMetricBall.rmNormSq G.flow u x)
          ≤ (c * B.radius) ^ 2 * (Cp * (18 / B.radius ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = 18 * Cp * c ^ 2 := h1
        _ ≤ 1 := h3
    rcases le_or_gt 0 (Perelman.FlowMetricBall.rmNormSq G.flow u x) with hN | hN
    · have hNeq := Real.sq_sqrt hN
      have hnn : 0 ≤ (c * B.radius) ^ 2 *
          Real.sqrt (Perelman.FlowMetricBall.rmNormSq G.flow u x) := by positivity
      calc (c * B.radius) ^ 4 * Perelman.FlowMetricBall.rmNormSq G.flow u x
          = (c * B.radius) ^ 4 *
              Real.sqrt (Perelman.FlowMetricBall.rmNormSq G.flow u x) ^ 2 := by
            rw [hNeq]
        _ = ((c * B.radius) ^ 2 *
              Real.sqrt (Perelman.FlowMetricBall.rmNormSq G.flow u x)) ^ 2 := by ring
        _ ≤ 1 := pow_le_one₀ hnn hkey
    · have : (c * B.radius) ^ 4 * Perelman.FlowMetricBall.rmNormSq G.flow u x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hN.le
      exact this.trans zero_le_one
  have hk := hpar τ (B.shrink c hc0) hτt hcρ hpar'
  have hvol : (B.shrink c hc0).volume ≤ B.volume :=
    Perelman.FlowMetricBall.volume_mono (Perelman.FlowMetricBall.shrink_nested B hc0 hc1)
  refine ⟨mul_pos hk.1 (pow_pos hc0 3), ?_⟩
  have hk2 := hk.2
  rw [hdim] at hk2 ⊢
  change ENNReal.ofReal κ * ENNReal.ofReal (c * B.radius) ^ 3 ≤ _ at hk2
  have heq : ENNReal.ofReal (κ * c ^ 3) * ENNReal.ofReal B.radius ^ 3 =
      ENNReal.ofReal κ * ENNReal.ofReal (c * B.radius) ^ 3 := by
    rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (mul_pos hk.1 (pow_pos hc0 3)).le,
      ← ENNReal.ofReal_pow (mul_pos hc0 hr).le, ← ENNReal.ofReal_mul hk.1.le]
    congr 1
    ring
  rw [heq]
  exact hk2.trans hvol

theorem exists_spatial_noncollapsing_on_window_of_parabolic_of_derivative_bound
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) (Ctime : ℝ≥0) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)
        {qcan t' κ ρ₀ rho t₀ t₁ : ℝ},
        Perelman.PhiAlmostNonnegative G.flow (Ico a s) Phi →
        G.DerivativeBoundBefore Ctime qcan t' →
        (∀ (τ : (RealTimeInterval.closedOpen a s G.lt).FlowTime)
          (B : Perelman.FlowMetricBall G.flow τ), (τ : ℝ) ≤ t' → B.radius ≤ ρ₀ →
            B.IsParabolicallyRmControlled → B.IsKappaNoncollapsed κ) →
        rho ≤ 1 → c * rho ≤ ρ₀ → qcan * rho ^ 2 < 9 → a ≤ t₀ - rho ^ 2 →
        t₁ ≤ t' →
        ∀ (τ : (RealTimeInterval.closedOpen a s G.lt).FlowTime)
          (B : Perelman.FlowMetricBall G.flow τ),
          t₀ ≤ (τ : ℝ) → (τ : ℝ) ≤ t₁ → B.radius ≤ rho →
          B.IsSpatiallyKappaNoncollapsed (κ * c ^ 3) := by
  obtain ⟨c, hc0, hc1, hmain⟩ :=
    exists_spatial_noncollapsing_of_parabolic_of_derivative_bound hPhi Ctime
  refine ⟨c, hc0, hc1, ?_⟩
  intro P a s G qcan t' κ ρ₀ rho t₀ t₁ hpinch hder hpar hrho1 hcρ hq ha ht₁ τ B
    hτ₀ hτ₁ hrB
  have hr := B.radius_pos
  have hsq : B.radius ^ 2 ≤ rho ^ 2 := pow_le_pow_left₀ hr.le hrB 2
  have hq0 : qcan * B.radius ^ 2 < 9 := by
    rcases le_or_gt qcan 0 with hq0 | hq0
    · nlinarith [sq_nonneg B.radius]
    · nlinarith
  refine hmain G hpinch hder hpar τ B (by linarith) (hτ₁.trans ht₁) ?_ (hrB.trans hrho1) hq0
  exact (mul_le_mul_of_nonneg_left hrB hc0.le).trans hcρ

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab
end
end SlabSpatialNoncollapsingBridgeSource

