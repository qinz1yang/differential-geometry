module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
public import DifferentialGeometry.Analysis.Calculus.EndpointDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Operator.GradientEstimate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
public import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import DifferentialGeometry.Analysis.Multilinear.Alternating.Wedge
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.LocalExtension
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.GoodFrame
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Continuity
public import Mathlib.Tactic.Linarith
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.IntervalTransport

@[expose] public section

section ClosedSlabEndpointsSource

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace OrientedThreeStage.ClosedSlab

variable {P : OrientedThreeStage.{u}} {u v : ℝ} (G : P.ClosedSlab u v)

theorem ricciAt_continuousOn (x : P.Carrier) (X Y : TangentSpace ThreeModel x) :
    ContinuousOn (fun t => G.flow.ricciAt t x (vec2 X Y)) (Icc u v) := by
  have heval := tensor0SFamilyContinuousOnSet.eval_continuous
    (I := ThreeModel) (M := P.Carrier) (s := 2) G.equation.ricciCont
    (P := Icc u v) (τ := fun t => t.1) (b := fun _ => x)
    continuous_subtype_val (fun t => t.2) continuous_const
    (v := fun i _ => vec2 X Y i) (fun _ => continuous_const)
  rw [continuousOn_iff_continuous_domRestrict]
  exact heval

theorem endpoint_derivatives (x : P.Carrier) (X Y : TangentSpace ThreeModel x) :
    HasDerivWithinAt (fun t => (G.flow.base.metric t).inner x X Y)
      (-2 * G.flow.ricciAt u x (vec2 X Y)) (Ici u) u ∧
    HasDerivWithinAt (fun t => (G.flow.base.metric t).inner x X Y)
      (-2 * G.flow.ricciAt v x (vec2 X Y)) (Iic v) v := by
  exact DifferentialGeometry.Analysis.hasDerivWithinAt_endpoints_of_hasDerivWithinAt_Ioo
    G.lt (G.equation.smoothMetric.coeff_cont x X Y)
    (continuousOn_const.mul (G.ricciAt_continuousOn x X Y))
    (fun t ht => G.equation.equation ⟨t, ht⟩ x X Y)

def restrictClosed {a b : ℝ} (hua : u ≤ a) (hab : a < b) (hbv : b ≤ v) :
    P.ClosedSlab a b where
  lt := hab
  flow := G.flow.timeRestrict _
  equation := isSolutionOn_timeRestrict G.equation
    (fun _ ht => ⟨hua.trans ht.1, ht.2.trans hbv⟩)
    (fun _ ht => ⟨hua.trans_lt ht.1, ht.2.trans_le hbv⟩)
  smoothUpTo := G.smoothUpTo.mono (fun _ ht => ⟨hua.trans ht.1, ht.2.trans hbv⟩)

def restrictIncoming {a b : ℝ} (hua : u ≤ a) (hab : a < b) (hbv : b ≤ v) :
    P.IncomingSlab a b where
  lt := hab
  flow := G.flow.timeRestrict _
  equation := isSolutionOn_timeRestrict G.equation
    (fun _ ht => ⟨hua.trans ht.1, ht.2.le.trans hbv⟩)
    (fun _ ht => ⟨hua.trans_lt ht.1, ht.2.trans_le hbv⟩)
  smoothUpTo := G.smoothUpTo.mono (fun _ ht => ⟨hua.trans ht.1, ht.2.le.trans hbv⟩)

end OrientedThreeStage.ClosedSlab

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

end ClosedSlabEndpointsSource

section SlabGradientScalarControlOfPositiveMaximumSource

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

theorem scalar_le_four_mul_max_of_gradient_bound_of_max_pos (S : SolutionOn (I := I) (M := M) D)
    {Cgrad : ℝ≥0} {qcan t r : ℝ} {x y : M}
    (hgrad : ∀ w, qcan < S.scalar t w → ∀ v : TangentSpace I w,
      |scalarDifferential (I := I) S t w v| ≤
        Cgrad * S.scalar t w * Real.sqrt (S.scalar t w) *
          Real.sqrt ((S.base.metric t).inner w v v))
    (hmax : 0 < max (S.scalar t x) qcan)
    (hr : (Cgrad : ℝ) * r * Real.sqrt (max (S.scalar t x) qcan) ≤ 1 / 4)
    (hy : y ∈ riemannianClosedBallOf (I := I) (S.base.metric t) x r) :
    S.scalar t y ≤ 4 * max (S.scalar t x) qcan := by
  exact DifferentialGeometry.Geometry.Operator.le_four_mul_max_of_gradient_bound
    (S.base.metric t) (fun w => S.scalar t w)
    (scalarSmoothOfSolution (I := I) S t) Cgrad.coe_nonneg hgrad hmax hr hy

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u

namespace OrientedThreeStage.IncomingSlab

variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

theorem scalar_le_four_mul_max_of_gradient_bound_at_time_of_max_pos
    {Cgrad : ℝ≥0} {qcan t r : ℝ} {x y : P.Carrier}
    (hgrad : ∀ w, qcan < G.flow.scalar t w → ∀ v : TangentSpace Topology.Manifold.ThreeSpaceModel w,
      |scalarDifferential G.flow t w v| ≤
        Cgrad * G.flow.scalar t w * Real.sqrt (G.flow.scalar t w) *
          Real.sqrt ((G.flow.base.metric t).inner w v v))
    (hmax : 0 < max (G.flow.scalar t x) qcan)
    (hr : (Cgrad : ℝ) * r * Real.sqrt (max (G.flow.scalar t x) qcan) ≤ 1 / 4)
    (hy : y ∈ riemannianClosedBallOf (I := Topology.Manifold.ThreeSpaceModel) (G.flow.base.metric t) x r) :
    G.flow.scalar t y ≤ 4 * max (G.flow.scalar t x) qcan := by
  have : IsManifold Topology.Manifold.ThreeSpaceModel 1 P.Carrier := IsManifold.of_le (n := ∞) (by decide)
  exact scalar_le_four_mul_max_of_gradient_bound_of_max_pos G.flow hgrad hmax hr hy

end OrientedThreeStage.IncomingSlab

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

end SlabGradientScalarControlOfPositiveMaximumSource

section SlabJointSmoothnessSource

noncomputable section
open Bundle Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage

universe u
variable {P : OrientedThreeStage.{u}}

private theorem inner_chartVector_sum (g : P.Metric) (p y : P.Carrier) (v w : ThreeSpace) :
    g.inner y ((trivializationAt ThreeSpace (TangentSpace ThreeModel) p).symmL ℝ y v)
      ((trivializationAt ThreeSpace (TangentSpace ThreeModel) p).symmL ℝ y w) =
      ∑ i : Fin 3, ∑ j : Fin 3, v i * w j *
        g.inner y (P.chartVector p y i) (P.chartVector p y j) := by
  classical
  let e := trivializationAt ThreeSpace (TangentSpace ThreeModel) p
  have hv : v = ∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℝ) := by
    have h := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr v).symm
    convert h using 1; ext; simp
  have hw : w = ∑ i : Fin 3, w i • EuclideanSpace.single i (1 : ℝ) := by
    have h := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr w).symm
    convert h using 1; ext; simp
  have hev : e.symmL ℝ y v = ∑ i : Fin 3, v i • P.chartVector p y i := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, chartVector, e]
  have hew : e.symmL ℝ y w = ∑ i : Fin 3, w i • P.chartVector p y i := by
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul, chartVector, e]
  rw [hev, hew]
  have hL : g.inner y (∑ i : Fin 3, v i • P.chartVector p y i) =
      ∑ i : Fin 3, v i • g.inner y (P.chartVector p y i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [hL, sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_apply, smul_eq_mul, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul]
  ring

private theorem inCoordinates_metric_eq_chartVector_sum
    (g : P.Metric) (p : P.Carrier) {y : P.Carrier}
    (hy : y ∈ (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet)
    (v w : ThreeSpace) :
    ContinuousLinearMap.inCoordinates ThreeSpace (TangentSpace ThreeModel)
      (ThreeSpace →L[ℝ] ℝ) (fun y : P.Carrier => TangentSpace ThreeModel y →L[ℝ] ℝ)
      p y p y (g.inner y) v w =
      ∑ i : Fin 3, ∑ j : Fin 3, v i * w j *
        g.inner y (P.chartVector p y i) (P.chartVector p y j) := by
  have hyR : y ∈ (trivializationAt ℝ (Bundle.Trivial P.Carrier ℝ) p).baseSet := mem_univ y
  rw [inCoordinates_apply_eq₂ (𝕜 := ℝ)
    (F₁ := ThreeSpace) (F₂ := ThreeSpace) (F₃ := ℝ)
    (E₁ := TangentSpace ThreeModel) (E₂ := TangentSpace ThreeModel)
    (E₃ := Bundle.Trivial P.Carrier ℝ)
    (x₀ := p) (x := y) (ϕ := g.inner y) (v := v) (w := w) hy hy hyR]
  rw [(trivializationAt ℝ (Bundle.Trivial P.Carrier ℝ) p).coe_linearMapAt_of_mem hyR]
  simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hy v, ← Trivialization.symmL_apply (R := ℝ) _ hy w]
  exact inner_chartVector_sum g p y v w

theorem MetricSmoothUpTo.jointContMDiffOn {g : ℝ → P.Metric} {J : Set ℝ}
    (hg : P.MetricSmoothUpTo g J) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
      (ThreeModel.prod 𝓘(ℝ, ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)) ∞
      (fun q : ℝ × P.Carrier => (⟨q.2, (g q.1).inner q.2⟩ :
        TotalSpace (ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set P.Carrier)) := by
  classical
  intro q hq
  obtain ⟨U, hU, hxU, hUb, V, hV, htV, A, hA, heq⟩ := hg q.2 q.1 hq.1
  rw [contMDiffWithinAt_hom_bundle]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  apply contMDiffWithinAt_clm_of_pointwise
  intro v
  apply contMDiffWithinAt_clm_of_pointwise
  intro w
  have hs : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ) ∞
      (fun z : ℝ × P.Carrier => ∑ i : Fin 3, ∑ j : Fin 3, v i * w j * A z i j)
      (J ×ˢ univ) q := by
    have hlocal : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ) ∞
        (fun z : ℝ × P.Carrier => ∑ i : Fin 3, ∑ j : Fin 3, v i * w j * A z i j)
        (V ×ˢ U) :=
      fun z hz => ContMDiffWithinAt.sum fun i _ =>
        ContMDiffWithinAt.sum fun j _ => contMDiffWithinAt_const.mul (hA i j z hz)
    exact (hlocal q ⟨htV, hxU⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds ((hV.prod hU).mem_nhds ⟨htV, hxU⟩))
  apply hs.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((hV.prod hU).mem_nhds ⟨htV, hxU⟩)] with z hz hzu
    rw [inCoordinates_metric_eq_chartVector_sum (g z.1) q.2 (hUb hzu.2)]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [heq z.1 ⟨hzu.1, hz.1⟩ z.2 hzu.2 i j]
  · rw [inCoordinates_metric_eq_chartVector_sum (g q.1) q.2 (hUb hxU)]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [heq q.1 ⟨htV, hq.1⟩ q.2 hxU i j]

theorem MetricSmoothUpTo.restrictOpen_jointContMDiffOn
    {g : ℝ → P.Metric} {J : Set ℝ} (hg : P.MetricSmoothUpTo g J)
    (U : TopologicalSpace.Opens P.Carrier) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
      (ThreeModel.prod 𝓘(ℝ, ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)) ∞
      (fun q : ℝ × U => (⟨q.2, ((g q.1).restrictOpen U).inner q.2⟩ :
        TotalSpace (ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set U)) := by
  let _ : IsManifold ThreeModel 1 U := IsManifold.of_le (n := ∞) (by decide)
  apply metricCLMSection_jointContMDiffOn_of_chartGram_on (I := ThreeModel)
    (fun t => (g t).restrictOpen U) J
  intro p i j
  refine chartGramMatrix_joint_contMDiffOn_of_parametric_pullback (I := ThreeModel)
    (J := ThreeModel) g J hg.jointContMDiffOn
    (fun t => (g t).restrictOpen U) (fun _ y => (y : P.Carrier))
    (contMDiff_subtype_val.comp contMDiff_snd) ?_ p i j
  intro t _ x v w
  rw [SmoothRiemannianMetric.restrictOpen_inner,
    DifferentialGeometry.mfderiv_subtype_val_apply, DifferentialGeometry.mfderiv_subtype_val_apply]

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage

end

end SlabJointSmoothnessSource

section SlabSpatialJetsSource

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage

universe u
variable (P : OrientedThreeStage.{u})

private theorem localFrame_euclidean_eq_chartVector (p x : P.Carrier)
    (hx : x ∈ (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet)
    (i : Fin 3) :
    (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).localFrame
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i x = P.chartVector p x i := by
  rw [Trivialization.localFrame_apply_of_mem_baseSet _ _ hx]
  change _ = (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).symmL ℝ x _
  rw [Trivialization.symmL_apply _ hx]
  simp [Trivialization.basisAt]

theorem MetricSmoothUpTo.toSmoothMetricFamilyUpTo {g : ℝ → P.Metric} {J : Set ℝ}
    (hg : P.MetricSmoothUpTo g J) :
    SmoothMetricFamilyUpTo (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis g J := by
  intro p t ht
  obtain ⟨U, hU, hpU, hUb, V, hV, htV, A, hA, heq⟩ := hg p t ht
  refine ⟨U, hU, hpU, hUb, V, hV, htV, A, hA, ?_⟩
  intro s hs x hx i j
  rw [localFrame_euclidean_eq_chartVector P p x (hUb hx),
    localFrame_euclidean_eq_chartVector P p x (hUb hx)]
  exact heq s hs x hx i j

theorem MetricSmoothUpTo.exists_covariantComponent_extension
    {g : ℝ → P.Metric} {J : Set ℝ} (hg : P.MetricSmoothUpTo g J)
    (gRef : P.Metric) (p : P.Carrier) {t : ℝ} (ht : t ∈ J) (a : ℕ) :
    let e := trivializationAt ThreeSpace (TangentSpace ThreeModel) p
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let frame := e.localFrame b
    let chr := fun x => christoffelSymbolInFrame (leviCivitaConnection gRef)
      frame (e.isLocalFrameOn_localFrame_baseSet ThreeModel 1 b) x
    ∃ U : Set P.Carrier, IsOpen U ∧ p ∈ U ∧ U ⊆ e.baseSet ∧
      ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧
        ∃ A : ℝ × P.Carrier → (Fin (2 + a) → Fin 3) → ℝ,
          (∀ n, ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞
            (fun q => A q n) (V ×ˢ U)) ∧
          ∀ s ∈ V ∩ J, ∀ x ∈ U, ∀ n,
            A (s, x) n = iterCovComp (I := ThreeModel) frame chr
              (frameComp0S (metricTensorField (g s)) frame) a x n := by
  intro e b frame chr
  exact SmoothMetricFamily.exists_covariantComponent_extension (I := ThreeModel) b
    (hg.toSmoothMetricFamilyUpTo P) gRef p ht a

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage

end

end SlabSpatialJetsSource

section SlabTensorContinuitySource

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage

universe u
variable (P : OrientedThreeStage.{u})

theorem tensorFamily_normSq_continuousOn {r : ℕ} {J : Set ℝ} {g : ℝ → P.Metric}
    {A : (t : ℝ) → (x : P.Carrier) → Tensor0SSpace r ThreeModel x}
    (hg : tensor0SFamilyContinuousOnSet 2 J (fun t x => metricTensorField (g t) x))
    (hA : tensor0SFamilyContinuousOnSet r J A) :
    ContinuousOn (fun q : ℝ × P.Carrier => normSq0S (g q.1) q.2 r (A q.1 q.2))
      (J ×ˢ univ) := by
  intro q hq
  let e := trivializationAt ThreeSpace (TangentSpace ThreeModel) q.2
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hx : q.2 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q.2
  have hlocal : ContinuousOn
      (fun z : ℝ × P.Carrier => normSq0S (g z.1) z.2 r (A z.1 z.2))
      (J ×ˢ e.baseSet) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine DifferentialGeometry.CheegerGromovCompactness.normSq_continuous_in_frame
      (I := ThreeModel) (M := P.Carrier) (Q := ↥(J ×ˢ e.baseSet)) (d := 3) (r := r) b q.2
      (fun z => z.1.2) (fun z => g z.1.1)
      (fun z => A z.1.1 z.1.2) (fun z => z.2.2) ?_ ?_
    · intro i j
      have h := continuousOn_iff_continuous_domRestrict.mp
        (DifferentialGeometry.CheegerGromovCompactness.tensorFamily_frame_continuousOn
          (I := ThreeModel) (M := P.Carrier) hg q.2 b ![i, j])
      simp only [metricTensorField_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      exact h
    · intro n
      exact continuousOn_iff_continuous_domRestrict.mp
        (DifferentialGeometry.CheegerGromovCompactness.tensorFamily_frame_continuousOn
          (I := ThreeModel) (M := P.Carrier) hA q.2 b n)
  have hn : J ×ˢ e.baseSet ∈ 𝓝[J ×ˢ (univ : Set P.Carrier)] q := by
    rw [mem_nhdsWithin]
    refine ⟨univ ×ˢ e.baseSet, isOpen_univ.prod e.open_baseSet, ⟨mem_univ _, hx⟩, ?_⟩
    intro z hz
    exact ⟨hz.2.1, hz.1.2⟩
  exact (hlocal q ⟨hq.1, hx⟩).mono_of_mem_nhdsWithin hn

theorem ClosedSlab.riemannNorm_continuousOn {u v : ℝ} (G : P.ClosedSlab u v) :
    ContinuousOn (fun q : ℝ × P.Carrier =>
      Real.sqrt (normSq0S (G.flow.base.metric q.1) q.2 4 (G.flow.base.rm04 q.1 q.2)))
      (Icc u v ×ˢ univ) :=
  (P.tensorFamily_normSq_continuousOn G.equation.smoothMetric.metricTensor_cont
    G.equation.rm04Cont).sqrt

theorem ClosedSlab.curvature_bound {u v : ℝ} (G : P.ClosedSlab u v) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc u v, ∀ x : P.Carrier,
      Real.sqrt (normSq0S (G.flow.base.metric t) x 4 (G.flow.base.rm04 t x)) ≤ K := by
  have hcompact : IsCompact (Icc u v ×ˢ (univ : Set P.Carrier)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨K, hK⟩ := (hcompact.image_of_continuousOn (G.riemannNorm_continuousOn P)).bddAbove
  refine ⟨max K 0, le_max_right _ _, fun t ht x => ?_⟩
  exact (hK ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩).trans (le_max_left _ _)

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage

end

end SlabTensorContinuitySource

section SlabTimeTranslationSource

set_option autoImplicit false

noncomputable section

open Bundle Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage

universe u
variable {P : OrientedThreeStage.{u}}

theorem MetricSmoothUpTo.timeTranslate {g : ℝ → P.Metric} {J J' : Set ℝ}
    (hg : P.MetricSmoothUpTo g J) (a : ℝ)
    (hJ : MapsTo (fun t => t - a) J' J) :
    P.MetricSmoothUpTo (fun t => g (t - a)) J' := by
  intro p t ht
  obtain ⟨U, hU, hp, hUb, V, hV, htV, A, hA, hEq⟩ := hg p (t - a) (hJ ht)
  refine ⟨U, hU, hp, hUb, (fun s : ℝ => s - a) ⁻¹' V,
    hV.preimage (continuous_id.sub continuous_const), htV,
    (fun z i j => A (z.1 - a, z.2) i j), ?_, ?_⟩
  · intro i j
    have hmap : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) (𝓘(ℝ, ℝ).prod ThreeModel) ∞
        (fun z : ℝ × P.Carrier => (z.1 - a, z.2)) :=
      (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
    exact (hA i j).comp hmap.contMDiffOn (fun z hz => ⟨hz.1, hz.2⟩)
  · intro s hs x hx i j
    exact hEq (s - a) ⟨hs.1, hJ hs.2⟩ x hx i j

def translatedFlow {D : RealTimeInterval}
    (S : SolutionOn (I := ThreeModel) (M := P.Carrier) D)
    (a : ℝ) (D' : RealTimeInterval) :
    SolutionOn (I := ThreeModel) (M := P.Carrier) D' :=
  (S.timeShift (-a)).timeRestrict D'

private theorem translatedFlow_metric_eq {D : RealTimeInterval}
    (S : SolutionOn (I := ThreeModel) (M := P.Carrier) D)
    (a : ℝ) (D' : RealTimeInterval) :
    (translatedFlow S a D').base.metric = fun t => S.base.metric (t - a) := rfl

theorem translatedFlow_equation {D D' : RealTimeInterval}
    {S : SolutionOn (I := ThreeModel) (M := P.Carrier) D}
    (hS : IsSolutionOn S) (a : ℝ)
    (hcarrier : D'.carrier = {t | t - a ∈ D.carrier})
    (hregular : D'.regular = {t | t - a ∈ D.regular}) :
    IsSolutionOn (translatedFlow S a D') := by
  apply isSolutionOn_cast (isSolutionOn_timeShift hS (-a))
  · rw [hcarrier]
    ext t
    simp only [RealTimeInterval.timeShift_carrier, mem_ofPred_eq, sub_eq_add_neg]
  · rw [hregular]
    ext t
    simp only [RealTimeInterval.timeShift_regular, mem_ofPred_eq, sub_eq_add_neg]

def IncomingSlab.timeTranslate {s e : ℝ} (G : P.IncomingSlab s e) (a : ℝ) :
    P.IncomingSlab (s + a) (e + a) where
  lt := add_lt_add_left G.lt a
  flow := translatedFlow G.flow a _
  equation := translatedFlow_equation G.equation a
    (Set.preimage_sub_const_Ico a s e).symm (Set.preimage_sub_const_Ioo a s e).symm
  smoothUpTo := by
    simpa only [translatedFlow_metric_eq] using G.smoothUpTo.timeTranslate a
      (show MapsTo (fun t => t - a) (Ico (s + a) (e + a)) (Ico s e) from
        fun t ht => by rwa [← Set.preimage_sub_const_Ico a s e] at ht)

def ClosedSlab.timeTranslate {s e : ℝ} (G : P.ClosedSlab s e) (a : ℝ) :
    P.ClosedSlab (s + a) (e + a) where
  lt := add_lt_add_left G.lt a
  flow := translatedFlow G.flow a _
  equation := translatedFlow_equation G.equation a
    (Set.preimage_sub_const_Icc a s e).symm (Set.preimage_sub_const_Ioo a s e).symm
  smoothUpTo := by
    simpa only [translatedFlow_metric_eq] using G.smoothUpTo.timeTranslate a
      (show MapsTo (fun t => t - a) (Icc (s + a) (e + a)) (Icc s e) from
        fun t ht => by rwa [← Set.preimage_sub_const_Icc a s e] at ht)

@[simp] theorem IncomingSlab.timeTranslate_metric {s e : ℝ}
    (G : P.IncomingSlab s e) (a t : ℝ) :
    (G.timeTranslate a).flow.base.metric t = G.flow.base.metric (t - a) := rfl

@[simp] theorem ClosedSlab.timeTranslate_metric {s e : ℝ}
    (G : P.ClosedSlab s e) (a t : ℝ) :
    (G.timeTranslate a).flow.base.metric t = G.flow.base.metric (t - a) := rfl

theorem IncomingSlab.timeTranslate_metric_add {s e : ℝ}
    (G : P.IncomingSlab s e) (a t : ℝ) :
    (G.timeTranslate a).flow.base.metric (t + a) = G.flow.base.metric t := by
  rw [timeTranslate_metric, add_sub_cancel_right]

theorem ClosedSlab.timeTranslate_metric_add {s e : ℝ}
    (G : P.ClosedSlab s e) (a t : ℝ) :
    (G.timeTranslate a).flow.base.metric (t + a) = G.flow.base.metric t := by
  rw [timeTranslate_metric, add_sub_cancel_right]

theorem IncomingSlab.timeTranslate_initial_metric {s e : ℝ}
    (G : P.IncomingSlab s e) (a : ℝ) :
    (G.timeTranslate a).flow.base.metric (s + a) = G.flow.base.metric s :=
  G.timeTranslate_metric_add a s

theorem ClosedSlab.timeTranslate_initial_metric {s e : ℝ}
    (G : P.ClosedSlab s e) (a : ℝ) :
    (G.timeTranslate a).flow.base.metric (s + a) = G.flow.base.metric s :=
  G.timeTranslate_metric_add a s

@[simp] theorem IncomingSlab.timeTranslate_riemannNorm {s e : ℝ}
    (G : P.IncomingSlab s e) (a t : ℝ) (x : P.Carrier) :
    (G.timeTranslate a).riemannNorm t x = G.riemannNorm (t - a) x := rfl

theorem IncomingSlab.timeTranslate_singularEndpoint_iff {s e : ℝ}
    (G : P.IncomingSlab s e) (a : ℝ) :
    (G.timeTranslate a).SingularEndpoint ↔ G.SingularEndpoint := by
  constructor
  · intro h L hL d hd
    have hd' : d + a ∈ Ico (s + a) (e + a) :=
      ⟨add_le_add_left hd.1 a, add_lt_add_left hd.2 a⟩
    obtain ⟨t, ht, x, hx⟩ := h L hL (d + a) hd'
    refine ⟨t - a, ⟨?_, ?_⟩, x, ?_⟩
    · linarith [ht.1]
    · linarith [ht.2]
    · simpa only [timeTranslate_riemannNorm] using hx
  · intro h L hL d hd
    have hd' : d - a ∈ Ico s e := by
      constructor <;> linarith [hd.1, hd.2]
    obtain ⟨t, ht, x, hx⟩ := h L hL (d - a) hd'
    refine ⟨t + a, ⟨?_, ?_⟩, x, ?_⟩
    · linarith [ht.1]
    · linarith [ht.2]
    · simpa only [timeTranslate_riemannNorm, add_sub_cancel_right] using hx

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage

end

end SlabTimeTranslationSource
