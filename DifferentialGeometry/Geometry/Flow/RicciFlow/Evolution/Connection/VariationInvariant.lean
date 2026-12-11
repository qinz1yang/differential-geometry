module

public import DifferentialGeometry.Geometry.Connection.MetricTrace.NormBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.InitialConnectionDifference
public import DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.TensorProductNorm
public import DifferentialGeometry.Geometry.Curvature.Riemann.Tensor

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.MetricTrace

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Filter Set DifferentialGeometry.Geometry.TensorField
open scoped _root_.Manifold ContDiff _root_.Topology _root_.Bundle BigOperators

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M]
  [SigmaCompactSpace M] [T2Space M]

def nablaRicci
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (s : Real) (y : M) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 y :=
  metricNablaRic (I := I) (M := M) (S.metric s) y

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem nablaRicTraceAt_nablaRicci
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (s : Real)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {y : M} (basis : Module.Basis Idx Real (TangentSpace I y))
    (gInv : Idx → Idx → Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (M := M) (S.metric s) y basis gInv) :
    NablaRicTraceAt (I := I) basis gInv
      (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S s 1 y) (nablaRicci (I := I) S s y) := by
  have h := DifferentialGeometry.Geometry.Curvature.Metric.levi_civita_covariant_ricci_eq_riemann_trace (I := I) (M := M)
    (S.metric s) basis gInv hinv
  intro A B C
  exact h A B C

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [IsManifold I 1 M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem exists_metricOrthonormalBasis
    (g : SmoothRiemannianMetric I M) (y : M) :
    ∃ b : Module.Basis (Fin (Module.finrank Real (TangentSpace I y))) Real
        (TangentSpace I y),
      ∀ i j, g.inner y (b i) (b j) = if i = j then (1 : Real) else 0 := by
  classical
  let Dat := (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g y).metric
  let _ : InnerProductSpace.Core Real (TangentSpace I y) := Dat.toCore
  let _ : NormedAddCommGroup (TangentSpace I y) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I y) _ _ _ Dat.toCore
  let _ : InnerProductSpace Real (TangentSpace I y) :=
    @InnerProductSpace.ofCore Real (TangentSpace I y) _ _ _ Dat.toCore.toCore
  let ob := stdOrthonormalBasis Real (TangentSpace I y)
  refine ⟨ob.toBasis, ?_⟩
  intro i j
  have hinner : Inner.inner Real (ob i) (ob j) = Dat.inner (ob i) (ob j) :=
    DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner Dat (ob i) (ob j)
  change g.inner y (ob.toBasis i) (ob.toBasis j) = if i = j then (1 : Real) else 0
  rw [← DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner
    (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g y) (ob.toBasis i) (ob.toBasis j)]
  change Dat.inner (ob i) (ob j) = if i = j then (1 : Real) else 0
  rw [← hinner]
  exact ob.inner_eq_ite i j

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [IsManifold I 1 M] [SigmaCompactSpace M] [T2Space M] in
private theorem metricInverseInBasis_identity_of_orthonormal
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {y : M}
    (b : Module.Basis Idx Real (TangentSpace I y))
    (hON : ∀ i j, g.inner y (b i) (b j) = if i = j then (1 : Real) else 0) :
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g y b (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) := by
  intro i j
  constructor <;> simp [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hON]

private def nablaRicTraceSlots : Equiv.Perm (Fin 5) where
  toFun := ![2, 0, 3, 4, 1]
  invFun := ![1, 4, 0, 2, 3]
  left_inv := by decide
  right_inv := by decide

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [SigmaCompactSpace M]
  [T2Space M] in
omit [IsManifold I 1 M] in
private theorem normSq0S_le_of_nablaRicTraceAt
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {y : M}
    (basis : Module.Basis Idx Real (TangentSpace I y))
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g y basis (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    (NRm : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 5 y)
    (NRic : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 y)
    (htrace : NablaRicTraceAt (I := I) basis (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) NRm NRic) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y 3 NRic ≤
      (Fintype.card Idx : Real) ^ 5 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y 5 NRm := by
  classical
  have htraceTensor : NRic = metricTraceFirstTwo0STensor (I := I) g
      (NRm.domDomCongr nablaRicTraceSlots) := by
    refine tensor0SSpace_ext (𝕜 := Real) (I := I) (M := M) 3 y ?_
    intro slots
    rw [show slots = vec3 (I := I) (slots 0) (slots 1) (slots 2) from by
      funext a
      fin_cases a <;> rfl]
    rw [htrace (slots 0) (slots 1) (slots 2)]
    have hterm : ∀ i j : Idx,
        (NRm.domDomCongr nablaRicTraceSlots)
            (metricTraceInput (I := I) (basis i) (basis j)
              (vec3 (I := I) (slots 0) (slots 1) (slots 2))) =
          NRm (vec5 (I := I) (slots 0) (basis i) (slots 1) (slots 2) (basis j)) := by
      intro i j
      rw [Tensor0SSpace.domDomCongr_apply]
      congr 1
      funext a
      rw [metricTraceInput_apply]
      fin_cases a <;> simp [vec3, vec5, nablaRicTraceSlots]
    rw [metricTraceFirstTwo0STensor_apply,
      metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis
        (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) hinv]
    unfold metricTrace0S2InBasis
    simp only [hterm]
  have hnorm := trace_normSq_rank_le (I := I) (M := M) g (s := 3)
    (T := NRm.domDomCongr nablaRicTraceSlots)
  rw [← htraceTensor] at hnorm
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.normSq0S_domDomCongr (I := I) g y basis hinv nablaRicTraceSlots NRm] at hnorm
  have hcard : (Fintype.card Idx : Real) = (Module.finrank Real E : Real) := by
    rw [← Module.finrank_eq_card_basis basis]
    rfl
  simpa only [hcard, Nat.reduceAdd] using hnorm

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem nablaRicciNormBoundOn_nablaRicci
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) :
    NablaRicciNormBoundOn (I := I) S T
      (Real.sqrt ((Module.finrank Real E : Real) ^ 5)) (nablaRicci (I := I) S) := by
  classical
  intro s _ y
  obtain ⟨b, hON⟩ := exists_metricOrthonormalBasis (I := I) (S.metric s) y
  have hinv := metricInverseInBasis_identity_of_orthonormal (I := I) (S.metric s) b hON
  have htrace := nablaRicTraceAt_nablaRicci (I := I) S s b
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric
      (Idx := Fin (Module.finrank Real (TangentSpace I y)))) hinv
  have hbound := normSq0S_le_of_nablaRicTraceAt (I := I) (S.metric s) b hinv
    (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S s 1 y) (nablaRicci (I := I) S s y) htrace
  have hcard : (Fintype.card (Fin (Module.finrank Real (TangentSpace I y))) : Real) =
      (Module.finrank Real E : Real) := by
    rw [Fintype.card_fin]
    rfl
  rw [hcard] at hbound
  have hfinal : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric s) y 3 (nablaRicci (I := I) S s y) ≤
      (Module.finrank Real E : Real) ^ 5 *
        nablaKRm04NormSqIntrinsic (I := I) S 1 s y := hbound
  calc Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric s) y 3 (nablaRicci (I := I) S s y))
      ≤ Real.sqrt ((Module.finrank Real E : Real) ^ 5 *
          nablaKRm04NormSqIntrinsic (I := I) S 1 s y) := Real.sqrt_le_sqrt hfinal
    _ = Real.sqrt ((Module.finrank Real E : Real) ^ 5) *
          Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S 1 s y) :=
        Real.sqrt_mul (by positivity) _

def koszulRicciCovector {y : M}
    (NRy : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 y)
    (u w : TangentSpace I y) : TangentSpace I y →ₗ[Real] Real where
  toFun v :=
    -NRy (vec3 (I := I) u w v) - NRy (vec3 (I := I) w u v)
      + NRy (vec3 (I := I) v u w)
  map_add' := by
    intro a b
    have h1 := NRy.map_update_add (vec3 (I := I) u w a) 2 a b
    have h2 := NRy.map_update_add (vec3 (I := I) w u a) 2 a b
    have h3 := NRy.map_update_add (vec3 (I := I) a u w) 0 a b
    simp only [vec3_update_two, vec3_update_zero] at h1 h2 h3
    rw [h1, h2, h3]
    ring
  map_smul' := by
    intro c a
    have h1 := NRy.map_update_smul (vec3 (I := I) u w a) 2 c a
    have h2 := NRy.map_update_smul (vec3 (I := I) w u a) 2 c a
    have h3 := NRy.map_update_smul (vec3 (I := I) a u w) 0 c a
    simp only [vec3_update_two, vec3_update_zero] at h1 h2 h3
    rw [h1, h2, h3]
    simp only [RingHom.id_apply, smul_eq_mul]
    ring

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] in
omit [IsManifold I 1 M] in
@[simp] theorem koszulRicciCovector_apply {y : M}
    (NRy : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 y)
    (u w v : TangentSpace I y) :
    koszulRicciCovector (I := I) NRy u w v =
      -NRy (vec3 (I := I) u w v) - NRy (vec3 (I := I) w u v)
        + NRy (vec3 (I := I) v u w) := rfl

def connectionVariationSpeed
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (s : Real) (y : M)
    (u w : TangentSpace I y) : TangentSpace I y :=
  DifferentialGeometry.Geometry.Metric.metricSharp (I := I) (S.metric s) y
    (koszulRicciCovector (I := I) (nablaRicci (I := I) S s y) u w)

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem connectionVariationKoszulOn_connectionVariationSpeed
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) :
    ConnectionVariationKoszulOn (I := I) S T
      (connectionVariationSpeed (I := I) S) (nablaRicci (I := I) S) := by
  intro s _ y u w v
  exact DifferentialGeometry.Geometry.Metric.inner_metricSharp (I := I) (S.metric s) y
    (koszulRicciCovector (I := I) (nablaRicci (I := I) S s y) u w) v

def ConnectionDifferenceTimeDerivativeOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (Z : Real → (y : M) → TangentSpace I y → TangentSpace I y → TangentSpace I y) :
    Prop :=
  ∀ s ∈ Set.Icc (0 : Real) T, ∀ x : M, ∀ u w v : TangentSpace I x,
    HasDerivWithinAt
      (fun r : Real => (S.metric 0).inner x
        (CovariantDerivative.difference
          (leviCivitaConnection (I := I) (S.metric r))
          (leviCivitaConnection (I := I) (S.metric 0)) x u w) v)
      ((S.metric 0).inner x (Z s x u w) v) (Set.Icc (0 : Real) T) s

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [IsManifold I 1 M]
  [SigmaCompactSpace M] in
private theorem connectionDifference_metric_zero_self
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (x : M) (u w : TangentSpace I x) :
    CovariantDerivative.difference
        (leviCivitaConnection (I := I) (S.metric 0))
        (leviCivitaConnection (I := I) (S.metric 0)) x u w = 0 := by
  have h := congrFun
    (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_self
      (I := I) (S.metric 0)) x
  have h2 := congrArg
    (fun A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x =>
      A u w) h
  simpa [DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference] using h2

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [IsManifold I 1 M]
  [SigmaCompactSpace M] in
theorem connectionDifferenceTimeIntegralOn_of_hasDerivWithinAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) {T : Real}
    {Z : Real → (y : M) → TangentSpace I y → TangentSpace I y → TangentSpace I y}
    (hderiv : ConnectionDifferenceTimeDerivativeOn (I := I) S T Z)
    (hcont : ∀ x : M, ∀ u w v : TangentSpace I x,
      ContinuousOn (fun s : Real => (S.metric 0).inner x (Z s x u w) v)
        (Set.Icc (0 : Real) T)) :
    ConnectionDifferenceTimeIntegralOn (I := I) S T Z := by
  intro t ht x u w v
  obtain ⟨ht0, htT⟩ := ht
  have hsub : Set.Icc (0 : Real) t ⊆ Set.Icc (0 : Real) T :=
    Set.Icc_subset_Icc le_rfl htT
  have hint : IntervalIntegrable
      (fun s : Real => (S.metric 0).inner x (Z s x u w) v)
      MeasureTheory.volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht0.le]
    exact (hcont x u w v).mono hsub
  refine ⟨hint, ?_⟩
  have hpair : ∀ s ∈ Set.Icc (0 : Real) T,
      HasDerivWithinAt
        (fun r : Real => (S.metric 0).inner x
          (CovariantDerivative.difference
            (leviCivitaConnection (I := I) (S.metric r))
            (leviCivitaConnection (I := I) (S.metric 0)) x u w) v)
        ((S.metric 0).inner x (Z s x u w) v) (Set.Icc (0 : Real) T) s :=
    fun s hs => hderiv s hs x u w v
  have hcontF : ContinuousOn
      (fun r : Real => (S.metric 0).inner x
        (CovariantDerivative.difference
          (leviCivitaConnection (I := I) (S.metric r))
          (leviCivitaConnection (I := I) (S.metric 0)) x u w) v)
      (Set.Icc (0 : Real) t) := by
    intro s hs
    exact ((hpair s (hsub hs)).continuousWithinAt).mono hsub
  have hright : ∀ s ∈ Set.Ioo (0 : Real) t,
      HasDerivWithinAt
        (fun r : Real => (S.metric 0).inner x
          (CovariantDerivative.difference
            (leviCivitaConnection (I := I) (S.metric r))
            (leviCivitaConnection (I := I) (S.metric 0)) x u w) v)
        ((S.metric 0).inner x (Z s x u w) v) (Set.Ioi s) s := by
    intro s hs
    have hsT : s < T := lt_of_lt_of_le hs.2 htT
    have hnhds : Set.Icc (0 : Real) T ∈ nhds s := Icc_mem_nhds hs.1 hsT
    exact ((hpair s ⟨hs.1.le, hsT.le⟩).hasDerivAt hnhds).hasDerivWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    ht0.le hcontF hright hint
  rw [hftc]
  simp [connectionDifference_metric_zero_self (I := I) S x u w]

end DifferentialGeometry.RicciFlow
