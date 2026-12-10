module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.BelowScaleVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Invariance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.NoncollapseLocalization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.BufferedControl

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [T2Space M] [SigmaCompactSpace M]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

open DifferentialGeometry.RicciFlow.Noncollapsing (FlowMetricBall KappaNoncollapsedBelowScale)
open DifferentialGeometry.RicciFlow.Perelman (SpatiallyKappaNoncollapsedBelowScale kappaNoncollapsedBelowScale_of_metric_eqOn spatiallyKappaNoncollapsedBelowScale_of_metric_eqOn)

def surgeryRegion (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) : Set (Real × M) :=
  {p | ∃ V W : TangentSpace I p.2,
    (S'.metric p.1).inner p.2 V W ≠ (S.metric p.1).inner p.2 V W}

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem not_mem_surgeryRegion_iff (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (p : Real × M) :
    p ∉ surgeryRegion S S' ↔ ∀ V W : TangentSpace I p.2,
      (S'.metric p.1).inner p.2 V W = (S.metric p.1).inner p.2 V W := by
  rw [show p ∈ surgeryRegion S S' ↔ ∃ V W : TangentSpace I p.2,
      (S'.metric p.1).inner p.2 V W ≠ (S.metric p.1).inner p.2 V W from Set.mem_ofPred]
  constructor
  · intro h V W
    by_contra hne
    exact h ⟨V, W, hne⟩
  · rintro h ⟨V, W, hne⟩
    exact hne (h V W)

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem metric_eq_of_forall_not_mem_surgeryRegion (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {s : Real} (h : ∀ x : M, (s, x) ∉ surgeryRegion S S') :
    S'.metric s = S.metric s := by
  refine SmoothRiemannianMetric.ext_inner fun x v w => ?_
  exact ((not_mem_surgeryRegion_iff S S' (s, x)).1 (h x)) v w

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem surgeryRegion_self (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) :
    surgeryRegion S S = ∅ := by
  ext p
  rw [show p ∈ surgeryRegion S S ↔ ∃ V W : TangentSpace I p.2,
      (S.metric p.1).inner p.2 V W ≠ (S.metric p.1).inner p.2 V W from Set.mem_ofPred]
  simp

def surgeryRegionMissesParabolicBalls (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval)
    (rho : Real) : Prop :=
  ∀ (t : D.FlowTime) (r : Real), 0 < r → r ≤ rho →
    ∀ s ∈ Set.Icc ((t : Real) - r ^ 2) (t : Real), ∀ x : M, (s, x) ∉ surgeryRegion S S'

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem surgeryRegionMissesParabolicBalls_iff (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (rho : Real) :
    surgeryRegionMissesParabolicBalls S S' D rho ↔
      ∀ (t : D.FlowTime) (r : Real), 0 < r → r ≤ rho →
        ∀ s ∈ Set.Icc ((t : Real) - r ^ 2) (t : Real),
          S'.metric s = S.metric s := by
  constructor
  · intro h t r hr hrle s hs
    exact metric_eq_of_forall_not_mem_surgeryRegion S S' fun x => h t r hr hrle s hs x
  · intro h t r hr hrle s hs x
    rw [not_mem_surgeryRegion_iff]
    intro V W
    rw [h t r hr hrle s hs]

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem surgeryRegionMissesParabolicBalls_self (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (rho : Real) :
    surgeryRegionMissesParabolicBalls S S D rho := by
  intro t r hr hrle s hs x
  rw [surgeryRegion_self S]
  exact Set.notMem_empty (s, x)

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem exists_surgeryRegion_of_not_surgeryRegionMissesParabolicBalls
    (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) {rho : Real}
    (h : ¬ surgeryRegionMissesParabolicBalls S S' D rho) :
    ∃ (t : D.FlowTime) (r s : Real) (x : M), 0 < r ∧ r ≤ rho ∧
      s ∈ Set.Icc ((t : Real) - r ^ 2) (t : Real) ∧ (s, x) ∈ surgeryRegion S S' := by
  by_contra hc
  refine h ?_
  rw [surgeryRegionMissesParabolicBalls_iff]
  intro t r hr hrle s hs
  refine SmoothRiemannianMetric.ext_inner fun x v w => ?_
  by_contra hne
  exact hc ⟨t, r, s, x, hr, hrle, hs, ⟨v, w, hne⟩⟩

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem surgeryRegionMissesParabolicBalls_mono (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {rho rho' : Real} (h : rho ≤ rho')
    (hmiss : surgeryRegionMissesParabolicBalls S S' D rho') :
    surgeryRegionMissesParabolicBalls S S' D rho :=
  fun t r hr hrle => hmiss t r hr (le_trans hrle h)

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem surgeryRegionMissesParabolicBalls_comp (S S' S'' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (rho : Real) (h₁ : surgeryRegionMissesParabolicBalls S S' D rho)
    (h₂ : surgeryRegionMissesParabolicBalls S' S'' D rho) :
    surgeryRegionMissesParabolicBalls S S'' D rho := by
  have h₁' := (surgeryRegionMissesParabolicBalls_iff S S' rho).1 h₁
  have h₂' := (surgeryRegionMissesParabolicBalls_iff S' S'' rho).1 h₂
  exact (surgeryRegionMissesParabolicBalls_iff S S'' rho).2 fun t r hr hrle s hs => by
    rw [h₂' t r hr hrle s hs, h₁' t r hr hrle s hs]

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem metric_eq_of_surgeryRegionMissesParabolicBalls (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {rho : Real} (hrho : 0 < rho) (h : surgeryRegionMissesParabolicBalls S S' D rho)
    (t : D.FlowTime) :
    S'.metric (t : Real) = S.metric (t : Real) :=
  ((surgeryRegionMissesParabolicBalls_iff S S' rho).1 h) t rho hrho le_rfl (t : Real)
    ⟨by linarith [sq_nonneg rho], le_rfl⟩

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem metric_eq_of_surgeryRegionMissesParabolicBalls_of_mem
    (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) {rho s : Real} (hrho : 0 < rho)
    (h : surgeryRegionMissesParabolicBalls S S' D rho)
    (hs : ∃ t : D.FlowTime, (t : Real) - rho ^ 2 ≤ s ∧ s ≤ (t : Real)) :
    S'.metric s = S.metric s := by
  obtain ⟨t, ht⟩ := hs
  exact ((surgeryRegionMissesParabolicBalls_iff S S' rho).1 h) t rho hrho le_rfl s ht

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem metricDomination_of_surgeryRegionMissesParabolicBalls
    (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) {rho : Real}
    (h : surgeryRegionMissesParabolicBalls S S' D rho) :
    metricDomination S S' D rho := by
  intro t r hr hrle s hs x v
  rw [((surgeryRegionMissesParabolicBalls_iff S S' rho).1 h) t r hr hrle s hs]

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem surgeryRegionAgreesOnParabolicBalls_of_surgeryRegionMissesParabolicBalls
    (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) {rho : Real}
    (h : surgeryRegionMissesParabolicBalls S S' D rho) :
    surgeryRegionAgreesOnParabolicBalls S S' D rho := by
  intro t B' hr s hs
  refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun x _ v w => ?_⟩
  have hmetric := ((surgeryRegionMissesParabolicBalls_iff S S' rho).1 h) t B'.radius
    B'.radius_pos hr s hs
  rw [hmetric]

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem isSurgeryNoncollapsingStep_of_surgeryRegionMissesParabolicBalls
    (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) {rho : Real}
    (h : surgeryRegionMissesParabolicBalls S S' D rho) :
    isSurgeryNoncollapsingStep S S' D rho :=
  ⟨metricDomination_of_surgeryRegionMissesParabolicBalls S S' h,
    surgeryRegionAgreesOnParabolicBalls_of_surgeryRegionMissesParabolicBalls S S' h⟩

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem surgeryRegion_misses_parabolicBalls_of_agreesOn
    (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) {rho : Real}
    (h : surgeryRegionAgreesOnParabolicBalls S S' D rho) :
    ∀ (t : D.FlowTime) (B' : FlowMetricBall S' t), B'.radius ≤ rho →
      ∀ s ∈ Set.Icc ((t : Real) - B'.radius ^ 2) (t : Real),
        ∀ x ∈ B'.setAt s, (s, x) ∉ surgeryRegion S S' := by
  intro t B' hr s hs x hx
  obtain ⟨U, _hUopen, hball, hagree⟩ := h t B' hr s hs
  exact (not_mem_surgeryRegion_iff S S' (s, x)).2 (hagree x (hball hx))

theorem kappaNoncollapsedBelowScale_of_surgeryRegionMisses
    (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (kappa rho : Real)
    (h : KappaNoncollapsedBelowScale S D kappa rho)
    (hmiss : surgeryRegionMissesParabolicBalls S S' D rho) :
    KappaNoncollapsedBelowScale S' D kappa rho :=
  kappaNoncollapsedBelowScale_of_isSurgeryNoncollapsingStep S S' kappa rho h
    (isSurgeryNoncollapsingStep_of_surgeryRegionMissesParabolicBalls S S' hmiss)

theorem spatiallyKappaNoncollapsedBelowScale_of_surgeryRegionMisses
    (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (kappa rho : Real)
    (h : SpatiallyKappaNoncollapsedBelowScale S D kappa rho)
    (hmiss : surgeryRegionMissesParabolicBalls S S' D rho) :
    SpatiallyKappaNoncollapsedBelowScale S' D kappa rho :=
  spatiallyKappaNoncollapsedBelowScale_of_isSurgeryNoncollapsingStep S S' kappa rho h
    (isSurgeryNoncollapsingStep_of_surgeryRegionMissesParabolicBalls S S' hmiss)

end DifferentialGeometry.RicciFlow.Surgery

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

section OldData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
variable [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 M]
variable [T2Space M] [SigmaCompactSpace M]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

open DifferentialGeometry.RicciFlow.Noncollapsing (KappaNoncollapsedBelowScale FlowMetricBall)
open DifferentialGeometry.RicciFlow.Perelman (mul_pow_le_volume_toReal_of_kappaNoncollapsedBelowScale)

def _root_.DifferentialGeometry.RicciFlow.Surgery.StandardCap.OldData.noncollapsingBelowScale (d : StandardCap.OldData)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (rho : Real) : Prop :=
  KappaNoncollapsedBelowScale S D d.noncollapsing rho

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.StandardCap.OldData.noncollapsingBelowScale_iff (d : StandardCap.OldData)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M)) (rho : Real) :
    d.noncollapsingBelowScale S D rho ↔ KappaNoncollapsedBelowScale S D d.noncollapsing rho :=
  Iff.rfl

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.StandardCap.OldData.noncollapsingBelowScale_of_surgeryRegionMisses (d : StandardCap.OldData)
    (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M)) (rho : Real)
    (h : d.noncollapsingBelowScale S D rho)
    (hmiss : surgeryRegionMissesParabolicBalls S S' D rho) :
    d.noncollapsingBelowScale S' D rho :=
  kappaNoncollapsedBelowScale_of_isSurgeryNoncollapsingStep S S' d.noncollapsing rho h
    (isSurgeryNoncollapsingStep_of_surgeryRegionMissesParabolicBalls S S' hmiss)

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.StandardCap.OldData.noncollapsingBelowScale_of_isSurgeryNoncollapsingStep (d : StandardCap.OldData)
    (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M)) (rho : Real)
    (h : d.noncollapsingBelowScale S D rho)
    (hstep : isSurgeryNoncollapsingStep S S' D rho) :
    d.noncollapsingBelowScale S' D rho :=
  kappaNoncollapsedBelowScale_of_isSurgeryNoncollapsingStep S S' d.noncollapsing rho h hstep

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.StandardCap.OldData.mul_pow_le_volume_toReal_of_noncollapsingBelowScale (d : StandardCap.OldData)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M)) {rho : Real}
    (h : d.noncollapsingBelowScale S D rho) {t : D.FlowTime} (B : FlowMetricBall S t)
    (hr : B.radius ≤ rho) (hB : B.IsRmControlled) (hvol : B.volume ≠ ⊤) :
    d.noncollapsing * B.radius ^ Module.finrank Real DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≤ (B.volume).toReal :=
  mul_pow_le_volume_toReal_of_kappaNoncollapsedBelowScale S h B hr hB hvol

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.StandardCap.OldData.not_noncollapsingBelowScale_of_volume_toReal_lt (d : StandardCap.OldData)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M)) {rho : Real} {t : D.FlowTime}
    (B : FlowMetricBall S t) (hr : B.radius ≤ rho) (hB : B.IsRmControlled)
    (hvol : B.volume ≠ ⊤)
    (hlt : (B.volume).toReal < d.noncollapsing * B.radius ^ Module.finrank Real DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :
    ¬ d.noncollapsingBelowScale S D rho := fun h =>
  absurd (StandardCap.OldData.mul_pow_le_volume_toReal_of_noncollapsingBelowScale d S h B hr hB hvol)
    (not_le_of_gt hlt)

end OldData

section Data

theorem exists_oldData_noncollapsing_eq (v : Real) (hv : 0 < v) :
    ∃ d : StandardCap.OldData, d.noncollapsing = v :=
  ⟨{ horizon := 1
     horizon_pos := one_pos
     initialParameter := 1
     initialParameter_pos := one_pos
     epsilon := 1
     epsilon_pos := one_pos
     comparisonConstant := 1
     comparisonConstant_pos := one_pos
     volumeConstant := 1
     volumeConstant_pos := one_pos
     scaleLower := 1
     scaleLower_pos := one_pos
     noncollapsing := v
     noncollapsing_pos := hv
     olderLength := 1
     olderLength_pos := one_pos
     energyBound := 1
     olderLength_le_energy := le_rfl }, rfl⟩

end Data

section OldDataCountermodel

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
variable [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 M]
variable [T2Space M] [SigmaCompactSpace M]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

open DifferentialGeometry.RicciFlow.Noncollapsing (KappaNoncollapsedBelowScale FlowMetricBall)
open DifferentialGeometry.RicciFlow.Perelman (mul_pow_le_volume_toReal_of_kappaNoncollapsedBelowScale)

theorem exists_oldData_noncollapsing_not_noncollapsingBelowScale
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M)) {rho v : Real} (hv : 0 < v)
    {t : D.FlowTime} (B : FlowMetricBall S t) (hr : B.radius ≤ rho)
    (hB : B.IsRmControlled) (hvol : B.volume ≠ ⊤)
    (hlt : (B.volume).toReal < v * B.radius ^ Module.finrank Real DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :
    ∃ d : StandardCap.OldData, d.noncollapsing = v ∧ ¬ d.noncollapsingBelowScale S D rho := by
  obtain ⟨d, hd⟩ := exists_oldData_noncollapsing_eq v hv
  exact ⟨d, hd, fun h => d.not_noncollapsingBelowScale_of_volume_toReal_lt S
    B hr hB hvol (by rw [hd]; exact hlt) h⟩

end OldDataCountermodel

end DifferentialGeometry.RicciFlow.Surgery.Contract
