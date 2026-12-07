module

public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.FirstNull.Basic
public import DifferentialGeometry.Topology.Order.FirstZero
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.FirstNull.Signs

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Parabolic

noncomputable section

section TensorFirstNullCompactnessSource

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Topology

open DifferentialGeometry.Geometry.Operator

open Bundle DifferentialGeometry.Tensor0SBundle Set
open Filter
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]

structure TensorFirstNullCompactnessOn
    (G : Real -> SmoothRiemannianMetric I M)
    (S : TwoTensorFamily (I := I) (M := M))
    (epsilon delta t0 : Real) : Prop where
  firstNull_of_failure :
    (∀ x, TwoTensorPositiveDefiniteAt (I := I) (M := M)
      (tensorBarrierFamily (I := I) (M := M) G S epsilon delta t0 t0) x) ->
    (¬ TwoTensorFamilyNonnegativeOn (I := I) (M := M)
      (tensorBarrierFamily (I := I) (M := M) G S epsilon delta t0)
      (Set.Icc t0 (t0 + delta))) ->
    Nonempty (TensorFirstNullData (I := I) (M := M) G S epsilon delta t0)

namespace TensorFirstNullCompactnessOn

omit [IsManifold I 2 M] in
theorem of_section
    (G : Real -> SmoothRiemannianMetric I M)
    (S : TwoTensorSecFamily (I := I) (M := M))
    (epsilon delta t0 : Real)
    (hcompact :
      IsCompact
        (Set.univ :
          Set (MetricUnitTangentSlab (I := I) (M := M) G t0 (t0 + delta))))
    (hunit_cont :
      Continuous
        (barrierUnitQuad (I := I) (M := M) G
          (twoTensorSecToFamily (I := I) (M := M) S)
          epsilon delta t0 t0 (t0 + delta)))
    (hfixed_cont :
      ∀ x (v : TangentSpace I x),
        ContinuousOn
          (fun t : Real =>
            tensorBarrierFamily (I := I) (M := M) G
              (twoTensorSecToFamily (I := I) (M := M) S)
              epsilon delta t0 t x v v)
          (Set.Icc t0 (t0 + delta))) :
    TensorFirstNullCompactnessOn (I := I) (M := M) G
      (twoTensorSecToFamily (I := I) (M := M) S) epsilon delta t0 := by
  classical
  let Sraw : TwoTensorFamily (I := I) (M := M) :=
    twoTensorSecToFamily (I := I) (M := M) S
  let B : TwoTensorFamily (I := I) (M := M) :=
    tensorBarrierFamily (I := I) (M := M) G Sraw epsilon delta t0
  let slab := MetricUnitTangentSlab (I := I) (M := M) G t0 (t0 + delta)
  let φ : slab -> Real :=
    barrierUnitQuad (I := I) (M := M) G Sraw epsilon delta t0 t0 (t0 + delta)
  refine ⟨?_⟩
  intro hinit_pos hfail
  have htime : Continuous (fun p : slab => p.1.1) :=
    metricUnitSlab_timeVal_cont (I := I) (M := M) G t0 (t0 + delta)
  have h0 : ∀ p : slab, p.1.1 = t0 -> 0 < φ p := by
    intro p hp
    have hvne : MetricUnitTangent.vec (I := I) (M := M) p.2 ≠ 0 := by
      intro hv
      have hbad : (0 : Real) = 1 := by
        simpa [hv] using MetricUnitTangent.unit (I := I) (M := M) p.2
      norm_num at hbad
    have hpos := hinit_pos (MetricUnitTangent.base (I := I) (M := M) p.2)
      (MetricUnitTangent.vec (I := I) (M := M) p.2) hvne
    simpa [φ, barrierUnitQuad, B, Sraw, hp] using hpos
  have hneg : ∃ p : slab, p.1.1 ∈ Set.Icc t0 (t0 + delta) ∧ φ p < 0 := by
    obtain ⟨pbad, hpbad⟩ :=
      failure_unitSlab (I := I) (M := M) G S epsilon delta t0 t0
        (t0 + delta) hfail
    exact ⟨pbad, pbad.1.2, hpbad⟩
  have hbelow : ∀ p : slab, p.1.1 ∈ Set.Ioc t0 (t0 + delta) -> φ p < 0 ->
      ∀ᶠ s in nhdsWithin (p.1.1) (Set.Iio (p.1.1)),
        s ∈ Set.Icc t0 (t0 + delta) ∧
          ∃ q : slab, q.1.1 = s ∧ φ q < 0 := by
    intro p hpIoc hpneg
    let x : M := MetricUnitTangent.base (I := I) (M := M) p.2
    let v : TangentSpace I x := MetricUnitTangent.vec (I := I) (M := M) p.2
    have hpIcc : p.1.1 ∈ Set.Icc t0 (t0 + delta) := ⟨hpIoc.1.le, hpIoc.2⟩
    have hcontAt : ContinuousWithinAt (fun s : Real => B s x v v)
        (Set.Icc t0 (t0 + delta)) p.1.1 :=
      (hfixed_cont x v).continuousWithinAt hpIcc
    have hnegB : B p.1.1 x v v < 0 := by
      simpa [φ, barrierUnitQuad, B, Sraw, x, v] using hpneg
    have hpre : {s : Real | B s x v v < 0} ∈
        nhdsWithin p.1.1 (Set.Icc t0 (t0 + delta)) :=
      hcontAt.preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds hnegB)
    obtain ⟨U, hU, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
    have hU' : U ∩ Set.Ioi t0 ∈ 𝓝 p.1.1 :=
      inter_mem hU (Ioi_mem_nhds hpIoc.1)
    filter_upwards [nhdsWithin_le_nhds hU', self_mem_nhdsWithin] with s hs hst
    have hsI : s ∈ Set.Icc t0 (t0 + delta) :=
      ⟨hs.2.le, hst.le.trans hpIoc.2⟩
    have hsneg : B s x v v < 0 := hUsub ⟨hs.1, hsI⟩
    obtain ⟨q, hqtime, hqneg⟩ :=
      negBarrier_unitSlab (I := I) (M := M) G S epsilon delta t0 t0
        (t0 + delta) s hsI x v hsneg
    exact ⟨hsI, q, hqtime, hqneg⟩
  obtain ⟨p1, hp1t, hp1null, hp1nonneg⟩ :=
    DifferentialGeometry.Topology.exists_first_zero_of_compact_time htime hunit_cont hcompact
      h0 hneg hbelow
  let t1 : Real := p1.1.1
  let x1 : M := MetricUnitTangent.base (I := I) (M := M) p1.2
  let v1 : TangentSpace I x1 := MetricUnitTangent.vec (I := I) (M := M) p1.2
  have hv1_ne : v1 ≠ 0 := by
    intro hv
    have hbad : (0 : Real) = 1 := by
      simpa [v1, hv] using MetricUnitTangent.unit (I := I) (M := M) p1.2
    norm_num at hbad
  refine Nonempty.intro
    { t1 := t1
      x1 := x1
      v := v1
      t1_mem := hp1t
      v_ne_zero := hv1_ne
      unit := MetricUnitTangent.unit (I := I) (M := M) p1.2
      nonnegative_until := ?_
      null := ?_ }
  · intro t ht x v
    by_contra hnot
    have hnegV : B t x v v < 0 := lt_of_not_ge hnot
    obtain ⟨u, hunitu, hnegu⟩ :=
      negBarrier_unit (I := I) (M := M) G S epsilon delta t0 t x v
        (by simpa [B, Sraw] using hnegV)
    have htfull : t ∈ Set.Icc t0 (t0 + delta) := ⟨ht.1, ht.2.trans hp1t.2⟩
    let q : slab :=
      ⟨⟨t, htfull⟩, (⟨(⟨x, u⟩ : TangentBundle I M), hunitu⟩ :
        MetricUnitTangent (I := I) (M := M) (G t))⟩
    have hqnonneg : 0 ≤ φ q := hp1nonneg q ⟨ht.1, ht.2⟩
    have hqu : 0 ≤ B t x u u := by
      simpa [φ, barrierUnitQuad, q, B, Sraw] using hqnonneg
    have hqu' : B t x u u < 0 := by simpa [B, Sraw] using hnegu
    linarith
  · simpa [φ, barrierUnitQuad, B, Sraw, t1, x1, v1] using hp1null

end TensorFirstNullCompactnessOn

namespace TensorFirstNullCompactnessOn

omit [IsManifold I 2 M] in
theorem of_section_timeSlab
    (G : Real -> SmoothRiemannianMetric I M)
    (S : TwoTensorSecFamily (I := I) (M := M))
    (epsilon delta t0 : Real)
    (hcompact :
      IsCompact
        (Set.univ :
          Set (MetricUnitTangentTimeSlab (I := I) (M := M) G
            (Set.Icc t0 (t0 + delta)))))
    (hunit_cont :
      Continuous
        (barrierTimeSlabQuad (I := I) (M := M) G
          (twoTensorSecToFamily (I := I) (M := M) S)
          epsilon delta t0 (Set.Icc t0 (t0 + delta))))
    (hfixed_cont :
      ∀ x (v : TangentSpace I x),
        ContinuousOn
          (fun t : Real =>
            tensorBarrierFamily (I := I) (M := M) G
              (twoTensorSecToFamily (I := I) (M := M) S)
              epsilon delta t0 t x v v)
          (Set.Icc t0 (t0 + delta))) :
    TensorFirstNullCompactnessOn (I := I) (M := M) G
      (twoTensorSecToFamily (I := I) (M := M) S) epsilon delta t0 := by
  classical
  let Sraw : TwoTensorFamily (I := I) (M := M) :=
    twoTensorSecToFamily (I := I) (M := M) S
  let B : TwoTensorFamily (I := I) (M := M) :=
    tensorBarrierFamily (I := I) (M := M) G Sraw epsilon delta t0
  let K : Set Real := Set.Icc t0 (t0 + delta)
  let slab := MetricUnitTangentTimeSlab (I := I) (M := M) G K
  let φ : slab -> Real :=
    barrierTimeSlabQuad (I := I) (M := M) G Sraw epsilon delta t0 K
  refine ⟨?_⟩
  intro hinit_pos hfail
  have htime : Continuous (fun p : slab => MetricUnitTangentTimeSlab.time (I := I) (M := M) p) :=
    metricUnitTimeSlab_timeVal_cont (I := I) (M := M) G K
  have h0 : ∀ p : slab, MetricUnitTangentTimeSlab.time (I := I) (M := M) p = t0 -> 0 < φ p := by
    intro p hp
    have hvne : MetricUnitTangentTimeSlab.vec (I := I) (M := M) p ≠ 0 := by
      intro hv
      have hbad : (0 : Real) = 1 := by
        simpa [hv] using MetricUnitTangentTimeSlab.unit (I := I) (M := M) p
      norm_num at hbad
    have hpos := hinit_pos (MetricUnitTangentTimeSlab.base (I := I) (M := M) p)
      (MetricUnitTangentTimeSlab.vec (I := I) (M := M) p) hvne
    simpa [φ, barrierTimeSlabQuad, B, Sraw, hp] using hpos
  have hneg : ∃ p : slab, MetricUnitTangentTimeSlab.time (I := I) (M := M) p ∈ K ∧ φ p < 0 := by
    obtain ⟨pbad, hpbad⟩ :=
      failure_timeSlab (I := I) (M := M) G S epsilon delta t0 (K := K) hfail
    exact ⟨pbad, MetricUnitTangentTimeSlab.time_mem (I := I) (M := M) pbad, hpbad⟩
  have hbelow : ∀ p : slab,
      MetricUnitTangentTimeSlab.time (I := I) (M := M) p ∈ Set.Ioc t0 (t0 + delta) ->
      φ p < 0 ->
      ∀ᶠ s in nhdsWithin (MetricUnitTangentTimeSlab.time (I := I) (M := M) p)
        (Set.Iio (MetricUnitTangentTimeSlab.time (I := I) (M := M) p)),
        s ∈ K ∧ ∃ q : slab,
          MetricUnitTangentTimeSlab.time (I := I) (M := M) q = s ∧ φ q < 0 := by
    intro p hpIoc hpneg
    let x : M := MetricUnitTangentTimeSlab.base (I := I) (M := M) p
    let v : TangentSpace I x := MetricUnitTangentTimeSlab.vec (I := I) (M := M) p
    have hpIcc : MetricUnitTangentTimeSlab.time (I := I) (M := M) p ∈ Set.Icc t0 (t0 + delta) :=
      ⟨hpIoc.1.le, hpIoc.2⟩
    have hcontAt : ContinuousWithinAt (fun s : Real => B s x v v)
        (Set.Icc t0 (t0 + delta)) (MetricUnitTangentTimeSlab.time (I := I) (M := M) p) :=
      (hfixed_cont x v).continuousWithinAt hpIcc
    have hnegB : B (MetricUnitTangentTimeSlab.time (I := I) (M := M) p) x v v < 0 := by
      simpa [φ, barrierTimeSlabQuad, B, Sraw, x, v] using hpneg
    have hpre : {s : Real | B s x v v < 0} ∈
        nhdsWithin (MetricUnitTangentTimeSlab.time (I := I) (M := M) p)
          (Set.Icc t0 (t0 + delta)) :=
      hcontAt.preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds hnegB)
    obtain ⟨U, hU, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
    have hU' : U ∩ Set.Ioi t0 ∈ 𝓝 (MetricUnitTangentTimeSlab.time (I := I) (M := M) p) :=
      inter_mem hU (Ioi_mem_nhds hpIoc.1)
    filter_upwards [nhdsWithin_le_nhds hU', self_mem_nhdsWithin] with s hs hst
    have hsI : s ∈ Set.Icc t0 (t0 + delta) :=
      ⟨hs.2.le, hst.le.trans hpIoc.2⟩
    have hsneg : B s x v v < 0 := hUsub ⟨hs.1, hsI⟩
    obtain ⟨q, hqtime, hqneg⟩ :=
      negBarrier_timeSlab (I := I) (M := M) G S epsilon delta t0 s (K := K) hsI x v hsneg
    exact ⟨hsI, q, hqtime, hqneg⟩
  obtain ⟨p1, hp1t, hp1null, hp1nonneg⟩ :=
    DifferentialGeometry.Topology.exists_first_zero_of_compact_time htime hunit_cont hcompact
      h0 hneg hbelow
  let t1 : Real := MetricUnitTangentTimeSlab.time (I := I) (M := M) p1
  let x1 : M := MetricUnitTangentTimeSlab.base (I := I) (M := M) p1
  let v1 : TangentSpace I x1 := MetricUnitTangentTimeSlab.vec (I := I) (M := M) p1
  have hv1_ne : v1 ≠ 0 := by
    intro hv
    have hbad : (0 : Real) = 1 := by
      simpa [v1, hv] using MetricUnitTangentTimeSlab.unit (I := I) (M := M) p1
    norm_num at hbad
  refine Nonempty.intro
    { t1 := t1
      x1 := x1
      v := v1
      t1_mem := hp1t
      v_ne_zero := hv1_ne
      unit := MetricUnitTangentTimeSlab.unit (I := I) (M := M) p1
      nonnegative_until := ?_
      null := ?_ }
  · intro t ht x v
    by_contra hnot
    have hnegV : B t x v v < 0 := lt_of_not_ge hnot
    obtain ⟨u, hunitu, hnegu⟩ :=
      negBarrier_unit (I := I) (M := M) G S epsilon delta t0 t x v
        (by simpa [B, Sraw] using hnegV)
    have htfull : t ∈ Set.Icc t0 (t0 + delta) := ⟨ht.1, ht.2.trans hp1t.2⟩
    let q : slab :=
      ⟨(⟨t, htfull⟩, (⟨x, u⟩ : TangentBundle I M)), hunitu⟩
    have hqnonneg : 0 ≤ φ q := hp1nonneg q ⟨ht.1, ht.2⟩
    have hqu : 0 ≤ B t x u u := by
      simpa [φ, barrierTimeSlabQuad, q, B, Sraw] using hqnonneg
    have hqu' : B t x u u < 0 := by simpa [B, Sraw] using hnegu
    linarith
  · simpa [φ, barrierTimeSlabQuad, B, Sraw, t1, x1, v1] using hp1null

end TensorFirstNullCompactnessOn

end TensorFirstNullCompactnessSource

section TensorWeakMaximumPrincipleSource

open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature

open Bundle DifferentialGeometry.Tensor0SBundle Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]

structure TensorWeakMaximumPrincipleCompactness
    (G : Real -> SmoothRiemannianMetric I M)
    (S : TwoTensorFamily (I := I) (M := M))
    (X : TimeDependentVectorField (I := I) (M := M))
    (N : TwoTensorReaction (I := I) (M := M))
    (T : Real) : Prop where
  symmetric : TwoTensorFamilySymmetricOn (I := I) (M := M) S (Set.Icc 0 T)
  bilinear :
    ∀ t, t ∈ Set.Icc 0 T -> ∀ x,
      TwoTensorBilinearAt (I := I) (M := M) (S t) x
  barrierRegularity :
    TensorBarrierRegularityOn (I := I) (M := M) G S X N T
  firstNullCompactness :
    ∀ epsilon delta t0 : Real,
      0 < epsilon ->
      0 < delta ->
      Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
      TensorFirstNullCompactnessOn (I := I) (M := M) G S epsilon delta t0

structure TensorWeakMaximumPrincipleRegularityOn
    (G : Real -> SmoothRiemannianMetric I M)
    (S : TwoTensorFamily (I := I) (M := M))
    (X : TimeDependentVectorField (I := I) (M := M))
    (N : TwoTensorReaction (I := I) (M := M))
    (T : Real) : Prop where
  symmetric : TwoTensorFamilySymmetricOn (I := I) (M := M) S (Set.Icc 0 T)
  bilinear :
    ∀ t, t ∈ Set.Icc 0 T -> ∀ x,
      TwoTensorBilinearAt (I := I) (M := M) (S t) x
  barrierRegularity :
    TensorBarrierRegularityOn (I := I) (M := M) G S X N T
  firstNullCompactness :
    ∀ epsilon delta t0 : Real,
      0 < epsilon ->
      0 < delta ->
      Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
      TensorFirstNullCompactnessOn (I := I) (M := M) G S epsilon delta t0
  firstNullScalarSigns :
    ∀ epsilon delta t0 : Real,
      0 < epsilon ->
      0 < delta ->
      Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
      ∀ (nabla2Barrier : TensorNabla2Family (I := I) (M := M))
        (nablaBarrier : TensorNabla1Family (I := I) (M := M)),
      (hstrict : TensorBarrierStrictSupersolutionOn (I := I) (M := M)
        G S X N nabla2Barrier nablaBarrier epsilon delta t0) ->
      (hnull : TensorNullEigenvectorCondition (I := I) (M := M)
        G N (Set.Icc t0 (t0 + delta))) ->
      (d : TensorFirstNullData (I := I) (M := M) G S epsilon delta t0) ->
      TensorFirstNullScalarSigns (I := I) (M := M) G S X N
        nabla2Barrier nablaBarrier epsilon delta t0 d

namespace TensorWeakMaximumPrincipleRegularityOn

omit [IsManifold I 2 M] [IsManifold I 1 M] in
theorem toCompactness
    {G : Real -> SmoothRiemannianMetric I M}
    {S : TwoTensorFamily (I := I) (M := M)}
    {X : TimeDependentVectorField (I := I) (M := M)}
    {N : TwoTensorReaction (I := I) (M := M)}
    {T : Real}
    (h : TensorWeakMaximumPrincipleRegularityOn (I := I) (M := M) G S X N T) :
    TensorWeakMaximumPrincipleCompactness (I := I) (M := M) G S X N T where
  symmetric := h.symmetric
  bilinear := h.bilinear
  barrierRegularity := h.barrierRegularity
  firstNullCompactness := h.firstNullCompactness

end TensorWeakMaximumPrincipleRegularityOn

structure TensorWeakMaximumPrincipleSectionCompactness
    (G : Real -> SmoothRiemannianMetric I M)
    (S : TwoTensorSecFamily (I := I) (M := M))
    (X : TimeDependentVectorField (I := I) (M := M))
    (N : TwoTensorReaction (I := I) (M := M))
    (T : Real) : Prop where
  symmetric :
    TwoTensorFamilySymmetricOn (I := I) (M := M)
      (twoTensorSecToFamily (I := I) (M := M) S) (Set.Icc 0 T)
  barrierRegularity :
    TensorBarrierRegularityOn (I := I) (M := M) G
      (twoTensorSecToFamily (I := I) (M := M) S) X N T
  unitSlabCompact :
    ∀ delta t0 : Real,
      0 < delta ->
      Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
      IsCompact
        (Set.univ :
          Set (MetricUnitTangentTimeSlab (I := I) (M := M) G
            (Set.Icc t0 (t0 + delta))))
  metricQuadCont :
    ∀ delta t0 : Real,
      0 < delta ->
      Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
      Continuous
        (metricBundleQuad (I := I) (M := M) G
          (Set.Icc t0 (t0 + delta)))
  tensorQuadCont :
    ∀ delta t0 : Real,
      0 < delta ->
      Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
      Continuous
        (tensorSecBundleQuad (I := I) (M := M) S
          (Set.Icc t0 (t0 + delta)))
  barrierFixedContinuous :
    ∀ epsilon delta t0 : Real,
      0 < epsilon ->
      0 < delta ->
      Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
      ∀ x (v : TangentSpace I x),
        ContinuousOn
          (fun t : Real =>
            tensorBarrierFamily (I := I) (M := M) G
              (twoTensorSecToFamily (I := I) (M := M) S)
              epsilon delta t0 t x v v)
          (Set.Icc t0 (t0 + delta))

structure TensorWeakMaximumPrincipleSectionRegularity
    (G : Real -> SmoothRiemannianMetric I M)
    (S : TwoTensorSecFamily (I := I) (M := M))
    (X : TimeDependentVectorField (I := I) (M := M))
    (N : TwoTensorReaction (I := I) (M := M))
    (T : Real) : Prop where
  symmetric :
    TwoTensorFamilySymmetricOn (I := I) (M := M)
      (twoTensorSecToFamily (I := I) (M := M) S) (Set.Icc 0 T)
  barrierRegularity :
    TensorBarrierRegularityOn (I := I) (M := M) G
      (twoTensorSecToFamily (I := I) (M := M) S) X N T
  unitSlabCompact :
    ∀ delta t0 : Real,
      0 < delta ->
      Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
      IsCompact
        (Set.univ :
          Set (MetricUnitTangentTimeSlab (I := I) (M := M) G
            (Set.Icc t0 (t0 + delta))))
  metricQuadCont :
    ∀ delta t0 : Real,
      0 < delta ->
      Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
      Continuous
        (metricBundleQuad (I := I) (M := M) G
          (Set.Icc t0 (t0 + delta)))
  tensorQuadCont :
    ∀ delta t0 : Real,
      0 < delta ->
      Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
      Continuous
        (tensorSecBundleQuad (I := I) (M := M) S
          (Set.Icc t0 (t0 + delta)))
  barrierFixedContinuous :
    ∀ epsilon delta t0 : Real,
      0 < epsilon ->
      0 < delta ->
      Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
      ∀ x (v : TangentSpace I x),
        ContinuousOn
          (fun t : Real =>
            tensorBarrierFamily (I := I) (M := M) G
              (twoTensorSecToFamily (I := I) (M := M) S)
              epsilon delta t0 t x v v)
          (Set.Icc t0 (t0 + delta))
  firstNullScalarSigns :
    ∀ epsilon delta t0 : Real,
      0 < epsilon ->
      0 < delta ->
      Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
      ∀ (nabla2Barrier : TensorNabla2Family (I := I) (M := M))
        (nablaBarrier : TensorNabla1Family (I := I) (M := M)),
      (hstrict : TensorBarrierStrictSupersolutionOn (I := I) (M := M)
        G (twoTensorSecToFamily (I := I) (M := M) S) X N
        nabla2Barrier nablaBarrier epsilon delta t0) ->
      (hnull : TensorNullEigenvectorCondition (I := I) (M := M)
        G N (Set.Icc t0 (t0 + delta))) ->
      (d : TensorFirstNullData (I := I) (M := M) G
        (twoTensorSecToFamily (I := I) (M := M) S) epsilon delta t0) ->
      TensorFirstNullScalarSigns (I := I) (M := M) G
        (twoTensorSecToFamily (I := I) (M := M) S) X N
        nabla2Barrier nablaBarrier epsilon delta t0 d

namespace TensorWeakMaximumPrincipleSectionCompactness

omit [IsManifold I 2 M] in
theorem ofCompact
    [CompactSpace M] [T2Space M]
    {G : Real -> SmoothRiemannianMetric I M}
    {S : TwoTensorSecFamily (I := I) (M := M)}
    {X : TimeDependentVectorField (I := I) (M := M)}
    {N : TwoTensorReaction (I := I) (M := M)}
    {T : Real}
    (hsym :
      TwoTensorFamilySymmetricOn (I := I) (M := M)
        (twoTensorSecToFamily (I := I) (M := M) S) (Set.Icc 0 T))
    (hbar :
      TensorBarrierRegularityOn (I := I) (M := M) G
        (twoTensorSecToFamily (I := I) (M := M) S) X N T)
    (hMetric :
      ∀ delta t0 : Real,
        0 < delta ->
        Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
        Continuous
          (metricBundleQuad (I := I) (M := M) G
            (Set.Icc t0 (t0 + delta))))
    (hTensor :
      ∀ delta t0 : Real,
        0 < delta ->
        Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
        Continuous
          (tensorSecBundleQuad (I := I) (M := M) S
            (Set.Icc t0 (t0 + delta))))
    (hFixed :
      ∀ epsilon delta t0 : Real,
        0 < epsilon ->
        0 < delta ->
        Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
        ∀ x (v : TangentSpace I x),
          ContinuousOn
            (fun t : Real =>
              tensorBarrierFamily (I := I) (M := M) G
                (twoTensorSecToFamily (I := I) (M := M) S)
                epsilon delta t0 t x v v)
            (Set.Icc t0 (t0 + delta))) :
    TensorWeakMaximumPrincipleSectionCompactness (I := I) (M := M) G S X N T where
  symmetric := hsym
  barrierRegularity := hbar
  unitSlabCompact := by
    intro delta t0 hdelta hsub
    exact metricUnitTimeSlab_icc_compact_of_bundle (I := I) (M := M)
      G t0 (t0 + delta) (G t0)
      (by
        change Continuous (metricBundleQuad (I := I) (M := M) G
          (Set.Icc t0 (t0 + delta)))
        exact hMetric delta t0 hdelta hsub)
  metricQuadCont := hMetric
  tensorQuadCont := hTensor
  barrierFixedContinuous := hFixed

omit [IsManifold I 2 M] in
theorem ofTotal
    [CompactSpace M] [T2Space M]
    {G : Real -> SmoothRiemannianMetric I M}
    {S : TwoTensorSecFamily (I := I) (M := M)}
    {X : TimeDependentVectorField (I := I) (M := M)}
    {N : TwoTensorReaction (I := I) (M := M)}
    {T : Real}
    (hsym :
      TwoTensorFamilySymmetricOn (I := I) (M := M)
        (twoTensorSecToFamily (I := I) (M := M) S) (Set.Icc 0 T))
    (hbar :
      TensorBarrierRegularityOn (I := I) (M := M) G
        (twoTensorSecToFamily (I := I) (M := M) S) X N T)
    (hMetric :
      ∀ delta t0 : Real,
        0 < delta ->
        Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
        Continuous
          (fun q : {t : Real // t ∈ Set.Icc t0 (t0 + delta)} × TangentBundle I M =>
            TotalSpace.mk' (Tensor0SModel 2 Real E)
              (E := fun x : M => Tensor0SSpace 2 I x) q.2.proj
              (metricTensorField (I := I) (G q.1.1) q.2.proj)))
    (hTensor :
      ∀ delta t0 : Real,
        0 < delta ->
        Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
        Continuous
          (fun q : {t : Real // t ∈ Set.Icc t0 (t0 + delta)} × TangentBundle I M =>
            TotalSpace.mk' (Tensor0SModel 2 Real E)
              (E := fun x : M => Tensor0SSpace 2 I x) q.2.proj
              (S q.1.1 q.2.proj)))
    (hFixed :
      ∀ epsilon delta t0 : Real,
        0 < epsilon ->
        0 < delta ->
        Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
        ∀ x (v : TangentSpace I x),
          ContinuousOn
            (fun t : Real =>
              tensorBarrierFamily (I := I) (M := M) G
                (twoTensorSecToFamily (I := I) (M := M) S)
                epsilon delta t0 t x v v)
            (Set.Icc t0 (t0 + delta))) :
    TensorWeakMaximumPrincipleSectionCompactness (I := I) (M := M) G S X N T :=
  ofCompact (I := I) (M := M)
    (G := G) (S := S) (X := X) (N := N) (T := T)
    hsym hbar
    (fun delta t0 hdelta hsub =>
      DifferentialGeometry.Analysis.Parabolic.metricFamQuadCont (I := I) (M := M)
        G (Set.Icc t0 (t0 + delta))
        (hMetric delta t0 hdelta hsub))
    (fun delta t0 hdelta hsub =>
      DifferentialGeometry.Analysis.Parabolic.tensorQuadCont (I := I) (M := M)
        S (Set.Icc t0 (t0 + delta))
        (hTensor delta t0 hdelta hsub))
    hFixed

omit [IsManifold I 2 M] in
theorem ofSmoothMetric
    [CompactSpace M] [T2Space M]
    {D : RealTimeInterval}
    (G : MetricConnectionFamilyOn (I := I) (M := M) D)
    {S : TwoTensorSecFamily (I := I) (M := M)}
    {X : TimeDependentVectorField (I := I) (M := M)}
    {N : TwoTensorReaction (I := I) (M := M)}
    {T : Real}
    (hTsub : Set.Icc 0 T ⊆ D.carrier)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hsym :
      TwoTensorFamilySymmetricOn (I := I) (M := M)
        (twoTensorSecToFamily (I := I) (M := M) S) (Set.Icc 0 T))
    (hbar :
      TensorBarrierRegularityOn (I := I) (M := M) (fun t => G.metric t)
        (twoTensorSecToFamily (I := I) (M := M) S) X N T)
    (hTensor :
      ∀ delta t0 : Real,
        0 < delta ->
        Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
        Continuous
          (fun q : {t : Real // t ∈ Set.Icc t0 (t0 + delta)} × TangentBundle I M =>
            TotalSpace.mk' (Tensor0SModel 2 Real E)
              (E := fun x : M => Tensor0SSpace 2 I x) q.2.proj
              (S q.1.1 q.2.proj)))
    (hFixed :
      ∀ epsilon delta t0 : Real,
        0 < epsilon ->
        0 < delta ->
        Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
        ∀ x (v : TangentSpace I x),
          ContinuousOn
            (fun t : Real =>
              tensorBarrierFamily (I := I) (M := M) (fun t => G.metric t)
                (twoTensorSecToFamily (I := I) (M := M) S)
                epsilon delta t0 t x v v)
            (Set.Icc t0 (t0 + delta))) :
    TensorWeakMaximumPrincipleSectionCompactness (I := I) (M := M) (fun t => G.metric t) S X N T :=
  ofTotal (I := I) (M := M)
    (G := fun t => G.metric t) (S := S) (X := X) (N := N) (T := T)
    hsym hbar
    (fun _delta _t0 _hdelta hsub =>
      metricTensor_tangentBundle_cont_of_metricFamilySmoothOn
        (I := I) (M := M) G.metric hG
        (fun _t ht => hTsub (hsub ht)))
    hTensor hFixed

omit [IsManifold I 2 M] in
theorem toRaw
    {G : Real -> SmoothRiemannianMetric I M}
    {S : TwoTensorSecFamily (I := I) (M := M)}
    {X : TimeDependentVectorField (I := I) (M := M)}
    {N : TwoTensorReaction (I := I) (M := M)}
    {T : Real}
    (h : TensorWeakMaximumPrincipleSectionCompactness (I := I) (M := M) G S X N T) :
    TensorWeakMaximumPrincipleCompactness (I := I) (M := M) G
      (twoTensorSecToFamily (I := I) (M := M) S) X N T where
  symmetric := h.symmetric
  bilinear := fun t _ht x => twoTensorSecToFamily_bilin (I := I) (M := M) S t x
  barrierRegularity := h.barrierRegularity
  firstNullCompactness := by
    intro epsilon delta t0 hepsilon hdelta hsub
    exact DifferentialGeometry.Analysis.Parabolic.TensorFirstNullCompactnessOn.of_section_timeSlab (I := I) (M := M)
      G S epsilon delta t0
      (h.unitSlabCompact delta t0 hdelta hsub)
      (barrierTimeCont (I := I) (M := M) G S epsilon delta t0
        (Set.Icc t0 (t0 + delta))
        (h.tensorQuadCont delta t0 hdelta hsub)
        (h.metricQuadCont delta t0 hdelta hsub))
      (h.barrierFixedContinuous epsilon delta t0 hepsilon hdelta hsub)

end TensorWeakMaximumPrincipleSectionCompactness

namespace TensorWeakMaximumPrincipleSectionRegularity

omit [IsManifold I 2 M] in
theorem toCompactness
    {G : Real -> SmoothRiemannianMetric I M}
    {S : TwoTensorSecFamily (I := I) (M := M)}
    {X : TimeDependentVectorField (I := I) (M := M)}
    {N : TwoTensorReaction (I := I) (M := M)}
    {T : Real}
    (h : TensorWeakMaximumPrincipleSectionRegularity (I := I) (M := M) G S X N T) :
    TensorWeakMaximumPrincipleSectionCompactness (I := I) (M := M) G S X N T where
  symmetric := h.symmetric
  barrierRegularity := h.barrierRegularity
  unitSlabCompact := h.unitSlabCompact
  metricQuadCont := h.metricQuadCont
  tensorQuadCont := h.tensorQuadCont
  barrierFixedContinuous := h.barrierFixedContinuous

omit [IsManifold I 2 M] in
theorem ofCompact
    [CompactSpace M] [T2Space M]
    {G : Real -> SmoothRiemannianMetric I M}
    {S : TwoTensorSecFamily (I := I) (M := M)}
    {X : TimeDependentVectorField (I := I) (M := M)}
    {N : TwoTensorReaction (I := I) (M := M)}
    {T : Real}
    (hsym :
      TwoTensorFamilySymmetricOn (I := I) (M := M)
        (twoTensorSecToFamily (I := I) (M := M) S) (Set.Icc 0 T))
    (hbar :
      TensorBarrierRegularityOn (I := I) (M := M) G
        (twoTensorSecToFamily (I := I) (M := M) S) X N T)
    (hMetric :
      ∀ delta t0 : Real,
        0 < delta ->
        Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
        Continuous
          (metricBundleQuad (I := I) (M := M) G
            (Set.Icc t0 (t0 + delta))))
    (hTensor :
      ∀ delta t0 : Real,
        0 < delta ->
        Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
        Continuous
          (tensorSecBundleQuad (I := I) (M := M) S
            (Set.Icc t0 (t0 + delta))))
    (hFixed :
      ∀ epsilon delta t0 : Real,
        0 < epsilon ->
        0 < delta ->
        Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
        ∀ x (v : TangentSpace I x),
          ContinuousOn
            (fun t : Real =>
              tensorBarrierFamily (I := I) (M := M) G
                (twoTensorSecToFamily (I := I) (M := M) S)
                epsilon delta t0 t x v v)
            (Set.Icc t0 (t0 + delta)))
    (hSigns :
      ∀ epsilon delta t0 : Real,
        0 < epsilon ->
        0 < delta ->
        Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
        ∀ (nabla2Barrier : TensorNabla2Family (I := I) (M := M))
          (nablaBarrier : TensorNabla1Family (I := I) (M := M)),
        (hstrict : TensorBarrierStrictSupersolutionOn (I := I) (M := M)
          G (twoTensorSecToFamily (I := I) (M := M) S) X N
          nabla2Barrier nablaBarrier epsilon delta t0) ->
        (hnull : TensorNullEigenvectorCondition (I := I) (M := M)
          G N (Set.Icc t0 (t0 + delta))) ->
        (d : TensorFirstNullData (I := I) (M := M) G
          (twoTensorSecToFamily (I := I) (M := M) S) epsilon delta t0) ->
        TensorFirstNullScalarSigns (I := I) (M := M) G
          (twoTensorSecToFamily (I := I) (M := M) S) X N
          nabla2Barrier nablaBarrier epsilon delta t0 d) :
    TensorWeakMaximumPrincipleSectionRegularity (I := I) (M := M) G S X N T where
  symmetric := hsym
  barrierRegularity := hbar
  unitSlabCompact := by
    intro delta t0 hdelta hsub
    exact metricUnitTimeSlab_icc_compact_of_bundle (I := I) (M := M)
      G t0 (t0 + delta) (G t0)
      (by
        change Continuous (metricBundleQuad (I := I) (M := M) G
          (Set.Icc t0 (t0 + delta)))
        exact hMetric delta t0 hdelta hsub)
  metricQuadCont := hMetric
  tensorQuadCont := hTensor
  barrierFixedContinuous := hFixed
  firstNullScalarSigns := hSigns

omit [IsManifold I 2 M] in
theorem ofTotal
    [CompactSpace M] [T2Space M]
    {G : Real -> SmoothRiemannianMetric I M}
    {S : TwoTensorSecFamily (I := I) (M := M)}
    {X : TimeDependentVectorField (I := I) (M := M)}
    {N : TwoTensorReaction (I := I) (M := M)}
    {T : Real}
    (hsym :
      TwoTensorFamilySymmetricOn (I := I) (M := M)
        (twoTensorSecToFamily (I := I) (M := M) S) (Set.Icc 0 T))
    (hbar :
      TensorBarrierRegularityOn (I := I) (M := M) G
        (twoTensorSecToFamily (I := I) (M := M) S) X N T)
    (hMetric :
      ∀ delta t0 : Real,
        0 < delta ->
        Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
        Continuous
          (fun q : {t : Real // t ∈ Set.Icc t0 (t0 + delta)} × TangentBundle I M =>
            TotalSpace.mk' (Tensor0SModel 2 Real E)
              (E := fun x : M => Tensor0SSpace 2 I x) q.2.proj
              (metricTensorField (I := I) (G q.1.1) q.2.proj)))
    (hTensor :
      ∀ delta t0 : Real,
        0 < delta ->
        Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
        Continuous
          (fun q : {t : Real // t ∈ Set.Icc t0 (t0 + delta)} × TangentBundle I M =>
            TotalSpace.mk' (Tensor0SModel 2 Real E)
              (E := fun x : M => Tensor0SSpace 2 I x) q.2.proj
              (S q.1.1 q.2.proj)))
    (hFixed :
      ∀ epsilon delta t0 : Real,
        0 < epsilon ->
        0 < delta ->
        Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
        ∀ x (v : TangentSpace I x),
          ContinuousOn
            (fun t : Real =>
              tensorBarrierFamily (I := I) (M := M) G
                (twoTensorSecToFamily (I := I) (M := M) S)
                epsilon delta t0 t x v v)
            (Set.Icc t0 (t0 + delta)))
    (hSigns :
      ∀ epsilon delta t0 : Real,
        0 < epsilon ->
        0 < delta ->
        Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
        ∀ (nabla2Barrier : TensorNabla2Family (I := I) (M := M))
          (nablaBarrier : TensorNabla1Family (I := I) (M := M)),
        (hstrict : TensorBarrierStrictSupersolutionOn (I := I) (M := M)
          G (twoTensorSecToFamily (I := I) (M := M) S) X N
          nabla2Barrier nablaBarrier epsilon delta t0) ->
        (hnull : TensorNullEigenvectorCondition (I := I) (M := M)
          G N (Set.Icc t0 (t0 + delta))) ->
        (d : TensorFirstNullData (I := I) (M := M) G
          (twoTensorSecToFamily (I := I) (M := M) S) epsilon delta t0) ->
        TensorFirstNullScalarSigns (I := I) (M := M) G
          (twoTensorSecToFamily (I := I) (M := M) S) X N
          nabla2Barrier nablaBarrier epsilon delta t0 d) :
    TensorWeakMaximumPrincipleSectionRegularity (I := I) (M := M) G S X N T :=
  ofCompact (I := I) (M := M)
    (G := G) (S := S) (X := X) (N := N) (T := T)
    hsym hbar
    (fun delta t0 hdelta hsub =>
      DifferentialGeometry.Analysis.Parabolic.metricFamQuadCont (I := I) (M := M)
        G (Set.Icc t0 (t0 + delta))
        (hMetric delta t0 hdelta hsub))
    (fun delta t0 hdelta hsub =>
      DifferentialGeometry.Analysis.Parabolic.tensorQuadCont (I := I) (M := M)
        S (Set.Icc t0 (t0 + delta))
        (hTensor delta t0 hdelta hsub))
    hFixed hSigns

omit [IsManifold I 2 M] in
theorem ofSmoothMetric
    [CompactSpace M] [T2Space M]
    {D : RealTimeInterval}
    (G : MetricConnectionFamilyOn (I := I) (M := M) D)
    {S : TwoTensorSecFamily (I := I) (M := M)}
    {X : TimeDependentVectorField (I := I) (M := M)}
    {N : TwoTensorReaction (I := I) (M := M)}
    {T : Real}
    (hTsub : Set.Icc 0 T ⊆ D.carrier)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hsym :
      TwoTensorFamilySymmetricOn (I := I) (M := M)
        (twoTensorSecToFamily (I := I) (M := M) S) (Set.Icc 0 T))
    (hbar :
      TensorBarrierRegularityOn (I := I) (M := M) (fun t => G.metric t)
        (twoTensorSecToFamily (I := I) (M := M) S) X N T)
    (hTensor :
      ∀ delta t0 : Real,
        0 < delta ->
        Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
        Continuous
          (fun q : {t : Real // t ∈ Set.Icc t0 (t0 + delta)} × TangentBundle I M =>
            TotalSpace.mk' (Tensor0SModel 2 Real E)
              (E := fun x : M => Tensor0SSpace 2 I x) q.2.proj
              (S q.1.1 q.2.proj)))
    (hFixed :
      ∀ epsilon delta t0 : Real,
        0 < epsilon ->
        0 < delta ->
        Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
        ∀ x (v : TangentSpace I x),
          ContinuousOn
            (fun t : Real =>
              tensorBarrierFamily (I := I) (M := M) (fun t => G.metric t)
                (twoTensorSecToFamily (I := I) (M := M) S)
                epsilon delta t0 t x v v)
            (Set.Icc t0 (t0 + delta)))
    (hSigns :
      ∀ epsilon delta t0 : Real,
        0 < epsilon ->
        0 < delta ->
        Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T ->
        ∀ (nabla2Barrier : TensorNabla2Family (I := I) (M := M))
          (nablaBarrier : TensorNabla1Family (I := I) (M := M)),
        (hstrict : TensorBarrierStrictSupersolutionOn (I := I) (M := M)
          (fun t => G.metric t) (twoTensorSecToFamily (I := I) (M := M) S) X N
          nabla2Barrier nablaBarrier epsilon delta t0) ->
        (hnull : TensorNullEigenvectorCondition (I := I) (M := M)
          (fun t => G.metric t) N (Set.Icc t0 (t0 + delta))) ->
        (d : TensorFirstNullData (I := I) (M := M) (fun t => G.metric t)
          (twoTensorSecToFamily (I := I) (M := M) S) epsilon delta t0) ->
        TensorFirstNullScalarSigns (I := I) (M := M) (fun t => G.metric t)
          (twoTensorSecToFamily (I := I) (M := M) S) X N
          nabla2Barrier nablaBarrier epsilon delta t0 d) :
    TensorWeakMaximumPrincipleSectionRegularity (I := I) (M := M) (fun t => G.metric t) S X N T :=
  ofTotal (I := I) (M := M)
    (G := fun t => G.metric t) (S := S) (X := X) (N := N) (T := T)
    hsym hbar
    (fun _delta _t0 _hdelta hsub =>
      metricTensor_tangentBundle_cont_of_metricFamilySmoothOn
        (I := I) (M := M) G.metric hG
        (fun _t ht => hTsub (hsub ht)))
    hTensor hFixed hSigns

omit [IsManifold I 2 M] in
theorem toRaw
    {G : Real -> SmoothRiemannianMetric I M}
    {S : TwoTensorSecFamily (I := I) (M := M)}
    {X : TimeDependentVectorField (I := I) (M := M)}
    {N : TwoTensorReaction (I := I) (M := M)}
    {T : Real}
    (h : TensorWeakMaximumPrincipleSectionRegularity (I := I) (M := M) G S X N T) :
    TensorWeakMaximumPrincipleRegularityOn (I := I) (M := M) G
      (twoTensorSecToFamily (I := I) (M := M) S) X N T where
  symmetric := h.symmetric
  bilinear := fun t _ht x => twoTensorSecToFamily_bilin (I := I) (M := M) S t x
  barrierRegularity := h.barrierRegularity
  firstNullCompactness := by
    intro epsilon delta t0 hepsilon hdelta hsub
    exact DifferentialGeometry.Analysis.Parabolic.TensorFirstNullCompactnessOn.of_section_timeSlab (I := I) (M := M)
      G S epsilon delta t0
      (h.unitSlabCompact delta t0 hdelta hsub)
      (barrierTimeCont (I := I) (M := M) G S epsilon delta t0
        (Set.Icc t0 (t0 + delta))
        (h.tensorQuadCont delta t0 hdelta hsub)
        (h.metricQuadCont delta t0 hdelta hsub))
      (h.barrierFixedContinuous epsilon delta t0 hepsilon hdelta hsub)
  firstNullScalarSigns := h.firstNullScalarSigns

end TensorWeakMaximumPrincipleSectionRegularity

end TensorWeakMaximumPrincipleSource

section TensorBarrierCertificationSource

open DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Geometry.Operator

open Bundle DifferentialGeometry.Tensor0SBundle Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]

private theorem reaction_bound_of_abs {a b R : Real}
    (h : |a - b| ≤ R) : b ≤ a + R := by
  have hnegR : -R ≤ -|a - b| := neg_le_neg h
  have hnegabs : -|a - b| ≤ a - b := neg_abs_le (a - b)
  have hle : -R ≤ a - b := le_trans hnegR hnegabs
  linarith

private theorem reactionErr_lt_gain
    {K epsilon delta c g : Real}
    (hK : 0 ≤ K)
    (hepsilon : 0 < epsilon)
    (hc_nonneg : 0 ≤ c)
    (hc_le : c ≤ 2 * delta)
    (hsmall : 4 * K * delta < 1)
    (hg : 0 < g) :
    K * |epsilon * c * g| < (epsilon / 2) * g := by
  have harg_nonneg : 0 ≤ epsilon * c * g := by
    exact mul_nonneg (mul_nonneg (le_of_lt hepsilon) hc_nonneg) (le_of_lt hg)
  rw [abs_of_nonneg harg_nonneg]
  have hkc_le : K * c ≤ K * (2 * delta) :=
    mul_le_mul_of_nonneg_left hc_le hK
  have htwo : K * (2 * delta) < 1 / 2 := by
    nlinarith
  have hkc_lt : K * c < 1 / 2 := lt_of_le_of_lt hkc_le htwo
  have hepsg_pos : 0 < epsilon * g := mul_pos hepsilon hg
  have hmul := mul_lt_mul_of_pos_right hkc_lt hepsg_pos
  nlinarith

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [IsManifold I 2 M] in
theorem strictBarrierBounds
    {G : Real -> SmoothRiemannianMetric I M}
    {S : TwoTensorFamily (I := I) (M := M)}
    {X : TimeDependentVectorField (I := I) (M := M)}
    {N : TwoTensorReaction (I := I) (M := M)}
    {T t0 : Real}
    (hreg : TensorWeakMaximumPrincipleCompactness (I := I) (M := M) G S X N T)
    (ht0 : t0 ∈ Set.Icc 0 T)
    (ht0T : t0 < T) :
    ∃ delta0 K : Real,
      0 < delta0 ∧ 0 ≤ K ∧ t0 + delta0 ≤ T ∧
        ∀ delta : Real,
          0 < delta ->
          delta ≤ delta0 ->
          4 * K * delta < 1 ->
          ∀ epsilon : Real,
            SmallBarrierEps epsilon ->
            ∃ metricDeriv : TensorQuadraticFormFamily (I := I) (M := M),
            ∃ reactionErr : TensorQuadraticFormFamily (I := I) (M := M),
            ∃ metricGain : TensorQuadraticFormFamily (I := I) (M := M),
              (∀ t, t ∈ Set.Ioc t0 (t0 + delta) ->
                ∀ x, ∀ v : TangentSpace I x,
                  HasDerivWithinAt (fun s : Real => (G s).inner x v v)
                    (metricDeriv t x v) (Set.Icc t0 (t0 + delta)) t) ∧
              (∀ t, t ∈ Set.Ioc t0 (t0 + delta) ->
                ∀ x, ∀ v : TangentSpace I x,
                  metricGain t x v ≤
                    epsilon * ((G t).inner x v v +
                      (delta + t - t0) * metricDeriv t x v)) ∧
              (∀ t, t ∈ Set.Ioc t0 (t0 + delta) ->
                ∀ x, ∀ v : TangentSpace I x,
                  N t (G t)
                      (tensorBarrierFamily (I := I) (M := M)
                        G S epsilon delta t0 t) x v v ≤
                    N t (G t) (S t) x v v + reactionErr t x v) ∧
              (∀ t, t ∈ Set.Ioc t0 (t0 + delta) ->
                ∀ x, ∀ v : TangentSpace I x,
                  v ≠ 0 -> reactionErr t x v < metricGain t x v) := by
  obtain ⟨delta0, hdelta0, hdelta0T, hmetric⟩ :=
    hreg.barrierRegularity.metricGainControl t0 ht0 ht0T
  have hsub0 : Set.Icc t0 (t0 + delta0) ⊆ Set.Icc 0 T := by
    intro t ht
    exact ⟨le_trans ht0.1 ht.1, le_trans ht.2 hdelta0T⟩
  obtain ⟨K, hK, hLip⟩ :=
    hreg.barrierRegularity.smallBarrierLip delta0 t0 hdelta0 hsub0
  refine ⟨delta0, K, hdelta0, hK, hdelta0T, ?_⟩
  intro delta hdelta hdelta_le hsmall epsilon hepsilon
  obtain ⟨metricDeriv, hmetric_deriv, hmetric_gain⟩ :=
    hmetric delta hdelta hdelta_le epsilon hepsilon
  let reactionErr : TensorQuadraticFormFamily (I := I) (M := M) :=
    fun t x v =>
      K * |epsilon * (delta + t - t0) * (G t).inner x v v|
  let metricGain : TensorQuadraticFormFamily (I := I) (M := M) :=
    fun t x v => (epsilon / 2) * (G t).inner x v v
  refine ⟨metricDeriv, reactionErr, metricGain, hmetric_deriv, ?_, ?_, ?_⟩
  · intro t ht x v
    exact hmetric_gain t ht x v
  · intro t ht x v
    have ht_closed : t ∈ Set.Icc t0 (t0 + delta) := ⟨le_of_lt ht.1, ht.2⟩
    have hLip_t := hLip epsilon delta hepsilon hdelta hdelta_le t ht_closed x v
    dsimp [reactionErr]
    exact reaction_bound_of_abs (a := N t (G t) (S t) x v v)
      (b := N t (G t)
        (tensorBarrierFamily (I := I) (M := M) G S epsilon delta t0 t) x v v)
      hLip_t
  · intro t ht x v hv
    dsimp [reactionErr, metricGain]
    have htime_nonneg : 0 ≤ delta + t - t0 := by
      have ht_sub : 0 ≤ t - t0 := sub_nonneg.mpr (le_of_lt ht.1)
      have hsum : 0 ≤ delta + (t - t0) :=
        add_nonneg (le_of_lt hdelta) ht_sub
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hsum
    have htime_le : delta + t - t0 ≤ 2 * delta := by
      have ht_le : t - t0 ≤ delta := by linarith [ht.2]
      linarith
    exact reactionErr_lt_gain (K := K) (epsilon := epsilon) (delta := delta)
      (c := delta + t - t0) (g := (G t).inner x v v)
      hK hepsilon.1 htime_nonneg htime_le hsmall ((G t).pos x v hv)

structure TensorParabolicSupersolutionWithDriftOn
    (G : Real -> SmoothRiemannianMetric I M)
    (S : TwoTensorFamily (I := I) (M := M))
    (X : TimeDependentVectorField (I := I) (M := M))
    (N : TwoTensorReaction (I := I) (M := M))
    (nabla2S : TensorNabla2Family (I := I) (M := M))
    (nablaS : TensorNabla1Family (I := I) (M := M))
    (T : Real) : Prop where
  evaluatedInequality :
    TensorParabolicInequalityWithDriftOn (I := I) (M := M) G S X N
      nabla2S nablaS T

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [IsManifold I 2 M] in
theorem tensorBarrier_initial_positive
    {G : Real -> SmoothRiemannianMetric I M}
    {S : TwoTensorFamily (I := I) (M := M)}
    {epsilon delta t0 : Real}
    (hepsilon : 0 < epsilon)
    (hdelta : 0 < delta)
    (hinit : TwoTensorFamilyNonnegativeAtTime (I := I) (M := M) S t0) :
    ∀ x, TwoTensorPositiveDefiniteAt (I := I) (M := M)
      (tensorBarrierFamily (I := I) (M := M) G S epsilon delta t0 t0) x := by
  intro x v hv
  have hS : 0 ≤ S t0 x v v := hinit x v
  have hmetric : 0 < (G t0).inner x v v := (G t0).pos x v hv
  have hcoeff : 0 < epsilon * (delta + t0 - t0) := by
    have htime : delta + t0 - t0 = delta := by ring
    rw [htime]
    exact mul_pos hepsilon hdelta
  have hbarrier : 0 < epsilon * (delta + t0 - t0) * (G t0).inner x v v :=
    mul_pos hcoeff hmetric
  exact add_pos_of_nonneg_of_pos hS hbarrier

private theorem exists_small_delta
    {t0 T delta0 K : Real}
    (hroom : t0 < T)
    (hdelta0 : 0 < delta0)
    (hK : 0 ≤ K) :
    ∃ delta : Real,
      0 < delta ∧ delta ≤ delta0 ∧ t0 + delta ≤ T ∧ 4 * K * delta < 1 := by
  let delta : Real :=
    min (min (delta0 / 2) ((T - t0) / 2)) (1 / (4 * K + 1))
  have hdelta0_half_pos : 0 < delta0 / 2 := by positivity
  have hroom_half_pos : 0 < (T - t0) / 2 := by linarith
  have hden_pos : 0 < 4 * K + 1 := by nlinarith
  have hrecip_pos : 0 < 1 / (4 * K + 1) := by positivity
  have hdelta_pos : 0 < delta := by
    dsimp [delta]
    exact lt_min (lt_min hdelta0_half_pos hroom_half_pos) hrecip_pos
  have hdelta_le_half0 : delta ≤ delta0 / 2 := by
    dsimp [delta]
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hdelta_le_room_half : delta ≤ (T - t0) / 2 := by
    dsimp [delta]
    exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hdelta_le_recip : delta ≤ 1 / (4 * K + 1) := by
    dsimp [delta]
    exact min_le_right _ _
  have hdelta_le_delta0 : delta ≤ delta0 := by linarith
  have hdelta_le_room : delta ≤ T - t0 := by linarith
  have htime : t0 + delta ≤ T := by linarith
  have hcoef_nonneg : 0 ≤ 4 * K := by nlinarith
  have hmul_le :
      4 * K * delta ≤ 4 * K * (1 / (4 * K + 1)) := by
    exact mul_le_mul_of_nonneg_left hdelta_le_recip hcoef_nonneg
  have hfrac_lt : 4 * K * (1 / (4 * K + 1)) < 1 := by
    field_simp [hden_pos.ne']
    nlinarith
  have hstrict : 4 * K * delta < 1 := lt_of_le_of_lt hmul_le hfrac_lt
  exact Exists.intro delta
    (And.intro hdelta_pos
      (And.intro hdelta_le_delta0 (And.intro htime hstrict)))

omit [IsManifold I 2 M] [IsManifold I 1 M] in
theorem tensorBarrier_strict_supersolution
    {G : Real -> SmoothRiemannianMetric I M}
    {S : TwoTensorFamily (I := I) (M := M)}
    {X : TimeDependentVectorField (I := I) (M := M)}
    {N : TwoTensorReaction (I := I) (M := M)}
    {nabla2S : TensorNabla2Family (I := I) (M := M)}
    {nablaS : TensorNabla1Family (I := I) (M := M)}
    {t0 T : Real}
    (ht0 : t0 ∈ Set.Icc 0 T)
    (ht0T : t0 < T)
    (hreg : TensorWeakMaximumPrincipleRegularityOn (I := I) (M := M) G S X N T)
    (hparabolic : TensorParabolicSupersolutionWithDriftOn
      (I := I) (M := M) G S X N nabla2S nablaS T) :
    ∃ delta : Real, 0 < delta ∧ t0 + delta ≤ T ∧
      TensorBarrierUniformStrictOnSlab (I := I) (M := M) G S X N
        delta t0 := by
  obtain ⟨delta0, K, hdelta0, hK, _hdelta0T, hstrict_bounds⟩ :=
    strictBarrierBounds (I := I) (M := M)
      hreg.toCompactness ht0 ht0T
  obtain ⟨delta, hdelta, hdelta_le_delta0, hdeltaT, hsmall⟩ :=
    exists_small_delta (t0 := t0) (T := T) (delta0 := delta0) (K := K)
      ht0T hdelta0 hK
  refine ⟨delta, hdelta, hdeltaT, ?_⟩
  intro epsilon hepsilon
  obtain ⟨metricDeriv, reactionErr, metricGain,
      hmetric_deriv, hgain, hreaction, hmargin⟩ :=
    hstrict_bounds delta hdelta hdelta_le_delta0 hsmall epsilon hepsilon
  refine ⟨nabla2S, nablaS, ?_⟩
  have hsubInterior : Set.Ioc t0 (t0 + delta) ⊆ Set.Ioc 0 T := by
    intro t ht
    exact ⟨lt_of_le_of_lt ht0.1 ht.1, le_trans ht.2 hdeltaT⟩
  exact strictBarrier_of_derivative_estimate (I := I) (M := M)
    (G := G) (S := S) (X := X) (N := N)
    (nabla2S := nabla2S) (nablaS := nablaS)
    (epsilon := epsilon) (delta := delta) (t0 := t0) (T := T)
    hsubInterior hparabolic.evaluatedInequality
    metricDeriv reactionErr metricGain hmetric_deriv hgain hreaction hmargin

omit [IsManifold I 2 M] [IsManifold I 1 M] in
theorem certSlab_of_regularity
    {G : Real -> SmoothRiemannianMetric I M}
    {S : TwoTensorFamily (I := I) (M := M)}
    {X : TimeDependentVectorField (I := I) (M := M)}
    {N : TwoTensorReaction (I := I) (M := M)}
    {nabla2S : TensorNabla2Family (I := I) (M := M)}
    {nablaS : TensorNabla1Family (I := I) (M := M)}
    {t0 T : Real}
    (ht0 : t0 ∈ Set.Icc 0 T)
    (ht0T : t0 < T)
    (hreg : TensorWeakMaximumPrincipleRegularityOn (I := I) (M := M) G S X N T)
    (hparabolic : TensorParabolicSupersolutionWithDriftOn
      (I := I) (M := M) G S X N nabla2S nablaS T) :
    ∃ delta : Real, 0 < delta ∧ t0 + delta ≤ T ∧
      TensorStrictCertSlab (I := I) (M := M) G S X N delta t0 := by
  obtain ⟨delta, hdelta, hdeltaT, hstrict_uniform⟩ :=
    tensorBarrier_strict_supersolution (I := I) (M := M)
      (G := G) (S := S) (X := X) (N := N)
      ht0 ht0T hreg hparabolic
  refine ⟨delta, hdelta, hdeltaT, ?_⟩
  intro epsilon hepsilon
  obtain ⟨nabla2Barrier, nablaBarrier, hstrict⟩ :=
    hstrict_uniform epsilon hepsilon
  refine ⟨?_⟩
  refine
    { nabla2Barrier := nabla2Barrier
      nablaBarrier := nablaBarrier
      strict := hstrict
      signs := ?_ }
  intro hnull d
  have hsub : Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T := by
    intro t ht
    exact ⟨le_trans ht0.1 ht.1, le_trans ht.2 hdeltaT⟩
  exact
    hreg.firstNullScalarSigns epsilon delta t0 hepsilon.1 hdelta hsub
      nabla2Barrier nablaBarrier hstrict hnull d

theorem strictCert_sec
    [I.Boundaryless] [T2Space M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M -> Type _) I]
    {G : Real -> SmoothRiemannianMetric I M}
    {S : TwoTensorSecFamily (I := I) (M := M)}
    {X : TimeDependentVectorField (I := I) (M := M)}
    {N : TwoTensorReaction (I := I) (M := M)}
    {nablaS : TensorNabla1SecFamily (I := I) (M := M)}
    {nabla2S : TensorNabla2SecFamily (I := I) (M := M)}
    {cov : Real -> CovariantDerivative I E (TangentSpace I : M -> Type _)}
    {t0 T : Real}
    (ht0 : t0 ∈ Set.Icc 0 T)
    (ht0T : t0 < T)
    (hreg : TensorWeakMaximumPrincipleSectionCompactness (I := I) (M := M) G S X N T)
    (hparabolic : TensorParabolicSupersolutionWithDriftOn
      (I := I) (M := M) G (twoTensorSecToFamily (I := I) (M := M) S) X N
      (fun t x => nabla2S t x) (fun t x => nablaS t x) T)
    (hcov1 : ∀ t : Real,
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (cov t) (1 : WithTop ℕ∞))
    (hcovInf : ∀ t : Real,
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (cov t) (∞ : WithTop ℕ∞))
    (hmc : ∀ t : Real,
      DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) (cov t) (G t))
    (hS : TensorSpatialDerivs (I := I) (M := M) cov S nablaS nabla2S) :
    ∃ delta : Real, 0 < delta ∧ t0 + delta ≤ T ∧
      TensorStrictCertSlab (I := I) (M := M) G
        (twoTensorSecToFamily (I := I) (M := M) S) X N delta t0 := by
  obtain ⟨delta0, K, hdelta0, hK, _hdelta0T, hstrict_bounds⟩ :=
    strictBarrierBounds (I := I) (M := M)
      hreg.toRaw ht0 ht0T
  obtain ⟨delta, hdelta, hdelta_le_delta0, hdeltaT, hsmall⟩ :=
    exists_small_delta (t0 := t0) (T := T) (delta0 := delta0) (K := K)
      ht0T hdelta0 hK
  refine ⟨delta, hdelta, hdeltaT, ?_⟩
  intro epsilon hepsilon
  obtain ⟨metricDeriv, reactionErr, metricGain,
      hmetric_deriv, hgain, hreaction, hmargin⟩ :=
    hstrict_bounds delta hdelta hdelta_le_delta0 hsmall epsilon hepsilon
  have hsubInterior : Set.Ioc t0 (t0 + delta) ⊆ Set.Ioc 0 T := by
    intro t ht
    exact ⟨lt_of_le_of_lt ht0.1 ht.1, le_trans ht.2 hdeltaT⟩
  have hsubClosed : Set.Icc t0 (t0 + delta) ⊆ Set.Icc 0 T := by
    intro t ht
    exact ⟨le_trans ht0.1 ht.1, le_trans ht.2 hdeltaT⟩
  have hstrict : TensorBarrierStrictSupersolutionOn (I := I) (M := M)
      G (twoTensorSecToFamily (I := I) (M := M) S) X N
      (fun t x => nabla2S t x) (fun t x => nablaS t x)
      epsilon delta t0 :=
    strictBarrier_of_derivative_estimate (I := I) (M := M)
      (G := G) (S := twoTensorSecToFamily (I := I) (M := M) S)
      (X := X) (N := N)
      (nabla2S := fun t x => nabla2S t x)
      (nablaS := fun t x => nablaS t x)
      (epsilon := epsilon) (delta := delta) (t0 := t0) (T := T)
      hsubInterior hparabolic.evaluatedInequality
      metricDeriv reactionErr metricGain hmetric_deriv hgain hreaction hmargin
  refine ⟨⟨fun t x => nabla2S t x, fun t x => nablaS t x, hstrict, ?_⟩⟩
  intro hnull d
  obtain ⟨Xsec, hXsec⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      d.x1 (X d.t1 d.x1)
  have hsym :
      TwoTensorFamilySymmetricOn (I := I) (M := M)
        (twoTensorSecToFamily (I := I) (M := M) S)
        (Set.Icc t0 (t0 + delta)) := by
    intro t ht x
    exact hreg.symmetric t (hsubClosed ht) x
  have hlapMin : LaplacianNonnegativeAtSpatialMin (I := I) (cov d.t1) (G d.t1) :=
    laplacianNonnegativeAtSpatialMin_of_metricCompatible
      (I := I) (cov d.t1) (G d.t1) (hmc d.t1)
  exact scalarSigns_secHess (I := I) (M := M)
    (G := G) (S := S) (X := X) (N := N)
    (nablaS := nablaS) (nabla2S := nabla2S) (cov := cov)
    hstrict hnull hsym d (hcov1 d.t1) (hcovInf d.t1) hmc hS
    (Xsec := Xsec) (hlapMin := hlapMin) (hX := hXsec.symm)

omit [IsManifold I 2 M] in
theorem certSlab_of_sectionRegularity
    {G : Real -> SmoothRiemannianMetric I M}
    {S : TwoTensorSecFamily (I := I) (M := M)}
    {X : TimeDependentVectorField (I := I) (M := M)}
    {N : TwoTensorReaction (I := I) (M := M)}
    {nabla2S : TensorNabla2Family (I := I) (M := M)}
    {nablaS : TensorNabla1Family (I := I) (M := M)}
    {t0 T : Real}
    (ht0 : t0 ∈ Set.Icc 0 T)
    (ht0T : t0 < T)
    (hreg : TensorWeakMaximumPrincipleSectionRegularity (I := I) (M := M) G S X N T)
    (hparabolic : TensorParabolicSupersolutionWithDriftOn
      (I := I) (M := M) G (twoTensorSecToFamily (I := I) (M := M) S) X N
      nabla2S nablaS T) :
    ∃ delta : Real, 0 < delta ∧ t0 + delta ≤ T ∧
      TensorStrictCertSlab (I := I) (M := M) G
        (twoTensorSecToFamily (I := I) (M := M) S) X N delta t0 :=
  certSlab_of_regularity (I := I) (M := M)
    (G := G) (S := twoTensorSecToFamily (I := I) (M := M) S)
    (X := X) (N := N) ht0 ht0T hreg.toRaw hparabolic

end TensorBarrierCertificationSource

end

end DifferentialGeometry.Analysis.Parabolic
