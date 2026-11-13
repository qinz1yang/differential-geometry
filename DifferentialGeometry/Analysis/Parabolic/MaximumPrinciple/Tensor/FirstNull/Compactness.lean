module

public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.FirstNull.Basic
public import DifferentialGeometry.Topology.Order.FirstZero

@[expose] public section

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature
open scoped Topology

set_option autoImplicit false

open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry.Analysis.Parabolic

noncomputable section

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

end

end DifferentialGeometry.Analysis.Parabolic
