module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CoverRegular
public import DifferentialGeometry.Topology.Filter.FiniteIntersection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EmptyThickCores
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventRightFamily
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.BallProperties
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PersistTime
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.LocalVolumeOrder

public section

section


open DifferentialGeometry.Geometry.Measure

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius DifferentialGeometry.Geometry.Metric.Convergence
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem hpersist_same : ∀ (Q : ThreeManifold.EventData.OrientedThreeStage.{u}) (G : ℝ → Q.Metric) (a ε0 : ℝ) (ha : 0 < a),
      0 < ε0 → Q.MetricSmoothUpTo G (Icc a (a + ε0)) → ∀ w : ℝ, 0 < w →
      ∀ (p : Q.Carrier) (r : ℝ), 0 < r →
        curvatureRadius (scaleMetric a⁻¹ (inv_pos.mpr ha) (G a)) p = ENNReal.ofReal r →
        ENNReal.ofReal (w * r ^ 3) ≤ ballVolume (scaleMetric a⁻¹ (inv_pos.mpr ha) (G a)) p r →
        ∃ ε1 : ℝ, 0 < ε1 ∧ ∀ (t : ℝ) (ht : a < t), t ≤ a + ε1 →
          ∃ ρ : ℝ, 0 < ρ ∧
            curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr (ha.trans ht)) (G t)) p =
              ENNReal.ofReal ρ ∧
            ENNReal.ofReal (w / 2 * ρ ^ 3) ≤
              ballVolume (scaleMetric t⁻¹ (inv_pos.mpr (ha.trans ht)) (G t)) p ρ := by
  intro Q G a ε0 ha hε0 hG w hw p r hr hcr hvol
  let : MeasurableSpace Q.Carrier := borel _
  have : BorelSpace Q.Carrier := ⟨rfl⟩
  set g0 := scaleMetric a⁻¹ (inv_pos.mpr ha) (G a) with hg0
  have hg0' : normFamily Q G a = g0 := normFamily_of_pos Q G ha
  have hwr : 0 < w * r ^ 3 := mul_pos hw (pow_pos hr 3)
  have hm : ENNReal.ofReal (9 / 10 * (w * r ^ 3)) <
      DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier g0
        (riemannianBallOf g0 p r) :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hwr).2 (by linarith only [hwr])) hvol
  obtain ⟨l, hl0, hl1, hlv⟩ := exists_ball_measure g0 p hr _ hm
  set mu := (1 + l) / 2 with hmu
  set r1 := (1 + mu) / 2 with hr1
  have hlm : l < mu := by rw [hmu]; linarith only [hl1]
  have hmr1 : mu < r1 := by rw [hr1]; linarith only [hl1, hmu]
  have hr11 : r1 < 1 := by rw [hr1, hmu]; linarith only [hl1]
  have hmu0 : 0 < mu := hl0.trans hlm
  have hr10 : 0 < r1 := hmu0.trans hmr1
  obtain ⟨K0, hK0, hRm⟩ := exists_riemann_bound g0 p
  obtain ⟨q, hqb, hqns⟩ := cr_not_prop g0 p hr hcr (r2 := 21 / 20 * r)
    (by linarith only [hr])
  obtain ⟨epsq, hepsq0, hepsq1, hepsq⟩ := exists_eps_not_sectionalBoundedBelow g0 q
    (s := ((21 / 20 * r) ^ 2)⁻¹) (by positivity) hqns
  have hev : ∀ᶠ e : ℝ in 𝓝 0,
      ((((r1 * r) ^ 2)⁻¹ + e * (360 + K0)) / (1 - e) ^ 2 < ((mu * r) ^ 2)⁻¹) ∧
      (Real.sqrt (1 - e)⁻¹ * (mu * r) < r1 * r) ∧
      (Real.sqrt (1 + e) * (l * r) < mu * r) ∧
      (Real.sqrt (1 + e) * (21 / 20 * r) < (21 / 20) ^ 2 * r) ∧
      (Real.sqrt (((1 - e)⁻¹) ^ 3) < 9 / 8) := by
    refine ContinuousAt.eventually_lt (by fun_prop (disch := norm_num)) continuousAt_const ?_ |>.and ?_
    · norm_num
      rw [inv_lt_inv₀ (by positivity) (by positivity)]
      nlinarith only [mul_pos hmu0 hr, mul_pos hr10 hr, mul_pos (sub_pos.2 hmr1) hr]
    refine ContinuousAt.eventually_lt (by fun_prop (disch := norm_num)) continuousAt_const ?_ |>.and ?_
    · norm_num; nlinarith only [mul_pos (sub_pos.2 hmr1) hr]
    refine ContinuousAt.eventually_lt (by fun_prop (disch := norm_num)) continuousAt_const ?_ |>.and ?_
    · norm_num; nlinarith only [mul_pos (sub_pos.2 hlm) hr]
    refine ContinuousAt.eventually_lt (by fun_prop (disch := norm_num)) continuousAt_const ?_ |>.and ?_
    · norm_num; nlinarith only [hr]
    refine ContinuousAt.eventually_lt (by fun_prop (disch := norm_num)) continuousAt_const ?_
    norm_num
  obtain ⟨δ, hδ, hall⟩ := Metric.eventually_nhds_iff.mp hev
  set e := min (δ / 2) (min epsq (1 / 2)) with he
  have he0 : 0 < e := lt_min (half_pos hδ) (lt_min hepsq0 (by norm_num))
  have he1 : e ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have heq : e ≤ epsq := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨C1, C2, C3, C4, C5⟩ := hall (y := e) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos he0]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
  obtain ⟨ε1, hε1, hε1le, hsm⟩ := exists_metricDerivNorm_le_of_metricSmoothUpTo Q G ha hε0 hG he0
  refine ⟨ε1, hε1, fun t ht hta => ?_⟩
  set gt := scaleMetric t⁻¹ (inv_pos.mpr (ha.trans ht)) (G t) with hgt
  have hs : ∀ (x : Q.Carrier) (k : ℕ), k ≤ 2 → metricDerivNorm k gt g0 g0 x ≤ e := by
    intro x k hk
    have := hsm t ht hta x k hk
    rwa [normFamily_of_pos Q G (ha.trans ht), hg0'] at this
  have h1e : 0 < 1 - e := by linarith only [he1]
  have hup : ∀ (x : Q.Carrier) (v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
      gt.inner x v v ≤ (1 + e) * g0.inner x v v := fun x v =>
    (inner_bounds_of_metricDerivNorm_le g0 gt x (hs x 0 (by norm_num)) v).2
  have hdn : ∀ (x : Q.Carrier) (v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
      g0.inner x v v ≤ (1 - e)⁻¹ * gt.inner x v v := fun x v => by
    have := (inner_bounds_of_metricDerivNorm_le g0 gt x (hs x 0 (by norm_num)) v).1
    rw [← div_eq_inv_mul, le_div_iff₀ h1e]
    linarith only [this]
  have hc1 : 0 < 1 + e := by linarith only [he0]
  have hc2 : 0 < (1 - e)⁻¹ := inv_pos.2 h1e
  have hR2 : 0 < mu * r := mul_pos hmu0 hr
  have hR1 : 0 < r1 * r := mul_pos hr10 hr
  have hprop2 : ∀ q' ∈ riemannianBallOf gt p (mu * r),
      DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelowAt gt q' (-((mu * r) ^ 2)⁻¹) := by
    intro q' hq'
    have hsub : q' ∈ riemannianBallOf g0 p (r1 * r) :=
      riemannianBallOf_mono g0 p C2.le
        (riemannianBallOf_subset_of_inner_le gt g0 hc2 hdn p (mu * r) hq')
    have hsb0 := cr_prop_of_lt g0 p hcr hR1
      (by nlinarith only [mul_pos (sub_pos.2 hr11) hr]) q' hsub
    have hsb := sectionalBoundedBelow_transfer gt g0 q'
      (by linarith only [he0, he1]) (a := ((r1 * r) ^ 2)⁻¹)
      (K := K0) (by positivity) hK0 (fun k hk => hs q' k hk) hsb0 (hRm q')
    exact sb_mono gt q' (neg_le_neg C1.le) hsb
  have hlow := ofReal_le_curvatureRadius gt hR2 hprop2
  have hupper : curvatureRadius gt p ≤ ENNReal.ofReal (Real.sqrt (1 + e) * (21 / 20 * r)) := by
    refine cr_upper gt p fun R hR hpR => ?_
    by_contra hlt
    push Not at hlt
    have h1 : 21 / 20 * r ≤ Real.sqrt (1 + e) * (21 / 20 * r) := by
      have : 1 ≤ Real.sqrt (1 + e) := Real.one_le_sqrt.2 (by linarith only [he0])
      nlinarith only [this, mul_pos (by norm_num : (0 : ℝ) < 21 / 20) hr]
    have hqR := hpR q (riemannianBallOf_mono gt p hlt.le
      (riemannianBallOf_subset_of_inner_le g0 gt hc1 hup p _ hqb))
    refine hepsq gt (fun k hk => (hs q k hk).trans heq) ?_
    refine sb_mono gt q ?_ hqR
    exact neg_le_neg (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (h1.trans hlt.le) 2))
  have hne : curvatureRadius gt p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
  set ρ := (curvatureRadius gt p).toReal with hρ
  have hcrt : curvatureRadius gt p = ENNReal.ofReal ρ := (ENNReal.ofReal_toReal hne).symm
  have hρlo : mu * r ≤ ρ := by
    have := hlow; rw [hcrt] at this
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 this
  have hρhi : ρ ≤ Real.sqrt (1 + e) * (21 / 20 * r) := by
    have := hupper; rw [hcrt] at this
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
  have hρ0 : 0 < ρ := hR2.trans_le hρlo
  refine ⟨ρ, hρ0, hcrt, ?_⟩
  have hSsub : riemannianBallOf g0 p (l * r) ⊆ riemannianBallOf gt p ρ :=
    fun y hy => riemannianBallOf_mono gt p hρlo
      (riemannianBallOf_mono gt p C3.le
        (riemannianBallOf_subset_of_inner_le g0 gt hc1 hup p _ hy))
  have hSmeas : MeasurableSet (riemannianBallOf g0 p (l * r)) :=
    (isOpen_lt (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist g0 p) continuous_const).measurableSet
  have hv := Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_le_on gt g0 hSmeas hc2 (fun x _ v => hdn x v)
  have hfr : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  rw [hfr] at hv
  have hc0 : 0 < Real.sqrt (((1 - e)⁻¹) ^ 3) := Real.sqrt_pos.2 (by positivity)
  have hmain : ENNReal.ofReal (Real.sqrt (((1 - e)⁻¹) ^ 3)) *
      ENNReal.ofReal (w / 2 * ρ ^ 3) ≤ ENNReal.ofReal (Real.sqrt (((1 - e)⁻¹) ^ 3)) *
      DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier gt
        (riemannianBallOf gt p ρ) := by
    rw [← ENNReal.ofReal_mul hc0.le]
    refine le_trans ?_ (hv.trans (mul_le_mul' le_rfl (measure_mono hSsub)))
    refine le_trans ?_ hlv.le
    refine ENNReal.ofReal_le_ofReal ?_
    have hρ' : ρ ≤ (21 / 20) ^ 2 * r := hρhi.trans C4.le
    have hρ3 : ρ ^ 3 ≤ ((21 / 20) ^ 2 * r) ^ 3 := pow_le_pow_left₀ hρ0.le hρ' 3
    have h4 : w / 2 * ρ ^ 3 ≤ w / 2 * ((21 / 20) ^ 2 * r) ^ 3 :=
      mul_le_mul_of_nonneg_left hρ3 (by positivity)
    have h5 : Real.sqrt (((1 - e)⁻¹) ^ 3) * (w / 2 * ρ ^ 3) ≤ 9 / 8 * (w / 2 * ((21 / 20) ^ 2 * r) ^ 3) :=
      mul_le_mul C5.le h4 (by positivity) (by norm_num)
    nlinarith only [h5, hwr]
  have h0 : ENNReal.ofReal (Real.sqrt (((1 - e)⁻¹) ^ 3)) ≠ 0 := by simpa using hc0
  exact (ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top).1 hmain

end DifferentialGeometry.RicciFlow.LongTime
end
end
open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem thick_slice_of_family {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (s : RegularSlice F.observation) {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (hst : s.stage = Q) (m : Q.Metric) (hm : HEq s.metric m) (q : Q.Carrier) (w ρ : ℝ)
    (hc : CurvatureRadius.curvatureRadius (scaleMetric s.time⁻¹ (inv_pos.mpr s.positive) m) q = ENNReal.ofReal ρ)
    (hv : ENNReal.ofReal (w * ρ ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric s.time⁻¹ (inv_pos.mpr s.positive) m) q ρ) :
    CurvatureRadius.curvatureRadius s.normalizedMetric
        (cast (congrArg (fun Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u} => Q.Carrier) hst.symm) q) =
        ENNReal.ofReal ρ ∧
      ENNReal.ofReal (w * ρ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.normalizedMetric
        (cast (congrArg (fun Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u} => Q.Carrier) hst.symm) q) ρ := by
  subst hst
  obtain rfl := eq_of_heq hm
  exact ⟨hc, hv⟩

theorem cast_eq_of_sliceCast {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (s : RegularSlice F.observation) {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (hst : s.stage = Q) (x : (postStage F.observation s.time).Carrier) (q : Q.Carrier)
    (h : sliceCast s x =
      cast (congrArg (fun Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u} => Q.Carrier) hst.symm) q) :
    cast (congrArg (fun Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u} => Q.Carrier)
      ((postStage_eq_sliceStage s).trans hst)) x = q := by
  subst hst
  unfold sliceCast at h
  simpa using h

theorem cover_event_of_lim {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K count : ℕ)
    (model : Fin count → FiniteVolumeHyperbolicModel.{u}) (Tr : ∀ i, HyperbolicTruncation (model i))
    (start : Fin count → ℝ) (α : Fin count → ℝ → ℝ)
    (Ω : ∀ i, TopologicalSpace.Opens (ℝ × (model i).Carrier))
    (map : ∀ i (t : ℝ), start i ≤ t → (model i).Carrier → (postStage F.observation t).Carrier)
    (hstart : ∀ i, 0 < start i) (hpos : ∀ i t, start i ≤ t → 0 < α i t)
    (hdecay : ∀ i (ε : ℝ), 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → α i t < ε)
    (hsmooth : ∀ i t (ht : start i ≤ t),
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ (map i t ht) (sourceSlice (Ω i) t))
    (hemb : ∀ i t (ht : start i ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞
      (fun x : sourceSlice (Ω i) t => map i t ht x))
    (hball : ∀ i t, start i ≤ t → riemannianBallOf (model i).metric (model i).basepoint
      (2 * (α i t)⁻¹) ⊆ sourceSlice (Ω i) t)
    (hck : ∀ i t (ht : start i ≤ t), ∀ k : ℕ, k ≤ max K ⌈(α i t)⁻¹⌉₊ →
      ∀ p ∈ riemannianBallOf (model i).metric (model i).basepoint (2 * (α i t)⁻¹),
        Geometry.Hyperbolic.ckErr (model i) (postMetric F.observation t) t⁻¹ (map i t ht) k p < α i t)
    (hDone : ∀ w : ℝ, 0 < w → ∀ S : LatePointSequence F, IsWThickSequence S w →
      ¬ ∀ (i : Fin count) (R : ℝ), ∃ J : ℕ, ∀ j, J ≤ j → ∀ hj : start i ≤ (S.slices j).time,
        S.point j ∉ sliceCast (S.slices j) ''
          (map i _ hj '' riemannianBallOf (model i).metric (model i).basepoint R))
    (hlim : ∀ (i : Fin count) (a : ℝ) (ha : start i ≤ a) (Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
      (hQa : postStage F.observation a = Q) (N : ℝ), N + 1 < (α i a)⁻¹ → ∀ q : Q.Carrier,
      (∀ δ : ℝ, 0 < δ → ∃ (t : ℝ) (ht : start i ≤ t) (hQt : postStage F.observation t = Q),
        a < t ∧ t ≤ a + δ ∧ ∃ y ∈ riemannianBallOf (model i).metric (model i).basepoint N,
          cast (congrArg (fun Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u} => Q.Carrier) hQt) (map i t ht y) = q) →
      ∃ y ∈ riemannianBallOf (model i).metric (model i).basepoint (N + 1),
        cast (congrArg (fun Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u} => Q.Carrier) hQa) (map i a ha y) = q) :
    ∃ w0 : ℝ, 0 < w0 ∧ ∀ w : ℝ, 0 < w → ∃ T : ℝ, ∀ (t : ℝ) (ht0 : 0 < t), T ≤ t →
      t ∈ F.observation.eventTimes → ∀ w' : ℝ, w ≤ w' → w' ≤ w0 →
        ∀ (p : (postStage F.observation t).Carrier) (r : ℝ), 0 < r →
          CurvatureRadius.curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr ht0) (postMetric F.observation t)) p =
            ENNReal.ofReal r →
          ENNReal.ofReal (w' * r ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹ (inv_pos.mpr ht0) (postMetric F.observation t)) p r →
          ∃ (i : Fin count) (hi : start i ≤ t),
            p ∈ map i t hi '' riemannianBallOf (model i).metric (model i).basepoint w'⁻¹ := by
  choose w0 hw0 Tg hG using fun i => thick_transfer F K (model i) (Tr i) (start i)
    (hstart i) (α i) (Ω i) (map i) (hpos i) (hdecay i) (hemb i) (hsmooth i) (hball i) (hck i)
  have hsum0 : 0 ≤ ∑ i, (w0 i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.mpr (hw0 i)).le
  refine ⟨(1 + ∑ i, (w0 i)⁻¹)⁻¹, by positivity, fun w hw => ?_⟩
  have hw0le : ∀ i, (1 + ∑ i, (w0 i)⁻¹)⁻¹ ≤ w0 i := fun i => by
    have h1 : (w0 i)⁻¹ ≤ 1 + ∑ i, (w0 i)⁻¹ := by
      have := Finset.single_le_sum (f := fun i => (w0 i)⁻¹)
        (fun j _ => (inv_pos.mpr (hw0 j)).le) (Finset.mem_univ i)
      linarith
    simpa using inv_anti₀ (inv_pos.mpr (hw0 i)) h1
  obtain ⟨N, T₀, hcov⟩ := cover_regular_of_done F count model start map (w / 2)
    (hDone (w / 2) (half_pos hw))
  choose Td hTd using fun i => hdecay i (1 / ((N : ℝ) + 2)) (by positivity)
  refine ⟨max T₀ (∑ i, (|Tg i| + |Td i| + |start i|)),
    fun a ha0 hT hev w' hww' hw'0 p r hr hcr hth => ?_⟩
  have hTi : ∀ i, |Tg i| + |Td i| + |start i| ≤ a := fun i =>
    (Finset.single_le_sum (f := fun i => |Tg i| + |Td i| + |start i|) (fun j _ => by positivity)
      (Finset.mem_univ i)).trans ((le_max_right _ _).trans hT)
  have hsa : ∀ i, start i ≤ a := fun i => (le_abs_self _).trans
    (by linarith [abs_nonneg (Tg i), abs_nonneg (Td i), hTi i])
  have hw'pos : 0 < w' := hw.trans_le hww'
  have hT₀a : T₀ ≤ a := (le_max_left _ _).trans hT
  obtain ⟨Q, G, ε0, hε0, hsm, hQ, hpost, hslices⟩ := exists_smooth_right_family F.observation hev
  obtain ⟨hcrq, hthq⟩ := thick_cast_of_post F a hQ (G a) hpost (inv_pos.mpr ha0) p w' r hcr hth
  obtain ⟨q, hq⟩ : ∃ q : Q.Carrier,
      q = cast (congrArg (fun Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u} => Q.Carrier) hQ) p := ⟨_, rfl⟩
  rw [← hq] at hcrq hthq
  obtain ⟨ε1, hε1, hpers⟩ := hpersist_same Q G a ε0 ha0 hε0 hsm w' hw'pos q r hr hcrq hthq
  obtain ⟨ε2, hε2, -, hgap⟩ := exists_eventFree_gap F.observation (te := a)
  have hfreq : ∀ δ : ℝ, 0 < δ → ∃ i, ∃ (t : ℝ) (ht : start i ≤ t)
      (hQt : postStage F.observation t = Q), a < t ∧ t ≤ a + δ ∧
        ∃ y ∈ riemannianBallOf (model i).metric (model i).basepoint N,
          cast (congrArg (fun Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u} => Q.Carrier) hQt) (map i t ht y) = q := by
    intro δ hδ
    have hm0 : 0 < min (min δ ε0) (min ε1 ε2) := lt_min (lt_min hδ hε0) (lt_min hε1 hε2)
    have hmδ : min (min δ ε0) (min ε1 ε2) ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have hm0' : min (min δ ε0) (min ε1 ε2) ≤ ε0 := (min_le_left _ _).trans (min_le_right _ _)
    have hm1 : min (min δ ε0) (min ε1 ε2) ≤ ε1 := (min_le_right _ _).trans (min_le_left _ _)
    have hm2 : min (min δ ε0) (min ε1 ε2) ≤ ε2 := (min_le_right _ _).trans (min_le_right _ _)
    have hnot : a + min (min δ ε0) (min ε1 ε2) ∉ F.observation.eventTimes := fun hmem =>
      hgap _ hmem (by linarith) (by linarith)
    obtain ⟨s, hs⟩ := regularSlice_exists_of_not_eventTime F.observation _ (by linarith) hnot
    have hs1 : a < s.time := by rw [hs]; linarith
    obtain ⟨hst, hsmet⟩ := hslices s hs1 (by rw [hs]; linarith)
    obtain ⟨ρ, hρ, hc, hv⟩ := hpers s.time hs1 (by rw [hs]; linarith)
    obtain ⟨hc', hv'⟩ := thick_slice_of_family F s hst (G s.time) hsmet q (w' / 2) ρ hc hv
    have hv'' : ENNReal.ofReal (w / 2 * ρ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.normalizedMetric
        (cast (congrArg (fun Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u} => Q.Carrier) hst.symm) q) ρ :=
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity))).trans hv'
    obtain ⟨i, hi, x, ⟨y, hy, rfl⟩, hx⟩ := hcov s (hT₀a.trans hs1.le) _ ρ hρ hc' hv''
    exact ⟨i, s.time, hi, (postStage_eq_sliceStage s).trans hst, hs1,
      by rw [hs]; linarith, y, hy, cast_eq_of_sliceCast F s hst _ q hx⟩
  obtain ⟨i, hi⟩ := DifferentialGeometry.Topology.exists_frequent_index (fun i δ => ∃ (t : ℝ) (ht : start i ≤ t)
      (hQt : postStage F.observation t = Q), a < t ∧ t ≤ a + δ ∧
        ∃ y ∈ riemannianBallOf (model i).metric (model i).basepoint N,
          cast (congrArg (fun Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u} => Q.Carrier) hQt) (map i t ht y) = q)
    (fun _ _ _ hδδ' ⟨t, ht, hQt, h1, h2, h3⟩ => ⟨t, ht, hQt, h1, h2.trans (by linarith), h3⟩) hfreq
  have hαa := hpos i a (hsa i)
  have hα1 : α i a < 1 / ((N : ℝ) + 2) := hTd i a ((le_abs_self _).trans
    (by linarith [abs_nonneg (Tg i), abs_nonneg (start i), hTi i]))
  have hαN : (N : ℝ) + 2 < (α i a)⁻¹ := by
    rw [lt_inv_comm₀ (by positivity) hαa]; simpa [one_div] using hα1
  obtain ⟨y, hy, hyq⟩ := hlim i a (hsa i) Q hQ N (by linarith) q hi
  rw [hq] at hyq
  have hyp : map i a (hsa i) y = p := (cast_inj _).1 hyq
  subst hyp
  refine ⟨i, hsa i, y, ?_, rfl⟩
  exact hG i a (hsa i) ((le_abs_self _).trans
      (by linarith [abs_nonneg (Td i), abs_nonneg (start i), hTi i])) w' hw'pos
    (hw'0.trans (hw0le i)) y (DifferentialGeometry.riemannianBallOf_mono _ _ (by linarith) hy) r hr hcr hth

end DifferentialGeometry.RicciFlow.LongTime
