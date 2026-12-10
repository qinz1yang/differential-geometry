module

public import DifferentialGeometry.Analysis.Calculus.AntitoneLevelLimit
public import DifferentialGeometry.Analysis.Calculus.Compactness.ArzelaAscoli
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalBundleCompactness
public import DifferentialGeometry.Geometry.Comparison.Soul.SbrDirectional
public import DifferentialGeometry.Geometry.Comparison.Soul.SbrFlowUniqueness
public import DifferentialGeometry.Geometry.Comparison.Soul.SbrGradient
public import DifferentialGeometry.Geometry.Comparison.Soul.SbrMetricVelocity
public import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
public import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff
public import DifferentialGeometry.Topology.MetricSpace.Approximation
public import DifferentialGeometry.Topology.MetricSpace.PiecewiseCurve
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Soul

section Metric

variable {X : Type*} [MetricSpace X]

theorem exists_nearest_superlevel
    (F : X → ℝ) (hF : Continuous F) (hC : IsCompact {z : X | 0 ≤ F z})
    {s : ℝ} (hs : 0 ≤ s) (q : X) (hq : s ≤ F q) (x : X) :
    ∃ y : X, s ≤ F y ∧ IsMinOn (dist x) {z : X | s ≤ F z} y := by
  have hK : IsCompact {z : X | s ≤ F z} :=
    hC.of_isClosed_subset (isClosed_le continuous_const hF) (fun _ hz => hs.trans hz)
  exact hK.exists_isMinOn ⟨q, hq⟩ (continuous_const.dist continuous_id).continuousOn

end Metric

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

private theorem exists_intrinsic_segment_dist_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p q : M) :
    ∃ v : TangentSpace I p, intrinsicGeodesic g hEnorm p v 1 = q ∧
      ∀ t : ℝ, 0 ≤ t →
        dist p (intrinsicGeodesic g hEnorm p v t) ≤ dist p q * t := by
  obtain ⟨v, hv, hlen⟩ := Exponential.minExp_of_ne_top (I := I) g hEnorm p q (by
    rw [← IsRiemannianManifold.out (I := I)]
    exact edist_ne_top p q)
  rw [← IsRiemannianManifold.out (I := I), edist_dist,
    ENNReal.toReal_ofReal dist_nonneg] at hlen
  refine ⟨v, hv, ?_⟩
  intro t ht
  have h := Exponential.intrinsicGeodesic_riemannianEDist_le g hEnorm p v ht
  rw [← IsRiemannianManifold.out (I := I), edist_dist,
    intrinsicGeodesic_zero, sub_zero, hlen] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg dist_nonneg ht)).mp h

theorem nearest_superlevel_eq_level
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {F : M → ℝ} (hF : Continuous F) {r s : ℝ} {x y : M}
    (hx : F x = r) (hrs : r < s) (hy : s ≤ F y)
    (hnearest : IsMinOn (dist x) {z : M | s ≤ F z} y) :
    F y = s := by
  apply le_antisymm ?_ hy
  by_contra hnot
  have hys : s < F y := lt_of_not_ge hnot
  have hxy : x ≠ y := by
    intro heq
    have hFy : F y = r := heq ▸ hx
    linarith
  have hdpos : 0 < dist x y := dist_pos.mpr hxy
  obtain ⟨v, hone, hdist⟩ := exists_intrinsic_segment_dist_le g hEnorm x y
  have hcont : Continuous (fun t : ℝ => F (intrinsicGeodesic g hEnorm x v t)) :=
    hF.comp (intrinsicGeodesic_continuous g hEnorm x v)
  have hs : s ∈ Ioo (F (intrinsicGeodesic g hEnorm x v 0))
      (F (intrinsicGeodesic g hEnorm x v 1)) := by
    rw [intrinsicGeodesic_zero, hone, hx]
    exact ⟨hrs, hys⟩
  obtain ⟨t, ht, hFt⟩ :=
    intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn hs
  have hnear : dist x y ≤ dist x (intrinsicGeodesic g hEnorm x v t) :=
    (isMinOn_iff.mp hnearest) _ hFt.ge
  have hstrict : dist x (intrinsicGeodesic g hEnorm x v t) < dist x y :=
    (hdist t ht.1.le).trans_lt (by
      nlinarith [mul_pos hdpos (sub_pos.mpr ht.2)])
  exact (not_lt_of_ge hnear) hstrict

theorem nearest_superlevel_dist_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (F : M → ℝ)
    (hconc : ∀ (p : M) (v : TangentSpace I p),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))
    (hC : IsCompact {z : M | 0 ≤ F z})
    {r s T m : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsT : s ≤ T) (hTm : T < m)
    (q : M) (hq : F q = m) {x y : M} (hx : F x = r)
    (hnearest : IsMinOn (dist x) {z : M | s ≤ F z} y) :
    dist x y ≤ Metric.diam {z : M | 0 ≤ F z} / (m - T) * (s - r) := by
  have hrm : r < m := (hrs.trans_le hsT).trans hTm
  have hmr : 0 < m - r := sub_pos.mpr hrm
  have hmt : 0 < m - T := sub_pos.mpr hTm
  have hsr : 0 ≤ s - r := sub_nonneg.mpr hrs.le
  let theta : ℝ := (s - r) / (m - r)
  have htheta : 0 ≤ theta := div_nonneg hsr hmr.le
  have hthetaone : theta ≤ 1 := (div_le_one₀ hmr).mpr (by linarith)
  obtain ⟨v, hone, hdist⟩ := exists_intrinsic_segment_dist_le g hEnorm x q
  have hconctheta := (hconc x v).2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    (sub_nonneg.mpr hthetaone) htheta (by ring : (1 - theta) + theta = 1)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, intrinsicGeodesic_zero,
    hone, hx, hq] at hconctheta
  have hcomb : (1 - theta) * r + theta * m = s := by
    dsimp only [theta]
    field_simp [hmr.ne']
    ring
  have hlevel : s ≤ F (intrinsicGeodesic g hEnorm x v theta) := by
    rwa [hcomb] at hconctheta
  have hxC : x ∈ {z : M | 0 ≤ F z} := by simpa only [mem_ofPred_eq, hx] using hr
  have hqC : q ∈ {z : M | 0 ≤ F z} := by
    change 0 ≤ F q
    rw [hq]
    linarith
  have hdiam : dist x q ≤ Metric.diam {z : M | 0 ≤ F z} :=
    Metric.dist_le_diam_of_mem hC.isBounded hxC hqC
  have hthetabound : theta ≤ (s - r) / (m - T) :=
    div_le_div_of_nonneg_left hsr hmt (by linarith)
  calc
    dist x y ≤ dist x (intrinsicGeodesic g hEnorm x v theta) :=
      (isMinOn_iff.mp hnearest) _ hlevel
    _ ≤ dist x q * theta := hdist theta htheta
    _ ≤ Metric.diam {z : M | 0 ≤ F z} * theta := mul_le_mul_of_nonneg_right hdiam htheta
    _ ≤ Metric.diam {z : M | 0 ≤ F z} * ((s - r) / (m - T)) :=
      mul_le_mul_of_nonneg_left hthetabound Metric.diam_nonneg
    _ = Metric.diam {z : M | 0 ≤ F z} / (m - T) * (s - r) := by ring

theorem exists_nearest_superlevel_exact_level
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (F : M → ℝ) (hF : Continuous F) (hC : IsCompact {z : M | 0 ≤ F z})
    {r s m : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsm : s ≤ m)
    (hmax : ∃ q : M, F q = m ∧ ∀ z : M, F z ≤ m)
    (x : M) (hx : F x = r) :
    ∃ y : M, F y = s ∧ IsMinOn (dist x) {z : M | s ≤ F z} y := by
  obtain ⟨q, hq, _hmax⟩ := hmax
  obtain ⟨y, hy, hnearest⟩ := exists_nearest_superlevel F hF hC
    (hr.trans hrs.le) q (by simpa only [hq] using hsm) x
  exact ⟨y, nearest_superlevel_eq_level g hEnorm hF hx hrs hy hnearest, hnearest⟩

theorem exists_nearest_superlevel_step
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (F : M → ℝ) (hF : Continuous F)
    (hconc : ∀ (p : M) (v : TangentSpace I p),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))
    (hC : IsCompact {z : M | 0 ≤ F z})
    {r s T m : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsT : s ≤ T) (hTm : T < m)
    (hmax : ∃ q : M, F q = m ∧ ∀ z : M, F z ≤ m)
    (x : M) (hx : F x = r) :
    ∃ y : M, F y = s ∧ IsMinOn (dist x) {z : M | s ≤ F z} y ∧
      dist x y ≤ Metric.diam {z : M | 0 ≤ F z} / (m - T) * (s - r) := by
  obtain ⟨y, hy, hnearest⟩ := exists_nearest_superlevel_exact_level g hEnorm F hF hC
    hr hrs (hsT.trans hTm.le) hmax x hx
  obtain ⟨q, hq, _hmax⟩ := hmax
  exact ⟨y, hy, hnearest,
    nearest_superlevel_dist_le g hEnorm F hconc hC hr hrs hsT hTm q hq hx hnearest⟩

end DifferentialGeometry.Geometry.Comparison.Soul

end

end

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Soul

section Gluing

variable {X : Type*} [MetricSpace X]

private theorem lipschitzWith_of_ordered_dist
    (K : ℝ≥0) (f : ℝ → X)
    (h : ∀ s t : ℝ, s ≤ t → dist (f s) (f t) ≤ K * (t - s)) :
    LipschitzWith K f := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rcases le_total s t with hst | hts
  · simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
      using h s t hst
  · simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts), dist_comm]
      using h t s hts

end Gluing

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

private theorem lipschitzWith_intrinsicGeodesic_of_speed_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) (v : TangentSpace I p) (K : ℝ≥0)
    (hK : Real.sqrt (g.inner p v v) ≤ K) :
    LipschitzWith K (intrinsicGeodesic g hEnorm p v) := by
  apply lipschitzWith_of_ordered_dist
  intro s t hst
  have h := Exponential.intrinsicGeodesic_riemannianEDist_le g hEnorm p v hst
  rw [← IsRiemannianManifold.out (I := I), edist_dist] at h
  have hd := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hst))).mp h
  exact hd.trans (mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr hst))

theorem exists_nearest_superlevel_euler_polygon
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (F : M → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F)
    (hconc : ∀ (p : M) (v : TangentSpace I p),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))
    (hC : IsCompact {z : M | 0 ≤ F z})
    {a T m : ℝ} (ha : 0 ≤ a) (haT : a < T) (hTm : T < m)
    (hmax : ∃ q : M, F q = m ∧ ∀ z : M, F z ≤ m)
    (N : ℕ) (hN : 0 < N) (x : M) (hx : F x = a) :
    let mesh : ℝ := (T - a) / (N : ℝ)
    let time : ℕ → ℝ := fun i => a + (i : ℝ) * mesh
    let K : ℝ≥0 := Real.toNNReal (Metric.diam {z : M | 0 ≤ F z} / (m - T))
    ∃ (node : ℕ → M) (v : (i : ℕ) → TangentSpace I (node i)) (curve : ℝ → M),
      node 0 = x ∧
      (∀ i ≤ N, F (node i) = time i) ∧
      (∀ i ≤ N, node i ∈ {z : M | 0 ≤ F z}) ∧
      (∀ i < N, IsMinOn (dist (node i)) {z : M | time (i + 1) ≤ F z} (node (i + 1)) ∧
        dist (node i) (node (i + 1)) ≤ K * mesh) ∧
      (∀ i < N, intrinsicGeodesic g hEnorm (node i) (v i) 1 = node (i + 1) ∧
        Real.sqrt (g.inner (node i) (v i) (v i)) = dist (node i) (node (i + 1))) ∧
      LipschitzWith K curve ∧ curve a = x ∧
      (∀ i ≤ N, curve (time i) = node i) ∧
      (∀ i < N, EqOn curve
        (fun t => intrinsicGeodesic g hEnorm (node i) (v i) ((t - time i) / mesh))
        (Icc (time i) (time (i + 1)))) ∧
      MapsTo curve (Icc a T) {z : M | 0 ≤ F z} ∧
      ∀ t ∈ Icc a T, t ≤ F (curve t) ∧ F (curve t) ≤ t + (L : ℝ) * K * mesh := by
  classical
  dsimp only
  let mesh : ℝ := (T - a) / (N : ℝ)
  let time : ℕ → ℝ := fun i => a + (i : ℝ) * mesh
  let K : ℝ≥0 := Real.toNNReal (Metric.diam {z : M | 0 ≤ F z} / (m - T))
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmesh : 0 < mesh := div_pos (sub_pos.mpr haT) hNreal
  have hK : (K : ℝ) = Metric.diam {z : M | 0 ≤ F z} / (m - T) :=
    Real.coe_toNNReal _ (div_nonneg Metric.diam_nonneg (sub_pos.mpr hTm).le)
  have htime : StrictMono time := by
    intro i j hij
    simpa only [time, add_comm] using
      add_lt_add_left (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hmesh) a
  have htime0 : time 0 = a := by simp only [time, Nat.cast_zero, zero_mul, add_zero]
  have htimeN : time N = T := by
    dsimp only [time, mesh]
    field_simp [hNreal.ne']
    ring
  have hstep (i : ℕ) : time (i + 1) - time i = mesh := by
    simp only [time, Nat.cast_add, Nat.cast_one]
    ring
  have htime_nonneg (i : ℕ) : 0 ≤ time i := by
    rw [← htime0] at ha
    exact ha.trans (htime.monotone (Nat.zero_le i))
  have hnext : ∀ i < N, ∀ p : M, F p = time i →
      ∃ q : M, F q = time (i + 1) ∧
        IsMinOn (dist p) {z : M | time (i + 1) ≤ F z} q ∧
        dist p q ≤ K * mesh := by
    intro i hi p hp
    have hiT : time (i + 1) ≤ T := by
      rw [← htimeN]
      exact htime.monotone (Nat.succ_le_of_lt hi)
    obtain ⟨q, hq, hmin, hdist⟩ := exists_nearest_superlevel_step g hEnorm F
      hF.continuous hconc hC (htime_nonneg i) (htime (Nat.lt_succ_self i))
      hiT hTm hmax p hp
    refine ⟨q, hq, hmin, ?_⟩
    simpa only [hstep, hK] using hdist
  let nextNode (i : ℕ) (p : M) : M :=
    if hi : i < N then
      if hp : F p = time i then (hnext i hi p hp).choose else p
    else p
  let node : ℕ → M := Nat.rec x (fun i p => nextNode i p)
  have hnode0 : node 0 = x := rfl
  have hnode_succ (i : ℕ) : node (i + 1) = nextNode i (node i) := rfl
  have hnodelevel : ∀ i ≤ N, F (node i) = time i := by
    intro i
    induction i with
    | zero =>
      intro _hi
      simpa only [hnode0, htime0] using hx
    | succ i ih =>
      intro hi
      have hiN : i < N := Nat.lt_of_succ_le hi
      have hp := ih (Nat.le_of_succ_le hi)
      rw [hnode_succ]
      dsimp only [nextNode]
      rw [dite_eq_left hiN, dite_eq_left hp]
      exact (hnext i hiN (node i) hp).choose_spec.1
  have hnodeC : ∀ i ≤ N, node i ∈ {z : M | 0 ≤ F z} := by
    intro i hi
    change 0 ≤ F (node i)
    rw [hnodelevel i hi]
    exact htime_nonneg i
  have hnodestep : ∀ i < N,
      IsMinOn (dist (node i)) {z : M | time (i + 1) ≤ F z} (node (i + 1)) ∧
        dist (node i) (node (i + 1)) ≤ K * mesh := by
    intro i hi
    have hp := hnodelevel i hi.le
    rw [hnode_succ]
    dsimp only [nextNode]
    rw [dite_eq_left hi, dite_eq_left hp]
    exact (hnext i hi (node i) hp).choose_spec.2
  have hminseg (i : ℕ) : ∃ v : TangentSpace I (node i),
      intrinsicGeodesic g hEnorm (node i) v 1 = node (i + 1) ∧
        Real.sqrt (g.inner (node i) v v) = dist (node i) (node (i + 1)) := by
    obtain ⟨v, hv, hlen⟩ := Exponential.minExp_of_ne_top g hEnorm (node i) (node (i + 1)) (by
      rw [← IsRiemannianManifold.out (I := I)]
      exact edist_ne_top _ _)
    rw [← IsRiemannianManifold.out (I := I), edist_dist,
      ENNReal.toReal_ofReal dist_nonneg] at hlen
    exact ⟨v, hv, hlen⟩
  choose v hvend hvspeed using hminseg
  let segment (i : ℕ) (t : ℝ) : M :=
    intrinsicGeodesic g hEnorm (node i) (v i) ((t - time i) / mesh)
  have hleft (i : ℕ) : segment i (time i) = node i := by
    simp only [segment, sub_self, zero_div, intrinsicGeodesic_zero]
  have hright (i : ℕ) : segment i (time (i + 1)) = node (i + 1) := by
    simp only [segment, hstep, div_self hmesh.ne', hvend]
  have hseglip : ∀ i < N, LipschitzWith K (segment i) := by
    intro i hi
    let speed : ℝ≥0 := Real.toNNReal (dist (node i) (node (i + 1)))
    have hspeed : (speed : ℝ) = dist (node i) (node (i + 1)) :=
      Real.coe_toNNReal _ dist_nonneg
    have hLip := lipschitzWith_intrinsicGeodesic_of_speed_le g hEnorm
      (node i) (v i) speed (by rw [hvspeed, hspeed])
    apply lipschitzWith_of_ordered_dist
    intro s t hst
    have hparam : (s - time i) / mesh ≤ (t - time i) / mesh :=
      div_le_div_of_nonneg_right (sub_le_sub_right hst _) hmesh.le
    have hd : dist (segment i s) (segment i t) ≤
        dist (node i) (node (i + 1)) * ((t - time i) / mesh - (s - time i) / mesh) := by
      simpa only [segment, hspeed, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr hparam), neg_sub] using
        hLip.dist_le_mul ((s - time i) / mesh) ((t - time i) / mesh)
    refine hd.trans ((mul_le_mul_of_nonneg_right (hnodestep i hi).2
      (sub_nonneg.mpr hparam)).trans_eq ?_)
    field_simp
    ring
  let err : ℝ := (L : ℝ) * K * mesh
  have herr : 0 ≤ err := mul_nonneg (mul_nonneg L.coe_nonneg K.coe_nonneg) hmesh.le
  have hseglevel : ∀ i < N, ∀ t ∈ Icc (time i) (time (i + 1)),
      t ≤ F (segment i t) ∧ F (segment i t) ≤ t + err := by
    intro i hi t ht
    let theta : ℝ := (t - time i) / mesh
    have htheta : 0 ≤ theta := div_nonneg (sub_nonneg.mpr ht.1) hmesh.le
    have hthetaone : theta ≤ 1 := (div_le_one₀ hmesh).mpr (by
      have hs := hstep i
      linarith [ht.2])
    have hconctheta := (hconc (node i) (v i)).2
      (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
      (sub_nonneg.mpr hthetaone) htheta (by ring : (1 - theta) + theta = 1)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, intrinsicGeodesic_zero,
      hvend, hnodelevel i hi.le, hnodelevel (i + 1) (Nat.succ_le_of_lt hi)] at hconctheta
    have hcomb : (1 - theta) * time i + theta * time (i + 1) = t := by
      calc
        (1 - theta) * time i + theta * time (i + 1) =
            time i + theta * (time (i + 1) - time i) := by ring
        _ = time i + (t - time i) := by
          rw [hstep]
          dsimp only [theta]
          rw [div_mul_cancel₀ _ hmesh.ne']
        _ = t := by ring
    have hlower : t ≤ F (segment i t) := by
      rw [hcomb] at hconctheta
      exact hconctheta
    have hsegdist : dist (segment i t) (node i) ≤ K * mesh := by
      have hd := (hseglip i hi).dist_le_mul t (time i)
      rw [hleft, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hd
      refine hd.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
      have hs := hstep i
      linarith [ht.2]
    have hvalue := hF.dist_le_mul (segment i t) (node i)
    rw [Real.dist_eq, hnodelevel i hi.le] at hvalue
    have hupper : F (segment i t) - time i ≤ err :=
      (le_abs_self _).trans (hvalue.trans (by
        dsimp only [err]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsegdist L.coe_nonneg))
    exact ⟨hlower, by linarith [ht.1]⟩
  obtain ⟨curve, hcurveLip, hcurve0, hnodes, hpieces, hlevels⟩ :=
    DifferentialGeometry.Topology.MetricSpace.exists_glued_mesh_curve K N time htime node segment F err herr
      (hnodelevel 0 (Nat.zero_le N)) (fun i _hi => hleft i) (fun i _hi => hright i)
      hseglip hseglevel
  have hstart : curve a = x := by simpa only [htime0, hnode0] using hcurve0
  have hlevels' : ∀ t ∈ Icc a T,
      t ≤ F (curve t) ∧ F (curve t) ≤ t + (L : ℝ) * K * mesh := by
    simpa only [htime0, htimeN] using hlevels
  refine ⟨node, v, curve, hnode0, hnodelevel, hnodeC, hnodestep,
    (fun i _hi => ⟨hvend i, hvspeed i⟩), hcurveLip, hstart, hnodes, hpieces, ?_, hlevels'⟩
  intro t ht
  exact (ha.trans ht.1).trans (hlevels' t ht).1

end DifferentialGeometry.Geometry.Comparison.Soul

end

end

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Soul

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem exists_nearest_superlevel_euler_limit
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (F : M → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F)
    (hconc : ∀ (p : M) (v : TangentSpace I p),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))
    (hC : IsCompact {z : M | 0 ≤ F z})
    {a T m : ℝ} (ha : 0 ≤ a) (haT : a < T) (hTm : T < m)
    (hmax : ∃ q : M, F q = m ∧ ∀ z : M, F z ≤ m)
    (x : M) (hx : F x = a) :
    let mesh : ℕ → ℝ := fun k => (T - a) / ((k + 1 : ℕ) : ℝ)
    let time : ℕ → ℕ → ℝ := fun k i => a + (i : ℝ) * mesh k
    let K : ℝ≥0 := Real.toNNReal (Metric.diam {z : M | 0 ≤ F z} / (m - T))
    ∃ (node : ℕ → ℕ → M) (v : (k i : ℕ) → TangentSpace I (node k i))
      (polygon : ℕ → ℝ → M) (phi : ℕ → ℕ) (eta : ℝ → M),
      (∀ k : ℕ, node k 0 = x ∧
        (∀ i ≤ k + 1, F (node k i) = time k i) ∧
        (∀ i ≤ k + 1, node k i ∈ {z : M | 0 ≤ F z}) ∧
        (∀ i < k + 1,
          IsMinOn (dist (node k i)) {z : M | time k (i + 1) ≤ F z} (node k (i + 1)) ∧
            dist (node k i) (node k (i + 1)) ≤ K * mesh k) ∧
        (∀ i < k + 1, intrinsicGeodesic g hEnorm (node k i) (v k i) 1 = node k (i + 1) ∧
          Real.sqrt (g.inner (node k i) (v k i) (v k i)) = dist (node k i) (node k (i + 1))) ∧
        LipschitzWith K (polygon k) ∧ polygon k a = x ∧
        (∀ i ≤ k + 1, polygon k (time k i) = node k i) ∧
        (∀ i < k + 1, EqOn (polygon k)
          (fun t => intrinsicGeodesic g hEnorm (node k i) (v k i) ((t - time k i) / mesh k))
          (Icc (time k i) (time k (i + 1)))) ∧
        MapsTo (polygon k) (Icc a T) {z : M | 0 ≤ F z} ∧
        ∀ t ∈ Icc a T, t ≤ F (polygon k t) ∧
          F (polygon k t) ≤ t + (L : ℝ) * K * mesh k) ∧
      StrictMono phi ∧
      Tendsto (fun n => mesh (phi n)) atTop (𝓝 0) ∧
      TendstoUniformlyOn (fun n => polygon (phi n)) eta atTop (Icc a T) ∧
      LipschitzWith K eta ∧ eta a = x ∧
      MapsTo eta (Icc a T) {z : M | 0 ≤ F z} ∧
      ∀ t ∈ Icc a T, F (eta t) = t := by
  classical
  dsimp only
  let mesh : ℕ → ℝ := fun k => (T - a) / ((k + 1 : ℕ) : ℝ)
  let time : ℕ → ℕ → ℝ := fun k i => a + (i : ℝ) * mesh k
  let K : ℝ≥0 := Real.toNNReal (Metric.diam {z : M | 0 ≤ F z} / (m - T))
  have hpolygons := fun k : ℕ => exists_nearest_superlevel_euler_polygon
    g hEnorm F L hF hconc hC ha haT hTm hmax (k + 1) (Nat.succ_pos k) x hx
  dsimp only at hpolygons
  choose node v polygon hnode0 hnodelevel hnodeC hstep hmin hpolyLip hpolyStart
    hpolyNodes hpolyPieces hpolyMaps hpolyLevels using hpolygons
  let family : ℕ → C(Icc a T, M) := fun k =>
    ⟨fun t => polygon k t.1, (hpolyLip k).continuous.comp continuous_subtype_val⟩
  have hfamilyLip (k : ℕ) : LipschitzWith K (family k) := by
    simpa only [mul_one, family, K, ContinuousMap.coe_mk, Function.comp_def] using
      (hpolyLip k).comp (LipschitzWith.subtype_val (Icc a T))
  have hequi : Equicontinuous (fun k => (family k : Icc a T → M)) :=
    (LipschitzWith.uniformEquicontinuous
      (fun k => (family k : Icc a T → M)) K hfamilyLip).equicontinuous
  obtain ⟨phi, limit, hphi, hconv⟩ := DifferentialGeometry.Analysis.arzela_subseq_compact
    {z : M | 0 ≤ F z} hC family (fun k t => hpolyMaps k t.2) hequi
  have hlimitLip : LipschitzWith K limit := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    apply le_of_tendsto ((hconv.tendsto_at s).dist (hconv.tendsto_at t))
    exact Eventually.of_forall fun n => (hfamilyLip (phi n)).dist_le_mul s t
  let eta : ℝ → M := fun t => limit (projIcc a T haT.le t)
  have hetaLip : LipschitzWith K eta := by
    simpa only [mul_one, eta, Function.comp_def] using
      hlimitLip.comp (LipschitzWith.projIcc haT.le)
  have hetaRestrict : eta ∘ (Subtype.val : Icc a T → ℝ) = (limit : Icc a T → M) := by
    funext t
    dsimp only [eta, Function.comp_def]
    rw [projIcc_val haT.le]
  have huniform : TendstoUniformlyOn (fun n => polygon (phi n)) eta atTop (Icc a T) := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe, hetaRestrict]
    exact hconv
  have hetaStart : eta a = x := by
    have hstartlim : Tendsto (fun _ : ℕ => x) atTop (𝓝 (eta a)) := by
      simpa only [hpolyStart] using huniform.tendsto_at (show a ∈ Icc a T from ⟨le_rfl, haT.le⟩)
    exact tendsto_nhds_unique hstartlim tendsto_const_nhds
  have hetaMaps : MapsTo eta (Icc a T) {z : M | 0 ≤ F z} := by
    intro t ht
    exact hC.isClosed.mem_of_tendsto (huniform.tendsto_at ht)
      (Eventually.of_forall fun n => hpolyMaps (phi n) ht)
  have hmesh : Tendsto mesh atTop (𝓝 0) := by
    simpa only [mesh, Nat.cast_add, Nat.cast_one, mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T - a)
  have hsubmesh : Tendsto (fun n => mesh (phi n)) atTop (𝓝 0) :=
    hmesh.comp hphi.tendsto_atTop
  have herr : Tendsto (fun n => (L : ℝ) * K * mesh (phi n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsubmesh.const_mul ((L : ℝ) * K)
  have hetaLevel : ∀ t ∈ Icc a T, F (eta t) = t := by
    intro t ht
    have hvalue : Tendsto (fun n => F (polygon (phi n) t)) atTop (𝓝 (F (eta t))) :=
      hF.continuous.continuousAt.tendsto.comp (huniform.tendsto_at ht)
    have hlower : t ≤ F (eta t) :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hvalue
        (Eventually.of_forall fun n => (hpolyLevels (phi n) t ht).1)
    have huplimit : Tendsto (fun n => t + (L : ℝ) * K * mesh (phi n)) atTop (𝓝 t) := by
      simpa only [add_zero] using herr.const_add t
    have hupper : F (eta t) ≤ t :=
      le_of_tendsto_of_tendsto hvalue huplimit
        (Eventually.of_forall fun n => (hpolyLevels (phi n) t ht).2)
    exact le_antisymm hupper hlower
  refine ⟨node, v, polygon, phi, eta, ?_, hphi, hsubmesh, huniform,
    hetaLip, hetaStart, hetaMaps, hetaLevel⟩
  intro k
  exact ⟨hnode0 k, hnodelevel k, hnodeC k, hstep k, hmin k, hpolyLip k,
    hpolyStart k, hpolyNodes k, hpolyPieces k, hpolyMaps k, hpolyLevels k⟩

end DifferentialGeometry.Geometry.Comparison.Soul

end

end

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Soul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem exists_local_superlevel_step_of_positive_direction
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {F : M → ℝ} (hF : Continuous F)
    (hconc : ∀ (q : M) (w : TangentSpace I q),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm q w t)))
    (p : M) (v : TangentSpace I p) (hunit : g.inner p v v = 1)
    {a : ℝ} (ha : 0 < a) (hder : a < intrinsicRightDerivative g hEnorm F p v) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ q ∈ U, ∀ τ : ℝ, 0 < τ → τ < δ →
        ∃ y : M, F q + τ ≤ F y ∧ dist q y ≤ τ / a := by
  obtain ⟨b, hab, hbD⟩ := exists_between hder
  have hb : 0 < b := ha.trans hab
  have hlim := tendsto_intrinsicRightDerivative g hEnorm F p v (hconc p v)
  have hboth : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧
      b < (F (intrinsicGeodesic g hEnorm p v t) - F p) / t := by
    filter_upwards [self_mem_nhdsWithin, hlim.eventually (lt_mem_nhds hbD)] with t ht hbt
    exact ⟨ht, hbt⟩
  obtain ⟨t₀, ht₀, hsecant⟩ := hboth.exists
  let J : TangentBundle I M → ℝ := fun z =>
    (F (intrinsicGeodesic g hEnorm z.proj z.snd t₀) - F z.proj) / t₀
  let speed : TangentBundle I M → ℝ := fun z => Real.sqrt (g.inner z.proj z.snd z.snd)
  have hJ : Continuous J :=
    ((hF.comp (continuous_intrinsicGeodesic_fixed_time g hEnorm t₀)).sub
      (hF.comp (FiberBundle.continuous_proj E (TangentSpace I)))).div_const t₀
  have hspeed : Continuous speed :=
    Real.continuous_sqrt.comp (tangentSquaredLength_contMDiff g).continuous
  let W : Set (TangentBundle I M) := {z | b < J z ∧ speed z < b / a}
  have hW : IsOpen W :=
    (isOpen_lt continuous_const hJ).inter (isOpen_lt hspeed continuous_const)
  have hvW : (⟨p, v⟩ : TangentBundle I M) ∈ W := by
    refine ⟨hsecant, ?_⟩
    change Real.sqrt (g.inner p v v) < b / a
    rw [hunit, Real.sqrt_one, lt_div_iff₀ ha, one_mul]
    exact hab
  let U : Set M := (fun z : TangentBundle I M => z.proj) '' W
  have hU : IsOpen U := (FiberBundle.isOpenMap_proj E (TangentSpace I)) W hW
  refine ⟨U, hU, ⟨⟨p, v⟩, hvW, rfl⟩, b * t₀, mul_pos hb ht₀, ?_⟩
  rintro q ⟨⟨y, w⟩, hw, rfl⟩ τ hτ hτδ
  let s : ℝ := τ / b
  have hs : 0 < s := div_pos hτ hb
  have hst : s < t₀ := by
    apply (div_lt_iff₀ hb).2
    simpa only [mul_comm] using hτδ
  have hmono := ((hconc y w).neg.monotoneOn_slope_gt (mem_univ (0 : ℝ)))
    ⟨mem_univ s, hs⟩ ⟨mem_univ t₀, ht₀⟩ hst.le
  have hslope : (F (intrinsicGeodesic g hEnorm y w t₀) - F y) / t₀ ≤
      (F (intrinsicGeodesic g hEnorm y w s) - F y) / s := by
    simp only [Pi.neg_apply, slope_def_field, intrinsicGeodesic_zero, sub_zero] at hmono
    convert! neg_le_neg hmono using 1 <;> ring
  have hgain : F y + τ ≤ F (intrinsicGeodesic g hEnorm y w s) := by
    have hquot : b < (F (intrinsicGeodesic g hEnorm y w s) - F y) / s :=
      hw.1.trans_le hslope
    have hnum := (lt_div_iff₀ hs).mp hquot
    have heq : b * s = τ := by dsimp only [s]; field_simp [hb.ne']
    linarith
  refine ⟨intrinsicGeodesic g hEnorm y w s, hgain, ?_⟩
  have hed := Exponential.intrinsicGeodesic_riemannianEDist_le g hEnorm y w hs.le
  have hd := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
  rw [← IsRiemannianManifold.out (I := I), edist_dist,
    ENNReal.toReal_ofReal dist_nonneg,
    ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hs.le)),
    intrinsicGeodesic_zero, sub_zero] at hd
  have hspeedBound : Real.sqrt (g.inner y w w) < b / a := hw.2
  calc
    dist y (intrinsicGeodesic g hEnorm y w s) ≤ Real.sqrt (g.inner y w w) * s := hd
    _ ≤ (b / a) * s := mul_le_mul_of_nonneg_right hspeedBound.le hs.le
    _ = τ / a := by dsimp only [s]; field_simp [ha.ne', hb.ne']

end DifferentialGeometry.Geometry.Comparison.Soul

end

end

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal BigOperators
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Soul

section Metric

variable {X : Type*} [MetricSpace X]


end Metric

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem exists_nearest_superlevel_limit_with_local_speed
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (F : M → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F)
    (hconc : ∀ (p : M) (v : TangentSpace I p),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))
    (hC : IsCompact {z : M | 0 ≤ F z})
    {a T m : ℝ} (ha : 0 ≤ a) (haT : a < T) (hTm : T < m)
    (hmax : ∃ q : M, F q = m ∧ ∀ z : M, F z ≤ m)
    (x : M) (hx : F x = a) :
    ∃ eta : ℝ → M,
      LipschitzWith (Real.toNNReal (Metric.diam {z : M | 0 ≤ F z} / (m - T))) eta ∧
      eta a = x ∧ MapsTo eta (Icc a T) {z : M | 0 ≤ F z} ∧
      (∀ t ∈ Icc a T, F (eta t) = t) ∧
      ∀ s ∈ Ico a T, ∀ v : TangentSpace I (eta s), g.inner (eta s) v v = 1 →
        ∀ a0 : ℝ, 0 < a0 → a0 < intrinsicRightDerivative g hEnorm F (eta s) v →
          ∃ delta : ℝ, 0 < delta ∧ ∀ h : ℝ, 0 < h → h < delta → s + h ≤ T →
            dist (eta (s + h)) (eta s) ≤ h / a0 := by
  obtain ⟨node, _v, polygon, phi, eta, hpolygons, _hphi, hmesh, hconv,
    hetaLip, hetaStart, hetaMaps, hetaLevel⟩ :=
    exists_nearest_superlevel_euler_limit g hEnorm F L hF hconc hC ha haT hTm hmax x hx
  refine ⟨eta, hetaLip, hetaStart, hetaMaps, hetaLevel, ?_⟩
  intro s hs w hw a0 ha0 hder
  obtain ⟨U, hU, hp, epsilon, hepsilon, hlocal⟩ :=
    exists_local_superlevel_step_of_positive_direction g hEnorm hF.continuous hconc
      (eta s) w hw ha0 hder
  apply DifferentialGeometry.Topology.MetricSpace.local_speed_of_nearest_mesh_limit F haT (fun n => phi n + 1)
    (fun n => Nat.succ_pos (phi n))
    (Real.toNNReal (Metric.diam {z : M | 0 ≤ F z} / (m - T)))
    (fun n => node (phi n)) (fun n => polygon (phi n)) eta hmesh
    ?_ ?_ ?_ ?_ hconv ⟨hs.1, hs.2.le⟩ ha0 U hU hp epsilon hepsilon hlocal
  · intro n i hi
    obtain ⟨_h0, hlevels, _hC, _hsteps, _hmin, _hLip, _hstart, _hnodes, _hpieces,
      _hmaps, _hvalues⟩ := hpolygons (phi n)
    exact hlevels i hi
  · intro n i hi
    obtain ⟨_h0, _hlevels, _hC, hsteps, _hmin, _hLip, _hstart, _hnodes, _hpieces,
      _hmaps, _hvalues⟩ := hpolygons (phi n)
    exact (hsteps i hi).1
  · intro n
    obtain ⟨_h0, _hlevels, _hC, _hsteps, _hmin, hLip, _hstart, _hnodes, _hpieces,
      _hmaps, _hvalues⟩ := hpolygons (phi n)
    exact hLip
  · intro n i hi
    obtain ⟨_h0, _hlevels, _hC, _hsteps, _hmin, _hLip, _hstart, hnodes, _hpieces,
      _hmaps, _hvalues⟩ := hpolygons (phi n)
    exact hnodes i hi

end DifferentialGeometry.Geometry.Comparison.Soul

end

end

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Soul

private theorem exists_positive_rate_inv_lt
    {r epsilon : ℝ} (hr : 0 < r) (hepsilon : 0 < epsilon) :
    ∃ a0 : ℝ, 0 < a0 ∧ a0 < r ∧ a0⁻¹ < r⁻¹ + epsilon := by
  let b : ℝ := r⁻¹ + epsilon / 2
  have hb : 0 < b := add_pos (inv_pos.mpr hr) (half_pos hepsilon)
  have hrb : r⁻¹ < b := by dsimp only [b]; linarith
  refine ⟨b⁻¹, inv_pos.mpr hb, ?_, ?_⟩
  · simpa only [one_div, inv_inv] using one_div_lt_one_div_of_lt (inv_pos.mpr hr) hrb
  · rw [inv_inv]
    dsimp only [b]
    linarith

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem exists_nearest_superlevel_limit_with_gradient_speed
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (F : M → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F)
    (hconc : ∀ (p : M) (v : TangentSpace I p),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))
    (hC : IsCompact {z : M | 0 ≤ F z})
    {a T m : ℝ} (ha : 0 ≤ a) (haT : a < T) (hTm : T < m)
    (hmax : ∃ q : M, F q = m ∧ ∀ z : M, F z ≤ m)
    (x : M) (hx : F x = a) :
    ∃ eta : ℝ → M,
      LipschitzWith (Real.toNNReal (Metric.diam {z : M | 0 ≤ F z} / (m - T))) eta ∧
      eta a = x ∧ MapsTo eta (Icc a T) {z : M | 0 ≤ F z} ∧
      (∀ t ∈ Icc a T, F (eta t) = t) ∧
      ∀ s ∈ Ico a T,
        let G := intrinsicGeneralizedGradient g hEnorm hF hconc (eta s)
        G ≠ 0 ∧ 0 < Real.sqrt (g.inner (eta s) G G) ∧
          ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ h in 𝓝[>] (0 : ℝ),
            dist (eta (s + h)) (eta s) / h ≤
              (Real.sqrt (g.inner (eta s) G G))⁻¹ + epsilon := by
  obtain ⟨eta, hetaLip, hetaStart, hetaMaps, hetaLevel, hetaSpeed⟩ :=
    exists_nearest_superlevel_limit_with_local_speed
      g hEnorm F L hF hconc hC ha haT hTm hmax x hx
  obtain ⟨q, hq, _hqmax⟩ := hmax
  refine ⟨eta, hetaLip, hetaStart, hetaMaps, hetaLevel, ?_⟩
  intro s hs
  let G := intrinsicGeneralizedGradient g hEnorm hF hconc (eta s)
  let r : ℝ := Real.sqrt (g.inner (eta s) G G)
  have hlt : F (eta s) < F q := by
    rw [hetaLevel s ⟨hs.1, hs.2.le⟩, hq]
    exact hs.2.trans hTm
  have hG : G ≠ 0 := intrinsicGeneralizedGradient_ne_zero_of_lt g hEnorm hF hconc hlt
  have hr : 0 < r :=
    (intrinsicGeneralizedGradient_norm_pos_le_of_lt g hEnorm hF hconc hlt).1
  refine ⟨hG, hr, ?_⟩
  intro epsilon hepsilon
  let U : TangentSpace I (eta s) := r⁻¹ • G
  obtain ⟨hUnorm, hUvalue, _hUmax, _hUunique⟩ :=
    intrinsicGeneralizedGradient_unit_maximizer g hEnorm hF hconc (eta s) hG
  have hunit : g.inner (eta s) U U = 1 := by
    have hsq := Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g (eta s) U)
    rw [hUnorm, one_pow] at hsq
    exact hsq.symm
  have hvalue : intrinsicRightDerivative g hEnorm F (eta s) U = r := hUvalue
  obtain ⟨a0, ha0, ha0r, ha0inv⟩ := exists_positive_rate_inv_lt hr hepsilon
  obtain ⟨delta, hdelta, hlocal⟩ := hetaSpeed s hs U hunit a0 ha0 (by
    rw [hvalue]
    exact ha0r)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hdelta (sub_pos.mpr hs.2))] with h hh
  have hhdelta : h < delta := hh.2.trans_le (min_le_left _ _)
  have hhT : h < T - s := hh.2.trans_le (min_le_right _ _)
  have hdist := hlocal h hh.1 hhdelta (by linarith)
  have hquot : dist (eta (s + h)) (eta s) / h ≤ a0⁻¹ := by
    apply (div_le_iff₀ hh.1).mpr
    simpa only [div_eq_mul_inv, mul_comm] using hdist
  exact hquot.trans ha0inv.le

end DifferentialGeometry.Geometry.Comparison.Soul

end

end

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Soul

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
private theorem hasMFDerivWithinAt_of_time_shift
    (eta : ℝ → M) (s : ℝ) (V : TangentSpace I (eta s))
    (hshift : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun h => eta (s + h)) (Ici 0) 0
      (ContinuousLinearMap.toSpanSingleton ℝ V)) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I eta (Ici s) s
      (ContinuousLinearMap.toSpanSingleton ℝ V) := by
  have htime : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun t : ℝ => t - s) (Ici s) s (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id s).sub_const s).hasMFDerivAt.hasMFDerivWithinAt
  have houter : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I
      (fun h => eta (s + h)) (Ici 0) (s - s)
      (ContinuousLinearMap.toSpanSingleton ℝ V) := by
    convert! hshift using 1
    rw [sub_self]
  have hcomp := houter.comp (f := fun t : ℝ => t - s) s htime (by
    intro t ht
    change s ≤ t at ht
    change 0 ≤ t - s
    exact sub_nonneg.mpr ht)
  have hfun : (fun h => eta (s + h)) ∘ (fun t : ℝ => t - s) = eta := by
    funext t
    change eta (s + (t - s)) = eta t
    congr 1
    ring
  rw [hfun] at hcomp
  convert! hcomp using 1

theorem exists_finite_normalized_ascent_curve
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (F : M → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F)
    (hconc : ∀ (p : M) (v : TangentSpace I p),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))
    (hC : IsCompact {z : M | 0 ≤ F z})
    {a T m : ℝ} (ha : 0 ≤ a) (haT : a < T) (hTm : T < m)
    (hmax : ∃ q : M, F q = m ∧ ∀ z : M, F z ≤ m)
    (x : M) (hx : F x = a) :
    ∃ eta : ℝ → M,
      LipschitzWith (Real.toNNReal (Metric.diam {z : M | 0 ≤ F z} / (m - T))) eta ∧
      eta a = x ∧ MapsTo eta (Icc a T) {z : M | 0 ≤ F z} ∧
      (∀ t ∈ Icc a T, F (eta t) = t) ∧
      ∀ s ∈ Ico a T,
        let G := intrinsicGeneralizedGradient g hEnorm hF hconc (eta s)
        G ≠ 0 ∧ HasMFDerivWithinAt 𝓘(ℝ, ℝ) I eta (Ici s) s
          (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (eta s) G G)⁻¹ • G)) := by
  obtain ⟨eta, hetaLip, hetaStart, hetaMaps, hetaLevel, hetaSpeed⟩ :=
    exists_nearest_superlevel_limit_with_gradient_speed
      g hEnorm F L hF hconc hC ha haT hTm hmax x hx
  refine ⟨eta, hetaLip, hetaStart, hetaMaps, hetaLevel, ?_⟩
  intro s hs
  obtain ⟨hG, _hGnorm, hspeed⟩ := hetaSpeed s hs
  refine ⟨hG, ?_⟩
  have hlevel : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      F ((fun r => eta (s + r)) h) = F ((fun r => eta (s + r)) 0) + h := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs.2)] with h hh
    simp only [add_zero]
    rw [hetaLevel (s + h) ⟨by linarith [hs.1, hh.1], by linarith [hh.2]⟩,
      hetaLevel s ⟨hs.1, hs.2.le⟩]
  have hzero := hasMFDerivWithinAt_normalized_intrinsicGeneralizedGradient
    g hEnorm hF hconc (fun h => eta (s + h))
    (by rw [add_zero]; exact hG) hlevel
    (by rw [add_zero]; simpa only [dist_comm] using hspeed)
  let G := intrinsicGeneralizedGradient g hEnorm hF hconc (eta s)
  have hzero' : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I
      (fun h => eta (s + h)) (Ici 0) 0
      (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (eta s) G G)⁻¹ • G)) := by
    rw [add_zero] at hzero
    exact hzero
  exact hasMFDerivWithinAt_of_time_shift eta s ((g.inner (eta s) G G)⁻¹ • G) hzero'

end DifferentialGeometry.Geometry.Comparison.Soul

end

end

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Soul

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem exists_maximal_normalized_ascent_curve
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (F : M → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F)
    (hconc : ∀ (p : M) (v : TangentSpace I p),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))
    (hC : IsCompact {z : M | 0 ≤ F z})
    {a m : ℝ} (ha : 0 ≤ a) (ham : a < m)
    (hmax : ∃ q : M, F q = m ∧ ∀ z : M, F z ≤ m)
    (x : M) (hx : F x = a) :
    ∃ eta : ℝ → M,
      ContinuousOn eta (Icc a m) ∧ eta a = x ∧
      MapsTo eta (Icc a m) {z : M | 0 ≤ F z} ∧
      (∀ t ∈ Icc a m, F (eta t) = t) ∧
      (∀ s ∈ Ico a m,
        let G := intrinsicGeneralizedGradient g hEnorm hF hconc (eta s)
        G ≠ 0 ∧ HasMFDerivWithinAt 𝓘(ℝ, ℝ) I eta (Ici s) s
          (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (eta s) G G)⁻¹ • G))) ∧
      ∀ T ∈ Ioo a m,
        LipschitzOnWith
          (Real.toNNReal (Metric.diam {z : M | 0 ≤ F z} / (m - T))) eta (Icc a T) := by
  classical
  let J := {T : ℝ // T ∈ Ioo a m}
  have hfinite (T : J) := exists_finite_normalized_ascent_curve
    g hEnorm F L hF hconc hC ha T.2.1 T.2.2 hmax x hx
  choose c hcLip hcStart hcMaps hcLevel hcDer using hfinite
  have hcAgree (T U : J) : EqOn (c T) (c U) (Icc a (min T.1 U.1)) := by
    apply eqOn_normalized_intrinsicGeneralizedGradient_overlap g hEnorm hF hconc
      (c T) (c U) (hcLip T).continuous.continuousOn (hcLip U).continuous.continuousOn
      (fun s hs => (hcDer T s hs).2) (fun s hs => (hcDer U s hs).2)
      (fun s hs => hcLevel T s ⟨hs.1, hs.2.le⟩)
      (fun s hs => hcLevel U s ⟨hs.1, hs.2.le⟩)
    exact (hcStart T).trans (hcStart U).symm
  let middle (s : ℝ) (hs : s ∈ Ico a m) : J :=
    ⟨(s + m) / 2, by constructor <;> linarith [hs.1, hs.2]⟩
  have hmiddle (s : ℝ) (hs : s ∈ Ico a m) : s < (middle s hs).1 := by
    dsimp only [middle]
    linarith [hs.2]
  let eta : ℝ → M := fun s => if hs : s ∈ Ico a m then c (middle s hs) s else x
  have hpatch (T : J) (s : ℝ) (hs : s ∈ Icc a T.1) : eta s = c T s := by
    have hsm : s ∈ Ico a m := ⟨hs.1, hs.2.trans_lt T.2.2⟩
    simp only [eta, dite_eq_left hsm]
    exact hcAgree (middle s hsm) T ⟨hs.1, le_min (hmiddle s hsm).le hs.2⟩
  have hetaData (s : ℝ) (hs : s ∈ Ico a m) :
      eta s ∈ {z : M | 0 ≤ F z} ∧ F (eta s) = s := by
    have hsT : s ∈ Icc a (middle s hs).1 := ⟨hs.1, (hmiddle s hs).le⟩
    rw [hpatch (middle s hs) s hsT]
    exact ⟨hcMaps (middle s hs) hsT, hcLevel (middle s hs) s hsT⟩
  have hetaStart : eta a = x := by
    have ha' : a ∈ Ico a m := ⟨le_rfl, ham⟩
    rw [hpatch (middle a ha') a ⟨le_rfl, (hmiddle a ha').le⟩]
    exact hcStart _
  have hetaCont : ContinuousOn eta (Ico a m) := by
    intro s hs
    let T := middle s hs
    have hsT : s < T.1 := hmiddle s hs
    apply (hcLip T).continuous.continuousAt.continuousWithinAt.congr_of_eventuallyEq
      ?_ (hpatch T s ⟨hs.1, hsT.le⟩)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hsT)] with t ht htT
    exact hpatch T t ⟨ht.1, htT.le⟩
  have hetaDer (s : ℝ) (hs : s ∈ Ico a m) :
      let G := intrinsicGeneralizedGradient g hEnorm hF hconc (eta s)
      G ≠ 0 ∧ HasMFDerivWithinAt 𝓘(ℝ, ℝ) I eta (Ici s) s
        (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (eta s) G G)⁻¹ • G)) := by
    let T := middle s hs
    have hsT : s < T.1 := hmiddle s hs
    have hbase : eta s = c T s := hpatch T s ⟨hs.1, hsT.le⟩
    have hevent : eta =ᶠ[𝓝[Ici s] s] c T := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hsT)] with t ht htT
      exact hpatch T t ⟨hs.1.trans ht, htT.le⟩
    have hdata := hcDer T s ⟨hs.1, hsT⟩
    refine ⟨?_, ?_⟩
    · rw [hbase]
      exact hdata.1
    · have hder := hdata.2.congr_of_eventuallyEq hevent hbase
      rw [← hbase] at hder
      exact hder
  have hetaDist (q : M) (_hqC : q ∈ {z : M | 0 ≤ F z}) (hqm : F q = m) :
      AntitoneOn (fun s => dist (eta s) q) (Ico a m) := by
    intro s hs t ht hst
    let T := middle t ht
    have htT : t < T.1 := hmiddle t ht
    have hsT : s ∈ Icc a T.1 := ⟨hs.1, hst.trans htT.le⟩
    have htT' : t ∈ Icc a T.1 := ⟨ht.1, htT.le⟩
    have hdist := antitoneOn_dist_fixed_normalized_intrinsicGeneralizedGradient
      g hEnorm hF hconc (c T) (hcLip T).continuous.continuousOn
      (fun r hr => (hcDer T r hr).2) q (by
        intro r hr
        rw [hcLevel T r ⟨hr.1, hr.2.le⟩, hqm]
        exact hr.2.le.trans T.2.2.le)
    change dist (eta t) q ≤ dist (eta s) q
    rw [hpatch T t htT', hpatch T s hsT]
    exact hdist hsT htT' hst
  obtain ⟨q, _hqC, _hqm, hbarCont, hbarEq, _hbarEnd, hbarData⟩ :=
    Analysis.Calculus.exists_continuous_level_extension_of_dist_antitone hC F hF.continuous.continuousOn
      eta ham hetaCont (fun s hs => (hetaData s hs).1)
      (fun s hs => (hetaData s hs).2) hetaDist
  let etaBar := Function.update eta m q
  have hbarPatch (T : J) (s : ℝ) (hs : s ∈ Icc a T.1) : etaBar s = c T s :=
    (hbarEq ⟨hs.1, hs.2.trans_lt T.2.2⟩).trans (hpatch T s hs)
  refine ⟨etaBar, hbarCont, ?_, (fun s hs => (hbarData s hs).1),
    (fun s hs => (hbarData s hs).2), ?_, ?_⟩
  · exact (hbarEq ⟨le_rfl, ham⟩).trans hetaStart
  · intro s hs
    have hbase : etaBar s = eta s := hbarEq hs
    have hevent : etaBar =ᶠ[𝓝[Ici s] s] eta := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs.2)] with t ht
      exact Function.update_of_ne ht.ne q eta
    have hdata := hetaDer s hs
    refine ⟨?_, ?_⟩
    · rw [hbase]
      exact hdata.1
    · have hder := hdata.2.congr_of_eventuallyEq hevent hbase
      rw [← hbase] at hder
      exact hder
  · intro T hT
    let U : J := ⟨T, hT⟩
    intro s hs t ht
    rw [hbarPatch U s hs, hbarPatch U t ht]
    exact hcLip U s t

end DifferentialGeometry.Geometry.Comparison.Soul

end

end

namespace DifferentialGeometry.Geometry.Comparison.Soul

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  (F : M → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F)
  (hconc : ∀ (p : M) (v : TangentSpace I p),
    ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))
  (hC : IsCompact {z : M | 0 ≤ F z}) {m : ℝ}
  (hmax : ∃ q : M, F q = m ∧ ∀ z : M, F z ≤ m)

def selectedMaximalAscent (x : M) : ℝ → M :=
  if hx : 0 ≤ F x ∧ F x < m then
    (exists_maximal_normalized_ascent_curve g hEnorm F L hF hconc hC
      hx.1 hx.2 hmax x rfl).choose
  else fun _ => x

local notation "c" => selectedMaximalAscent g hEnorm F L hF hconc hC hmax

theorem selectedMaximalAscent_spec (x : M) (hx : 0 ≤ F x ∧ F x < m) :
    ContinuousOn (c x) (Icc (F x) m) ∧ c x (F x) = x ∧
      MapsTo (c x) (Icc (F x) m) {z : M | 0 ≤ F z} ∧
      (∀ t ∈ Icc (F x) m, F (c x t) = t) ∧
      (∀ t ∈ Ico (F x) m,
        let G := intrinsicGeneralizedGradient g hEnorm hF hconc (c x t)
        G ≠ 0 ∧ HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (c x) (Ici t) t
          (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (c x t) G G)⁻¹ • G))) ∧
      ∀ T ∈ Ioo (F x) m,
        LipschitzOnWith (Real.toNNReal (Metric.diam {z : M | 0 ≤ F z} / (m - T)))
          (c x) (Icc (F x) T) := by
  unfold selectedMaximalAscent
  rw [dite_eq_left hx]
  exact (exists_maximal_normalized_ascent_curve g hEnorm F L hF hconc hC
    hx.1 hx.2 hmax x rfl).choose_spec

def sharafutdinovLevelMap (s : ℝ) (x : M) : M :=
  if s ≤ F x then x else c x s

local notation "R" => sharafutdinovLevelMap g hEnorm F L hF hconc hC hmax

theorem sharafutdinovLevelMap_of_le (s : ℝ) (x : M) (hs : s ≤ F x) : R s x = x := by
  simp only [sharafutdinovLevelMap, ite_eq_left hs]

theorem sharafutdinovLevelMap_eq_ascent (x : M) (hx : 0 ≤ F x ∧ F x < m)
    {s : ℝ} (hs : F x ≤ s) : R s x = c x s := by
  by_cases h : s ≤ F x
  · have heq : s = F x := le_antisymm h hs
    subst s
    rw [sharafutdinovLevelMap_of_le g hEnorm F L hF hconc hC hmax _ _ le_rfl]
    exact (selectedMaximalAscent_spec g hEnorm F L hF hconc hC hmax x hx).2.1.symm
  · simp only [sharafutdinovLevelMap, ite_eq_right h]

theorem sharafutdinovLevelMap_level {s : ℝ} (hs : s ∈ Icc 0 m)
    {x : M} (hx : 0 ≤ F x) : F (R s x) = max (F x) s := by
  by_cases h : s ≤ F x
  · rw [sharafutdinovLevelMap_of_le g hEnorm F L hF hconc hC hmax s x h,
      max_eq_left h]
  · have hxs : F x < s := lt_of_not_ge h
    have hx' : 0 ≤ F x ∧ F x < m := ⟨hx, hxs.trans_le hs.2⟩
    rw [sharafutdinovLevelMap_eq_ascent g hEnorm F L hF hconc hC hmax x hx' hxs.le,
      (selectedMaximalAscent_spec g hEnorm F L hF hconc hC hmax x hx').2.2.2.1
        s ⟨hxs.le, hs.2⟩, max_eq_right hxs.le]

theorem sharafutdinovLevelMap_image {s : ℝ} (hs : s ∈ Icc 0 m) :
    R s '' {z : M | 0 ≤ F z} = {z : M | s ≤ F z} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change s ≤ F (R s x)
    rw [sharafutdinovLevelMap_level g hEnorm F L hF hconc hC hmax hs hx]
    exact le_max_right _ _
  · intro hy
    exact ⟨y, hs.1.trans hy,
      sharafutdinovLevelMap_of_le g hEnorm F L hF hconc hC hmax s y hy⟩

theorem sharafutdinovLevelMap_mapsTo {s : ℝ} (hs : s ∈ Icc 0 m) :
    MapsTo (R s) {z : M | 0 ≤ F z} {z : M | 0 ≤ F z} := by
  intro x hx
  change 0 ≤ F (R s x)
  rw [sharafutdinovLevelMap_level g hEnorm F L hF hconc hC hmax hs hx]
  exact hx.trans (le_max_left _ _)

private theorem selectedMaximalAscent_dist_fixed
    (x y : M) (hx : 0 ≤ F x ∧ F x < m) {t : ℝ}
    (ht : t ∈ Icc (F x) m) (hty : t ≤ F y) : dist (c x t) y ≤ dist x y := by
  obtain ⟨hcont, hstart, _hmaps, hlevel, hder, _hlip⟩ :=
    selectedMaximalAscent_spec g hEnorm F L hF hconc hC hmax x hx
  have hanti := antitoneOn_dist_fixed_normalized_intrinsicGeneralizedGradient
    g hEnorm hF hconc (c x) (a := F x) (b := t)
    (hcont.mono (fun u hu => ⟨hu.1, hu.2.trans ht.2⟩))
    (fun u hu => (hder u ⟨hu.1, hu.2.trans_le ht.2⟩).2) y (by
      intro u hu
      rw [hlevel u ⟨hu.1, hu.2.le.trans ht.2⟩]
      exact hu.2.le.trans hty)
  have hd := hanti (show F x ∈ Icc (F x) t from ⟨le_rfl, ht.1⟩)
    (show t ∈ Icc (F x) t from ⟨ht.1, le_rfl⟩) ht.1
  simpa only [hstart] using hd

private theorem sharafutdinovLevelMap_dist_le_of_level_le
    {s : ℝ} (hs : s ∈ Icc 0 m) (x y : M)
    (hx : 0 ≤ F x) (hy : 0 ≤ F y) (hxy : F x ≤ F y) :
    dist (R s x) (R s y) ≤ dist x y := by
  by_cases hsx : s ≤ F x
  · rw [sharafutdinovLevelMap_of_le g hEnorm F L hF hconc hC hmax s x hsx,
      sharafutdinovLevelMap_of_le g hEnorm F L hF hconc hC hmax s y (hsx.trans hxy)]
  · have hxs : F x < s := lt_of_not_ge hsx
    have hx' : 0 ≤ F x ∧ F x < m := ⟨hx, hxs.trans_le hs.2⟩
    rw [sharafutdinovLevelMap_eq_ascent g hEnorm F L hF hconc hC hmax x hx' hxs.le]
    by_cases hsy : s ≤ F y
    · rw [sharafutdinovLevelMap_of_le g hEnorm F L hF hconc hC hmax s y hsy]
      exact selectedMaximalAscent_dist_fixed g hEnorm F L hF hconc hC hmax
        x y hx' ⟨hxs.le, hs.2⟩ hsy
    · have hys : F y < s := lt_of_not_ge hsy
      have hy' : 0 ≤ F y ∧ F y < m := ⟨hy, hys.trans_le hs.2⟩
      rw [sharafutdinovLevelMap_eq_ascent g hEnorm F L hF hconc hC hmax y hy' hys.le]
      obtain ⟨hxcont, _hxstart, _hxmaps, hxlevel, hxder, _hxlip⟩ :=
        selectedMaximalAscent_spec g hEnorm F L hF hconc hC hmax x hx'
      obtain ⟨hycont, hystart, _hymaps, hylevel, hyder, _hylip⟩ :=
        selectedMaximalAscent_spec g hEnorm F L hF hconc hC hmax y hy'
      have hanti := antitoneOn_dist_normalized_intrinsicGeneralizedGradient
        g hEnorm hF hconc (c x) (c y) (a := F y) (b := s)
        (hxcont.mono (fun u hu => ⟨hxy.trans hu.1, hu.2.trans hs.2⟩))
        (hycont.mono (fun u hu => ⟨hu.1, hu.2.trans hs.2⟩))
        (fun u hu => (hxder u ⟨hxy.trans hu.1, hu.2.trans_le hs.2⟩).2)
        (fun u hu => (hyder u ⟨hu.1, hu.2.trans_le hs.2⟩).2) (by
          intro u hu
          rw [hxlevel u ⟨hxy.trans hu.1, hu.2.le.trans hs.2⟩,
            hylevel u ⟨hu.1, hu.2.le.trans hs.2⟩])
      have hd := hanti (show F y ∈ Icc (F y) s from ⟨le_rfl, hys.le⟩)
        (show s ∈ Icc (F y) s from ⟨hys.le, le_rfl⟩) hys.le
      change dist (c x s) (c y s) ≤ dist (c x (F y)) (c y (F y)) at hd
      rw [hystart] at hd
      exact hd.trans (selectedMaximalAscent_dist_fixed g hEnorm F L hF hconc hC hmax
        x y hx' ⟨hxy, hy'.2.le⟩ le_rfl)

theorem sharafutdinovLevelMap_lipschitzOnWith {s : ℝ} (hs : s ∈ Icc 0 m) :
    LipschitzOnWith 1 (R s) {z : M | 0 ≤ F z} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp only [NNReal.coe_one, one_mul]
  rcases le_total (F x) (F y) with hxy | hyx
  · exact sharafutdinovLevelMap_dist_le_of_level_le g hEnorm F L hF hconc hC hmax
      hs x y hx hy hxy
  · simpa only [dist_comm] using
      sharafutdinovLevelMap_dist_le_of_level_le g hEnorm F L hF hconc hC hmax
        hs y x hy hx hyx

theorem sharafutdinovLevelMap_continuousOn_orbit {x : M} (hx : 0 ≤ F x) :
    ContinuousOn (fun s => R s x) (Icc 0 m) := by
  have hxm : F x ≤ m := hmax.choose_spec.2 x
  by_cases hlt : F x < m
  · have hx' : 0 ≤ F x ∧ F x < m := ⟨hx, hlt⟩
    obtain ⟨hcont, hstart, _hmaps, _hlevel, _hder, _hlip⟩ :=
      selectedMaximalAscent_spec g hEnorm F L hF hconc hC hmax x hx'
    have hmaxcont : Continuous (fun s : ℝ => max (F x) s) := continuous_const.max continuous_id
    have hc : ContinuousOn (fun s => c x (max (F x) s)) (Icc 0 m) :=
      hcont.comp hmaxcont.continuousOn (fun s hs =>
        ⟨le_max_left _ _, max_le hxm hs.2⟩)
    apply hc.congr
    intro s _hs
    change R s x = c x (max (F x) s)
    by_cases h : s ≤ F x
    · rw [sharafutdinovLevelMap_of_le g hEnorm F L hF hconc hC hmax s x h,
        max_eq_left h, hstart]
    · rw [max_eq_right (le_of_not_ge h)]
      exact sharafutdinovLevelMap_eq_ascent g hEnorm F L hF hconc hC hmax x hx'
        (le_of_not_ge h)
  · have heq : F x = m := le_antisymm hxm (le_of_not_gt hlt)
    apply (continuousOn_const : ContinuousOn (fun _ : ℝ => x) (Icc (0 : ℝ) m)).congr
    intro s hs
    exact sharafutdinovLevelMap_of_le g hEnorm F L hF hconc hC hmax s x (by
      simpa only [heq] using hs.2)

theorem sharafutdinovLevelMap_hasMFDerivWithinAt_orbit {x : M} (hx : 0 ≤ F x)
    {t : ℝ} (hxt : F x ≤ t) (htm : t < m) :
    let G := intrinsicGeneralizedGradient g hEnorm hF hconc (R t x)
    G ≠ 0 ∧ HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s => R s x) (Ici t) t
      (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (R t x) G G)⁻¹ • G)) := by
  have hx' : 0 ≤ F x ∧ F x < m := ⟨hx, hxt.trans_lt htm⟩
  have hdata := (selectedMaximalAscent_spec g hEnorm F L hF hconc hC hmax x hx').2.2.2.2.1
    t ⟨hxt, htm⟩
  have hbase : R t x = c x t :=
    sharafutdinovLevelMap_eq_ascent g hEnorm F L hF hconc hC hmax x hx' hxt
  have hevent : (fun s => R s x) =ᶠ[𝓝[Ici t] t] c x := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact sharafutdinovLevelMap_eq_ascent g hEnorm F L hF hconc hC hmax x hx' (hxt.trans hs)
  refine ⟨?_, ?_⟩
  · rw [hbase]
    exact hdata.1
  · have hder := hdata.2.congr_of_eventuallyEq hevent hbase
    rw [← hbase] at hder
    exact hder

end DifferentialGeometry.Geometry.Comparison.Soul

end
