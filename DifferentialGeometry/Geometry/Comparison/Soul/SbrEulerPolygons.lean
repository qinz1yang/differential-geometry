module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import DifferentialGeometry.Geometry.Comparison.Soul.SbrNearestStep
public import DifferentialGeometry.Topology.Metric.PiecewiseCurve

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Topology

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

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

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
  have h := intrinsicGeodesic_riemannianEDist_le g hEnorm p v hst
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
    obtain ⟨v, hv, hlen⟩ := minExp_of_ne_top g hEnorm (node i) (node (i + 1)) (by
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
    DifferentialGeometry.Topology.Metric.exists_glued_mesh_curve K N time htime node segment F err herr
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

end DifferentialGeometry.Geometry.Topology

end
