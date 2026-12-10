module

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Order.Compact
public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Comparison.Soul.SoulConvexCore

public section

set_option autoImplicit false

open DifferentialGeometry.Geometry.Comparison.Soul (exists_intrinsicGeodesic_eqOn_of_isGeodesicOn)

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Soul

section Metric

variable {X : Type*} [MetricSpace X]

theorem isCompact_busemann_sublevel_of_proper
    (c : ℝ≥0 → X) (hproper : IsProperMap (Busemann.Ray.busemann c))
    (hbelow : BddBelow (range (Busemann.Ray.busemann c))) (a : ℝ) :
    IsCompact {x : X | Busemann.Ray.busemann c x ≤ a} := by
  obtain ⟨L, hL⟩ := hbelow
  have hset : {x : X | Busemann.Ray.busemann c x ≤ a} = Busemann.Ray.busemann c ⁻¹' Icc L a := by
    ext x
    exact ⟨fun hx => ⟨hL ⟨x, rfl⟩, hx⟩, fun hx => hx.2⟩
  rw [hset]
  exact hproper.isCompact_preimage isCompact_Icc

theorem isCompact_busemann_level_of_proper
    (c : ℝ≥0 → X) (hproper : IsProperMap (Busemann.Ray.busemann c)) (a : ℝ) :
    IsCompact {x : X | Busemann.Ray.busemann c x = a} := by
  change IsCompact (Busemann.Ray.busemann c ⁻¹' ({a} : Set ℝ))
  exact hproper.isCompact_preimage isCompact_singleton

theorem exists_busemann_minimum_of_proper
    (c : ℝ≥0 → X) (hproper : IsProperMap (Busemann.Ray.busemann c))
    (hbelow : BddBelow (range (Busemann.Ray.busemann c))) :
    ∃ p : X, Busemann.Ray.busemann c p = (⨅ x : X, Busemann.Ray.busemann c x) ∧
      ∀ x : X, Busemann.Ray.busemann c p ≤ Busemann.Ray.busemann c x := by
  let _ : Nonempty X := ⟨c 0⟩
  have hK := isCompact_busemann_sublevel_of_proper c hproper hbelow (Busemann.Ray.busemann c (c 0))
  obtain ⟨p, _hp, hmin⟩ :=
    hK.exists_isMinOn ⟨c 0, by simp only [mem_ofPred_eq, le_refl]⟩
      hproper.continuous.continuousOn
  have hglobal (x : X) : Busemann.Ray.busemann c p ≤ Busemann.Ray.busemann c x := by
    by_cases hx : Busemann.Ray.busemann c x ≤ Busemann.Ray.busemann c (c 0)
    · exact (isMinOn_iff.mp hmin) x hx
    · exact ((isMinOn_iff.mp hmin) (c 0)
        (by simp only [mem_ofPred_eq, le_refl])).trans (le_of_not_ge hx)
  refine ⟨p, le_antisymm ?_ (ciInf_le hbelow p), hglobal⟩
  exact (le_ciInf_iff hbelow).mpr hglobal

theorem busemann_sublevel_nonempty_iff
    (c : ℝ≥0 → X) (hproper : IsProperMap (Busemann.Ray.busemann c))
    (hbelow : BddBelow (range (Busemann.Ray.busemann c))) (a : ℝ) :
    ({x : X | Busemann.Ray.busemann c x ≤ a}).Nonempty ↔
      (⨅ x : X, Busemann.Ray.busemann c x) ≤ a := by
  constructor
  · rintro ⟨x, hx⟩
    exact (ciInf_le hbelow x).trans hx
  · intro ha
    obtain ⟨p, hp, _hmin⟩ := exists_busemann_minimum_of_proper c hproper hbelow
    exact ⟨p, hp.le.trans ha⟩

theorem busemann_sublevel_mono (c : ℝ≥0 → X) :
    Monotone (fun a : ℝ => {x : X | Busemann.Ray.busemann c x ≤ a}) := by
  intro a b hab x hx
  exact hx.trans hab

theorem iUnion_busemann_sublevel_above_minimum
    (c : ℝ≥0 → X) (hbelow : BddBelow (range (Busemann.Ray.busemann c))) :
    (⋃ a : ℝ, ⋃ (_ : (⨅ x : X, Busemann.Ray.busemann c x) ≤ a),
      {x : X | Busemann.Ray.busemann c x ≤ a}) = univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr ⟨Busemann.Ray.busemann c x,
    mem_iUnion.mpr ⟨ciInf_le hbelow x, by simp only [mem_ofPred_eq, le_refl]⟩⟩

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

theorem exists_busemann_level_at_dist
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {c : ℝ≥0 → M} (hc : Isometry c) (p : M) (a : ℝ)
    (ha : Busemann.Ray.busemann c p ≤ a) :
    ∃ q : M, Busemann.Ray.busemann c q = a ∧ dist p q = a - Busemann.Ray.busemann c p := by
  obtain ⟨u, _hu, hiso, hcal⟩ := Busemann.Ray.CalibratedCoray.exists_calibrated_intrinsic_ray g hEnorm c hc p
  let s := a - Busemann.Ray.busemann c p
  have hs : 0 ≤ s := sub_nonneg.mpr ha
  refine ⟨intrinsicGeodesic g hEnorm p u s, ?_, ?_⟩
  · rw [hcal s hs]
    dsimp only [s]
    ring
  · have h := hiso.dist_eq 0 ⟨s, hs⟩
    change dist (intrinsicGeodesic g hEnorm p u 0)
      (intrinsicGeodesic g hEnorm p u s) = |(0 : ℝ) - s| at h
    simpa only [intrinsicGeodesic_zero, zero_sub, abs_neg, abs_of_nonneg hs] using h

theorem exists_busemann_gt_in_ball
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {c : ℝ≥0 → M} (hc : Isometry c) (p : M) {r : ℝ} (hr : 0 < r) :
    ∃ q ∈ Metric.ball p r, Busemann.Ray.busemann c p < Busemann.Ray.busemann c q := by
  obtain ⟨q, hq, hd⟩ := exists_busemann_level_at_dist g hEnorm hc p
    (Busemann.Ray.busemann c p + r / 2) (by linarith)
  refine ⟨q, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_comm, hd]
    linarith
  · rw [hq]
    linarith

theorem exists_busemann_maximum_on_frontier
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g)
    {c : ℝ≥0 → M} (hc : Isometry c)
    {K : Set M} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ y ∈ frontier K, ∀ x ∈ K, Busemann.Ray.busemann c x ≤ Busemann.Ray.busemann c y := by
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hne (Busemann.Ray.lipschitzWith_busemann hc).continuous.continuousOn
  refine ⟨y, ⟨subset_closure hy, ?_⟩, fun x hx => hmax hx⟩
  intro hyin
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hyin)
  obtain ⟨z, hz, hgt⟩ := exists_busemann_gt_in_ball g hEnorm hc y hr
  exact (not_lt_of_ge (hmax (hball hz))) hgt

theorem interior_busemann_sublevel_eq
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {c : ℝ≥0 → M} (hc : Isometry c) (a : ℝ) :
    interior {x : M | Busemann.Ray.busemann c x ≤ a} = {x : M | Busemann.Ray.busemann c x < a} := by
  ext p
  constructor
  · intro hp
    have hpa : Busemann.Ray.busemann c p ≤ a :=
      interior_subset (s := {x : M | Busemann.Ray.busemann c x ≤ a}) hp
    rcases lt_or_eq_of_le hpa with hlt | heq
    · exact hlt
    · obtain ⟨r, hr, hball⟩ :=
        Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
      obtain ⟨q, hqball, hqgt⟩ := exists_busemann_gt_in_ball g hEnorm hc p hr
      have hqa : Busemann.Ray.busemann c q ≤ a := hball hqball
      rw [heq] at hqgt
      exact False.elim ((not_lt_of_ge hqa) hqgt)
  · intro hp
    exact mem_interior.mpr ⟨{x : M | Busemann.Ray.busemann c x < a},
      (fun x hx => by change Busemann.Ray.busemann c x ≤ a; exact hx.le),
      isOpen_lt (Busemann.Ray.lipschitzWith_busemann hc).continuous continuous_const, hp⟩

theorem frontier_busemann_sublevel_eq
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {c : ℝ≥0 → M} (hc : Isometry c) (a : ℝ) :
    frontier {x : M | Busemann.Ray.busemann c x ≤ a} = {x : M | Busemann.Ray.busemann c x = a} := by
  rw [(isClosed_le (Busemann.Ray.lipschitzWith_busemann hc).continuous continuous_const).frontier_eq,
    interior_busemann_sublevel_eq g hEnorm hc a]
  ext x
  change (Busemann.Ray.busemann c x ≤ a ∧ ¬ Busemann.Ray.busemann c x < a) ↔ Busemann.Ray.busemann c x = a
  exact ⟨fun h => le_antisymm h.1 (le_of_not_gt h.2),
    fun h => ⟨h.le, not_lt_of_ge h.ge⟩⟩

theorem busemann_level_nonempty_iff
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {c : ℝ≥0 → M} (hc : Isometry c) (hproper : IsProperMap (Busemann.Ray.busemann c))
    (hbelow : BddBelow (range (Busemann.Ray.busemann c))) (a : ℝ) :
    ({x : M | Busemann.Ray.busemann c x = a}).Nonempty ↔
      (⨅ x : M, Busemann.Ray.busemann c x) ≤ a := by
  constructor
  · rintro ⟨x, hx⟩
    exact (ciInf_le hbelow x).trans hx.le
  · intro ha
    obtain ⟨p, hp, _hmin⟩ := exists_busemann_minimum_of_proper c hproper hbelow
    obtain ⟨q, hq, _hd⟩ := exists_busemann_level_at_dist g hEnorm hc p a (hp.le.trans ha)
    exact ⟨q, hq⟩

theorem interior_busemann_sublevel_nonempty_iff
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {c : ℝ≥0 → M} (hc : Isometry c) (hproper : IsProperMap (Busemann.Ray.busemann c))
    (hbelow : BddBelow (range (Busemann.Ray.busemann c))) (a : ℝ) :
    (interior {x : M | Busemann.Ray.busemann c x ≤ a}).Nonempty ↔
      (⨅ x : M, Busemann.Ray.busemann c x) < a := by
  rw [interior_busemann_sublevel_eq g hEnorm hc a]
  constructor
  · rintro ⟨x, hx⟩
    exact (ciInf_le hbelow x).trans_lt hx
  · intro ha
    obtain ⟨p, hp, _hmin⟩ := exists_busemann_minimum_of_proper c hproper hbelow
    exact ⟨p, hp.le.trans_lt ha⟩

variable [ConnectedSpace M]

theorem isTotallyConvex_busemann_sublevel
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {c : ℝ≥0 → M} (hc : Isometry c) (k : ℝ) :
    SoulConvexCore.IsTotallyConvex (I := I) g {x : M | Busemann.Ray.busemann c x ≤ k} := by
  intro γ a b hab hgeo hcont ha hb t ht
  rcases hab.eq_or_lt with rfl | hab
  · have ht' : t = a := le_antisymm ht.2 ht.1
    simpa only [ht'] using ha
  obtain ⟨q, v, r, heq⟩ := exists_intrinsicGeodesic_eqOn_of_isGeodesicOn g hEnorm hab hgeo hcont
  have hleft : Busemann.Ray.busemann c (intrinsicGeodesic g hEnorm q v (a - r)) ≤ k := by
    simpa only [mem_ofPred_eq, heq (left_mem_Icc.mpr hab.le)] using ha
  have hright : Busemann.Ray.busemann c (intrinsicGeodesic g hEnorm q v (b - r)) ≤ k := by
    simpa only [mem_ofPred_eq, heq (right_mem_Icc.mpr hab.le)] using hb
  change Busemann.Ray.busemann c (γ t) ≤ k
  rw [heq ht]
  have hconv := convexOn_busemann_intrinsicGeodesic g hEnorm hsec hc q v convex_univ
  exact (hconv.le_max_of_mem_Icc (mem_univ (a - r)) (mem_univ (b - r))
      ⟨sub_le_sub_right ht.1 r, sub_le_sub_right ht.2 r⟩).trans
        (max_le hleft hright)

theorem exists_minimizing_intrinsicGeodesic_in_busemann_sublevel
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {c : ℝ≥0 → M} (hc : Isometry c) {a : ℝ} {p q : M}
    (hp : Busemann.Ray.busemann c p ≤ a) (hq : Busemann.Ray.busemann c q ≤ a) :
    ∃ v : TangentSpace I p,
      intrinsicGeodesic g hEnorm p v 1 = q ∧
      MapsTo (intrinsicGeodesic g hEnorm p v) (Icc 0 1)
        {x : M | Busemann.Ray.busemann c x ≤ a} ∧
      Real.sqrt (g.inner p v v) = dist p q := by
  obtain ⟨v, hv, hlen⟩ := Exponential.minExp_of_ne_top (I := I) g hEnorm p q (by
    rw [← IsRiemannianManifold.out (I := I)]
    exact edist_ne_top p q)
  have hone : intrinsicGeodesic g hEnorm p v 1 = q := hv
  refine ⟨v, hone, ?_, ?_⟩
  · exact isTotallyConvex_busemann_sublevel g hEnorm hsec hc a
      (by norm_num : (0 : ℝ) ≤ 1)
      ((intrinsicGeodesic_isGeodesic g hEnorm p v).isGeodesicOn _)
      (intrinsicGeodesic_continuous g hEnorm p v).continuousOn
      (by simpa only [mem_ofPred_eq, intrinsicGeodesic_zero] using hp)
      (by simpa only [mem_ofPred_eq, hone] using hq)
  · rwa [← IsRiemannianManifold.out (I := I), edist_dist,
      ENNReal.toReal_ofReal dist_nonneg] at hlen

theorem busemann_sublevel_spec_of_proper
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {c : ℝ≥0 → M} (hc : Isometry c) (hproper : IsProperMap (Busemann.Ray.busemann c))
    (hbelow : BddBelow (range (Busemann.Ray.busemann c))) (a : ℝ)
    (ha : (⨅ x : M, Busemann.Ray.busemann c x) ≤ a) :
    ({x : M | Busemann.Ray.busemann c x ≤ a}).Nonempty ∧
      IsCompact {x : M | Busemann.Ray.busemann c x ≤ a} ∧
      IsPathConnected {x : M | Busemann.Ray.busemann c x ≤ a} ∧
      SoulConvexCore.IsTotallyConvex (I := I) g {x : M | Busemann.Ray.busemann c x ≤ a} := by
  have hne := (busemann_sublevel_nonempty_iff c hproper hbelow a).mpr ha
  have hconv : SoulConvexCore.IsTotallyConvex (I := I) g {x : M | Busemann.Ray.busemann c x ≤ a} :=
    isTotallyConvex_busemann_sublevel g hEnorm hsec hc a
  exact ⟨hne, isCompact_busemann_sublevel_of_proper c hproper hbelow a,
    hconv.isPathConnected g hEnorm hne, hconv⟩

end DifferentialGeometry.Geometry.Comparison.Soul

end
