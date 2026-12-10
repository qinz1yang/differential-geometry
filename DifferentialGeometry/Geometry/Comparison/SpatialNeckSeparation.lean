module

public import DifferentialGeometry.Geometry.Metric.Distance.CompactMinimizer
public import DifferentialGeometry.Geometry.Comparison.Toponogov.ComparisonAngle
public import DifferentialGeometry.Geometry.Neck.Spatial
public import Mathlib.Topology.VectorBundle.Riemannian
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.BasisPoints
public import DifferentialGeometry.Topology.ThreeManifold.TransverseGeometry

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Comparison.Toponogov
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Metric.Distance
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology.Manifold

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
private theorem isClosed_riemannianClosedBallOf (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (x : M)
    (r : ℝ) : IsClosed (riemannianClosedBallOf g x r) := by
  have hdist : Continuous (fun z => riemannianEDistOf g x z) := Distance.continuous_riemannianEDist g x
  exact isClosed_le hdist continuous_const

private theorem ofReal_le_of_le_add {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ENNReal.ofReal a ≤ ENNReal.ofReal b + ENNReal.ofReal c) : a ≤ b + c := by
  rw [← ENNReal.ofReal_add hb hc] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hb hc)).mp h

private theorem exists_minimizingArm_of_isCompact_closedBall (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    {x y : M} {ell r : ℝ} (hell : 0 < ell) (hy : ENNReal.ofReal ell ≤ riemannianEDistOf g x y)
    (hy' : riemannianEDistOf g x y < ENNReal.ofReal r)
    (hK : IsCompact (riemannianClosedBallOf g x r)) :
    ∃ a : Topology.ThreeManifold.MinimizingArm g x, ell ≤ a.length ∧ a.point a.length = y ∧
      riemannianEDistOf g x y = ENNReal.ofReal a.length ∧
      ∀ s ∈ Icc 0 a.length, riemannianEDistOf g x (a.point s) = ENNReal.ofReal s := by
  obtain ⟨γ, h0, h1, _, hmin⟩ :=
    exists_distance_parametrized_minimizer_of_isCompact_riemannianClosedBall g x y hy' hK
  have hfin : riemannianEDistOf g x y ≠ ⊤ := ne_top_of_lt hy'
  set L := (riemannianEDistOf g x y).toReal with hL
  have hellL : ell ≤ L := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hy
  have hLpos : 0 < L := hell.trans_le hellL
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hLpos.le⟩
  refine ⟨{ length := L
            length_pos := hLpos
            point := γ
            start := h0
            minimizing := fun s hs t ht => by
              unfold metricDistance
              rw [hmin s hs t ht, ENNReal.toReal_ofReal (abs_nonneg _)] },
    hellL, h1, (ENNReal.ofReal_toReal hfin).symm, ?_⟩
  intro s hs
  have h := hmin 0 h0L s hs
  rw [h0, zero_sub, abs_neg, abs_of_nonneg hs.1] at h
  exact h


omit [T2Space M] [SigmaCompactSpace M] in
private theorem minimizingArm_edistOf_eq {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {x : M}
    (a : Topology.ThreeManifold.MinimizingArm g x) {y z : ℝ} (hy : y ∈ Icc (0 : ℝ) a.length)
    (hz : z ∈ Icc (0 : ℝ) a.length) :
    riemannianEDistOf g (a.point y) (a.point z) = ENNReal.ofReal |y - z| := by
  have hd : (riemannianEDistOf g (a.point y) (a.point z)).toReal = |y - z| :=
    a.minimizing y hy z hz
  rcases eq_or_ne (riemannianEDistOf g (a.point y) (a.point z)) ⊤ with htop | hne
  · exfalso
    rw [htop, ENNReal.toReal_top] at hd
    have hyz : y = z := by
      have h := abs_eq_zero.mp hd.symm
      linarith
    rw [hyz, riemannianEDistOf_self] at htop
    exact (by simp : (0 : ℝ≥0∞) ≠ ⊤) htop
  · exact (ENNReal.ofReal_toReal hne).symm.trans (congrArg ENNReal.ofReal hd)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
private theorem minimizingArm_continuousOn_point {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {x : M}
    (a : Topology.ThreeManifold.MinimizingArm g x) : ContinuousOn a.point (Icc 0 a.length) := by
  let : RiemannianBundle (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ThreeSpace (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
  let : RegularSpace M := inferInstance
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M
  have hlip : LipschitzOnWith 1 a.point (Icc 0 a.length) := by
    intro y hy z hz
    rw [IsRiemannianManifold.out (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (a.point y) (a.point z), ENNReal.coe_one,
      one_mul, edist_dist, Real.dist_eq]
    exact le_of_eq (minimizingArm_edistOf_eq a hy hz)
  exact hlip.continuousOn

private theorem exists_arm_point_mem_side {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {x : M}
    (nk : SpatialNeck g eps x) {D r : ℝ} (hD : 7 < D)
    (hcentral : nk.map '' (univ ×ˢ ({0} : Set ℝ)) ⊆
      riemannianClosedBallOf g x (7 / Real.sqrt (metricScalarAt g x)))
    (hK : IsCompact (riemannianClosedBallOf g x r)) {W W' : Set M} (hW : IsOpen W)
    (hW' : IsOpen W') (hWW' : Disjoint W W')
    (hcover : riemannianBallOf g x r \ nk.map '' (univ ×ˢ ({0} : Set ℝ)) ⊆ W ∪ W')
    {y : M} (hyW : y ∈ W)
    (hy : ENNReal.ofReal (D / Real.sqrt (metricScalarAt g x)) ≤ riemannianEDistOf g x y)
    (hy' : riemannianEDistOf g x y < ENNReal.ofReal r) :
    ∃ a : Topology.ThreeManifold.MinimizingArm g x, D / Real.sqrt (metricScalarAt g x) ≤ a.length ∧
      a.point (D / Real.sqrt (metricScalarAt g x)) ∈ W ∧
      riemannianEDistOf g x (a.point (D / Real.sqrt (metricScalarAt g x))) =
        ENNReal.ofReal (D / Real.sqrt (metricScalarAt g x)) := by
  set sQ := Real.sqrt (metricScalarAt g x) with hsQdef
  have hsQ : 0 < sQ := Real.sqrt_pos.mpr nk.Q_pos
  set ell := D / sQ with hell
  have hellpos : 0 < ell := div_pos (by linarith) hsQ
  obtain ⟨a, hla, hend, hlen, hdist⟩ :=
    exists_minimizingArm_of_isCompact_closedBall g hellpos hy hy' hK
  have hsub : a.point '' Icc ell a.length ⊆ W ∪ W' := by
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : s ∈ Icc (0 : ℝ) a.length := ⟨hellpos.le.trans hs.1, hs.2⟩
    have hds := hdist s hs0
    refine hcover ⟨?_, ?_⟩
    · change riemannianEDistOf g x (a.point s) < ENNReal.ofReal r
      rw [hds]
      exact (ENNReal.ofReal_le_ofReal hs.2).trans_lt (hlen ▸ hy')
    · intro hS
      have hb := hcentral hS
      change riemannianEDistOf g x (a.point s) ≤ ENNReal.ofReal (7 / sQ) at hb
      rw [hds] at hb
      have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
      have h7 : 7 / sQ < ell := div_lt_div_of_pos_right hD hsQ
      linarith [hs.1]
  have hpre : IsPreconnected (a.point '' Icc ell a.length) :=
    isPreconnected_Icc.image _ (minimizingArm_continuousOn_point a |>.mono (Icc_subset_Icc_left hellpos.le))
  have hyT : y ∈ a.point '' Icc ell a.length := ⟨a.length, ⟨hla, le_rfl⟩, hend⟩
  have hpT : a.point ell ∈ a.point '' Icc ell a.length := ⟨ell, ⟨le_rfl, hla⟩, rfl⟩
  rcases hpre.subset_or_subset hW hW' hWW' hsub with hT | hT
  · exact ⟨a, hla, hT hpT, hdist ell ⟨hellpos.le, hla⟩⟩
  · exact absurd (hT hyT) (disjoint_left.mp hWW' hyW)

theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.exists_minimizing_arms_of_locally_separating_central_sphere
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {x : M} (nk : SpatialNeck g eps x)
    {D r : ℝ} (hD : 28 ≤ D) (hr : 3 * (D / Real.sqrt (metricScalarAt g x)) < r)
    (hK : IsCompact (riemannianClosedBallOf g x r))
    (hcentral : nk.map '' (univ ×ˢ ({0} : Set ℝ)) ⊆
      riemannianClosedBallOf g x (7 / Real.sqrt (metricScalarAt g x)))
    {U V : Set M} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : Disjoint U V)
    (hcover : riemannianBallOf g x r \ nk.map '' (univ ×ˢ ({0} : Set ℝ)) ⊆ U ∪ V)
    {y z : M} (hyU : y ∈ U) (hzV : z ∈ V)
    (hy : ENNReal.ofReal (D / Real.sqrt (metricScalarAt g x)) ≤ riemannianEDistOf g x y)
    (hy' : riemannianEDistOf g x y < ENNReal.ofReal r)
    (hz : ENNReal.ofReal (D / Real.sqrt (metricScalarAt g x)) ≤ riemannianEDistOf g x z)
    (hz' : riemannianEDistOf g x z < ENNReal.ofReal r) :
    ∃ (arms : Fin 2 → Topology.ThreeManifold.MinimizingArm g x) (ell : Fin 2 → ℝ),
      (∀ j, ell j ∈ Ioc 0 (arms j).length) ∧
      (∀ j, Real.sqrt (metricScalarAt g x) * ell j ∈ Icc D (2 * D)) ∧
      Real.pi / 2 ≤ comparisonAngle (ell 0) (ell 1)
        (metricDistance g ((arms 0).point (ell 0)) ((arms 1).point (ell 1))) := by
  set S := nk.map '' (univ ×ˢ ({0} : Set ℝ)) with hSdef
  set sQ := Real.sqrt (metricScalarAt g x) with hsQdef
  have hsQ : 0 < sQ := Real.sqrt_pos.mpr nk.Q_pos
  set ell := D / sQ with hell
  have hDpos : 0 < D := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 28) hD
  have hellpos : 0 < ell := div_pos hDpos hsQ
  have hr3 : 3 * ell < r := hr
  have hrpos : 0 < r := (mul_pos (by norm_num : (0 : ℝ) < 3) hellpos).trans hr3
  have hD7 : 7 < D := lt_of_lt_of_le (by norm_num : (7 : ℝ) < 28) hD
  obtain ⟨a, ha, hpU, hpx⟩ :=
    exists_arm_point_mem_side nk hD7 hcentral hK hU hV hUV hcover hyU hy hy'
  obtain ⟨b, hb, hqV, hqx⟩ :=
    exists_arm_point_mem_side nk hD7 hcentral hK hV hU hUV.symm
      (by rw [union_comm]; exact hcover) hzV hz hz'
  set p := a.point ell with hp
  set q := b.point ell with hq
  have hpx : riemannianEDistOf g x p = ENNReal.ofReal ell := hpx
  have hqx : riemannianEDistOf g x q = ENNReal.ofReal ell := hqx
  have hpq : riemannianEDistOf g p q ≤ ENNReal.ofReal (2 * ell) := by
    calc riemannianEDistOf g p q ≤ riemannianEDistOf g p x + riemannianEDistOf g x q :=
          riemannianEDistOf_triangle g p x q
      _ = ENNReal.ofReal ell + ENNReal.ofReal ell := by
          rw [riemannianEDistOf_comm g p x, hpx, hqx]
      _ = ENNReal.ofReal (2 * ell) := by
          rw [← ENNReal.ofReal_add hellpos.le hellpos.le]
          exact congrArg ENNReal.ofReal (two_mul ell).symm
  have hrl : 0 < r - ell := by linarith only [hr3, hellpos]
  have hKp : IsCompact (riemannianClosedBallOf g p (r - ell)) := by
    refine hK.of_isClosed_subset (isClosed_riemannianClosedBallOf g p _) ?_
    intro w hw
    change riemannianEDistOf g p w ≤ ENNReal.ofReal (r - ell) at hw
    change riemannianEDistOf g x w ≤ ENNReal.ofReal r
    calc riemannianEDistOf g x w ≤ riemannianEDistOf g x p + riemannianEDistOf g p w :=
          riemannianEDistOf_triangle g x p w
      _ ≤ ENNReal.ofReal ell + ENNReal.ofReal (r - ell) :=
          add_le_add hpx.le hw
      _ = ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_add hellpos.le hrl.le]
          congr 1
          ring
  have hpq' : riemannianEDistOf g p q < ENNReal.ofReal (r - ell) :=
    hpq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hrl).mpr (by linarith only [hr3]))
  obtain ⟨γ, hγ0, hγ1, hγs, hγmin⟩ :=
    exists_distance_parametrized_minimizer_of_isCompact_riemannianClosedBall g p q hpq' hKp
  have hfin : riemannianEDistOf g p q ≠ ⊤ := ne_top_of_lt hpq'
  set L := (riemannianEDistOf g p q).toReal with hLdef
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hL2 : L ≤ 2 * ell := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by norm_num) hellpos.le) hpq
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL0⟩
  have hLL : L ∈ Icc 0 L := ⟨hL0, le_rfl⟩
  have hcross : ∃ s ∈ Icc 0 L, γ s ∈ S := by
    by_contra hno
    have hnone : ∀ s ∈ Icc 0 L, γ s ∉ S := fun s hs h => hno ⟨s, hs, h⟩
    have hsub : γ '' Icc 0 L ⊆ U ∪ V := by
      rintro _ ⟨s, hs, rfl⟩
      refine hcover ⟨?_, hnone s hs⟩
      change riemannianEDistOf g x (γ s) < ENNReal.ofReal r
      have hps := hγmin 0 h0L s hs
      rw [hγ0, zero_sub, abs_neg, abs_of_nonneg hs.1] at hps
      calc riemannianEDistOf g x (γ s) ≤ riemannianEDistOf g x p + riemannianEDistOf g p (γ s) :=
            riemannianEDistOf_triangle g x p (γ s)
        _ = ENNReal.ofReal (ell + s) := by
            rw [hpx, hps, ENNReal.ofReal_add hellpos.le hs.1]
        _ < ENNReal.ofReal r :=
            (ENNReal.ofReal_lt_ofReal_iff hrpos).mpr (by linarith only [hs.2, hL2, hr3])
    have hpre : IsPreconnected (γ '' Icc 0 L) := isPreconnected_Icc.image _ hγs.continuousOn
    rcases hpre.subset_or_subset hU hV hUV hsub with hT | hT
    · exact disjoint_left.mp hUV (hT ⟨L, hLL, hγ1⟩) hqV
    · exact disjoint_left.mp hUV hpU (hT ⟨0, h0L, hγ0⟩)
  obtain ⟨s, hs, hsS⟩ := hcross
  have hwx : riemannianEDistOf g x (γ s) ≤ ENNReal.ofReal (7 / sQ) :=
    hcentral hsS
  have hws : riemannianEDistOf g (γ s) p = ENNReal.ofReal s := by
    have h := hγmin s hs 0 h0L
    rw [hγ0, sub_zero, abs_of_nonneg hs.1] at h
    exact h
  have hwq : riemannianEDistOf g (γ s) q = ENNReal.ofReal (L - s) := by
    have h := hγmin s hs L hLL
    rw [hγ1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)] at h
    exact h
  have h7 : (0 : ℝ) ≤ 7 / sQ := div_nonneg (by norm_num) hsQ.le
  have hle1 : ell ≤ 7 / sQ + s := by
    apply ofReal_le_of_le_add h7 hs.1
    calc ENNReal.ofReal ell = riemannianEDistOf g x p := hpx.symm
      _ ≤ riemannianEDistOf g x (γ s) + riemannianEDistOf g (γ s) p :=
          riemannianEDistOf_triangle g x (γ s) p
      _ ≤ ENNReal.ofReal (7 / sQ) + ENNReal.ofReal s :=
          add_le_add hwx hws.le
  have hle2 : ell ≤ 7 / sQ + (L - s) := by
    apply ofReal_le_of_le_add h7 (sub_nonneg.mpr hs.2)
    calc ENNReal.ofReal ell = riemannianEDistOf g x q := hqx.symm
      _ ≤ riemannianEDistOf g x (γ s) + riemannianEDistOf g (γ s) q :=
          riemannianEDistOf_triangle g x (γ s) q
      _ ≤ ENNReal.ofReal (7 / sQ) + ENNReal.ofReal (L - s) :=
          add_le_add hwx hwq.le
  have h14 : 2 * (7 / sQ) ≤ ell / 2 := by
    have h : (14 : ℝ) ≤ D / 2 := by linarith only [hD]
    calc
      2 * (7 / sQ) = 14 / sQ := by ring
      _ ≤ (D / 2) / sQ := div_le_div_of_nonneg_right h hsQ.le
      _ = ell / 2 := by rw [hell]; ring
  have hdpq : metricDistance g p q = L := rfl
  have hw : 3 / 2 * ell ≤ metricDistance g p q := by
    rw [hdpq]
    linarith only [hle1, hle2, h14]
  refine ⟨![a, b], fun _ => ell, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact ⟨hellpos, ha⟩
    · exact ⟨hellpos, hb⟩
  · intro j
    have hmul : sQ * ell = D := by
      rw [hell, mul_comm, div_mul_cancel₀ _ hsQ.ne']
    change sQ * ell ∈ Icc D (2 * D)
    rw [hmul]
    exact ⟨le_rfl, by linarith only [hD]⟩
  · change Real.pi / 2 ≤ comparisonAngle ell ell (metricDistance g p q)
    refine le_of_not_gt fun hlt => ?_
    have hpos := Real.arccos_lt_pi_div_two.mp hlt
    have hnum : ell ^ 2 + ell ^ 2 - metricDistance g p q ^ 2 ≤ 0 := by
      have h1 : 0 ≤ 3 / 2 * ell := mul_nonneg (by norm_num) hellpos.le
      have h2 := mul_self_le_mul_self h1 hw
      linear_combination h2 + (1 / 4) * sq_nonneg ell
    have hden : 0 ≤ 2 * ell * ell := mul_nonneg (mul_nonneg (by norm_num) hellpos.le) hellpos.le
    have hnp := div_nonpos_of_nonpos_of_nonneg hnum hden
    exact (not_lt_of_ge hnp) hpos

end DifferentialGeometry.Geometry.Comparison
