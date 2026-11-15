module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckRegionBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M]
  {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M}

theorem slab_subset_component {eps : ℝ} {x : M} (nk : SpatialNeck g eps x) {p w : M}
    (hw : w ∈ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) (hwp : w ∈ connectedComponent p) :
    nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ⊆ connectedComponent p := by
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) zero_le_one)
  have hS : IsPreconnected ((univ : Set (Sphere 2)) ×ˢ Ioo (-eps⁻¹) eps⁻¹) :=
    isPreconnected_univ.prod isPreconnected_Ioo
  have hA : IsPreconnected (nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) :=
    hS.image nk.map (nk.map.contMDiffOn_toFun.continuousOn.mono nk.domain)
  rw [connectedComponent_eq hwp]
  exact hA.subset_connectedComponent hw

variable [T2Space M]

theorem edist_far_lower {eps : ℝ} {x : M} (nk : SpatialNeck g eps x) :
    ENNReal.ofReal (eps⁻¹ / 2 * Real.sqrt (1 - eps) / Real.sqrt (metricScalarAt g x)) ≤
      riemannianEDistOf g x (nk.map (nk.center, 3 / 4 * eps⁻¹)) := by
  have hi : 0 < eps⁻¹ := inv_pos.mpr nk.eps_pos
  by_contra hlt
  have hball : nk.map (nk.center, 3 / 4 * eps⁻¹) ∈
      riemannianBallOf g x (eps⁻¹ / 2 * Real.sqrt (1 - eps) / Real.sqrt (metricScalarAt g x)) :=
    lt_of_not_ge hlt
  obtain ⟨z, hz, hzeq⟩ := nk.ball_subset_image_slab (half_pos hi) (half_lt_self hi) hball
  have hzsrc : z ∈ nk.map.source :=
    nk.domain ⟨mem_univ _, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have hysrc : (nk.center, 3 / 4 * eps⁻¹) ∈ nk.map.source :=
    nk.domain ⟨mem_univ _, by constructor <;> linarith⟩
  have he := nk.map.toPartialEquiv.injOn hzsrc hysrc hzeq
  have h2 := congrArg Prod.snd he
  change z.2 = 3 / 4 * eps⁻¹ at h2
  linarith [hz.2.2]

variable [SigmaCompactSpace M]

theorem domain_eq_component_of_posOrRound {η C1 C2 : ℝ} {p : M}
    (W : SpatialCanonicalWitness g η C1 C2 p)
    (h : (∃ wh d sc, W.alternative = SpatialCanonicalAlternative.positive wh d sc) ∨ ∃ wh R, W.alternative = SpatialCanonicalAlternative.round wh R) :
    W.domain.carrier = connectedComponent p := by
  rcases h with ⟨wh, -, -, -⟩ | ⟨wh, -, -⟩ <;> exact wh

private theorem real_contra_CXHB2 {eps C1 s t a b : ℝ} (heps : 0 < eps) (heps' : eps < 1 / 11)
    (ha : 0 < a) (hb : 0 < b) (hC1 : 1 ≤ C1) (hab : a ≤ s * b)
    (ht : t = Real.sqrt (1 - eps)) (hsmall : eps * (10 * C1 * s) ≤ 1)
    (hlt : eps⁻¹ / 2 * t / a < 4 * (C1 / b)) : False := by
  have ht2 : t ^ 2 = 1 - eps := by rw [ht, Real.sq_sqrt (by linarith)]
  have ht0 : 0 ≤ t := ht ▸ Real.sqrt_nonneg _
  have h1 : eps⁻¹ / 2 * t * b < 4 * C1 * a := by
    rw [mul_div_assoc', div_lt_div_iff₀ ha hb] at hlt
    linarith
  have h2 : t * b < 8 * C1 * a * eps := by
    have := mul_lt_mul_of_pos_right h1 heps
    have he : eps⁻¹ / 2 * t * b * eps = t * b / 2 := by field_simp
    linarith
  have h3 : 8 * C1 * a * eps ≤ 8 * C1 * (s * b) * eps := by
    have : 0 ≤ 8 * C1 * eps := by positivity
    nlinarith
  have h4 : t < 8 * C1 * s * eps := by
    have : t * b < 8 * C1 * s * eps * b := by nlinarith
    exact lt_of_mul_lt_mul_right this hb.le
  nlinarith

theorem disjoint_slab_of_wholeComponent {η C1 C2 eps : ℝ} {p x : M}
    (W : SpatialCanonicalWitness g η C1 C2 p) (hwhole : W.domain.carrier = connectedComponent p)
    (nk : SpatialNeck g eps x) (hsmall : eps * (10 * C1 * Real.sqrt C2) ≤ 1) :
    Disjoint (connectedComponent p) (nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) := by
  rw [Set.disjoint_left]
  intro w hwp hw
  have hsub := slab_subset_component nk hw hwp
  have hi : 0 < eps⁻¹ := inv_pos.mpr nk.eps_pos
  have hx : x ∈ W.domain.carrier := by
    rw [hwhole]
    refine hsub ⟨(nk.center, 0), ⟨mem_univ _, by constructor <;> linarith⟩, nk.center_eq⟩
  have hy : nk.map (nk.center, 3 / 4 * eps⁻¹) ∈ W.domain.carrier := by
    rw [hwhole]
    exact hsub ⟨_, ⟨mem_univ _, by constructor <;> linarith⟩, rfl⟩
  have hRp := W.Q_pos
  have hRx := nk.Q_pos
  have hpdom : p ∈ W.domain.carrier := interior_subset W.center_inside
  have hC2 : 1 ≤ C2 := by
    have h := (W.scalar_bounds p hpdom).2
    nlinarith
  have hC1 : 1 ≤ C1 := by
    have h := W.radius_lower.trans W.radius_upper
    have hsq := Real.sqrt_pos.mpr hRp
    rw [div_eq_mul_inv] at h
    nlinarith [inv_pos.mpr hsq, mul_inv_cancel₀ hsq.ne']
  have hrad0 : 0 < W.radius :=
    (inv_pos.mpr (Real.sqrt_pos.mpr hRp)).trans_le W.radius_lower
  have hdx : riemannianEDistOf g p x < ENNReal.ofReal (2 * W.radius) := W.inside_ball hx
  have hdy : riemannianEDistOf g p (nk.map (nk.center, 3 / 4 * eps⁻¹)) <
      ENNReal.ofReal (2 * W.radius) := W.inside_ball hy
  have hxy : riemannianEDistOf g x (nk.map (nk.center, 3 / 4 * eps⁻¹)) <
      ENNReal.ofReal (4 * W.radius) := by
    calc riemannianEDistOf g x (nk.map (nk.center, 3 / 4 * eps⁻¹))
        ≤ riemannianEDistOf g x p + riemannianEDistOf g p (nk.map (nk.center, 3 / 4 * eps⁻¹)) :=
          riemannianEDistOf_triangle g _ _ _
      _ < ENNReal.ofReal (2 * W.radius) + ENNReal.ofReal (2 * W.radius) := by
          rw [riemannianEDistOf_comm g x p]
          exact ENNReal.add_lt_add hdx hdy
      _ = ENNReal.ofReal (4 * W.radius) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  have hlow := (edist_far_lower nk).trans_lt hxy
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlow
  have hrad : 4 * W.radius ≤ 4 * (C1 / Real.sqrt (metricScalarAt g p)) := by
    linarith [W.radius_upper]
  have hxs : Real.sqrt (metricScalarAt g x) ≤
      Real.sqrt C2 * Real.sqrt (metricScalarAt g p) := by
    rw [← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt (W.scalar_bounds x hx).2
  exact real_contra_CXHB2 nk.eps_pos nk.eps_small (Real.sqrt_pos.mpr hRx)
    (Real.sqrt_pos.mpr hRp) hC1 hxs rfl hsmall (hlow.trans_le hrad)

end DifferentialGeometry.Geometry.Neck
