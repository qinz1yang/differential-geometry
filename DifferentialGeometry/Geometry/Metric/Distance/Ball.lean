import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.Topology.Connected.PathConnected
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import DifferentialGeometry.Topology.MetricSpace.PathConnected

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def riemannianClosedBallOf (g : SmoothRiemannianMetric I M) (x : M) (r : ℝ) : Set M :=
  {y | riemannianEDistOf (I := I) g x y ≤ ENNReal.ofReal r}

def riemannianBallOf (g : SmoothRiemannianMetric I M) (x : M) (r : ℝ) : Set M :=
  {y | riemannianEDistOf (I := I) g x y < ENNReal.ofReal r}

theorem riemannianClosedBallOf_mono (g : SmoothRiemannianMetric I M) (x : M) {r r' : ℝ}
    (h : r ≤ r') :
    riemannianClosedBallOf (I := I) g x r ⊆ riemannianClosedBallOf (I := I) g x r' := by
  intro y hy
  exact hy.trans (ENNReal.ofReal_le_ofReal h)

theorem riemannianBallOf_mono (g : SmoothRiemannianMetric I M) (x : M) {r r' : ℝ}
    (h : r ≤ r') :
    riemannianBallOf (I := I) g x r ⊆ riemannianBallOf (I := I) g x r' := by
  intro y hy
  exact hy.trans_le (ENNReal.ofReal_le_ofReal h)

theorem riemannianClosedBallOf_scaleMetric
    (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I M) (x : M) (r : ℝ) :
    riemannianClosedBallOf (I := I) (scaleMetric (I := I) c hc g) x (Real.sqrt c * r) =
      riemannianClosedBallOf (I := I) g x r := by
  ext y
  have ha0 : ENNReal.ofReal (Real.sqrt c) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.2 hc))
  have hatop : ENNReal.ofReal (Real.sqrt c) ≠ (⊤ : ENNReal) := ENNReal.ofReal_ne_top
  change riemannianEDistOf (I := I) (scaleMetric (I := I) c hc g) x y ≤
      ENNReal.ofReal (Real.sqrt c * r) ↔
    riemannianEDistOf (I := I) g x y ≤ ENNReal.ofReal r
  rw [edistOf_scale, ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
  constructor
  · intro h
    by_contra hcon
    exact absurd ((ENNReal.mul_lt_mul_iff_right ha0 hatop).2 (not_le.1 hcon)) (not_lt.2 h)
  · intro h
    by_contra hcon
    exact absurd ((ENNReal.mul_lt_mul_iff_right ha0 hatop).1 (not_le.1 hcon)) (not_lt.2 h)

theorem riemannianBallOf_scaleMetric_subset_of_le
    (g : SmoothRiemannianMetric I M) {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b)
    (p : M) :
    riemannianBallOf (I := I) (scaleMetric (I := I) b hb g) p r ⊆
      riemannianBallOf (I := I) (scaleMetric (I := I) a ha g) p r := by
  intro z hz
  change riemannianEDistOf (I := I) (scaleMetric (I := I) a ha g) p z < ENNReal.ofReal r
  have hz' : riemannianEDistOf (I := I) (scaleMetric (I := I) b hb g) p z < ENNReal.ofReal r := hz
  rw [edistOf_scale] at hz'
  rw [edistOf_scale]
  exact lt_of_le_of_lt
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hab)) le_rfl) hz' 

theorem riemannianBallOf_subset_of_scaled_edist_lt
    (g : SmoothRiemannianMetric I M) {Q rho Rad r : ℝ} (hQ : 0 < Q) {x c : M} {U : Set M}
    (hc : riemannianEDistOf (I := I) (scaleMetric (I := I) Q hQ g) x c <
      ENNReal.ofReal rho)
    (hrho : 0 ≤ rho) (hr : 0 ≤ r) (hrad : rho + Real.sqrt Q * r ≤ Rad)
    (hU : riemannianBallOf (I := I) (scaleMetric (I := I) Q hQ g) x Rad ⊆ U) :
    riemannianBallOf (I := I) g c r ⊆ U := by
  intro z hz
  apply hU
  have hcz : riemannianEDistOf (I := I) (scaleMetric (I := I) Q hQ g) c z <
      ENNReal.ofReal (Real.sqrt Q * r) := by
    rw [edistOf_scale, ENNReal.ofReal_mul (Real.sqrt_nonneg Q)]
    exact (ENNReal.mul_lt_mul_iff_right
      (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hQ)))
      ENNReal.ofReal_ne_top).2 hz
  have hsum : riemannianEDistOf (I := I) (scaleMetric (I := I) Q hQ g) x c +
      riemannianEDistOf (I := I) (scaleMetric (I := I) Q hQ g) c z <
      ENNReal.ofReal rho + ENNReal.ofReal (Real.sqrt Q * r) :=
    ENNReal.add_lt_add hc hcz
  have hsqr : 0 ≤ Real.sqrt Q * r := mul_nonneg (Real.sqrt_nonneg Q) hr
  have h1 : riemannianEDistOf (I := I) (scaleMetric (I := I) Q hQ g) x z <
      ENNReal.ofReal (rho + Real.sqrt Q * r) :=
    (riemannianEDistOf_triangle (I := I) (scaleMetric (I := I) Q hQ g) x c z).trans_lt
      (hsum.trans_eq (ENNReal.ofReal_add hrho hsqr).symm)
  exact h1.trans_le (ENNReal.ofReal_le_ofReal hrad)

theorem riemannianBallOf_subset_of_scaled_ball
    (g : SmoothRiemannianMetric I M) {Q Rad r : ℝ} (hQ : 0 < Q)
    (hr : Real.sqrt Q * r ≤ Rad) {x : M} {U : Set M}
    (hU : riemannianBallOf (I := I) (scaleMetric (I := I) Q hQ g) x Rad ⊆ U) :
    riemannianBallOf (I := I) g x r ⊆ U := by
  intro z hz
  apply hU
  change riemannianEDistOf (I := I) (scaleMetric (I := I) Q hQ g) x z < ENNReal.ofReal Rad
  rw [edistOf_scale]
  have hz' : riemannianEDistOf (I := I) g x z < ENNReal.ofReal r := hz
  have hsqrt : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  calc
    ENNReal.ofReal (Real.sqrt Q) * riemannianEDistOf (I := I) g x z <
        ENNReal.ofReal (Real.sqrt Q) * ENNReal.ofReal r :=
      (ENNReal.mul_lt_mul_iff_right (ne_of_gt (ENNReal.ofReal_pos.mpr hsqrt))
        ENNReal.ofReal_ne_top).2 hz'
    _ = ENNReal.ofReal (Real.sqrt Q * r) :=
      (ENNReal.ofReal_mul (Real.sqrt_nonneg Q)).symm
    _ ≤ ENNReal.ofReal Rad := ENNReal.ofReal_le_ofReal hr

theorem riemannianBallOf_subset_of_edist_lt
    (g : SmoothRiemannianMetric I M) {p q : M} {r R : ℝ}
    (h : riemannianEDistOf (I := I) g p q < ENNReal.ofReal R) :
    riemannianBallOf (I := I) g q r ⊆ riemannianBallOf (I := I) g p (R + r) := by
  intro z hz
  have hR : 0 ≤ R := le_of_lt (ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le h))
  have hr : 0 ≤ r := le_of_lt (ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hz))
  change riemannianEDistOf (I := I) g p z < ENNReal.ofReal (R + r)
  rw [ENNReal.ofReal_add hR hr]
  exact (riemannianEDistOf_triangle (I := I) g p q z).trans_lt (ENNReal.add_lt_add h hz)

theorem riemannianBallOf_scaleMetric
    (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I M) (x : M) (r : ℝ) :
    riemannianBallOf (I := I) (scaleMetric (I := I) c hc g) x (Real.sqrt c * r) =
      riemannianBallOf (I := I) g x r := by
  ext y
  have ha0 : ENNReal.ofReal (Real.sqrt c) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.2 hc))
  have hatop : ENNReal.ofReal (Real.sqrt c) ≠ (⊤ : ENNReal) := ENNReal.ofReal_ne_top
  change riemannianEDistOf (I := I) (scaleMetric (I := I) c hc g) x y <
      ENNReal.ofReal (Real.sqrt c * r) ↔
    riemannianEDistOf (I := I) g x y < ENNReal.ofReal r
  rw [edistOf_scale, ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
  exact ENNReal.mul_lt_mul_iff_right ha0 hatop

open Set Bundle Manifold in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem isPathConnected_riemannianBallOf_of_approx
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ} (hr : 0 < r)
    (hX : ∀ x y : M, ∀ R : ENNReal, riemannianEDistOf (I := I) g x y < R →
      ∃ γ : ℝ → M, ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧ γ 0 = x ∧ γ 1 = y ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, riemannianEDistOf (I := I) g x (γ t) < R) :
    IsPathConnected (riemannianBallOf g p r) := by
  refine ⟨p, ?_, ?_⟩
  · change riemannianEDistOf (I := I) g p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  intro q hq
  change riemannianEDistOf (I := I) g p q < ENNReal.ofReal r at hq
  obtain ⟨γ, hγ, hzero, hone, hbound⟩ := hX p q (ENNReal.ofReal r) hq
  let η : Path p q := ⟨⟨fun t => γ t, hγ.domRestrict⟩, hzero, hone⟩
  refine ⟨η, fun t => ?_⟩
  change riemannianEDistOf (I := I) g p (γ t) < ENNReal.ofReal r
  exact hbound t t.property

open Set Bundle Manifold in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem isPathConnected_riemannianBallOf
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (riemannianBallOf g p r) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  refine isPathConnected_riemannianBallOf_of_approx g p hr ?_
  intro x y R hxy
  change riemannianEDist I x y < R at hxy
  obtain ⟨γ, hzero, hone, hγ, hlength⟩ := exists_lt_of_riemannianEDist_lt hxy
  refine ⟨γ, hγ.continuousOn, hzero, hone, ?_⟩
  intro t ht
  change riemannianEDist I x (γ t) < R
  have hprefix := riemannianEDist_le_pathELength
    (hγ.mono (Icc_subset_Icc le_rfl ht.2)) hzero rfl ht.1
  exact (hprefix.trans (pathELength_mono (I := I) le_rfl ht.2)).trans_lt hlength

namespace Geometry.Metric

open Set in
theorem subset_ball_of_scaled_tip_distance_bounds
    (g : SmoothRiemannianMetric I M) (tip p : M) (K : Set M)
    {q S C R : ℝ} (hq : 0 < q) (hS : 0 < S) (hR : 0 < R)
    (hscale : S / q < C)
    (hp : riemannianEDistOf (scaleMetric q hq g) tip p ≤ ENNReal.ofReal (2 * R))
    (hK : ∀ x ∈ K, riemannianEDistOf (scaleMetric q hq g) tip x ≤ ENNReal.ofReal (2 * R)) :
    K ⊆ riemannianBallOf (scaleMetric S hS g) p (4 * R * Real.sqrt C) := by
  have hc : 0 < S / q := div_pos hS hq
  have hC : 0 < C := hc.trans hscale
  have heq : scaleMetric S hS g = scaleMetric (S / q) hc (scaleMetric q hq g) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [scaleMetric_inner]
    field_simp
  intro x hx
  have htip := riemannianEDistOf_triangle (scaleMetric q hq g) p tip x
  rw [riemannianEDistOf_comm (scaleMetric q hq g) p tip] at htip
  have hb : riemannianEDistOf (scaleMetric q hq g) p x ≤ ENNReal.ofReal (4 * R) := by
    have hh := htip.trans (add_le_add hp (hK x hx))
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 2 * R) (by positivity)] at hh
    simpa only [show 2 * R + 2 * R = 4 * R by ring] using hh
  change riemannianEDistOf (scaleMetric S hS g) p x < ENNReal.ofReal (4 * R * Real.sqrt C)
  rw [heq, edistOf_scale]
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt (S / q)) * ENNReal.ofReal (4 * R) :=
      mul_le_mul' le_rfl hb
    _ = ENNReal.ofReal (Real.sqrt (S / q) * (4 * R)) :=
      (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
    _ < _ := by
      apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by positivity) (Real.sqrt_pos.mpr hC))).mpr
      have hsqrt : Real.sqrt (S / q) < Real.sqrt C := Real.sqrt_lt_sqrt hc.le hscale
      nlinarith

end Geometry.Metric

end DifferentialGeometry
