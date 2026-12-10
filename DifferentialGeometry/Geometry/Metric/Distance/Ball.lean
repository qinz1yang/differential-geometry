module

public import DifferentialGeometry.Geometry.Metric.Distance.Defs
public import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import Mathlib.Topology.Connected.PathConnected
public import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
public import DifferentialGeometry.Topology.EMetricSpace.ChainBall
public import DifferentialGeometry.Topology.EMetricSpace.LocalBallProperty

public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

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

theorem riemannianBallOf_subset_riemannianClosedBallOf_of_le
    (g : SmoothRiemannianMetric I M) (x : M) {r r' : ℝ} (h : r ≤ r') :
    riemannianBallOf (I := I) g x r ⊆ riemannianClosedBallOf (I := I) g x r' := by
  intro y hy
  exact hy.le.trans (ENNReal.ofReal_le_ofReal h)

theorem riemannianClosedBallOf_subset_riemannianBallOf_of_lt
    (g : SmoothRiemannianMetric I M) (x : M) {r r' : ℝ} (h : r < r') (hr' : 0 < r') :
    riemannianClosedBallOf (I := I) g x r ⊆ riemannianBallOf (I := I) g x r' := by
  intro y hy
  exact lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff hr').2 h)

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

theorem isCompact_riemannianClosedBallOf_scaleMetric
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (p : M) (R : ℝ)
    (hball : IsCompact (riemannianClosedBallOf (I := I) g p R)) :
    IsCompact (riemannianClosedBallOf (I := I) (scaleMetric (I := I) c hc g) p
      (Real.sqrt c * R)) := by
  rw [riemannianClosedBallOf_scaleMetric (I := I) c hc g p R]
  exact hball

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
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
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
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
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

theorem exists_riemannianEDistOf_lt_of_mem_Icc
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : Continuous f) {y z : M}
    {r : ℝ} (hyz : riemannianEDistOf (I := I) g y z < ENNReal.ofReal r) {c : ℝ}
    (hc : c ∈ Set.Icc (f y) (f z)) :
    ∃ x, f x = c ∧ riemannianEDistOf (I := I) g x z < ENNReal.ofReal r := by
  have hr : 0 < r := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hyz)
  have hconn := (isPathConnected_riemannianBallOf g z hr).isConnected.isPreconnected
  have hy : y ∈ riemannianBallOf g z r := by
    change riemannianEDistOf (I := I) g z y < _
    rwa [riemannianEDistOf_comm]
  have hz : z ∈ riemannianBallOf g z r := by
    change riemannianEDistOf (I := I) g z z < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  obtain ⟨x, hx, hfx⟩ := hconn.intermediate_value hy hz hf.continuousOn hc
  refine ⟨x, hfx, ?_⟩
  have hx' : riemannianEDistOf (I := I) g z x < ENNReal.ofReal r := hx
  rwa [riemannianEDistOf_comm]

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

section MetricDistance

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ X]

theorem metricDistance_ge_of_not_mem_riemannianBallOf [PreconnectedSpace X]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel X) {x y : X} {r : ℝ}
    (h : y ∉ riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x r) :
    r ≤ Neck.metricDistance g x y :=
  (ENNReal.ofReal_le_iff_le_toReal (riemannianEDistOf_ne_top (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x y)).mp
    (not_lt.mp h)

end MetricDistance

end Geometry.Metric


theorem riemannianEDistOf_lt_of_add_le
    (g : SmoothRiemannianMetric I M) {O c z : M} {ρU R : ℝ}
    (hz : riemannianEDistOf (I := I) g c z < ENNReal.ofReal ρU)
    (hc : riemannianEDistOf (I := I) g O c + ENNReal.ofReal ρU ≤ ENNReal.ofReal R) :
    riemannianEDistOf (I := I) g O z < ENNReal.ofReal R := by
  have hfin : riemannianEDistOf (I := I) g O c ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hc)
  calc
    riemannianEDistOf (I := I) g O z ≤
        riemannianEDistOf (I := I) g O c + riemannianEDistOf (I := I) g c z :=
      riemannianEDistOf_triangle (I := I) g O c z
    _ < riemannianEDistOf (I := I) g O c + ENNReal.ofReal ρU := ENNReal.add_lt_add_left hfin hz
    _ ≤ ENNReal.ofReal R := hc

theorem not_mem_riemannianBallOf_of_nonpos
    (g : SmoothRiemannianMetric I M) (x w : M) {r : ℝ} (hr : r ≤ 0) :
    w ∉ riemannianBallOf (I := I) g x r := by
  intro hw
  have hw' : riemannianEDistOf (I := I) g x w < ENNReal.ofReal r := hw
  rw [ENNReal.ofReal_of_nonpos hr] at hw'
  exact ENNReal.not_lt_zero hw'

theorem riemannianBallOf_subset_of_center
    (g : SmoothRiemannianMetric I M) {O c : M} {ρU R : ℝ}
    (hc : riemannianEDistOf (I := I) g O c + ENNReal.ofReal ρU ≤ ENNReal.ofReal R) :
    riemannianBallOf (I := I) g c ρU ⊆ riemannianBallOf (I := I) g O R :=
  fun _ hz => riemannianEDistOf_lt_of_add_le g hz hc

theorem mem_of_riemannianEDist_le_of_lt
    (g : SmoothRiemannianMetric I M) (U : Set M) (y w v : M) {a b r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ r)
    (hU : ∀ x ∈ riemannianBallOf (I := I) g y r, x ∈ U)
    (hw : riemannianEDistOf (I := I) g y w ≤ ENNReal.ofReal a)
    (hv : riemannianEDistOf (I := I) g w v < ENNReal.ofReal b) : v ∈ U := by
  apply hU
  change riemannianEDistOf (I := I) g y v < ENNReal.ofReal r
  calc riemannianEDistOf (I := I) g y v ≤
        riemannianEDistOf (I := I) g y w + riemannianEDistOf (I := I) g w v :=
        riemannianEDistOf_triangle (I := I) g y w v
    _ < ENNReal.ofReal a + ENNReal.ofReal b :=
        ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw) hw hv
    _ = ENNReal.ofReal (a + b) := (ENNReal.ofReal_add ha hb).symm
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hab

theorem ball_subset_of_riemannianBallOf
    (g : SmoothRiemannianMetric I M) {x y : M} {a r R : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hxy : riemannianEDistOf (I := I) g x y ≤ ENNReal.ofReal a)
    (hR : r + a ≤ R) :
    riemannianBallOf (I := I) g y r ⊆ riemannianBallOf (I := I) g x R := by
  intro z hz
  change riemannianEDistOf (I := I) g y z < ENNReal.ofReal r at hz
  change riemannianEDistOf (I := I) g x z < ENNReal.ofReal R
  calc riemannianEDistOf (I := I) g x z ≤
        riemannianEDistOf (I := I) g x y + riemannianEDistOf (I := I) g y z :=
        riemannianEDistOf_triangle (I := I) g x y z
    _ < ENNReal.ofReal a + ENNReal.ofReal r :=
        ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxy) hxy hz
    _ = ENNReal.ofReal (a + r) := (ENNReal.ofReal_add ha hr).symm
    _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal (by linarith)

theorem riemannianEDistOf_le_nat_mul
    (g : SmoothRiemannianMetric I M) (p : ℕ → M) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {N : ℕ}
    (hchain : ∀ k < N, p (k + 1) ∈ riemannianBallOf (I := I) g (p k) r₀) :
    ∀ k ≤ N, riemannianEDistOf (I := I) g (p 0) (p k) ≤ ENNReal.ofReal (k * r₀) := by
  let : PseudoEMetricSpace M :=
    PseudoEMetricSpace.ofEDist (riemannianEDistOf (I := I) g)
      (fun x => riemannianEDistOf_self (I := I) g x)
      (fun x y => riemannianEDistOf_comm (I := I) g x y)
      (fun x y z => riemannianEDistOf_triangle (I := I) g x y z)
  change ∀ k ≤ N, edist (p 0) (p k) ≤ ENNReal.ofReal (k * r₀)
  change ∀ k < N, edist (p k) (p (k + 1)) < ENNReal.ofReal r₀ at hchain
  intro k hk
  rw [ENNReal.ofReal_mul' hr₀, ENNReal.ofReal_natCast]
  exact DifferentialGeometry.Topology.edist_le_nat_mul_of_chain p
    (fun j hj => (hchain j hj).le) k hk

theorem local_ball_property_of_scaled_edist_le
    (g : SmoothRiemannianMetric I M) (x y : M)
    {Q D σ : ℝ} (hQ : 0 < Q) (hD : 0 ≤ D) (P : M → ℝ → Prop)
    (hnear : riemannianEDistOf (I := I) (scaleMetric (I := I) Q hQ g) x y ≤
      ENNReal.ofReal D)
    (hloc : ∀ z : M, riemannianEDistOf (I := I) g x z < ENNReal.ofReal σ → ∀ b : ℝ,
      0 < b → b ≤ σ → P z b) :
    ∀ z : M, riemannianEDistOf (I := I) g y z < ENNReal.ofReal (σ - D / Real.sqrt Q) →
      ∀ b : ℝ, 0 < b → b ≤ σ - D / Real.sqrt Q → P z b := by
  let _ : PseudoEMetricSpace M :=
    PseudoEMetricSpace.ofEDist (riemannianEDistOf (I := I) g)
      (fun x => riemannianEDistOf_self (I := I) g x)
      (fun x y => riemannianEDistOf_comm (I := I) g x y)
      (fun x y z => riemannianEDistOf_triangle (I := I) g x y z)
  have hsq : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hDQ : 0 ≤ D / Real.sqrt Q := div_nonneg hD hsq.le
  have hxy : edist x y ≤ ENNReal.ofReal (D / Real.sqrt Q) := by
    change riemannianEDistOf (I := I) g x y ≤ ENNReal.ofReal (D / Real.sqrt Q)
    rw [DifferentialGeometry.edistOf_scale] at hnear
    have hmul : ENNReal.ofReal (Real.sqrt Q) * riemannianEDistOf (I := I) g x y ≤
        ENNReal.ofReal (Real.sqrt Q) * ENNReal.ofReal (D / Real.sqrt Q) := by
      rw [← ENNReal.ofReal_mul hsq.le, mul_div_cancel₀ _ hsq.ne']
      exact hnear
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hsq).ne'
      ENNReal.ofReal_ne_top).mp hmul
  have hloc' : ∀ z : M, edist x z < ENNReal.ofReal σ →
      ∀ b : ℝ, 0 < b → b ≤ σ → P z b := by
    intro z hz b hb hbσ
    exact hloc z (by exact hz) b hb hbσ
  exact DifferentialGeometry.local_ball_property_of_edist_le hDQ hxy hloc'

open Set Bundle Manifold MeasureTheory in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem riemannianBallOf_eq_of_eqOn_closedBall (g g' : SmoothRiemannianMetric I M)
    {W : Set M} {p : M} {R : ℝ}
    (hW : riemannianClosedBallOf (I := I) g p R ⊆ W)
    (heq : ∀ z ∈ W, ∀ v w : TangentSpace I z, g'.inner z v w = g.inner z v w)
    (hle : ∀ (z : M) (v : TangentSpace I z), g.inner z v v ≤ g'.inner z v v) :
    riemannianBallOf (I := I) g' p R = riemannianBallOf (I := I) g p R := by
  refine Set.Subset.antisymm ?_ ?_
  · intro y hy
    exact lt_of_le_of_lt (edistOf_mono (I := I) g g' (fun z v => hle z v) p y) hy
  · intro y hy
    have hpath : ∃ γ : ℝ → M, γ 0 = p ∧ γ 1 = y ∧
        ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc 0 1) ∧
        (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
          (g.inner (γ t) (mfderiv% γ t 1) (mfderiv% γ t 1)))) < ENNReal.ofReal R ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ W := by
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt (I := I) (x := p) (y := y) hy
      refine ⟨γ, h0, h1, hγ, ?_, ?_⟩
      · calc
          (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
              (g.inner (γ t) (mfderiv% γ t 1) (mfderiv% γ t 1))))
              = pathELength I γ 0 1 := by
            rw [pathELength_eq_lintegral_mfderiv_Ioo]
            refine lintegral_congr fun t => ?_
            rw [← ofReal_norm, norm_eq_sqrt_real_inner]
            congr 2
          _ < ENNReal.ofReal R := hlen
      · intro s hs
        refine hW ?_
        change Manifold.riemannianEDist I p (γ s) ≤ ENNReal.ofReal R
        have hp : Manifold.riemannianEDist I (γ 0) (γ s) ≤ pathELength I γ 0 s :=
          riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl hs.2)) rfl rfl hs.1
        rw [h0] at hp
        exact (hp.trans (pathELength_mono (I := I) le_rfl hs.2)).trans hlen.le
    obtain ⟨γ, h0, h1, hγ, hlen, hmem⟩ := hpath
    have hbound : riemannianEDistOf (I := I) g' p y ≤
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
          (g'.inner (γ t) (mfderiv% γ t 1) (mfderiv% γ t 1))) := by
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g'.toRiemannianMetric⟩
      calc
        Manifold.riemannianEDist I p y ≤ pathELength I γ 0 1 :=
          riemannianEDist_le_pathELength hγ h0 h1 zero_le_one
        _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
            (g'.inner (γ t) (mfderiv% γ t 1) (mfderiv% γ t 1))) := by
          rw [pathELength_eq_lintegral_mfderiv_Ioo]
          refine lintegral_congr fun t => ?_
          rw [← ofReal_norm, norm_eq_sqrt_real_inner]
          congr 2
    have hcongr : (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
          (g'.inner (γ t) (mfderiv% γ t 1) (mfderiv% γ t 1)))) =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
          (g.inner (γ t) (mfderiv% γ t 1) (mfderiv% γ t 1))) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      rw [heq (γ t) (hmem t ⟨ht.1.le, ht.2.le⟩)]
    change riemannianEDistOf (I := I) g' p y < ENNReal.ofReal R
    exact (hbound.trans_eq hcongr).trans_lt hlen
section BallInnerComparison

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem riemannianBallOf_subset_of_inner_le_mul_on
    {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type _} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type _} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g h : SmoothRiemannianMetric I M) (p : M) {r Q : ℝ} (hQ : 0 < Q) (hr : 0 < r) (Ω : Set M)
    (hΩ : riemannianBallOf h p (Real.sqrt Q * r) ⊆ Ω)
    (hlocal : ∀ q ∈ Ω, ∀ v : TangentSpace I q, h.inner q v v ≤ Q * g.inner q v v) :
    riemannianBallOf g p r ⊆ riemannianBallOf h p (Real.sqrt Q * r) := by
  intro z hz
  have hlen : ∀ (k : SmoothRiemannianMetric I M) (γ : ℝ → M) (a b : ℝ),
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨k.toRiemannianMetric⟩;
        pathELength I γ a b) =
        ∫⁻ s in Ioo a b, ENNReal.ofReal (Real.sqrt (k.inner (γ s)
          (mfderiv (modelWithCornersSelf ℝ ℝ) I γ s 1)
          (mfderiv (modelWithCornersSelf ℝ ℝ) I γ s 1))) := by
    intro k γ a b
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨k.toRiemannianMetric⟩
    rw [pathELength_eq_lintegral_mfderiv_Ioo]
    apply lintegral_congr
    intro s
    exact DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm k (γ s) _
  obtain ⟨γ, h0, h1, hγ, hγlen⟩ : ∃ γ : ℝ → M, γ 0 = p ∧ γ 1 = z ∧
      ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 γ (Icc 0 1) ∧
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
        pathELength I γ 0 1) < ENNReal.ofReal r := by
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    change riemannianEDist I p z < ENNReal.ofReal r at hz
    exact exists_lt_of_riemannianEDist_lt hz
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ
  have key : ∀ c ∈ Icc (0 : ℝ) 1, (∀ u ∈ Ioo (0 : ℝ) c, γ u ∈ Ω) →
      γ c ∈ riemannianBallOf h p (Real.sqrt Q * r) := by
    intro c hc hin
    have hcomp :
        (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h.toRiemannianMetric⟩;
          pathELength I γ 0 c) ≤ ENNReal.ofReal (Real.sqrt Q) *
        (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
          pathELength I γ 0 c) := by
      rw [hlen h, hlen g, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply setLIntegral_mono' measurableSet_Ioo
      intro s hs
      have hroot := Real.sqrt_le_sqrt
        (hlocal (γ s) (hin s hs) (mfderiv (modelWithCornersSelf ℝ ℝ) I γ s 1))
      rw [Real.sqrt_mul hQ.le] at hroot
      simpa only [ENNReal.ofReal_mul (Real.sqrt_nonneg Q)] using ENNReal.ofReal_le_ofReal hroot
    have hgle : (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
        pathELength I γ 0 c) ≤
        (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
          pathELength I γ 0 1) := by
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      exact pathELength_mono le_rfl hc.2
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h.toRiemannianMetric⟩
    change riemannianEDist I p (γ c) < ENNReal.ofReal (Real.sqrt Q * r)
    calc
      riemannianEDist I p (γ c) ≤ pathELength I γ 0 c :=
        riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl hc.2)) h0 rfl hc.1
      _ ≤ ENNReal.ofReal (Real.sqrt Q) *
          (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
            pathELength I γ 0 c) := hcomp
      _ ≤ ENNReal.ofReal (Real.sqrt Q) *
          (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
            pathELength I γ 0 1) := by gcongr
      _ < ENNReal.ofReal (Real.sqrt Q) * ENNReal.ofReal r :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hsQ).ne' ENNReal.ofReal_ne_top hγlen
      _ = ENNReal.ofReal (Real.sqrt Q * r) := (ENNReal.ofReal_mul (Real.sqrt_nonneg Q)).symm
  let B := riemannianBallOf h p (Real.sqrt Q * r)
  let A : Set ℝ := {c | c ∈ Icc (0 : ℝ) 1 ∧ ∀ u ∈ Icc (0 : ℝ) c, γ u ∈ B}
  have hpB : p ∈ B := by
    change riemannianEDistOf h p p < ENNReal.ofReal (Real.sqrt Q * r)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (mul_pos hsQ hr)
  have hA0 : (0 : ℝ) ∈ A := ⟨⟨le_rfl, zero_le_one⟩, fun u hu => by
    obtain rfl : u = 0 := le_antisymm hu.2 hu.1
    rw [h0]
    exact hpB⟩
  have hAne : A.Nonempty := ⟨0, hA0⟩
  have hAbdd : BddAbove A := ⟨1, fun c hc => hc.1.2⟩
  have hc0 : 0 ≤ sSup A := le_csSup hAbdd hA0
  have hc1 : sSup A ≤ 1 := csSup_le hAne fun x hx => hx.1.2
  have hbelow : ∀ u ∈ Ico (0 : ℝ) (sSup A), γ u ∈ B := by
    intro u hu
    obtain ⟨a, ha, hua⟩ := exists_lt_of_lt_csSup hAne hu.2
    exact ha.2 u ⟨hu.1, hua.le⟩
  have hcB : γ (sSup A) ∈ B :=
    key _ ⟨hc0, hc1⟩ fun u hu => hΩ (hbelow u ⟨hu.1.le, hu.2⟩)
  have hcA : ∀ u ∈ Icc (0 : ℝ) (sSup A), γ u ∈ B := fun u hu =>
    (eq_or_lt_of_le hu.2).elim (fun h' => h' ▸ hcB) fun h' => hbelow u ⟨hu.1, h'⟩
  have hc_eq : sSup A = 1 := by
    by_contra hne
    have hlt : sSup A < 1 := lt_of_le_of_ne hc1 hne
    have hcont : ContinuousWithinAt γ (Icc 0 1) (sSup A) := hγ.continuousOn _ ⟨hc0, hc1⟩
    have hBopen : IsOpen B := by
      change IsOpen (riemannianBallOf (I := I) h p (Real.sqrt Q * r))
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h.toRiemannianMetric⟩
      let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
        ⟨⟨h.inner, h.contMDiff.continuous, by intro y v w; rfl⟩⟩
      have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
      have : RegularSpace M := inferInstance
      let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
      have hcont : Continuous (fun y : M => riemannianEDistOf (I := I) h p y) :=
        continuous_const.edist continuous_id
      exact isOpen_lt hcont continuous_const
    have hev : γ ⁻¹' B ∈ nhdsWithin (sSup A) (Icc (0 : ℝ) 1) := hcont (hBopen.mem_nhds hcB)
    obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhdsWithin_iff.mp hev
    have hc'A : min 1 (sSup A + δ / 2) ∈ A := by
      refine ⟨⟨le_min zero_le_one (by linarith), min_le_left _ _⟩, fun u hu => ?_⟩
      rcases le_or_gt u (sSup A) with huc | huc
      · exact hcA u ⟨hu.1, huc⟩
      · refine hδB ⟨?_, hu.1, hu.2.trans (min_le_left _ _)⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor
        · linarith
        · linarith [hu.2.trans (min_le_right _ _)]
    have h1' : min 1 (sSup A + δ / 2) ≤ sSup A := le_csSup hAbdd hc'A
    have h2' : sSup A < min 1 (sSup A + δ / 2) := lt_min hlt (by linarith)
    linarith
  rw [← h1, ← hc_eq]
  exact hcB

end BallInnerComparison

end DifferentialGeometry
