module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import DifferentialGeometry.Geometry.Comparison.Toponogov.PuncturedConeApproximation
public import DifferentialGeometry.Geometry.Metric.ConeAnnulus
public import DifferentialGeometry.Topology.MetricSpace.ContinuousDistance
public import DifferentialGeometry.Geometry.Metric.ConeDistanceTriangle
public import DifferentialGeometry.Topology.MetricSpace.CompactApproximation

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped Topology
namespace DifferentialGeometry.Toponogov

local instance (a b : ℝ) (Y : Type*) [TopologicalSpace Y] [CompactSpace Y] :
    CompactSpace (Metric.ConeAnnulus a b Y) :=
  inferInstanceAs (CompactSpace (Set.Icc a b × Y))

section

universe u
variable {M : Type u} [MetricSpace M]
  {q : UniformSpace.Completion M} {r : ℝ}

theorem coneDistance_triangle_on_completed_directions
    (C : PuncturedConeApproximation q r) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let _ := C.angles.metricSpace
    ∀ x y z : UniformSpace.Completion (Quotient C.angles.setoid),
      Metric.coneDistance (a, x) (c, z) ≤
        Metric.coneDistance (a, x) (b, y) + Metric.coneDistance (b, y) (c, z) := by
  let _ := C.angles.metricSpace
  dsimp only
  intro x y z
  exact Metric.coneDistance_triangle ha.le hb.le hc.le

@[instance_reducible]
def PuncturedConeApproximation.annulusMetricSpace
    (C : PuncturedConeApproximation q r) {a b : ℝ} (ha : 0 < a) :
    let _ := C.angles.metricSpace
    MetricSpace (Metric.ConeAnnulus a b (UniformSpace.Completion (Quotient C.angles.setoid))) := by
  let _ := C.angles.metricSpace
  let _ : CompactSpace (UniformSpace.Completion (Quotient C.angles.setoid)) := C.compact_directions
  exact MetricSpace.ofContinuousDistOfCompact
    (fun x y => Metric.coneDistance ((x.1 : ℝ), x.2) ((y.1 : ℝ), y.2))
    (fun x => Metric.coneDistance_self _)
    (fun x y => Metric.coneDistance_comm _ _)
    (fun x y z => coneDistance_triangle_on_completed_directions C
      (ha.trans_le x.1.property.1) (ha.trans_le y.1.property.1) (ha.trans_le z.1.property.1) _ _ _)
    (fun x y h => by
      have heq := (Metric.coneDistance_eq_zero_iff
        (ha.trans_le x.1.property.1) (ha.trans_le y.1.property.1)).mp h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst heq))
        (congrArg (fun z : ℝ × UniformSpace.Completion (Quotient C.angles.setoid) => z.2) heq))
    (by
      change Continuous (fun p : (Icc a b × UniformSpace.Completion (Quotient C.angles.setoid)) ×
        (Icc a b × UniformSpace.Completion (Quotient C.angles.setoid)) =>
          Metric.coneDistance ((p.1.1 : ℝ), p.1.2) ((p.2.1 : ℝ), p.2.2))
      unfold Metric.coneDistance
      fun_prop)

@[simp] theorem PuncturedConeApproximation.annulusMetricSpace_dist
    (C : PuncturedConeApproximation q r) {a b : ℝ} (ha : 0 < a) :
    let _ := C.angles.metricSpace
    let _ : MetricSpace (Metric.ConeAnnulus a b (UniformSpace.Completion (Quotient C.angles.setoid))) :=
      C.annulusMetricSpace ha
    ∀ x y : Metric.ConeAnnulus a b (UniformSpace.Completion (Quotient C.angles.setoid)),
      dist x y = Metric.coneDistance ((x.1 : ℝ), x.2) ((y.1 : ℝ), y.2) := by
  intros
  rfl

theorem PuncturedConeApproximation.exists_annulus_approximation
    (C : PuncturedConeApproximation q r) {a b eps : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (heps : 0 < eps) :
    let _ := C.angles.metricSpace
    let _ : MetricSpace (Metric.ConeAnnulus a b (UniformSpace.Completion (Quotient C.angles.setoid))) :=
      C.annulusMetricSpace ha
    ∀ᶠ rho in 𝓝[>] (0 : ℝ),
      ∃ F : {x : M // dist (x : UniformSpace.Completion M) q / rho ∈ Icc a b} →
        Metric.ConeAnnulus a b (UniformSpace.Completion (Quotient C.angles.setoid)),
        (∀ x y, |dist (F x) (F y) - dist (x : M) (y : M) / rho| < eps) ∧
        (∀ z, ∃ x, dist z (F x) < eps) ∧
        (∀ x, |((F x).1 : ℝ) - dist (x.val : UniformSpace.Completion M) q / rho| < eps) := by
  classical
  let _ := C.angles.metricSpace
  let _ : MetricSpace (Metric.ConeAnnulus a b (UniformSpace.Completion (Quotient C.angles.setoid))) :=
    C.annulusMetricSpace ha
  dsimp only
  obtain ⟨S, _, hS, hnet, happrox⟩ := C.approximation a b (eps / 4) ha hab
    (by positivity) ∅ (by simp)
  let z (p : S) : Metric.ConeAnnulus a b (UniformSpace.Completion (Quotient C.angles.setoid)) :=
    (⟨p.val.2, hS p.val p.property⟩, C.angles.classOf p.val.1)
  filter_upwards [happrox, self_mem_nhdsWithin] with rho hrho hpos
  change 0 < rho at hpos
  obtain ⟨_, hsource, hcover, hpair⟩ := hrho
  let A := {x : M // dist (x : UniformSpace.Completion M) q / rho ∈ Icc a b}
  have hnear (x : A) : ∃ p : S,
      dist (x.val : UniformSpace.Completion M) (C.ray p.val.1 (rho * p.val.2)) / rho < eps / 4 := by
    obtain ⟨p, hp, hx⟩ := hcover x.val x.property
    exact ⟨⟨p, hp⟩, hx⟩
  choose p hp using hnear
  let F : A → Metric.ConeAnnulus a b (UniformSpace.Completion (Quotient C.angles.setoid)) := fun x => z (p x)
  have hdist (v w : S) :
      |dist (z v) (z w) -
        dist (C.ray v.val.1 (rho * v.val.2)) (C.ray w.val.1 (rho * w.val.2)) / rho| < eps / 4 :=
    hpair v.val v.property w.val w.property
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x y
    have hxy := hp x
    have hyx := hp y
    have hh := abs_lt.mp (hdist (p x) (p y))
    have htri₁ := dist_triangle4 (x.val : UniformSpace.Completion M)
      (C.ray (p x).val.1 (rho * (p x).val.2))
      (C.ray (p y).val.1 (rho * (p y).val.2)) (y.val : UniformSpace.Completion M)
    have htri₂ := dist_triangle4
      (C.ray (p x).val.1 (rho * (p x).val.2)) (x.val : UniformSpace.Completion M)
      (y.val : UniformSpace.Completion M) (C.ray (p y).val.1 (rho * (p y).val.2))
    have htri₁' := div_le_div_of_nonneg_right htri₁ hpos.le
    have htri₂' := div_le_div_of_nonneg_right htri₂ hpos.le
    rw [add_div, add_div, dist_comm (C.ray (p y).val.1 (rho * (p y).val.2)) (y.val : UniformSpace.Completion M),
      UniformSpace.Completion.dist_eq] at htri₁'
    rw [add_div, add_div, dist_comm (C.ray (p x).val.1 (rho * (p x).val.2)) (x.val : UniformSpace.Completion M),
      UniformSpace.Completion.dist_eq] at htri₂'
    change |dist (z (p x)) (z (p y)) - dist (x.val : M) (y.val : M) / rho| < eps
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · intro y
    obtain ⟨v, hv, hy⟩ := hnet y.1 y.1.property y.2
    obtain ⟨x, hx⟩ := (hsource v hv).1
    change (x : UniformSpace.Completion M) = C.ray v.1 (rho * v.2) at hx
    have hxA : x ∈ {x : M | dist (x : UniformSpace.Completion M) q / rho ∈ Icc a b} := by
      change dist (x : UniformSpace.Completion M) q / rho ∈ Icc a b
      rw [dist_comm, hx, (hsource v hv).2]
      exact hS v hv
    let xA : A := ⟨x, hxA⟩
    have hpnear := hp xA
    change dist (x : UniformSpace.Completion M)
      (C.ray (p xA).val.1 (rho * (p xA).val.2)) / rho < eps / 4 at hpnear
    rw [hx] at hpnear
    have hdist' := (abs_lt.mp (hdist ⟨v, hv⟩ (p xA))).2
    have hy' : dist y (z ⟨v, hv⟩) < eps / 4 := hy
    refine ⟨xA, ?_⟩
    have htri := dist_triangle y (z ⟨v, hv⟩) (z (p xA))
    change dist y (z (p xA)) < eps
    linarith only [htri, hdist', hy', hpnear, heps]
  · intro x
    have hrad : dist (C.ray (p x).val.1 (rho * (p x).val.2)) q / rho = (p x).val.2 := by
      rw [dist_comm]
      exact (hsource (p x).val (p x).property).2
    have hh : |dist (C.ray (p x).val.1 (rho * (p x).val.2)) q / rho -
        dist (x.val : UniformSpace.Completion M) q / rho| ≤
        dist (x.val : UniformSpace.Completion M) (C.ray (p x).val.1 (rho * (p x).val.2)) / rho := by
      rw [← sub_div, abs_div, abs_of_pos hpos]
      have ht := abs_dist_sub_le (C.ray (p x).val.1 (rho * (p x).val.2))
        (x.val : UniformSpace.Completion M) q
      rw [dist_comm (C.ray (p x).val.1 (rho * (p x).val.2))
        (x.val : UniformSpace.Completion M)] at ht
      exact div_le_div_of_nonneg_right ht hpos.le
    rw [hrad] at hh
    exact (hh.trans_lt (hp x)).trans (by linarith)

theorem PuncturedConeApproximation.exists_ball_approximation
    (C : PuncturedConeApproximation q r) {delta eps : ℝ}
    (hdelta : 0 < delta) (hsmall : delta < 1 / 2) (heps : 0 < eps) :
    let _ := C.angles.metricSpace
    let _ : MetricSpace (Metric.ConeAnnulus (1 / 2) (3 / 2)
      (UniformSpace.Completion (Quotient C.angles.setoid))) :=
      C.annulusMetricSpace (by norm_num : 0 < (1 / 2 : ℝ))
    ∀ᶠ rho in 𝓝[>] (0 : ℝ), ∃ hpos : 0 < rho,
      ∀ p : M, dist (p : UniformSpace.Completion M) q = rho →
        ∃ F : Metric.closedBall p (delta * rho) →
          Metric.ConeAnnulus (1 / 2) (3 / 2)
            (UniformSpace.Completion (Quotient C.angles.setoid)),
          (∀ x y, |dist (F x) (F y) - dist (x : M) (y : M) / rho| < eps) ∧
          (∀ z ∈ Metric.ball (F ⟨p, Metric.mem_closedBall_self (mul_pos hdelta hpos).le⟩)
            (delta / 2), ∃ x, dist z (F x) < eps) ∧
          (∀ x, |((F x).1 : ℝ) - dist (x.val : UniformSpace.Completion M) q / rho| < eps) := by
  let _ := C.angles.metricSpace
  let _ : MetricSpace (Metric.ConeAnnulus (1 / 2) (3 / 2)
    (UniformSpace.Completion (Quotient C.angles.setoid))) :=
      C.annulusMetricSpace (by norm_num : 0 < (1 / 2 : ℝ))
  dsimp only
  let eta := min eps (delta / 8)
  have heta : 0 < eta := lt_min heps (by positivity)
  have hetaE : eta ≤ eps := min_le_left _ _
  have hetaD : eta ≤ delta / 8 := min_le_right _ _
  filter_upwards [C.exists_annulus_approximation
    (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) heta,
    self_mem_nhdsWithin] with rho hrho hpos
  change 0 < rho at hpos
  refine ⟨hpos, ?_⟩
  intro p hp
  obtain ⟨A, hA, hcover, hrad⟩ := hrho
  have hin (x : Metric.closedBall p (delta * rho)) :
      dist (x.val : UniformSpace.Completion M) q / rho ∈ Icc (1 / 2) (3 / 2) := by
    have hx : dist (x : M) p ≤ delta * rho := x.property
    have ht := abs_dist_sub_le (x.val : UniformSpace.Completion M)
      (p : UniformSpace.Completion M) q
    rw [hp, UniformSpace.Completion.dist_eq] at ht
    obtain ⟨hl, hu⟩ := abs_le.mp ht
    constructor
    · apply (le_div_iff₀ hpos).mpr
      nlinarith only [hl, hx, mul_pos (sub_pos.mpr hsmall) hpos]
    · apply (div_le_iff₀ hpos).mpr
      nlinarith only [hu, hx, mul_pos (sub_pos.mpr hsmall) hpos]
  let j (x : Metric.closedBall p (delta * rho)) :
      {x : M // dist (x : UniformSpace.Completion M) q / rho ∈ Icc (1 / 2) (3 / 2)} :=
    ⟨x, hin x⟩
  let F := A ∘ j
  let p0 : Metric.closedBall p (delta * rho) :=
    ⟨p, Metric.mem_closedBall_self (mul_pos hdelta hpos).le⟩
  refine ⟨F, fun x y => (hA (j x) (j y)).trans_le hetaE, ?_,
    fun x => (hrad (j x)).trans_le hetaE⟩
  intro z hz
  have hz' : dist z (A (j p0)) < delta / 2 := hz
  obtain ⟨x, hx⟩ := hcover z
  have hpair := (abs_lt.mp (hA x (j p0))).1
  have htri := dist_triangle (A x) z (A (j p0))
  rw [dist_comm (A x) z] at htri
  have hdist : dist (x : M) p / rho < delta := by
    change -eta < dist (A x) (A (j p0)) - dist (x : M) p / rho at hpair
    linarith only [hpair, htri, hx, hz', hetaD, hdelta]
  have hxb : (x : M) ∈ Metric.closedBall p (delta * rho) :=
    ((div_lt_iff₀ hpos).mp hdist).le
  refine ⟨⟨x, hxb⟩, ?_⟩
  have hj : j ⟨x, hxb⟩ = x := Subtype.ext rfl
  change dist z (A (j ⟨x, hxb⟩)) < eps
  rw [hj]
  exact hx.trans_le hetaE

end

variable {M X : Type*} [MetricSpace M] [MetricSpace X]
  {q : UniformSpace.Completion M} {d : ℝ}

theorem PuncturedConeApproximation.exists_local_isometry_of_rescaled_convergence
    (C : PuncturedConeApproximation q d)
    (p : X) (x : ℕ → M) (f : ℕ → X → M) (rho : ℕ → ℝ)
    (hrho : ∀ i, 0 < rho i) (hrho0 : Tendsto rho atTop (𝓝 0))
    (hbase : ∀ i, f i p = x i)
    {R lower B : ℝ} (hR : 0 < R) (hlower : 0 < lower)
    (hcompact : IsCompact (closedBall p R))
    (hcenter : ∀ᶠ i in atTop, dist (x i : UniformSpace.Completion M) q / rho i ∈ Icc lower B)
    (hcover : ∀ᶠ i in atTop, closedBall (x i) (R / 4 * rho i) ⊆ f i '' closedBall p R)
    (hdist : ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
      ∀ a ∈ closedBall p R, ∀ b ∈ closedBall p R,
        |dist (f i a) (f i b) / rho i - dist a b| < eps) :
    let _ := C.angles.metricSpace
    let _ : MetricSpace (ConeAnnulus (lower / 2) (B + lower)
      (UniformSpace.Completion (Quotient C.angles.setoid))) :=
      C.annulusMetricSpace (by positivity : 0 < lower / 2)
    ∃ r : ℝ, ∃ hr : 0 < r, r < R ∧
      ∃ F : closedBall p r → ConeAnnulus (lower / 2) (B + lower)
        (UniformSpace.Completion (Quotient C.angles.setoid)),
        Isometry F ∧
        ((F ⟨p, mem_closedBall_self hr.le⟩).1 : ℝ) ∈ Icc (3 * lower / 4) (B + lower / 4) ∧
        ball (F ⟨p, mem_closedBall_self hr.le⟩) (r / 16) ⊆ range F := by
  let _ := C.angles.metricSpace
  let _ : CompactSpace (UniformSpace.Completion (Quotient C.angles.setoid)) := C.compact_directions
  let _ : MetricSpace (ConeAnnulus (lower / 2) (B + lower)
    (UniformSpace.Completion (Quotient C.angles.setoid))) :=
    C.annulusMetricSpace (by positivity : 0 < lower / 2)
  dsimp only
  let Y := ConeAnnulus (lower / 2) (B + lower) (UniformSpace.Completion (Quotient C.angles.setoid))
  let r := min (R / 8) (lower / 8)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrR : r ≤ R / 8 := min_le_left _ _
  have hr8 : r ≤ lower / 8 := min_le_right _ _
  have hsmall : r < R := by linarith
  let K := closedBall p r
  have hK : IsCompact K := hcompact.of_isClosed_subset isClosed_closedBall
    (_root_.Metric.closedBall_subset_closedBall hsmall.le)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let p0 : K := ⟨p, mem_closedBall_self hr.le⟩
  have hKR : K ⊆ closedBall p R := _root_.Metric.closedBall_subset_closedBall hsmall.le
  have hpR : p ∈ closedBall p R := mem_closedBall_self hR.le
  have hwithin : Tendsto rho atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hrho0, Eventually.of_forall hrho⟩
  have hB : lower ≤ B := by
    obtain ⟨i, hi⟩ := hcenter.exists
    exact hi.1.trans hi.2
  have happrox (eps : ℝ) (heps : 0 < eps) (hepsr : eps ≤ r / 100) :
      ∃ A : K → Y,
        (∀ a b, |dist (A a) (A b) - dist a b| < 2 * eps) ∧
        (∀ z ∈ ball (A p0) (r / 16), ∃ a, dist z (A a) < eps) ∧
        ((A p0).1 : ℝ) ∈ Icc (3 * lower / 4) (B + lower / 4) := by
    obtain ⟨i, ⟨hci, hcovi⟩, hdi, A, hA, hAcov, hArad⟩ :=
      ((hcenter.and hcover).and ((hdist eps heps).and
        (hwithin (C.exists_annulus_approximation (by positivity : 0 < lower / 2)
          (by linarith : lower / 2 ≤ B + lower) heps)))).exists
    have hin (a : K) : dist (f i a : UniformSpace.Completion M) q / rho i ∈ Icc (lower / 2) (B + lower) := by
      have hpair := (abs_lt.mp (hdi a (hKR a.property) p hpR)).2
      rw [hbase] at hpair
      have ha : dist (a : X) p ≤ r := a.property
      have hrad := div_le_div_of_nonneg_right
        (abs_dist_sub_le (f i a : UniformSpace.Completion M) (x i : UniformSpace.Completion M) q)
        (hrho i).le
      have hrad' : |dist (f i a : UniformSpace.Completion M) q / rho i -
          dist (x i : UniformSpace.Completion M) q / rho i| ≤ dist (f i a) (x i) / rho i := by
        simpa only [← sub_div, abs_div, abs_of_pos (hrho i), UniformSpace.Completion.dist_eq] using hrad
      have habs := abs_le.mp hrad'
      exact ⟨by linarith only [hpair, ha, habs.1, hci.1, hepsr, hr8, hlower],
        by linarith only [hpair, ha, habs.2, hci.2, hepsr, hr8, hlower]⟩
    let j : K → {a : M // dist (a : UniformSpace.Completion M) q / rho i ∈ Icc (lower / 2) (B + lower)} :=
      fun a => ⟨f i a, hin a⟩
    let F := A ∘ j
    refine ⟨F, ?_, ?_, ?_⟩
    · intro a b
      have h1 := abs_lt.mp (hA (j a) (j b))
      have h2 := abs_lt.mp (hdi a (hKR a.property) b (hKR b.property))
      change |dist (A (j a)) (A (j b)) - dist (a : X) (b : X)| < 2 * eps
      exact abs_lt.mpr ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩
    · intro z hz
      obtain ⟨y, hy⟩ := hAcov z
      have hz' : dist z (A (j p0)) < r / 16 := hz
      have hpair := (abs_lt.mp (hA y (j p0))).1
      change -eps < dist (A y) (A (j p0)) - dist (y : M) (f i p) / rho i at hpair
      rw [hbase] at hpair
      have htri := dist_triangle (A y) z (A (j p0))
      rw [dist_comm (A y) z] at htri
      have hnear : dist (y : M) (x i) / rho i < r / 8 := by
        linarith only [hpair, htri, hy, hz', hepsr, hr]
      have hyball : (y : M) ∈ closedBall (x i) (R / 4 * rho i) :=
        ((div_lt_iff₀ (hrho i)).mp (hnear.trans_le (by linarith))).le
      obtain ⟨a, ha, hay⟩ := hcovi hyball
      have hpair' := (abs_lt.mp (hdi a ha p hpR)).1
      rw [hay, hbase] at hpair'
      have har : a ∈ K := by
        change dist a p ≤ r
        linarith only [hpair', hnear, hepsr, hr]
      refine ⟨⟨a, har⟩, ?_⟩
      have hj : j ⟨a, har⟩ = y := Subtype.ext hay
      change dist z (A (j ⟨a, har⟩)) < eps
      rw [hj]
      exact hy
    · change ((A (j p0)).1 : ℝ) ∈ Icc (3 * lower / 4) (B + lower / 4)
      have hrad := abs_lt.mp (hArad (j p0))
      change -eps < ((A (j p0)).1 : ℝ) - dist (f i p : UniformSpace.Completion M) q / rho i ∧
        ((A (j p0)).1 : ℝ) - dist (f i p : UniformSpace.Completion M) q / rho i < eps at hrad
      rw [hbase] at hrad
      exact ⟨by linarith only [hrad.1, hci.1, hepsr, hr8, hlower],
        by linarith only [hrad.2, hci.2, hepsr, hr8, hlower]⟩
  let eps := fun n : ℕ => min (1 / ((n : ℝ) + 1)) (r / 100)
  have heps (n : ℕ) : 0 < eps n := lt_min (by positivity) (by positivity)
  have hepsr (n : ℕ) : eps n ≤ r / 100 := min_le_right _ _
  have heps0 : Tendsto eps atTop (𝓝 0) :=
    squeeze_zero (fun n => (heps n).le) (fun n => min_le_left _ _)
      tendsto_one_div_add_atTop_nhds_zero_nat
  choose A hA hcoverA hcenterA using fun n => happrox (eps n) (heps n) (hepsr n)
  obtain ⟨F, hF, hcluster, hcoverF⟩ := Metric.exists_isometry_mapClusterPt_of_compact_approximation
    A (by simpa using heps0.const_mul 2)
    (Eventually.of_forall fun n a b => (hA n a b).le) p0 (r / 16)
    (Eventually.of_forall fun n z hz => by
      obtain ⟨a, ha⟩ := hcoverA n z hz
      exact ⟨a, ha.le.trans (by linarith only [heps n])⟩)
  have hclosed : IsClosed {F : K → Y | ((F p0).1 : ℝ) ∈ Icc (3 * lower / 4) (B + lower / 4)} :=
    isClosed_Icc.preimage (continuous_subtype_val.comp (continuous_fst.comp (continuous_apply p0)))
  exact ⟨r, hr, hsmall, F, hF,
    hclosed.mem_of_mapClusterPt hcluster (Eventually.of_forall hcenterA), hcoverF⟩

private theorem exists_cone_coordinates_of_local_isometry
    (C : PuncturedConeApproximation q d) (p : X) {r lower B : ℝ} (hr : 0 < r) (hlower : 0 < lower) :
    let _ := C.angles.metricSpace
    let _ : MetricSpace (ConeAnnulus (lower / 2) (B + lower)
      (UniformSpace.Completion (Quotient C.angles.setoid))) :=
      C.annulusMetricSpace (by positivity : 0 < lower / 2)
    ∀ F : closedBall p r → ConeAnnulus (lower / 2) (B + lower)
      (UniformSpace.Completion (Quotient C.angles.setoid)),
      Isometry F →
      ((F ⟨p, mem_closedBall_self hr.le⟩).1 : ℝ) ∈ Icc (3 * lower / 4) (B + lower / 4) →
      ball (F ⟨p, mem_closedBall_self hr.le⟩) (r / 16) ⊆ range F →
      ∃ e : OpenPartialHomeomorph X (ℝ × UniformSpace.Completion (Quotient C.angles.setoid)),
        p ∈ e.source ∧ (∀ z ∈ e.target, 0 < z.1) ∧
        ∀ a ∈ e.source, ∀ b ∈ e.source, dist a b = Metric.coneDistance (e a) (e b) := by
  let _ := C.angles.metricSpace
  let _ : MetricSpace (ConeAnnulus (lower / 2) (B + lower)
    (UniformSpace.Completion (Quotient C.angles.setoid))) :=
    C.annulusMetricSpace (by positivity : 0 < lower / 2)
  dsimp only
  intro F hF hcenter hcover
  let Y := UniformSpace.Completion (Quotient C.angles.setoid)
  let A := ConeAnnulus (lower / 2) (B + lower) Y
  let p0 : closedBall p r := ⟨p, mem_closedBall_self hr.le⟩
  let delta := min (r / 32) (lower / 16)
  have hd : 0 < delta := lt_min (by positivity) (by positivity)
  have hdr : delta < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hd16 : delta < r / 16 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdsmall : delta ≤ lower / 16 := min_le_right _ _
  let U : TopologicalSpace.Opens X := ⟨ball p delta, isOpen_ball⟩
  have hp : p ∈ U := mem_ball_self hd
  let j : U → closedBall p r := fun a => ⟨a, a.property.le.trans hdr.le⟩
  have hj : Isometry j := Isometry.of_dist_eq fun _ _ => rfl
  let G := F ∘ j
  have hG : Isometry G := hF.comp hj
  have hGp (a : U) : dist (G a) (F p0) = dist (a : X) p := hF.dist_eq (j a) p0
  have hGrange : range G = ball (F p0) delta := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      change dist (G a) (F p0) < delta
      rw [hGp]
      exact a.property
    · intro hz
      obtain ⟨a, ha⟩ := hcover ((_root_.Metric.ball_subset_ball hd16.le) hz)
      have haU : (a : X) ∈ U := by
        change dist a p0 < delta
        rw [← hF.dist_eq a p0, ha]
        exact hz
      refine ⟨⟨a, haU⟩, ?_⟩
      change F (j ⟨a, haU⟩) = z
      have hja : j ⟨a, haU⟩ = a := Subtype.ext rfl
      rw [hja]
      exact ha
  let J : A → ℝ × Y := fun z => ((z.1 : ℝ), z.2)
  have hJ : Topology.IsEmbedding J := Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id
  have hinterior (z : A) (hz : z ∈ ball (F p0) delta) : (J z).1 ∈ Ioo (lower / 2) (B + lower) := by
    have hrad := Metric.abs_radius_sub_le_coneDistance
      (x := J z) (y := J (F p0))
      (show 0 ≤ (J z).1 from le_trans (by positivity) z.1.property.1)
      (show 0 ≤ (J (F p0)).1 from le_trans (by positivity) (F p0).1.property.1)
    change |(z.1 : ℝ) - ((F p0).1 : ℝ)| ≤ dist z (F p0) at hrad
    have hz' : dist z (F p0) < delta := hz
    have hh := abs_le.mp hrad
    exact ⟨by linarith only [hh.1, hz', hdsmall, hcenter.1, hlower],
      by linarith only [hh.2, hz', hdsmall, hcenter.2, hlower]⟩
  have hopen : IsOpen (J '' ball (F p0) delta) := by
    obtain ⟨V, hV, hpre⟩ := (hJ.isInducing.isOpen_iff (s := ball (F p0) delta)).mp isOpen_ball
    have heq : J '' ball (F p0) delta = V ∩ (Ioo (lower / 2) (B + lower) ×ˢ univ) := by
      ext z
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨show J a ∈ V from (show a ∈ J ⁻¹' V by rwa [hpre]), hinterior a ha, mem_univ _⟩
      · rintro ⟨hzV, hzrad, _⟩
        let a : A := (⟨z.1, hzrad.1.le, hzrad.2.le⟩, z.2)
        have ha : a ∈ ball (F p0) delta := by
          rw [← hpre]
          exact hzV
        exact ⟨a, ha, rfl⟩
    rw [heq]
    exact hV.inter (isOpen_Ioo.prod isOpen_univ)
  let H := J ∘ G
  have hH : Topology.IsOpenEmbedding H := by
    refine ⟨hJ.comp hG.isEmbedding, ?_⟩
    change IsOpen (range (J ∘ G))
    rw [range_comp, hGrange]
    exact hopen
  let _ : Nonempty U := ⟨⟨p, hp⟩⟩
  let inc := U.openPartialHomeomorphSubtypeCoe ⟨⟨p, hp⟩⟩
  let E := hH.toOpenPartialHomeomorph H
  let e := inc.symm.trans E
  have hsource : e.source = (U : Set X) := by
    simp [e, inc, E]
  have hinv (a : X) (ha : a ∈ (U : Set X)) : ((inc.symm a : U) : X) = a :=
    inc.right_inv (by simpa only [inc, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target] using ha)
  have heval (a : X) : e a = J (G (inc.symm a)) := rfl
  refine ⟨e, by rwa [hsource], ?_, ?_⟩
  · intro z hz
    rw [← e.right_inv hz, heval]
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < lower / 2) (G (inc.symm (e.symm z))).1.property.1
  · intro a ha b hb
    rw [heval, heval]
    change dist a b = dist (G (inc.symm a)) (G (inc.symm b))
    rw [hG.dist_eq]
    change dist a b = dist ((inc.symm a : U) : X) ((inc.symm b : U) : X)
    rw [hinv a (hsource ▸ ha), hinv b (hsource ▸ hb)]

theorem PuncturedConeApproximation.exists_cone_coordinates_of_rescaled_convergence
    (C : PuncturedConeApproximation q d)
    (p : X) (x : ℕ → M) (f : ℕ → X → M) (rho : ℕ → ℝ)
    (hrho : ∀ i, 0 < rho i) (hrho0 : Tendsto rho atTop (𝓝 0))
    (hbase : ∀ i, f i p = x i)
    {R lower B : ℝ} (hR : 0 < R) (hlower : 0 < lower)
    (hcompact : IsCompact (closedBall p R))
    (hcenter : ∀ᶠ i in atTop, dist (x i : UniformSpace.Completion M) q / rho i ∈ Icc lower B)
    (hcover : ∀ᶠ i in atTop, closedBall (x i) (R / 4 * rho i) ⊆ f i '' closedBall p R)
    (hdist : ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
      ∀ a ∈ closedBall p R, ∀ b ∈ closedBall p R,
        |dist (f i a) (f i b) / rho i - dist a b| < eps) :
    let _ := C.angles.metricSpace
    ∃ e : OpenPartialHomeomorph X (ℝ × UniformSpace.Completion (Quotient C.angles.setoid)),
      p ∈ e.source ∧ (∀ z ∈ e.target, 0 < z.1) ∧
      ∀ a ∈ e.source, ∀ b ∈ e.source, dist a b = Metric.coneDistance (e a) (e b) := by
  let _ := C.angles.metricSpace
  dsimp only
  let _ : MetricSpace (ConeAnnulus (lower / 2) (B + lower)
    (UniformSpace.Completion (Quotient C.angles.setoid))) :=
    C.annulusMetricSpace (by positivity : 0 < lower / 2)
  obtain ⟨r, hr, _, F, hF, hcenterF, hcoverF⟩ :=
    C.exists_local_isometry_of_rescaled_convergence p x f rho hrho hrho0 hbase
      hR hlower hcompact hcenter hcover hdist
  exact exists_cone_coordinates_of_local_isometry C p hr hlower F hF hcenterF hcoverF

end DifferentialGeometry.Toponogov
