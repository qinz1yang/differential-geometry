import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

set_option autoImplicit false
noncomputable section
open Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private theorem riemannianEDistOf_eq_on_inner_ball
    (g g' : SmoothRiemannianMetric I M) {p : M} {R r : ℝ} {U : Set M}
    (hr : 0 < r) (hR : 3 * r ≤ R)
    (hKU : riemannianClosedBallOf g p R ⊆ U)
    (heq : ∀ z ∈ U, g'.inner z = g.inner z)
    (hle : ∀ z (v : TangentSpace I z), g.inner z v v ≤ g'.inner z v v)
    {x y : M} (hx : x ∈ riemannianBallOf g p r) (hy : y ∈ riemannianBallOf g p r) :
    riemannianEDistOf g' x y = riemannianEDistOf g x y := by
  have hxp : riemannianEDistOf g p x < ENNReal.ofReal r := hx
  have hyp : riemannianEDistOf g p y < ENNReal.ofReal r := hy
  have hxy : riemannianEDistOf g x y < ENNReal.ofReal (2 * r) := by
    calc
      _ ≤ riemannianEDistOf g x p + riemannianEDistOf g p y :=
        riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal r + ENNReal.ofReal r :=
        ENNReal.add_lt_add (by rwa [riemannianEDistOf_comm]) hyp
      _ = ENNReal.ofReal (2 * r) := by rw [← ENNReal.ofReal_add hr.le hr.le]; congr 1; ring
  have hbuffer : {z : M | riemannianEDistOf g x z ≤ ENNReal.ofReal (2 * r)} ⊆ U := by
    intro z hz
    apply hKU
    change riemannianEDistOf g p z ≤ ENNReal.ofReal R
    calc
      _ ≤ riemannianEDistOf g p x + riemannianEDistOf g x z :=
        riemannianEDistOf_triangle _ _ _ _
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal (2 * r) := add_le_add hxp.le hz
      _ = ENNReal.ofReal (3 * r) := by rw [← ENNReal.ofReal_add hr.le (by positivity : (0 : ℝ) ≤ 2 * r)]; congr 1; ring
      _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal hR
  exact riemannianEDistOf_eq_of_eqOn_ball g g' hbuffer heq hle hxy

theorem exists_complete_metric_extension_of_riemannianClosedBall
    (g : SmoothRiemannianMetric I M) (p : M) {R : ℝ}
    (hK : IsCompact (riemannianClosedBallOf g p R)) :
    ∃ (g' : SmoothRiemannianMetric I M) (U : Set M),
      RiemannianMetricComplete g' ∧ IsOpen U ∧
      riemannianClosedBallOf g p R ⊆ U ∧
      (∀ z ∈ U, g'.inner z = g.inner z) ∧
      (∀ z (v : TangentSpace I z), g.inner z v v ≤ g'.inner z v v) ∧
      (∀ y ∈ riemannianBallOf g p R, riemannianEDistOf g' p y = riemannianEDistOf g p y) ∧
      (∀ r : ℝ, r ≤ R → riemannianBallOf g' p r = riemannianBallOf g p r) ∧
      (∀ r : ℝ, 0 ≤ r → r < R →
        riemannianClosedBallOf g' p r = riemannianClosedBallOf g p r) ∧
      ∀ r : ℝ, 0 < r → 3 * r ≤ R →
        ∀ x ∈ riemannianBallOf g p r, ∀ y ∈ riemannianBallOf g p r,
          riemannianEDistOf g' x y = riemannianEDistOf g x y := by
  obtain ⟨g', U, hcomplete, hU, hKU, heq, hle⟩ :=
    exists_riemannianMetricComplete_eqOn_of_isCompact g hK
  have hd : ∀ y ∈ riemannianBallOf g p R,
      riemannianEDistOf g' p y = riemannianEDistOf g p y :=
    fun y hy => riemannianEDistOf_eq_of_eqOn_ball g g' hKU heq hle hy
  have hmono (y : M) : riemannianEDistOf g p y ≤ riemannianEDistOf g' p y :=
    edistOf_mono g g' hle p y
  refine ⟨g', U, hcomplete, hU, hKU, heq, hle, hd, ?_, ?_, ?_⟩
  · intro r hr
    ext y
    constructor
    · intro hy
      exact (hmono y).trans_lt hy
    · intro hy
      have hyR : y ∈ riemannianBallOf g p R :=
        lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal hr)
      change riemannianEDistOf g' p y < ENNReal.ofReal r
      rw [hd y hyR]
      exact hy
  · intro r hr hrR
    ext y
    constructor
    · intro hy
      exact (hmono y).trans hy
    · intro hy
      have hyR : y ∈ riemannianBallOf g p R :=
        lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff (hr.trans_lt hrR)).mpr hrR)
      change riemannianEDistOf g' p y ≤ ENNReal.ofReal r
      rw [hd y hyR]
      exact hy
  · intro r hr hR x hx y hy
    exact riemannianEDistOf_eq_on_inner_ball g g' hr hR hKU heq hle hx hy

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]

theorem exists_riemannianMetricComplete_eqOn_ball
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y) (p : M) :
    ∃ (g' : SmoothRiemannianMetric I M) (r : ℝ) (U : Set M),
      0 < r ∧ RiemannianMetricComplete g' ∧ IsOpen U ∧
      Metric.closedBall p (4 * r) ⊆ U ∧
      (∀ z ∈ U, g'.inner z = g.inner z) ∧
      (∀ z (v : TangentSpace I z), g.inner z v v ≤ g'.inner z v v) ∧
      ∀ x ∈ Metric.ball p r, ∀ y ∈ Metric.ball p r,
        riemannianEDistOf g' x y = ENNReal.ofReal (dist x y) := by
  obtain ⟨R, hR, hK, -⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
      (I := I) g p (Filter.univ_mem)
  obtain ⟨g', U, hcomplete, hU, hKU, heq, hle, -, -, -, hdist⟩ :=
    exists_complete_metric_extension_of_riemannianClosedBall (I := I) g p hK
  let r := R / 8
  have hr : 0 < r := by positivity
  have hrR : 3 * r ≤ R := by
    dsimp only [r]
    linarith only [hR]
  have hKU' : Metric.closedBall p (4 * r) ⊆ U := by
    intro z hz
    apply hKU
    change riemannianEDistOf g p z ≤ ENNReal.ofReal R
    calc
      riemannianEDistOf g p z = edist p z := (hmetric p z).symm
      _ = ENNReal.ofReal (dist p z) := edist_dist p z
      _ = ENNReal.ofReal (dist z p) := by rw [dist_comm]
      _ ≤ ENNReal.ofReal R := by
        apply ENNReal.ofReal_le_ofReal
        have hd : dist z p ≤ 4 * r := hz
        dsimp only [r] at hd
        linarith only [hd, hR]
  refine ⟨g', r, U, hr, hcomplete, hU, hKU', heq, hle, ?_⟩
  intro x hx y hy
  have hxr : riemannianEDistOf g p x < ENNReal.ofReal r := by
    rw [← hmetric p x, edist_dist, dist_comm p x]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by simpa [Metric.mem_ball] using hx)
  have hyr : riemannianEDistOf g p y < ENNReal.ofReal r := by
    rw [← hmetric p y, edist_dist, dist_comm p y]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by simpa [Metric.mem_ball] using hy)
  calc
    riemannianEDistOf g' x y = riemannianEDistOf g x y :=
      hdist r hr hrR x hxr y hyr
    _ = edist x y := (hmetric x y).symm
    _ = ENNReal.ofReal (dist x y) := edist_dist x y

end DifferentialGeometry.Geometry
