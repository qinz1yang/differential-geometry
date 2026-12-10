module

public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
public import DifferentialGeometry.Geometry.Metric.Distance.Closure
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
public import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff ENNReal Bundle
open Bundle
open DifferentialGeometry
open DifferentialGeometry.Geometry.Comparison.Distance

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem mem_riemannianBallOf_self (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ} (hr : 0 < r) :
    p ∈ riemannianBallOf g p r := by
  change riemannianEDistOf g p p < ENNReal.ofReal r
  rw [riemannianEDistOf_self]
  exact ENNReal.ofReal_pos.mpr hr

end DifferentialGeometry

namespace DifferentialGeometry.Geometry

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_ball_eq_univ_of_compact_metric
    {N : Type*} [MetricSpace N]
    [CompactSpace N] [Nonempty N]
    (n : N) (T : ℝ) :
    ∃ R : ℝ, T < R ∧ 0 < R ∧ (∀ ρ : ℝ, 1 / 5 ≤ ρ → {y | dist n y / R ≤ ρ} = Set.univ) ∧
      ∀ ρ : ℝ, 1 / 5 ≤ ρ → Metric.ball n (ρ * R) = Set.univ := by
  have hcont : Continuous (fun y : N => dist n y) := continuous_const.dist continuous_id
  obtain ⟨D, -, hD⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty) hcont.continuousOn
  have hmax : ∀ y : N, dist n y ≤ dist n D := fun y => hD (Set.mem_univ y)
  have hD0 : 0 ≤ dist n D := dist_nonneg
  refine ⟨max (max T 0) (5 * dist n D) + 1, ?_, ?_, ?_, ?_⟩
  · have hT : T ≤ max T 0 := le_max_left _ _
    have hM : max T 0 ≤ max (max T 0) (5 * dist n D) := le_max_left _ _
    linarith
  · positivity
  · intro ρ hρ
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hy := hmax y
    have hR : 0 < max (max T 0) (5 * dist n D) + 1 := by positivity
    have h5 : 5 * dist n D < max (max T 0) (5 * dist n D) + 1 := by
      have := le_max_right (max T 0) (5 * dist n D)
      linarith
    have hDR : dist n D / (max (max T 0) (5 * dist n D) + 1) < 1 / 5 := by
      rw [div_lt_iff₀ hR]
      nlinarith
    have h1 : dist n y / (max (max T 0) (5 * dist n D) + 1) ≤ 1 / 5 :=
      (div_le_div_of_nonneg_right hy hR.le).trans hDR.le
    exact h1.trans hρ
  · intro ρ hρ
    ext y
    simp only [Metric.mem_ball, Set.mem_univ, iff_true]
    have hy := hmax y
    have hR : 0 < max (max T 0) (5 * dist n D) + 1 := by positivity
    have h5 : 5 * dist n D < max (max T 0) (5 * dist n D) + 1 := by
      have := le_max_right (max T 0) (5 * dist n D)
      linarith
    have hDlt : dist n D < (1 / 5) * (max (max T 0) (5 * dist n D) + 1) := by nlinarith
    have hlt : dist n y < (1 / 5) * (max (max T 0) (5 * dist n D) + 1) := hy.trans_lt hDlt
    simpa only [dist_comm] using hlt.trans_le (mul_le_mul_of_nonneg_right hρ hR.le)


end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_lt_radius_of_mem_riemannianBall (g : SmoothRiemannianMetric I M) (c z : M)
    {ρ : ℝ} (hz : z ∈ riemannianBallOf g c ρ) :
    ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' < ρ ∧ z ∈ riemannianBallOf g c ρ' := by
  obtain ⟨ρ', hρ'0, hzρ', hρ'ρ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hz
  have hpos : 0 < ENNReal.ofReal ρ' := lt_of_le_of_lt zero_le hzρ'
  have hρ'pos : 0 < ρ' := ENNReal.ofReal_pos.mp hpos
  have hρpos : 0 < ρ := ENNReal.ofReal_pos.mp (hpos.trans hρ'ρ)
  exact ⟨ρ', hρ'pos, (ENNReal.ofReal_lt_ofReal_iff hρpos).mp hρ'ρ, hzρ'⟩

section CompactClosedBall

variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [CompactSpace M]

theorem riemannianClosedBallOf_subset_closure_riemannianBallOf
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ} (hr : 0 < r) :
    riemannianClosedBallOf g p r ⊆ closure (riemannianBallOf g p r) := by
  rw [DifferentialGeometry.closure_riemannianBallOf g
    (RiemannianMetricComplete.of_compact g) p hr]

end CompactClosedBall

section CompactScaledBall

variable [FiniteDimensional ℝ E] [T2Space M]

theorem isCompact_riemannianClosedBallOf_and_subset_interior_scaledClosedBall_of_mem_scaledBall (g : SmoothRiemannianMetric I M)
    {Q R r : ℝ} (hQ : 0 < Q) (hR : 0 < R) (hr : 0 < r) {x z : M}
    (hK : IsCompact (riemannianClosedBallOf (scaleMetric Q hQ g) x (R + r)))
    (hz : riemannianEDistOf (scaleMetric Q hQ g) x z < ENNReal.ofReal R) :
    IsCompact (riemannianClosedBallOf g z (r / Real.sqrt Q)) ∧
      riemannianBallOf g z (r / Real.sqrt Q) ⊆
        interior (riemannianClosedBallOf (scaleMetric Q hQ g) x (R + r)) := by
  have heq : riemannianClosedBallOf (scaleMetric Q hQ g) z r =
      riemannianClosedBallOf g z (r / Real.sqrt Q) := by
    conv_lhs => rw [show r = Real.sqrt Q * (r / Real.sqrt Q) by field_simp]
    exact riemannianClosedBallOf_scaleMetric Q hQ g z _
  have hsub : riemannianClosedBallOf g z (r / Real.sqrt Q) ⊆
      riemannianBallOf (scaleMetric Q hQ g) x (R + r) := by
    intro y hy
    have hy' : riemannianEDistOf (scaleMetric Q hQ g) z y ≤ ENNReal.ofReal r := by
      change y ∈ riemannianClosedBallOf (scaleMetric Q hQ g) z r
      rwa [heq]
    change riemannianEDistOf (scaleMetric Q hQ g) x y < _
    calc
      _ ≤ riemannianEDistOf (scaleMetric Q hQ g) x z +
          riemannianEDistOf (scaleMetric Q hQ g) z y := riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal R + ENNReal.ofReal r :=
        ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy') hz hy'
      _ = ENNReal.ofReal (R + r) := (ENNReal.ofReal_add hR.le hr.le).symm
  refine ⟨hK.of_isClosed_subset (isClosed_riemannianClosedBallOf g z _) ?_, ?_⟩
  · intro y hy
    exact (show riemannianEDistOf (scaleMetric Q hQ g) x y < ENNReal.ofReal (R + r) from hsub hy).le
  · intro y hy
    exact riemannianBallOf_subset_interior_riemannianClosedBallOf _ _ _ (hsub (show riemannianEDistOf g z y ≤ ENNReal.ofReal (r / Real.sqrt Q) from le_of_lt hy))

end CompactScaledBall

section CompactBall

variable {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_ball_eq_univ_of_compact (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    [CompactSpace M] [PreconnectedSpace M] (x : M) :
    ∃ R : ℝ, 0 < R ∧ (Set.univ : Set M) ⊆ riemannianBallOf g x R := by
  have : Nonempty M := ⟨x⟩
  let : Bundle.RiemannianBundle (fun y : M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace
      (fun y : M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  have hfin : ∀ y : M, Manifold.riemannianEDist DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x y ≠ ⊤ := by
    intro y
    change riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x y ≠ ⊤
    exact riemannianEDistOf_ne_top (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x y
  have hcontOn := continuousOn_riemannianEDist_toReal_on_finite
    (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x
  have hfinite_set : {q : M |
      Manifold.riemannianEDist DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x q ≠ (⊤ : ℝ≥0∞)} = Set.univ := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact hfin q
  have hcont : Continuous (fun y : M =>
      (Manifold.riemannianEDist DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x y).toReal) :=
    continuousOn_univ.mp (by simpa only [hfinite_set] using hcontOn)
  obtain ⟨y₀, _, hmax⟩ :=
    isCompact_univ.exists_isMaxOn (Set.univ_nonempty) hcont.continuousOn
  refine ⟨max ((Manifold.riemannianEDist DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x y₀).toReal) 1 + 1,
    by positivity, fun y hy => ?_⟩
  change Manifold.riemannianEDist DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x y <
    ENNReal.ofReal (max ((Manifold.riemannianEDist DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x y₀).toReal) 1 + 1)
  apply (ENNReal.lt_ofReal_iff_toReal_lt (hfin y)).mpr
  have hle : (Manifold.riemannianEDist DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x y).toReal ≤
      max ((Manifold.riemannianEDist DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x y₀).toReal) 1 :=
    (hmax trivial).trans (le_max_left _ _)
  exact hle.trans_lt (lt_add_one _)

end CompactBall


theorem closedBall_one_subset_of_ball_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M)
    (b : M) (W : TopologicalSpace.Opens M) (k : ℕ)
    (hW : (W : Set M) = riemannianBallOf g b ((k + 3 : ℕ) : ℝ)) (z : M)
    (hz : z ∈ riemannianClosedBallOf g b ((k + 1 : ℕ) : ℝ)) :
    riemannianClosedBallOf g z 1 ⊆ W := by
  intro w hw
  rw [hW]
  have hz' : riemannianEDistOf g b z ≤ ENNReal.ofReal ((k + 1 : ℕ) : ℝ) := hz
  have hw' : riemannianEDistOf g z w ≤ ENNReal.ofReal 1 := hw
  change riemannianEDistOf g b w < ENNReal.ofReal ((k + 3 : ℕ) : ℝ)
  calc riemannianEDistOf g b w ≤ riemannianEDistOf g b z + riemannianEDistOf g z w :=
        riemannianEDistOf_triangle _ _ _ _
    _ ≤ ENNReal.ofReal ((k + 1 : ℕ) : ℝ) + ENNReal.ofReal 1 := add_le_add hz' hw'
    _ = ENNReal.ofReal (((k + 1 : ℕ) : ℝ) + 1) :=
        (ENNReal.ofReal_add (by positivity) (by norm_num)).symm
    _ < ENNReal.ofReal ((k + 3 : ℕ) : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by push_cast; linarith)

end DifferentialGeometry.Geometry.Metric
