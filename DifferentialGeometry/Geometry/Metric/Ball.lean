module

public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
public import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
public import DifferentialGeometry.Topology.ThreeManifold.CapCore

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff ENNReal Bundle
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian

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

section CompactBall

variable {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_ball_eq_univ_of_compact (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M)
    [CompactSpace M] [PreconnectedSpace M] (x : M) :
    ∃ R : ℝ, 0 < R ∧ (Set.univ : Set M) ⊆ riemannianBallOf g x R := by
  have : Nonempty M := ⟨x⟩
  let : Bundle.RiemannianBundle (fun y : M => TangentSpace Topology.Manifold.ThreeSpaceModel y) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace
      (fun y : M => TangentSpace Topology.Manifold.ThreeSpaceModel y) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  have hfin : ∀ y : M, Manifold.riemannianEDist Topology.Manifold.ThreeSpaceModel x y ≠ ⊤ := by
    intro y
    change riemannianEDistOf (I := Topology.Manifold.ThreeSpaceModel) g x y ≠ ⊤
    exact riemannianEDistOf_ne_top (I := Topology.Manifold.ThreeSpaceModel) g x y
  have hcontOn := continuousOn_riemannianEDist_toReal_on_finite
    (I := Topology.Manifold.ThreeSpaceModel) g x
  have hfinite_set : {q : M |
      Manifold.riemannianEDist Topology.Manifold.ThreeSpaceModel x q ≠ (⊤ : ℝ≥0∞)} = Set.univ := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact hfin q
  have hcont : Continuous (fun y : M =>
      (Manifold.riemannianEDist Topology.Manifold.ThreeSpaceModel x y).toReal) :=
    continuousOn_univ.mp (by simpa only [hfinite_set] using hcontOn)
  obtain ⟨y₀, _, hmax⟩ :=
    isCompact_univ.exists_isMaxOn (Set.univ_nonempty) hcont.continuousOn
  refine ⟨max ((Manifold.riemannianEDist Topology.Manifold.ThreeSpaceModel x y₀).toReal) 1 + 1,
    by positivity, fun y hy => ?_⟩
  change Manifold.riemannianEDist Topology.Manifold.ThreeSpaceModel x y <
    ENNReal.ofReal (max ((Manifold.riemannianEDist Topology.Manifold.ThreeSpaceModel x y₀).toReal) 1 + 1)
  apply (ENNReal.lt_ofReal_iff_toReal_lt (hfin y)).mpr
  have hle : (Manifold.riemannianEDist Topology.Manifold.ThreeSpaceModel x y).toReal ≤
      max ((Manifold.riemannianEDist Topology.Manifold.ThreeSpaceModel x y₀).toReal) 1 :=
    (hmax trivial).trans (le_max_left _ _)
  exact hle.trans_lt (lt_add_one _)

end CompactBall

end DifferentialGeometry.Geometry.Metric
