module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import DifferentialGeometry.Topology.MetricSpace.FirstExit

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace DifferentialGeometry.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
private theorem exists_path_length_bound
    [RiemannianBundle (TangentSpace I : M → Type _)]
    (x y : M) (hfin : riemannianEDist I x y ≠ ⊤)
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ γ : ℝ → M, ContinuousOn γ (Icc (0 : ℝ) 1) ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        riemannianEDist I x (γ t) + riemannianEDist I y (γ t) ≤ riemannianEDist I x y + ε := by
  have hlt : riemannianEDist I x y < riemannianEDist I x y + ε :=
    ENNReal.lt_add_right hfin (ENNReal.coe_ne_zero.mpr hε.ne')
  obtain ⟨γ, hγ0, hγ1, hγsmooth, hlen⟩ := exists_lt_of_riemannianEDist_lt hlt
  refine ⟨γ, hγsmooth.continuousOn, hγ0, hγ1, ?_⟩
  intro t ht
  have hpre : riemannianEDist I x (γ t) ≤ pathELength I γ 0 t :=
    riemannianEDist_le_pathELength (hγsmooth.mono (Icc_subset_Icc le_rfl ht.2))
      hγ0 rfl ht.1
  have hsuf : riemannianEDist I (γ t) y ≤ pathELength I γ t 1 :=
    riemannianEDist_le_pathELength (hγsmooth.mono (Icc_subset_Icc ht.1 le_rfl))
      rfl hγ1 ht.2
  calc
    riemannianEDist I x (γ t) + riemannianEDist I y (γ t) =
        riemannianEDist I x (γ t) + riemannianEDist I (γ t) y := by
      rw [Manifold.riemannianEDist_comm]
      exact congrArg (fun z => riemannianEDist I (γ t) x + z)
        Manifold.riemannianEDist_comm
    _ ≤ pathELength I γ 0 t + pathELength I γ t 1 := add_le_add hpre hsuf
    _ = pathELength I γ 0 1 := pathELength_add ht.1 ht.2
    _ ≤ riemannianEDist I x y + ε := hlen.le

theorem riemannianEDistOf_ball_subset_of_le_frontier_distance
    (g : SmoothRiemannianMetric I M) {A : Set M} {p : M}
    (hp : p ∈ interior A) {r : ℝ≥0∞}
    (hfront : ∀ q ∈ frontier A, r ≤ riemannianEDistOf g p q) :
    {y | riemannianEDistOf g p y < r} ⊆ interior A := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : EDist M := ⟨fun x y => riemannianEDist I y x⟩
  change Metric.eball p r ⊆ interior A
  refine Metric.eball_subset_interior_of_le_frontier_edist_of_path_length ?_ hp ?_
  · intro x y hfin ε hε
    exact exists_path_length_bound x y hfin ε hε
  · intro q hq
    exact hfront q hq

theorem riemannianEDistOf_closedBall_subset_of_le_frontier_distance [RegularSpace M]
    (g : SmoothRiemannianMetric I M) {A : Set M} (hA : IsClosed A) {p : M}
    (hp : p ∈ interior A) {r : ℝ≥0∞} (hr : r ≠ ⊤)
    (hfront : ∀ q ∈ frontier A, r ≤ riemannianEDistOf g p q) :
    {y | riemannianEDistOf g p y ≤ r} ⊆ A := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EDist M := ⟨fun x y => riemannianEDist I y x⟩
  change Metric.closedEBall p r ⊆ A
  have hbasis : ∀ y : M, (𝓝 y).HasBasis (fun ε : ℝ≥0∞ => 0 < ε) (Metric.eball y) := by
    intro y
    rw [Filter.hasBasis_iff]
    intro s
    constructor
    · intro hs
      obtain ⟨c, hc, hcs⟩ := setOfPred_riemannianEDist_lt_subset_nhds I hs
      refine ⟨c, by exact_mod_cast hc, ?_⟩
      intro x hx
      exact hcs (by
        change riemannianEDist I y x < c
        exact hx)
    · rintro ⟨c, hc, hcs⟩
      refine Filter.mem_of_superset (eventually_riemannianEDist_lt I y hc) ?_
      intro x hx
      exact hcs hx
  refine Metric.closedEBall_subset_of_le_frontier_edist_of_path_length hbasis ?_ hA hp hr ?_
  · intro x y hfin ε hε
    exact exists_path_length_bound x y hfin ε hε
  · intro q hq
    exact hfront q hq

end DifferentialGeometry.Geometry.Metric
