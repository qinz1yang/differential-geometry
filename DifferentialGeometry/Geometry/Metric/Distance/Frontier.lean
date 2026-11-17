module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import DifferentialGeometry.Topology.Connected.Frontier

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped ContDiff ENNReal Manifold

local notation "ThreeSpace" => EuclideanSpace ℝ (Fin 3)
local notation "ThreeModel" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

namespace DifferentialGeometry.Geometry.Metric

open Bundle

universe uE uH u

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem exists_pos_riemannianEDist_of_compact_subset_interior
    (g : SmoothRiemannianMetric I M) (K₀ K : Set M)
    (hK₀ : IsCompact K₀) (hinside : K₀ ⊆ interior K) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K₀, ∀ y ∈ frontier K,
      ENNReal.ofReal r ≤ riemannianEDistOf g x y := by
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let _ : RegularSpace M := inferInstance
  let _ : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  have hdis : Disjoint K₀ (frontier K) :=
    Set.disjoint_left.mpr fun x hx hy => hy.2 (hinside hx)
  obtain ⟨r, hr, hsep⟩ := Metric.exists_pos_forall_lt_edist hK₀ isClosed_frontier hdis
  refine ⟨r, by exact_mod_cast hr, ?_⟩
  intro x hx y hy
  change ENNReal.ofReal (r : ℝ) ≤ edist x y
  simpa only [ENNReal.ofReal_coe_nnreal] using (hsep x hx y hy).le

end DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry

open Bundle Set

variable {N : Type*} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold ThreeModel ∞ N]

theorem edist_sep (g : SmoothRiemannianMetric ThreeModel N) {C : Set N} {y p : N}
    (hy : y ∉ closure C) (hp : p ∈ interior C) {r : ℝ≥0∞}
    (hr : riemannianEDistOf g y p < r) :
    ∃ a ∈ frontier C, riemannianEDistOf g y a + riemannianEDistOf g a p < r := by
  let _ : Bundle.RiemannianBundle (TangentSpace ThreeModel : N → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨c, hc0, hc1, hcs, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt (I := ThreeModel) hr
  have hpre : IsPreconnected (c '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ hcs.continuousOn
  obtain ⟨-, ⟨τ, hτ, rfl⟩, hτf⟩ := DifferentialGeometry.Topology.preconnected_meets_frontier hpre
    ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ (by rw [hc1]; exact hp)
    (by rw [hc0]; exact hy)
  refine ⟨c τ, hτf, ?_⟩
  have h1 : riemannianEDistOf g y (c τ) ≤ Manifold.pathELength ThreeModel c 0 τ :=
    Manifold.riemannianEDist_le_pathELength (hcs.mono (Icc_subset_Icc le_rfl hτ.2)) hc0 rfl hτ.1
  have h2 : riemannianEDistOf g (c τ) p ≤ Manifold.pathELength ThreeModel c τ 1 :=
    Manifold.riemannianEDist_le_pathELength (hcs.mono (Icc_subset_Icc hτ.1 le_rfl)) rfl hc1 hτ.2
  calc riemannianEDistOf g y (c τ) + riemannianEDistOf g (c τ) p
      ≤ Manifold.pathELength ThreeModel c 0 τ + Manifold.pathELength ThreeModel c τ 1 := add_le_add h1 h2
    _ = Manifold.pathELength ThreeModel c 0 1 := Manifold.pathELength_add hτ.1 hτ.2
    _ < r := hlen

end DifferentialGeometry.Geometry

end
