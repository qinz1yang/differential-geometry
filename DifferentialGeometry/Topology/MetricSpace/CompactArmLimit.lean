module

public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import DifferentialGeometry.Topology.MetricSpace.GeodesicCompactness

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Set BoundedContinuousFunction
open scoped Topology NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

variable {X : Type*} [MetricSpace X]

theorem exists_uniform_limit_of_compact_metric_segments
    {K : Set X} (hK : IsCompact K) {length : ℕ → ℝ} {r : ℝ}
    (hlength : ∀ n, 0 ≤ length n) (hlengthT : Tendsto length atTop (𝓝 r))
    (c : ℕ → Icc (0 : ℝ) 1 → X)
    (hmem : ∀ n s, c n s ∈ K)
    (hdist : ∀ n s t, dist (c n s) (c n t) = length n * dist s t)
    {p q : X}
    (hp : Tendsto (fun n => c n ⟨0, by norm_num⟩) atTop (𝓝 p))
    (hq : Tendsto (fun n => c n ⟨1, by norm_num⟩) atTop (𝓝 q)) :
    ∃ (f : Icc (0 : ℝ) 1 → X) (phi : ℕ → ℕ),
      StrictMono phi ∧ Continuous f ∧ TendstoUniformly (fun n => c (phi n)) f atTop ∧
      f ⟨0, by norm_num⟩ = p ∧ f ⟨1, by norm_num⟩ = q ∧
      (∀ s, f s ∈ K) ∧ ∀ s t, dist (f s) (f t) = r * dist s t :=
  DifferentialGeometry.Topology.exists_uniform_limit_of_compact_lipschitz_segments
    hK hlength hlengthT c hmem hdist hp hq

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
