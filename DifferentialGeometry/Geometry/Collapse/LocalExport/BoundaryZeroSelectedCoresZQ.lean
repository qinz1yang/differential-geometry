import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceZeroDomains
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SelectedCoreOfCompactModel74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SelectedCoreOfSublevel74

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM)

theorem nonempty_selectedCore74_zeroSublevel (k : S.ZeroIdx) {a : ℝ}
    (ha : a ∈ Icc (1 / 5 : ℝ) 2) :
    Nonempty (SelectedSmoothCore74.{0, 0} {q : W.pieceInterior ⊤ | S.zeroRadial k q ≤ a}) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  rcases S.family.zero_sublevel_types k.1 ((Set.Finite.mem_toFinset _).mp k.2) a ha with
    h | h | h | h | h
  · exact nonempty_selectedCore74_ofCompactModel h
  · exact nonempty_selectedCore74_ofPointSoul h
  · exact nonempty_selectedCore74_ofCircleSoul h
  · exact nonempty_selectedCore74_ofProjectiveSoul h
  · exact nonempty_selectedCore74_ofKleinSoul h

theorem nonempty_selectedCore74_zero (k : S.ZeroIdx) :
    Nonempty
      (SelectedSmoothCore74.{0, 0} {q : W.pieceInterior ⊤ | S.zeroRadial k q ≤ 2 / 5}) :=
  S.nonempty_selectedCore74_zeroSublevel k ⟨by norm_num, by norm_num⟩

def zeroSelectedCores (k : S.ZeroIdx) :
    SelectedSmoothCore74.{0, 0} {q : W.pieceInterior ⊤ | S.zeroRadial k q ≤ 2 / 5} :=
  (S.nonempty_selectedCore74_zero k).some

theorem nonempty_zeroSelectedCores :
    Nonempty (∀ k : S.ZeroIdx,
      SelectedSmoothCore74.{0, 0} {q : W.pieceInterior ⊤ | S.zeroRadial k q ≤ 2 / 5}) :=
  ⟨S.zeroSelectedCores⟩

end BoundarySupply

end DifferentialGeometry.Geometry.Collapse
