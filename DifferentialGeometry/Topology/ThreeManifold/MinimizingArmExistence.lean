module

public import DifferentialGeometry.Geometry.Geodesic.MinimizingArm
public import DifferentialGeometry.Geometry.Metric.ConnectedComponentDistance

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_minimizingArm_of_edist_ne_top (g : SmoothRiemannianMetric ThreeSpaceModel M)
    (hg : RiemannianMetricComplete g) {x y : M} (hxy : x ≠ y)
    (hfin : riemannianEDistOf g x y ≠ ⊤) :
    ∃ a : Topology.ThreeManifold.MinimizingArm g x, a.length = metricDistance g x y ∧ a.point a.length = y := by
  let C := connectedComponentOpen (I := ThreeSpaceModel) x
  have hyC : y ∈ (C : Set M) := by
    apply Geometry.Metric.edistOf_ball_subset_connCompOpen g x
      ((riemannianEDistOf g x y).toReal + 1)
    change riemannianEDistOf g x y < ENNReal.ofReal _
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hfin,
      _root_.ENNReal.ofReal_one]
    exact ENNReal.lt_add_right hfin one_ne_zero
  let _ : ConnectedSpace C := connectedComponentOpen_connectedSpace (I := ThreeSpaceModel) x
  let _ : SigmaCompactSpace C := (isClosed_connectedComponent (x := x)).sigmaCompactSpace
  have hC := Geometry.Metric.riemannianMetricComplete_restrictOpen_connCompOpen g x hg
  let xC : C := ⟨x, mem_connectedComponent⟩
  let yC : C := ⟨y, hyC⟩
  have hne : xC ≠ yC := fun h => hxy (congrArg Subtype.val h)
  obtain ⟨a, hlen, hend⟩ := exists_minimizingArm_of_complete (g.restrictOpen C) hC xC yC hne
  have hdist : ∀ p q : C, metricDistance (g.restrictOpen C) p q = metricDistance g p q := by
    intro p q
    unfold metricDistance
    rw [Geometry.Metric.edistOf_restrictOpen_connCompOpen]
  refine ⟨{ length := a.length
            length_pos := a.length_pos
            point := fun s => (a.point s : M)
            start := by rw [a.start]
            minimizing := fun s hs t ht => by rw [← hdist]; exact a.minimizing s hs t ht },
    ?_, ?_⟩
  · change a.length = _
    rw [hlen, hdist]
  · change ((a.point a.length : C) : M) = y
    rw [hend]

end DifferentialGeometry.Topology.ThreeManifold
