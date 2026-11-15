module

public import DifferentialGeometry.Topology.ThreeManifold.TransverseGeometry

@[expose] public section

noncomputable section
open Bundle Manifold Set
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M]

theorem MinimizingArm.edistOf_eq {g : SmoothRiemannianMetric ThreeSpaceModel M} {x : M}
    (a : MinimizingArm g x) {y z : ℝ} (hy : y ∈ Icc (0 : ℝ) a.length)
    (hz : z ∈ Icc (0 : ℝ) a.length) :
    riemannianEDistOf g (a.point y) (a.point z) = ENNReal.ofReal |y - z| := by
  have hd : (riemannianEDistOf g (a.point y) (a.point z)).toReal = |y - z| :=
    a.minimizing y hy z hz
  rcases eq_or_ne (riemannianEDistOf g (a.point y) (a.point z)) ⊤ with htop | hne
  · exfalso
    rw [htop, ENNReal.toReal_top] at hd
    have hyz : y = z := by
      have h := abs_eq_zero.mp hd.symm
      linarith
    rw [hyz, riemannianEDistOf_self] at htop
    exact (by simp : (0 : ℝ≥0∞) ≠ ⊤) htop
  · exact (ENNReal.ofReal_toReal hne).symm.trans (congrArg ENNReal.ofReal hd)

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
protected theorem MinimizingArm.continuousOn_point [T2Space M] {g : SmoothRiemannianMetric ThreeSpaceModel M} {x : M}
    (a : MinimizingArm g x) : ContinuousOn a.point (Icc 0 a.length) := by
  let : RiemannianBundle (TangentSpace ThreeSpaceModel : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ThreeSpace (TangentSpace ThreeSpaceModel : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) ThreeSpaceModel
  let : RegularSpace M := inferInstance
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric ThreeSpaceModel M
  have hlip : LipschitzOnWith 1 a.point (Icc 0 a.length) := by
    intro y hy z hz
    rw [IsRiemannianManifold.out (I := ThreeSpaceModel) (a.point y) (a.point z), ENNReal.coe_one,
      one_mul, edist_dist, Real.dist_eq]
    exact le_of_eq (DifferentialGeometry.Topology.ThreeManifold.MinimizingArm.edistOf_eq a hy hz)
  exact hlip.continuousOn

end DifferentialGeometry.Topology.ThreeManifold
