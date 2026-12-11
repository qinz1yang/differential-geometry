module

public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import DifferentialGeometry.Topology.ThreeManifold.LocalOrientation
public import DifferentialGeometry.Topology.ThreeManifold.Homology.FundamentalClassDegree

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]



theorem eq_of_injective {o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M} {z z' : Topology.IntegralHomology M 3}
    (hz : DifferentialGeometry.Topology.ThreeManifold.IsFundamentalClass o z) (hz' : DifferentialGeometry.Topology.ThreeManifold.IsFundamentalClass o z') (x : M)
    (hinj : Function.Injective (DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3)) : z = z' :=
  hinj (by rw [hz x, hz' x])

theorem eq_of_subsingleton {o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M} {z z' : Topology.IntegralHomology M 3}
    (hz : DifferentialGeometry.Topology.ThreeManifold.IsFundamentalClass o z) (hz' : DifferentialGeometry.Topology.ThreeManifold.IsFundamentalClass o z') (x : M)
    (hsub : Subsingleton (Topology.IntegralHomology ({x}ᶜ : Set M) 3)) : z = z' :=
  eq_of_injective hz hz' x
    (DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative_compl_singleton_injective_of_subsingleton x hsub)

theorem eq_choose_of_injective {o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M}
    (h : ∃ z : Topology.IntegralHomology M 3, DifferentialGeometry.Topology.ThreeManifold.IsFundamentalClass o z) (x : M)
    (hinj : Function.Injective (DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3))
    {z' : Topology.IntegralHomology M 3} (hz' : DifferentialGeometry.Topology.ThreeManifold.IsFundamentalClass o z') :
    Classical.choose h = z' :=
  eq_of_injective (Classical.choose_spec h) hz' x hinj

theorem existsUnique_iff_exists_and_unique (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) :
    (∃! z : Topology.IntegralHomology M 3, DifferentialGeometry.Topology.ThreeManifold.IsFundamentalClass o z) ↔
      (∃ z : Topology.IntegralHomology M 3, DifferentialGeometry.Topology.ThreeManifold.IsFundamentalClass o z) ∧
        ∀ z z' : Topology.IntegralHomology M 3,
          DifferentialGeometry.Topology.ThreeManifold.IsFundamentalClass o z → DifferentialGeometry.Topology.ThreeManifold.IsFundamentalClass o z' → z = z' :=
  ⟨fun h => ⟨h.exists, fun _ _ hz hz' => h.unique hz hz'⟩,
    fun h => existsUnique_of_exists_of_unique h.1 h.2⟩



end DifferentialGeometry.Topology.ThreeManifold

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``DifferentialGeometry.Topology.ThreeManifold.IsFundamentalClass,
      ``DifferentialGeometry.Topology.ThreeManifold.eq_of_injective,
      ``DifferentialGeometry.Topology.ThreeManifold.eq_of_subsingleton,
      ``DifferentialGeometry.Topology.ThreeManifold.eq_choose_of_injective,
      ``DifferentialGeometry.Topology.ThreeManifold.existsUnique_iff_exists_and_unique] do
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => allowed.contains a) do
      throwError "unexpected axioms for {n}: {axs}"
