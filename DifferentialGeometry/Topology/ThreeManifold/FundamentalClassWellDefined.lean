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

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M]
    [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M]

def fundamentalClassRealization (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3) : Prop :=
  ∀ x : M, DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x

namespace FundamentalClassRealization

theorem eq_of_injective {o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M} {z z' : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3}
    (hz : fundamentalClassRealization o z) (hz' : fundamentalClassRealization o z') (x : M)
    (hinj : Function.Injective (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3)) : z = z' :=
  hinj (by rw [hz x, hz' x])

theorem eq_of_subsingleton {o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M} {z z' : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3}
    (hz : fundamentalClassRealization o z) (hz' : fundamentalClassRealization o z') (x : M)
    (hsub : Subsingleton (DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology ({x}ᶜ : Set M) 3)) : z = z' :=
  eq_of_injective hz hz' x
    (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_compl_singleton_injective_of_subsingleton x hsub)

theorem eq_choose_of_injective {o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M}
    (h : ∃ z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, fundamentalClassRealization o z) (x : M)
    (hinj : Function.Injective (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3))
    {z' : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3} (hz' : fundamentalClassRealization o z') :
    Classical.choose h = z' :=
  eq_of_injective (Classical.choose_spec h) hz' x hinj

theorem existsUnique_iff_exists_and_unique (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) :
    (∃! z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, fundamentalClassRealization o z) ↔
      (∃ z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, fundamentalClassRealization o z) ∧
        ∀ z z' : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3,
          fundamentalClassRealization o z → fundamentalClassRealization o z' → z = z' :=
  ⟨fun h => ⟨h.exists, fun _ _ hz hz' => h.unique hz hz'⟩,
    fun h => existsUnique_of_exists_of_unique h.1 h.2⟩

end FundamentalClassRealization

end DifferentialGeometry.Topology.ThreeManifold

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``DifferentialGeometry.Topology.ThreeManifold.fundamentalClassRealization,
      ``DifferentialGeometry.Topology.ThreeManifold.FundamentalClassRealization.eq_of_injective,
      ``DifferentialGeometry.Topology.ThreeManifold.FundamentalClassRealization.eq_of_subsingleton,
      ``DifferentialGeometry.Topology.ThreeManifold.FundamentalClassRealization.eq_choose_of_injective,
      ``DifferentialGeometry.Topology.ThreeManifold.FundamentalClassRealization.existsUnique_iff_exists_and_unique] do
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => allowed.contains a) do
      throwError "unexpected axioms for {n}: {axs}"
