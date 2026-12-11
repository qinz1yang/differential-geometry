module

public import DifferentialGeometry.Topology.ThreeManifold.LocalClassRealizationLocality
public import DifferentialGeometry.Topology.ThreeManifold.FundamentalClassMinimalHypotheses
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

section FundamentalClassReduction

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold


universe u

def PuncturedThreeManifoldTopHomologyVanishing
    (M : Type u) [TopologicalSpace M]
    (x₀ : M) : Prop :=
  (Subsingleton (Topology.IntegralHomology ({x₀}ᶜ : Set M) 2) ∧
    Subsingleton (Topology.IntegralHomology ({x₀}ᶜ : Set M) 3)) ∧
    ∀ x : M, Subsingleton (Topology.IntegralHomology ({x}ᶜ : Set M) 3)

theorem exists_unique_fundamentalClass_of_puncturedVanishing_of_localClassTransport
    (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [ConnectedSpace M]
    (x₀ : M) (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M)
    (hvan : PuncturedThreeManifoldTopHomologyVanishing M x₀)
    (htransport : localClassTransport o) :
    ∃! z : Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o x := by
  obtain ⟨⟨h₂, h₃⟩, htop⟩ := hvan
  exact exists_unique_fundamentalClass_of_surjective_and_injective o
    (localClassRealizationLocallyConstant_of_localClassTransport o htransport) x₀
    (Topology.absoluteToRelative_surjective_of_subsingleton_punctured x₀ h₂)
    (DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative_compl_singleton_injective_of_subsingleton x₀ h₃)

def ClosedThreeManifoldFundamentalClassFrontier : Prop :=
  (∀ (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] (x₀ : M), PuncturedThreeManifoldTopHomologyVanishing M x₀) ∧
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M), localClassTransport o

end DifferentialGeometry.Topology.ThreeManifold

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``DifferentialGeometry.Topology.ThreeManifold.PuncturedThreeManifoldTopHomologyVanishing,
      ``DifferentialGeometry.Topology.ThreeManifold.exists_unique_fundamentalClass_of_puncturedVanishing_of_localClassTransport,
      ``DifferentialGeometry.Topology.ThreeManifold.ClosedThreeManifoldFundamentalClassFrontier] do
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => allowed.contains a) do
      throwError "unexpected axioms for {n}: {axs}"

end

end FundamentalClassReduction

section OrientedDegreeGenerator

noncomputable section

open Bundle Manifold CategoryTheory AlgebraicTopology Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology.Manifold.Background

universe u

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

def orientedDegreeWith (zM : Topology.IntegralHomology M 3) (zN : Topology.IntegralHomology N 3)
    (hgenN : Function.Bijective (fun k : ℤ => k • zN)) (f : C(M, N)) : ℤ :=
  Classical.choose (hgenN.surjective (Topology.integralHomologyMap 3 f zM))

theorem orientedDegreeWith_spec (zM : Topology.IntegralHomology M 3) (zN : Topology.IntegralHomology N 3)
    (hgenN : Function.Bijective (fun k : ℤ => k • zN)) (f : C(M, N)) :
    Topology.integralHomologyMap 3 f zM = orientedDegreeWith zM zN hgenN f • zN :=
  (Classical.choose_spec (hgenN.surjective (Topology.integralHomologyMap 3 f zM))).symm

theorem orientedDegreeWith_eq_iff (zM : Topology.IntegralHomology M 3) (zN : Topology.IntegralHomology N 3)
    (hgenN : Function.Bijective (fun k : ℤ => k • zN)) (f : C(M, N)) (d : ℤ) :
    orientedDegreeWith zM zN hgenN f = d ↔
      Topology.integralHomologyMap 3 f zM = d • zN := by
  rw [orientedDegreeWith_spec]
  exact hgenN.injective.eq_iff.symm

section Charted

variable [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
  [IsManifold ThreeModel ∞ M] [IsManifold ThreeModel ∞ N]

def IsFundamentalClass (o : TangentOrientationSection M) (z : Topology.IntegralHomology M 3) : Prop :=
  ∀ x : M, absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x

omit [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M] in
theorem orientedDegreeWith_eq_iff_forall_localOrientationClass
    (zM : Topology.IntegralHomology M 3) (zN : Topology.IntegralHomology N 3)
    (hgenN : Function.Bijective (fun k : ℤ => k • zN)) (f : C(M, N)) (d : ℤ)
    (oN : TangentOrientationSection N) (hzN : IsFundamentalClass oN zN) (y : N)
    (hinj : Function.Injective (absoluteToRelative N ({y}ᶜ) 3)) :
    orientedDegreeWith zM zN hgenN f = d ↔
      ∀ q : N, absoluteToRelative N ({q}ᶜ) 3 (Topology.integralHomologyMap 3 f zM) =
        d • localOrientationClass oN q := by
  rw [orientedDegreeWith_eq_iff]
  constructor
  · intro h q
    rw [h, map_zsmul, hzN q]
  · intro h
    apply hinj
    rw [map_zsmul, hzN y, h y]

def OrientedDegreeRelation (oM : TangentOrientationSection M)
    (oN : TangentOrientationSection N) (f : C(M, N)) (d : ℤ) : Prop :=
  ∃ zM : Topology.IntegralHomology M 3, ∃ zN : Topology.IntegralHomology N 3,
    IsFundamentalClass oM zM ∧ IsFundamentalClass oN zN ∧
      Function.Bijective (fun k : ℤ => k • zN) ∧
        Topology.integralHomologyMap 3 f zM = d • zN

theorem exists_orientedDegreeWith_eq_iff_orientedDegreeRelation
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (f : C(M, N)) (d : ℤ) :
    (∃ (zM : Topology.IntegralHomology M 3) (zN : Topology.IntegralHomology N 3)
      (hgenN : Function.Bijective (fun k : ℤ => k • zN)),
        IsFundamentalClass oM zM ∧ IsFundamentalClass oN zN ∧
          orientedDegreeWith zM zN hgenN f = d) ↔
      OrientedDegreeRelation oM oN f d := by
  constructor
  · rintro ⟨zM, zN, hgenN, hzM, hzN, h⟩
    exact ⟨zM, zN, hzM, hzN, hgenN, (orientedDegreeWith_eq_iff zM zN hgenN f d).mp h⟩
  · rintro ⟨zM', zN', hzM', hzN', hgenN', h⟩
    exact ⟨zM', zN', hgenN', hzM', hzN', (orientedDegreeWith_eq_iff zM' zN' hgenN' f d).mpr h⟩

end Charted

end DifferentialGeometry.Topology.ThreeManifold

end

end OrientedDegreeGenerator
