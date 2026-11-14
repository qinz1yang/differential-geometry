module

public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ManifoldFundamentalClass
public import DifferentialGeometry.Topology.ThreeManifold.LocalOrientationGenerator
public import DifferentialGeometry.Topology.ThreeManifold.LocalOrientationRealization

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Bundle Manifold Set
open scoped Simplicial Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

variable (X : Type u) [TopologicalSpace X]
variable {X} {Y : Type u} [TopologicalSpace Y]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M]
    [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M]
variable {o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M} {x : M}

variable [hT2 : T2Space M] [hCompact : CompactSpace M]
include hT2 hCompact

theorem exists_unique_fundamentalClass (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) :
    ∃! z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x := by
  let uliftChart := (Homeomorph.ulift (X := DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace)).symm.toOpenPartialHomeomorph
  let : ChartedSpace (ULift.{u} DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace) M :=
    { atlas := (fun e : OpenPartialHomeomorph M DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace => e.trans uliftChart) ''
        atlas DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M
      chartAt := fun x => (chartAt DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace x).trans uliftChart
      mem_chart_source := fun x => by
        rw [OpenPartialHomeomorph.trans_source]
        exact ⟨mem_chart_source DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace x, trivial⟩
      chart_mem_atlas := fun x => ⟨chartAt DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace x, chart_mem_atlas DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace x, rfl⟩ }
  exact DifferentialGeometry.Topology.exists_unique_absolute_class_of_locally_realized_family
    (E := ULift.{u} DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace) 3
    (by rw [(ULift.moduleEquiv (R := ℝ) (M := DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace)).finrank_eq]; simp)
    (DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o) (localOrientationClass_locally_realized o)

def fundamentalClass (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3 :=
  Classical.choose (exists_unique_fundamentalClass o)

theorem fundamentalClass_local (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (x : M) :
    DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 (fundamentalClass o) = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x :=
  (Classical.choose_spec (exists_unique_fundamentalClass o)).1 x

variable [hConnected : ConnectedSpace M]
include hConnected

theorem fundamentalClass_generator (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) :
    Function.Bijective (fun z : ℤ => z • fundamentalClass o) := by
  let uliftChart := (Homeomorph.ulift (X := DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace)).symm.toOpenPartialHomeomorph
  let : ChartedSpace (ULift.{u} DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace) M :=
    { atlas := (fun e : OpenPartialHomeomorph M DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace => e.trans uliftChart) ''
        atlas DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M
      chartAt := fun x => (chartAt DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace x).trans uliftChart
      mem_chart_source := fun x => by
        rw [OpenPartialHomeomorph.trans_source]
        exact ⟨mem_chart_source DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace x, trivial⟩
      chart_mem_atlas := fun x => ⟨chartAt DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace x, chart_mem_atlas DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace x, rfl⟩ }
  obtain ⟨a, _, hu, ha, _⟩ :=
    DifferentialGeometry.Topology.exists_unique_absolute_generator_of_locally_realized_family
      (E := ULift.{u} DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace) 3
      (by rw [(ULift.moduleEquiv (R := ℝ) (M := DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace)).finrank_eq]; simp)
      (DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o) (localOrientationClass_generator o)
      (localOrientationClass_locally_realized o)
  rw [hu (fundamentalClass o) (fundamentalClass_local o)]
  exact ha

omit hT2 hCompact hConnected in
theorem exists_unique_fundamentalClass_of_exists (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M)
    (h : ∃ z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x)
    (hinj : ∃ x : M, Function.Injective (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3)) :
    ∃! z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z, hz, ?_⟩
  intro z' hz'
  obtain ⟨x, hx⟩ := hinj
  exact hx (by rw [hz, hz'])

omit hConnected in
theorem fundamentalClass_generator_of (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (x : M)
    (hlocal : Function.Bijective (fun z : ℤ => z • DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x))
    (hinj : Function.Injective (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3)) :
    Function.Bijective (fun z : ℤ => z • fundamentalClass o) := by
  let A : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3 →ₗ[ℤ] DifferentialGeometry.RicciFlow.Surgery.Topology.LocalIntegralHomology M x 3 :=
    (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3).hom
  have hA : ∀ z : ℤ, A (z • fundamentalClass o) = z • DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x := by
    intro z
    rw [map_zsmul, fundamentalClass_local]
  constructor
  · intro a b hab
    apply hlocal.injective
    have h := congrArg A hab
    rwa [hA, hA] at h
  · intro w
    obtain ⟨z, hz⟩ := hlocal.surjective (A w)
    exact ⟨z, hinj (hA z ▸ hz)⟩

def fundamentalClassEquiv (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) :
    ℤ ≃ₗ[ℤ] DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3 :=
  (AddEquiv.ofBijective
    ({ toFun := fun z : ℤ => z • fundamentalClass o
       map_zero' := zero_zsmul (fundamentalClass o)
       map_add' := fun z w => add_zsmul (fundamentalClass o) z w } :
      ℤ →+ DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3)
    (fundamentalClass_generator o)).toIntLinearEquiv

@[simp] theorem fundamentalClassEquiv_one (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) :
    fundamentalClassEquiv o 1 = fundamentalClass o := by
  change (1 : ℤ) • fundamentalClass o = fundamentalClass o
  exact one_smul ℤ (fundamentalClass o)

variable {N : Type u} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace N]
    [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]

def orientedDegree (oM : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (oN : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection N)
    (f : C(M, N)) : ℤ :=
  Classical.choose ((fundamentalClass_generator oN).surjective
    (DifferentialGeometry.RicciFlow.Surgery.Topology.integralHomologyMap 3 f (fundamentalClass oM)))

omit hConnected in
theorem orientedDegree_spec (oM : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (oN : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection N)
    (f : C(M, N)) :
    DifferentialGeometry.RicciFlow.Surgery.Topology.integralHomologyMap 3 f (fundamentalClass oM) =
      orientedDegree oM oN f • fundamentalClass oN :=
  (Classical.choose_spec ((fundamentalClass_generator oN).surjective
    (DifferentialGeometry.RicciFlow.Surgery.Topology.integralHomologyMap 3 f (fundamentalClass oM)))).symm

omit hConnected in
theorem orientedDegree_eq_iff (oM : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (oN : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection N)
    (f : C(M, N)) (d : ℤ) :
    orientedDegree oM oN f = d ↔
      DifferentialGeometry.RicciFlow.Surgery.Topology.integralHomologyMap 3 f (fundamentalClass oM) = d • fundamentalClass oN := by
  rw [orientedDegree_spec]
  exact (fundamentalClass_generator oN).injective.eq_iff.symm

end DifferentialGeometry.Topology.ThreeManifold
