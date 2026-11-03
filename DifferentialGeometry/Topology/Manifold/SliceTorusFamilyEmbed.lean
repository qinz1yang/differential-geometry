module

public import DifferentialGeometry.Topology.Manifold.ImmersionDifferential
public import DifferentialGeometry.Topology.Manifold.OpenEmbedding
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold TopologicalSpace DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

theorem exists_openEmbChart (U : Opens M) (hU : Nonempty U) (f : M → N)
    (hf : IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x)) :
    ∃ φ : PartialDiffeomorph (𝓡 3) (𝓡 3) M N ∞,
      φ.source = (U : Set M) ∧ (∀ x ∈ U, φ x = f x) ∧ φ.target = f '' (U : Set M) := by
  obtain ⟨Q', hQng, hQns, hQimm⟩ := hf.isImmersion
  have himm : ∀ x : U, Injective (mfderiv (𝓡 3) (𝓡 3) (fun x : U => f x) x) := fun x =>
    DifferentialGeometry.Topology.Manifold.injective_mfderiv_of_isImmersionAt
      (𝓡 3) (𝓡 3) _ x ⟨Q', hQng, hQns, hQimm x⟩
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
      _ hf.contMDiff himm (by simp)
  have hinjOn : Set.InjOn (fun x : U => f x) univ := fun x _ y _ h => hf.isEmbedding.injective h
  obtain ⟨d, hd, hdt, hdf⟩ :=
    DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
      (I := 𝓡 3) (J := 𝓡 3) (f := fun x : U => f x) (U := univ)
      (hloc.isLocalDiffeomorphOn univ) isOpen_univ ⟨Classical.choice hU, trivial⟩ hinjOn
  let e := (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := 𝓡 3) U hU).symm
  let Φ := e.trans d
  have he_source : (e.source : Set M) = (U : Set M) := by
    simp [e, DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal]
  have hsource : (Φ.source : Set M) = (U : Set M) := by
    change ((e.trans d).source : Set M) = (U : Set M)
    rw [PartialDiffeomorph.trans_source, he_source, hd]
    simp
  have hval : ∀ x ∈ (U : Set M), Φ x = f x := by
    intro x hx
    have he_apply : e x = ⟨x, hx⟩ := by
      change (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := 𝓡 3)
        U hU).symm x = ⟨x, hx⟩
      apply Subtype.ext
      exact (U.openPartialHomeomorphSubtypeCoe hU).right_inv (by simpa using hx)
    have hΦ : Φ x = d (e x) := rfl
    rw [hΦ]
    have hdx : d (e x) = f (e x) := congrFun hdf (e x)
    rw [hdx, he_apply]
  have htarget : (Φ.target : Set N) = f '' (U : Set M) := by
    rw [← Φ.toPartialEquiv.image_source_eq_target, hsource]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hval x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hval x hx⟩
  exact ⟨Φ, hsource, hval, htarget⟩

end DifferentialGeometry.RicciFlow.LongTime
