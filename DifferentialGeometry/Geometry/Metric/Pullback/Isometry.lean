module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Metric.Pullback.Local
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
public import DifferentialGeometry.Topology.ThreeManifold.CapCore

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function Manifold DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.RicciFlow.Surgery.Topology (ThreeSpace)
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

universe u

variable {M N : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold ThreeSpaceModel ∞ N] [T2Space N]

theorem exists_isometric_inverse_of_injective (g : SmoothRiemannianMetric ThreeSpaceModel M)
    {f : N → M} (hf : IsLocalDiffeomorph ThreeSpaceModel ThreeSpaceModel ∞ f) (hinj : Injective f)
    (w : N) :
    ∃ e : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel M N ∞, e.source = range f ∧
      (∀ y, e (f y) = y) ∧
      ∀ z ∈ e.source, ∀ v u : TangentSpace ThreeSpaceModel z,
        (localPullMetric g f hf).inner (e z) (mfderiv ThreeSpaceModel ThreeSpaceModel e z v)
          (mfderiv ThreeSpaceModel ThreeSpaceModel e z u) = g.inner z v u := by
  obtain ⟨d, hs, ht, hd⟩ := IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
    (hf.isLocalDiffeomorphOn univ) isOpen_univ ⟨w, trivial⟩ hinj.injOn
  have hd' : (d : N → M) = f := hd
  have hsrc : ∀ y : N, y ∈ d.source := fun y => by
    rw [hs]
    exact mem_univ y
  refine ⟨d.symm, ?_, fun y => ?_, ?_⟩
  · change d.toPartialEquiv.target = range f
    rw [ht, image_univ]
  · have h := d.left_inv' (hsrc y)
    rw [← hd']
    exact h
  intro z hz v u
  have hz' : z ∈ d.target := hz
  have hloc : (⇑d ∘ ⇑d.symm) =ᶠ[𝓝 z] id :=
    Filter.eventuallyEq_of_mem (d.open_target.mem_nhds hz') fun q hq => d.right_inv' hq
  have hcomp := mfderiv_comp z (d.mdifferentiableAt (by decide) (hsrc (d.symm z)))
    (d.symm.mdifferentiableAt (by decide) hz)
  rw [hloc.mfderiv_eq, mfderiv_id] at hcomp
  have hinv : ∀ a : TangentSpace ThreeSpaceModel z,
      mfderiv ThreeSpaceModel ThreeSpaceModel d (d.symm z)
        (mfderiv ThreeSpaceModel ThreeSpaceModel d.symm z a) = a := fun a =>
    (DFunLike.congr_fun hcomp a).symm
  have hval : d (d.symm z) = z := d.right_inv' hz'
  rw [localPullMetric_inner]
  rw [← hd'] at hf ⊢
  rw [hinv v, hinv u]
  generalize d (d.symm z) = q at hval ⊢
  subst hval
  rfl

end DifferentialGeometry.Geometry
