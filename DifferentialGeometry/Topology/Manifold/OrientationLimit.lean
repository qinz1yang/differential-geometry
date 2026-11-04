module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Maps
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Subsequence
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.Manifold.OrientationExhaustion
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_subsequence_preserves_tangentOrientation
    {X : PointedRiemannianSeq.{u, 0, 0} ThreeModel}
    {P : PointedRiemannianManifold.{u, 0, 0} ThreeModel} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps X P f)
    (hconn : ∀ i, IsPreconnected (F.partialDiffeomorph i).source)
    (o : ∀ i, TangentOrientationSection (X.obj i).M) :
    ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ O : TangentOrientationSection P.M,
      ∀ i y, y ∈ ((F.compSubseq σ hσ).partialDiffeomorph i).source →
        ∃ hf : Function.Bijective
            (mfderiv ThreeModel ThreeModel ((F.compSubseq σ hσ).partialDiffeomorph i) y),
          PreservesTangentOrientationAt O (o ((f ∘ σ) i))
            ((F.compSubseq σ hσ).partialDiffeomorph i) y hf := by
  let U : ℕ → TopologicalSpace.Opens P.M := fun i =>
    ⟨(F.partialDiffeomorph i).source, (F.partialDiffeomorph i).open_source⟩
  have hU : Monotone U := F.source_exhausts.monotone
  have hcover : ∀ x : P.M, ∃ i, x ∈ U i := by
    intro x
    obtain ⟨i, hi⟩ := F.source_exhausts.subset {x} isCompact_singleton
    exact ⟨i, hi i le_rfl (Set.mem_singleton x)⟩
  have hmain (n : ℕ) (hn : Module.finrank ℝ ThreeSpace = n)
      (oN : ∀ i, ManifoldOrientation ThreeModel (X.obj (f i)).M n) :
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ O : ManifoldOrientation ThreeModel P.M n,
        ∀ i y, y ∈ (F.partialDiffeomorph (σ i)).source →
          ∃ hf : Function.Bijective (mfderiv ThreeModel ThreeModel (F.partialDiffeomorph (σ i)) y),
            Orientation.map (Fin n)
              (LinearEquiv.ofBijective
                (mfderiv ThreeModel ThreeModel (F.partialDiffeomorph (σ i)) y).toLinearMap hf)
              (O.orientation y) = (oN (σ i)).orientation (F.partialDiffeomorph (σ i) y) := by
    cases hn
    let oS := fun i => smoothOrientationOfManifoldOrientation ThreeModel (oN i)
    obtain ⟨σ, hσ, O, hO⟩ :=
      exists_subsequence_preserves_smoothOrientation_on_monotone_open_cover ThreeModel
        U hU hcover hconn P.basepoint F.base_mem F.partialDiffeomorph
        (fun _ => Set.Subset.rfl) oS
    obtain ⟨O', hO'⟩ := exists_manifoldOrientation_eq_of_smoothOrientation ThreeModel O
    refine ⟨σ, hσ, O', fun i y hy => ?_⟩
    rw [hO']
    exact hO i y hy
  let oN : ∀ i, ManifoldOrientation ThreeModel (X.obj (f i)).M 3 := fun i =>
    { dimension_eq := by simp [ThreeSpace]
      orientation := (o (f i)).orientation
      locally_constant := (o (f i)).locally_constant }
  obtain ⟨σ, hσ, O, hO⟩ := hmain 3 (by simp [ThreeSpace]) oN
  exact ⟨σ, hσ, ⟨O.orientation, O.locally_constant⟩, hO⟩

end DifferentialGeometry.Topology.Manifold
