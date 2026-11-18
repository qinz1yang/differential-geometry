module

public import DifferentialGeometry.Topology.Manifold.SmoothOrientationPullback
public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.RegularSublevel
import DifferentialGeometry.External.CanonicalTopology.LinearAlgebra.Orientation
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

noncomputable section

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

open DifferentialGeometry
open DifferentialGeometry.Topology.Manifold


variable {E H M F K N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]

theorem preservesOrientation_pullback_of_comp_eq {n : ℕ} (hn : Module.finrank ℝ E = n)
    (f : M → N) (hf : ContMDiff I J ∞ f) (hbij : ∀ x, Bijective (mfderiv I J f x))
    (O : ManifoldOrientation J N n) (T : M ≃ₘ⟮I, I⟯ M) (hT : ∀ x, f (T x) = f x) :
    T.preservesOrientation
      (DifferentialGeometry.Topology.Manifold.manifoldOrientationPullback I J hn f hf hbij O)
      (DifferentialGeometry.Topology.Manifold.manifoldOrientationPullback I J hn f hf hbij O) := by
  intro x
  set o := DifferentialGeometry.Topology.Manifold.manifoldOrientationPullback I J hn f hf hbij O
  let Dx := (DifferentialGeometry.Topology.Manifold.differentialEquivOfBijective I J f
    hbij x).toLinearEquiv
  let DT := (DifferentialGeometry.Topology.Manifold.differentialEquivOfBijective I J f
    hbij (T x)).toLinearEquiv
  let dT := (T.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  have h1 : Orientation.map (Fin n) Dx (o.orientation x) = O.orientation (f x) :=
    DifferentialGeometry.Topology.Manifold.orientation_map_manifoldOrientationPullback
      I J hn f hf hbij O x
  have h2 : Orientation.map (Fin n) DT (o.orientation (T x)) = O.orientation (f (T x)) :=
    DifferentialGeometry.Topology.Manifold.orientation_map_manifoldOrientationPullback
      I J hn f hf hbij O (T x)
  have hchain : dT.trans DT = Dx := by
    apply LinearEquiv.ext
    intro v
    have hc := mfderiv_comp_apply (I' := I) x (hf.mdifferentiableAt (by simp) (x := T x))
      (T.mdifferentiable (by simp) x) v
    have hfT : f ∘ T = f := funext hT
    change mfderiv I J f (T x) (mfderiv I I T x v) = mfderiv I J f x v
    rw [← hc, hfT]
  have hmapeq : Orientation.map (Fin n) DT (Orientation.map (Fin n) dT (o.orientation x)) =
      Orientation.map (Fin n) DT (o.orientation (T x)) := by
    have e1 := DifferentialGeometry.orientation_map_trans dT DT (o.orientation x)
    rw [hchain] at e1
    have e2 : (O.orientation (f x) : Orientation ℝ F (Fin n)) = O.orientation (f (T x)) := by
      rw [hT x]
    exact e1.symm.trans (h1.trans (e2.trans h2.symm))
  exact (Orientation.map (Fin n) DT).injective hmapeq

end DifferentialGeometry.Topology
