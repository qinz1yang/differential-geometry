import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Analysis.InnerProductSpace.OrthogonalBasis

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_perp_basis
    (g : SmoothRiemannianMetric I M) (p : M) (u : TangentSpace I p)
    (v : Fin (Module.finrank Real E - 1) → TangentSpace I p)
    (hv : LinearIndependent Real v)
    (hperp : ∀ i, g.inner p u (v i) = 0)
    (hu : 0 < g.inner p u u) :
    ∃ B : Module.Basis (Option (Fin (Module.finrank Real E - 1))) Real E,
      B none = (u : E) ∧ ∀ i, B (some i) = (v i : E) := by
  classical
  let _ : FiniteDimensional ℝ (TangentSpace I p) := by
    change FiniteDimensional ℝ E
    infer_instance
  let cd : InnerProductSpace.Core ℝ (TangentSpace I p) := g.toRiemannianMetric.toCore p
  have hc : ContinuousAt (fun z : TangentSpace I p => cd.inner z z) 0 :=
    g.toRiemannianMetric.continuousAt p
  have hbnd : Bornology.IsVonNBounded ℝ {z : TangentSpace I p |
      RCLike.re (cd.inner z z) < 1} :=
    g.toRiemannianMetric.isVonNBounded p
  let nag : NormedAddCommGroup (TangentSpace I p) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let ips : InnerProductSpace ℝ (TangentSpace I p) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  have hu_ne : u ≠ 0 := by
    intro h
    rw [h] at hu
    simp at hu
  have hperp' : ∀ i, inner ℝ u (v i) = 0 := by
    intro i
    change g.inner p u (v i) = 0
    exact hperp i
  obtain ⟨B, hB, hBv⟩ :=
    DifferentialGeometry.Analysis.InnerProductSpace.exists_perp_basis
      (E := TangentSpace I p) u v hu_ne hv hperp'
  exact ⟨B, hB, hBv⟩

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
