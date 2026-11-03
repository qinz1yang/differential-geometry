module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import DifferentialGeometry.Geometry.Bundle.Section

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {M X : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace X] [ChartedSpace H' X] {n : ℕ∞ω}

theorem contMDiffAt_tangent_smul {a : X → ℝ} {v : X → TangentBundle I M} {x : X}
    (ha : ContMDiffAt J 𝓘(ℝ, ℝ) n a x) (hv : ContMDiffAt J I.tangent n v x) :
    ContMDiffAt J I.tangent n
      (fun y => (TotalSpace.mk' E (v y).proj (a y • (v y).2) : TangentBundle I M)) x := by
  simpa [TangentBundle] using
    ContMDiffAt.smul_bundle (IM := J) (IB := I)
      (V := fun y : M => TangentSpace I y) (F := E)
      (b := fun y : X => (v y).proj) (s := fun y : X => (v y).2)
      ha (by simpa [TangentBundle] using hv)

theorem contMDiff_tangent_scaling :
    ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) I.tangent n
      (fun p : ℝ × TangentBundle I M =>
        (TotalSpace.mk' E p.2.proj (p.1 • p.2.2) : TangentBundle I M)) := by
  simpa [TangentBundle] using
    ContMDiff.smul_bundle (IM := 𝓘(ℝ, ℝ).prod I.tangent) (IB := I)
      (V := fun y : M => TangentSpace I y) (F := E)
      (b := fun p : ℝ × TangentBundle I M => p.2.proj)
      (f := fun p : ℝ × TangentBundle I M => p.1)
      (s := fun p : ℝ × TangentBundle I M => p.2.2)
      contMDiff_fst contMDiff_snd

end DifferentialGeometry.Geometry
