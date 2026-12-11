module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import DifferentialGeometry.Analysis.InnerProductSpace.RadialProjection
public import Mathlib.Analysis.InnerProductSpace.Calculus

public section

namespace DifferentialGeometry.Analysis.InnerProductSpace

open Set
open scoped Manifold ContDiff

theorem contMDiffOn_unitSphereNormalize
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] :
    ContMDiffOn 𝓘(ℝ, E) (𝓡 n) ∞
      (fun v : (⟨{v : E | v ≠ 0}, isOpen_ne⟩ : TopologicalSpace.Opens E) =>
        unitSphereNormalize (⟨(v : E), show (v : E) ≠ 0 from v.2⟩ : {v : E // v ≠ 0}))
      Set.univ := by
  have hne : ∀ v : (⟨{v : E | v ≠ 0}, isOpen_ne⟩ : TopologicalSpace.Opens E),
      (v : E) ≠ 0 := fun v => show (v : E) ≠ 0 from v.2
  have hmem : ∀ v : (⟨{v : E | v ≠ 0}, isOpen_ne⟩ : TopologicalSpace.Opens E),
      ‖(v : E)‖⁻¹ • (v : E) ∈ Metric.sphere (0 : E) 1 := by
    intro v
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne v))]
  have hval : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (fun v : (⟨{v : E | v ≠ 0}, isOpen_ne⟩ : TopologicalSpace.Opens E) =>
        ‖(v : E)‖⁻¹ • (v : E)) := by
    intro v
    have hn : ContDiffAt ℝ ∞ (fun z : E => ‖z‖⁻¹) v :=
      (contDiffAt_norm ℝ (hne v)).inv (norm_ne_zero_iff.mpr (hne v))
    exact (contMDiffAt_subtype_iff (f := fun z : E => ‖z‖⁻¹ • z)).mpr
      (hn.smul contDiffAt_id).contMDiffAt
  exact (hval.codRestrict_sphere hmem).contMDiffOn

end DifferentialGeometry.Analysis.InnerProductSpace
