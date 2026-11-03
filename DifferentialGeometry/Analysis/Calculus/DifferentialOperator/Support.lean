module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

@[expose] public section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Calculus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
theorem tsupport_differentialOperator_subset_of_linearFunctional
    (u ψ : ℝ × M → ℝ)
    (A : (z : ℝ × M) → (TangentSpace I z.2 →L[ℝ] ℝ) → ℝ)
    (hA : ∀ z, A z (0 : TangentSpace I z.2 →L[ℝ] ℝ) = 0) :
    tsupport (fun z => u z * deriv (fun t => ψ (t, z.2)) z.1 +
      A z (mvfderiv I (fun x => ψ (z.1, x)) z.2)) ⊆ tsupport ψ := by
  apply closure_minimal _ (isClosed_tsupport ψ)
  rintro ⟨t, x⟩ hz
  by_contra hzψ
  have hmem : ∀ᶠ y in 𝓝 (t, x), y ∈ (tsupport ψ)ᶜ :=
    (isClosed_tsupport ψ).isOpen_compl.mem_nhds hzψ
  have hzero : ∀ᶠ y in 𝓝 (t, x), ψ y = 0 :=
    hmem.mono (fun y hy => image_eq_zero_of_notMem_tsupport hy)
  rw [nhds_prod_eq] at hzero
  have hslice : (fun r : ℝ => ψ (r, x)) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
    filter_upwards [(tendsto_id.prodMk tendsto_const_nhds).eventually hzero] with r hr
    exact hr
  have hspatial : (fun y : M => ψ (t, y)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [(tendsto_const_nhds.prodMk tendsto_id).eventually hzero] with y hy
    exact hy
  have hderiv : deriv (fun r => ψ (r, x)) t = 0 := by
    rw [hslice.deriv_eq, deriv_const]
  have hmf : mvfderiv I (fun y => ψ (t, y)) x = 0 := by
    have h := hspatial.mfderiv_eq (I := I) (I' := 𝓘(ℝ))
    rw [mfderiv_const] at h
    simp only [mvfderiv, h, ContinuousLinearMap.comp_zero]
  have hL : u (t, x) * deriv (fun r => ψ (r, x)) t +
      A (t, x) (mvfderiv I (fun y => ψ (t, y)) x) = 0 := by
    rw [hderiv, hmf, hA, mul_zero, add_zero]
  exact hz hL

omit [IsManifold I ∞ M] in
theorem tsupport_differentialOperator_subset
    (u ψ : ℝ × M → ℝ) (V : (t : ℝ) → (x : M) → TangentSpace I x) :
    tsupport (fun z => u z * (deriv (fun t => ψ (t, z.2)) z.1 +
      mvfderiv I (fun x => ψ (z.1, x)) z.2 (V z.1 z.2))) ⊆ tsupport ψ := by
  have h := tsupport_differentialOperator_subset_of_linearFunctional u ψ
    (fun z φ => u z * φ (V z.1 z.2)) (fun z => by simp)
  convert h using 1
  ext z
  simp only [mul_add]

end DifferentialGeometry.Analysis.Calculus
