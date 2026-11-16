module

public import DifferentialGeometry.Topology.Manifold.FiniteOrderFlow.BufferedFibreStability

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem edgeInterp_abs_scaled_le {s a δ : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ha : |a| ≤ δ) : |s * a| ≤ δ := by
  rw [abs_mul, abs_of_nonneg hs.1]
  calc
    s * |a| ≤ 1 * δ := mul_le_mul hs.2 ha (abs_nonneg a) (by norm_num)
    _ = δ := one_mul δ

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
theorem hasMFDerivAt_edgeInterp {u₀ w : M → ℝ × ℝ} {x : M} {A₀ A₁ : TangentSpace I x →L[ℝ] ℝ × ℝ}
    (hu₀ : HasMFDerivAt I 𝓘(ℝ, ℝ × ℝ) u₀ x A₀) (hw : HasMFDerivAt I 𝓘(ℝ, ℝ × ℝ) w x A₁) (s : ℝ) :
    HasMFDerivAt I 𝓘(ℝ, ℝ × ℝ) (fun y => (1 - s) • u₀ y + s • w y) x ((1 - s) • A₀ + s • A₁) :=
  (hu₀.const_smul (1 - s)).add (hw.const_smul s)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [TopologicalSpace M] [IsManifold I ∞ M] in
theorem edgeInterp_mem_window {u₀ w : M → ℝ × ℝ} {x : M} {s c e δ : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hv1 : |(w x).1 - (u₀ x).1| ≤ δ) (hv2 : |(w x).2 - (u₀ x).2| ≤ δ)
    (h1 : ((1 - s) • u₀ x + s • w x).1 = c) (h2 : ((1 - s) • u₀ x + s • w x).2 ≤ e) :
    |(u₀ x).1 - c| ≤ δ ∧ (u₀ x).2 ≤ e + δ := by
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  have hv1' := abs_le.mp (edgeInterp_abs_scaled_le hs hv1)
  have hv2' := abs_le.mp (edgeInterp_abs_scaled_le hs hv2)
  refine ⟨?_, ?_⟩
  · rw [abs_le]
    constructor <;> nlinarith only [h1, hv1'.1, hv1'.2]
  · nlinarith only [h2, hv2'.1]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [TopologicalSpace M] [IsManifold I ∞ M] in
theorem edgeInterp_mem_boundary_window {u₀ w : M → ℝ × ℝ} {x : M} {s e δ : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hv2 : |(w x).2 - (u₀ x).2| ≤ δ)
    (h2 : ((1 - s) • u₀ x + s • w x).2 = e) :
    |(u₀ x).2 - e| ≤ δ := by
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2
  have hv2' := abs_le.mp (edgeInterp_abs_scaled_le hs hv2)
  rw [abs_le]
  constructor <;> nlinarith only [h2, hv2'.1, hv2'.2]

end DifferentialGeometry.Topology.Manifold
