module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import DifferentialGeometry.Analysis.LinearAlgebra.OrientedUnitLine

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis

theorem rayleigh_minimizer_eq_or_eq_neg
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {μ ν : ℝ} {v w : V}
    (hv : B v v = 1) (hw : B w w = 1)
    (hev : T v = μ • v) (hew : T w = ν • w)
    (hminv : ∀ z : V, B z z = 1 → μ ≤ B (T z) z)
    (hminw : ∀ z : V, B z z = 1 → ν ≤ B (T z) z)
    (hsimple : Module.End.eigenspace T ν = Submodule.span ℝ {w}) :
    μ = ν ∧ (v = w ∨ v = -w) := by
  have hRayleigh : ∀ (a : ℝ) (z : V), B z z = 1 → T z = a • z → B (T z) z = a := by
    intro a z hz he
    rw [he, map_smul, LinearMap.smul_apply, hz]
    simp
  have heval : μ = ν := le_antisymm
    ((hminv w hw).trans_eq (hRayleigh ν w hw hew))
    ((hminw v hv).trans_eq (hRayleigh μ v hv hev))
  have hline : v ∈ Submodule.span ℝ {w} := by
    rw [← hsimple]
    exact Module.End.mem_eigenspace_iff.mpr (hev.trans (by rw [heval]))
  exact ⟨heval, eq_or_eq_neg_of_unit_of_mem_span B v w hv hw hline⟩

end DifferentialGeometry.Analysis.Spectral
