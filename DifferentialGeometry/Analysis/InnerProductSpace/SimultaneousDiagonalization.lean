module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import DifferentialGeometry.Geometry.Metric.MetricFiberData.Defs

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.InnerProductSpace

open scoped BigOperators RealInnerProductSpace
open DifferentialGeometry.Tensor0SBundle

theorem exists_basis_diagonalizing_of_quadraticForm_le
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (g h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hg_symm : ∀ v w, g v w = g w v)
    (hg_pos : ∀ v, v ≠ 0 → 0 < g v v)
    (hh_symm : ∀ v w, h v w = h w v)
    (_hh_pos : ∀ v, v ≠ 0 → 0 < h v v)
    {C : ℝ} (_hC : 1 ≤ C)
    (hle : ∀ v, C⁻¹ * g v v ≤ h v v ∧ h v v ≤ C * g v v) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V,
      ∃ mu : Fin (Module.finrank ℝ V) → ℝ,
        (∀ i, C⁻¹ ≤ mu i ∧ mu i ≤ C) ∧
        (∀ i j, g (b i) (b j) = if i = j then 1 else 0) ∧
        (∀ i j, h (b i) (b j) = if i = j then mu i else 0) := by
  classical
  let D : MetricFiberData V :=
    MetricFiberData.ofBilinForm g ⟨hg_symm⟩ (fun v hv => hg_pos v hv)
  let core : InnerProductSpace.Core ℝ V := D.toCore
  let : InnerProductSpace.Core ℝ V := core
  let : NormedAddCommGroup V :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := V)
  let : InnerProductSpace ℝ V :=
    @InnerProductSpace.ofCore ℝ V _ _ _ core.toCore
  let T : V →ₗ[ℝ] V := (D.sharp : Module.Dual ℝ V ≃ₗ[ℝ] V).toLinearMap.comp h
  have hTg (X Y : V) : g (T X) Y = h X Y := by
    change D.inner (T X) Y = h X Y
    change D.inner (D.sharp (h X)) Y = h X Y
    rw [MetricFiberData.inner_apply, MetricFiberData.sharp, LinearEquiv.apply_symm_apply]
  have hT : T.IsSymmetric := by
    intro X Y
    rw [MetricFiberData.toCore_inner D (T X) Y,
      MetricFiberData.toCore_inner D X (T Y)]
    calc
      D.inner (T X) Y = h X Y := hTg X Y
      _ = h Y X := hh_symm X Y
      _ = D.inner (T Y) X := (hTg Y X).symm
      _ = D.inner X (T Y) := D.symm (T Y) X
  let n := Module.finrank ℝ V
  let ob := hT.eigenvectorBasis (rfl : Module.finrank ℝ V = n)
  let basis : Module.Basis (Fin n) ℝ V := ob.toBasis
  let lam : Fin n → ℝ := fun i => hT.eigenvalues (rfl : Module.finrank ℝ V = n) i
  have hg_orth : ∀ i j : Fin n, g (basis i) (basis j) = if i = j then 1 else 0 := by
    intro i j
    have hij := ob.inner_eq_ite i j
    have hinner : Inner.inner ℝ (ob i) (ob j) = D.inner (ob i) (ob j) :=
      MetricFiberData.toCore_inner D (ob i) (ob j)
    change g (basis i) (basis j) = if i = j then 1 else 0
    change D.inner (ob i) (ob j) = if i = j then 1 else 0
    rw [← hinner]
    exact hij
  have hT_eig (i : Fin n) : T (basis i) = lam i • basis i := by
    simp [basis, lam, ob, hT.apply_eigenvectorBasis (rfl : Module.finrank ℝ V = n) i]
  have hh_diag : ∀ i j : Fin n, h (basis i) (basis j) = if i = j then lam i else 0 := by
    intro i j
    calc
      h (basis i) (basis j) = g (T (basis i)) (basis j) := (hTg (basis i) (basis j)).symm
      _ = g (lam i • basis i) (basis j) := by rw [hT_eig i]
      _ = if i = j then lam i else 0 := by
        by_cases hij : i = j
        · simp [hij, hg_orth]
        · simp [hij, hg_orth]
  have hbound : ∀ i, C⁻¹ ≤ lam i ∧ lam i ≤ C := by
    intro i
    have hi := hle (basis i)
    have hgii : g (basis i) (basis i) = 1 := by simpa using hg_orth i i
    have hhii : h (basis i) (basis i) = lam i := by simpa using hh_diag i i
    rw [hgii, hhii] at hi
    simpa using hi
  exact ⟨basis, lam, hbound, hg_orth, hh_diag⟩

end DifferentialGeometry.Analysis.InnerProductSpace

namespace LinearMap

open DifferentialGeometry.Analysis.InnerProductSpace

theorem exists_orthonormal_basis_diagonalizing
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (g h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hgsymm : ∀ x y, g x y = g y x)
    (hhsymm : ∀ x y, h x y = h y x)
    (hg : ∀ v, v ≠ 0 → 0 < g v v)
    (hh : ∀ v, v ≠ 0 → 0 < h v v)
    {C : ℝ} (hC : 1 ≤ C)
    (hequiv : ∀ v, C⁻¹ * g v v ≤ h v v ∧ h v v ≤ C * g v v) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V,
      (∀ i j, g (b i) (b j) = if i = j then 1 else 0) ∧
      ∃ μ : Fin (Module.finrank ℝ V) → ℝ,
        (∀ i j, h (b i) (b j) = if i = j then μ i else 0) ∧
        ∀ i, C⁻¹ ≤ μ i ∧ μ i ≤ C := by
  obtain ⟨b, μ, hbound, hgorth, hhdiag⟩ :=
    exists_basis_diagonalizing_of_quadraticForm_le g h hgsymm hg hhsymm hh hC hequiv
  exact ⟨b, hgorth, μ, hhdiag, hbound⟩

end LinearMap
