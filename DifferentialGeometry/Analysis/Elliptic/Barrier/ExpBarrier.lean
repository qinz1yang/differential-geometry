module

public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
public import DifferentialGeometry.Geometry.Curvature.Riemann.Basic.Field

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [I.Boundaryless] [T2Space M] in
private theorem laplacian_exp_neg_mul (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (α : ℝ) (x : M) :
    laplacian (leviCivitaConnection g) g (fun y => Real.exp (-α * f y)) x =
      Real.exp (-α * f x) * (α ^ 2 *
        g.inner x (gradientFun g f x) (gradientFun g f x) -
          α * laplacian (leviCivitaConnection g) g f x) := by
  let Φ : ℝ → ℝ := fun s => Real.exp (-α * s)
  have hΦ (s : ℝ) : HasDerivAt Φ ((-α) * Real.exp (-α * s)) s := by
    have h : HasDerivAt Φ (Real.exp (-α * s) * (-α)) s := by
      simpa only [Φ, id_eq, mul_one] using (((hasDerivAt_id s).const_mul (-α)).exp)
    exact h.congr_deriv (by ring)
  have hderiv : deriv Φ = fun s => (-α) * Real.exp (-α * s) :=
    funext fun s => (hΦ s).deriv
  have hsecond : deriv (deriv Φ) (f x) = α ^ 2 * Real.exp (-α * f x) := by
    rw [hderiv]
    calc
      _ = (-α) * ((-α) * Real.exp (-α * f x)) := ((hΦ (f x)).const_mul (-α)).deriv
      _ = _ := by ring
  have hΦ' : DifferentiableAt ℝ (deriv Φ) (f x) := by
    rw [hderiv]
    exact ((hΦ (f x)).const_mul (-α)).differentiableAt
  have h := laplacian_comp (leviCivitaConnection g) g (φ := Φ) (f := f) (x := x)
    (fun s => (hΦ s).differentiableAt) hΦ'
    (hf.mdifferentiable (by simp)) (gradientFun_mdiffAt g hf x)
  rw [(hΦ (f x)).deriv, hsecond] at h
  change laplacian (leviCivitaConnection g) g (fun y => Real.exp (-α * f y)) x = _ at h
  rw [h]
  ring

theorem exists_exp_neg_strict_subharmonic_on_compact
    (g : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hgrad : ∀ x ∈ K, gradientFun g f x ≠ 0) :
    ∃ alpha > 0, ∀ x ∈ K,
      0 < laplacian (leviCivitaConnection g) g (fun y => Real.exp (-alpha * f y)) x := by
  let q : M → ℝ := fun x =>
    g.inner x (gradientFun g f x) (gradientFun g f x)
  have hq : Continuous q := by
    have hgradSmooth := gradientFun_smooth g hf
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (CovariantDerivative.metric_inner_contMDiffAt g
      hgradSmooth.contMDiffAt hgradSmooth.contMDiffAt le_rfl).continuousAt
  have hqpos : ∀ x ∈ K, 0 < q x := by
    intro x hx
    exact g.pos x _ (hgrad x hx)
  obtain ⟨m, hm, hm_bound⟩ := hK.exists_forall_le' hq.continuousOn hqpos
  have hLapCont : Continuous (laplacian (leviCivitaConnection g) g f) := by
    have heq : laplacian (leviCivitaConnection g) g f = ΔG g ⟨f, hf⟩ :=
      funext fun x => laplacian_levi_eq g hf x
    exact heq.symm ▸ (Δ_g_contMDiff g ⟨f, hf⟩).continuous
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hLapCont.continuousOn
  let B : ℝ := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hB_bound (x : M) (hx : x ∈ K) :
      laplacian (leviCivitaConnection g) g f x ≤ B := by
    have habs : |laplacian (leviCivitaConnection g) g f x| ≤ B₀ := by
      simpa only [Real.norm_eq_abs] using hB₀ x hx
    exact (le_abs_self _).trans (habs.trans (le_max_left B₀ 0))
  let alpha : ℝ := (B + 1) / m
  have halpha : 0 < alpha :=
    div_pos (add_pos_of_nonneg_of_pos hB zero_lt_one) hm
  have halpha_m : alpha * m = B + 1 := div_mul_cancel₀ _ hm.ne'
  refine ⟨alpha, halpha, ?_⟩
  intro x hx
  rw [laplacian_exp_neg_mul g f hf alpha x]
  apply mul_pos (Real.exp_pos _)
  have hq_bound : m ≤ q x := hm_bound x hx
  have hlap_bound : laplacian (leviCivitaConnection g) g f x ≤ B := hB_bound x hx
  have hlin : B + 1 ≤ alpha * q x := by
    rw [← halpha_m]
    exact mul_le_mul_of_nonneg_left hq_bound halpha.le
  have hgap : 0 < alpha * q x - laplacian (leviCivitaConnection g) g f x := by
    linarith only [hlin, hlap_bound]
  calc
    alpha ^ 2 * q x - alpha * laplacian (leviCivitaConnection g) g f x =
        alpha * (alpha * q x - laplacian (leviCivitaConnection g) g f x) := by ring
    _ > 0 := mul_pos halpha hgap

end DifferentialGeometry.Analysis

end
