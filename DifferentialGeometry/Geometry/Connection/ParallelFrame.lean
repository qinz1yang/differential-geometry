module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import DifferentialGeometry.Geometry.Bundle.Section
public import DifferentialGeometry.Topology.Manifold.PrescribedDifferential

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Connection

open _root_.Bundle Filter Manifold Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_localFrame_parallelAt (n : ℕ) (x : M)
    (v : Module.Basis (Fin n) ℝ (TangentSpace I x)) (w : TangentSpace I x)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    ∃ V : Fin n → (y : M) → TangentSpace I y,
      (∀ a, V a x = v a) ∧ (∀ a, (cov (V a) x) w = 0) ∧
        (∀ a, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
          (fun y => (⟨y, V a y⟩ : TotalSpace E (TangentSpace I : M → Type _)))) := by
  classical
  rcases eq_or_ne w 0 with hw | hw
  · subst hw
    choose W hW using fun a => ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := TangentSpace I) x (v a)
    refine ⟨fun a => ⇑(W a), fun a => hW a, fun a => ?_, fun a => (W a).contMDiff⟩
    rw [map_zero]
  · obtain ⟨α, hαw⟩ : ∃ α : TangentSpace I x →L[ℝ] ℝ, α w = 1 := by
      have hrepr : v.repr w ≠ 0 := by
        intro h
        exact hw (v.repr.injective (by simpa using h))
      obtain ⟨j, hj⟩ : ∃ j : Fin n, v.repr w j ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hrepr (by ext j; exact hc j)
      have hcoord : v.coord j w = v.repr w j := by simp [Module.Basis.coord]
      refine ⟨(v.repr w j)⁻¹ • (LinearMap.toContinuousLinearMap (v.coord j)), ?_⟩
      rw [smul_apply, LinearMap.coe_toContinuousLinearMap', smul_eq_mul, hcoord,
        inv_mul_cancel₀ hj]
    obtain ⟨φ, hφd, hφx, hφder, -, -⟩ :=
      DifferentialGeometry.Topology.Manifold.exists_smooth_function_with_differential
        (I := I) x 0 α (U := Set.univ) Filter.univ_mem
    choose W hW using fun a => ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := TangentSpace I) x (v a)
    choose Z hZ using fun a => ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := TangentSpace I) x ((cov (⇑(W a)) x) w)
    refine ⟨fun a => (⇑(W a) : (y : M) → TangentSpace I y) +
        (-φ) • (⇑(Z a)), fun a => ?_, fun a => ?_, fun a => ?_⟩
    · simp only [Pi.add_apply]
      simp [hW a, hφx]
    · have hmdW : MDiffAt (T% (⇑(W a) : (y : M) → TangentSpace I y)) x :=
        (W a).contMDiff.mdifferentiableAt (by simp)
      have hmdZ : MDiffAt (T% (⇑(Z a) : (y : M) → TangentSpace I y)) x :=
        (Z a).contMDiff.mdifferentiableAt (by simp)
      have hmdφ : MDiffAt (-φ) x := (hφd.mdifferentiableAt (by simp)).neg
      have hmdZsm : MDiffAt
          (T% ((-φ) • (⇑(Z a) : (y : M) → TangentSpace I y))) x :=
        hmdφ.smul_section hmdZ
      have hadd := (cov.isCovariantDerivativeOn (s := Set.univ)).add hmdW hmdZsm (Set.mem_univ x)
      have hlei := (cov.isCovariantDerivativeOn (s := Set.univ)).leibniz hmdZ hmdφ (Set.mem_univ x)
      rw [hadd, hlei, add_apply, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply]
      rw [hZ a, Pi.neg_apply, hφx, neg_zero, zero_smul, zero_add]
      rw [mvfderiv_neg, neg_apply, hφder, hαw]
      simp
    · have h1 : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
          (T% (⇑(W a) : (y : M) → TangentSpace I y)) := (W a).contMDiff
      have h2 : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
          (T% (⇑(Z a) : (y : M) → TangentSpace I y)) := (Z a).contMDiff
      have h3 : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
          (T% ((-φ) • (⇑(Z a) : (y : M) → TangentSpace I y))) :=
        hφd.neg.smul_section h2
      have h4 := h1.add_section h3
      simpa only [Pi.add_apply, Pi.smul_apply] using h4

end DifferentialGeometry.Geometry.Connection

end
