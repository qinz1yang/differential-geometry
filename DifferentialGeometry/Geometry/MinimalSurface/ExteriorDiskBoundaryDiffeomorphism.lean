module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import Mathlib.Topology.Homotopy.Lifting
public import DifferentialGeometry.Topology.Embedding.PeriodicCurveIsotopy
public import DifferentialGeometry.Topology.Embedding.Sphere
public import DifferentialGeometry.Topology.Homeomorph.Ball
public import DifferentialGeometry.Analysis.Calculus.DiskTraceApproximation
public import DifferentialGeometry.Topology.Order.IntermediateValue
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.MinimalSurface

theorem surjective_of_periodic_lift {g : ℝ → ℝ} (hc : Continuous g)
    (hp : ∀ x, g (x + 1) = g x + 1) : Function.Surjective g := by
  have hper : Function.Periodic (fun x => g x - x) 1 := fun x => by
    simp only [hp]
    ring
  have hn : ∀ n : ℤ, g n = g 0 + n := fun n => by
    have h := hper.int_mul n 0
    simp only [zero_add, mul_one, sub_zero] at h
    linarith
  intro y
  have h1 : ∃ a, g a < y := by
    obtain ⟨n, hn'⟩ := exists_int_gt (g 0 - y)
    exact ⟨-(n : ℝ), by
      have := hn (-n)
      norm_num at this
      linarith⟩
  have h2 : ∃ b, y < g b := by
    obtain ⟨n, hn'⟩ := exists_int_gt (y - g 0)
    exact ⟨(n : ℝ), by
      have := hn n
      linarith⟩
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  obtain ⟨z, -, hz⟩ := IsPreconnected.exists_eq_of_mem_closure (U := univ) (f := g) (c := y)
    isPreconnected_univ hc.continuousOn (by simp) (by simp) ha hb.le
  exact ⟨z, hz⟩

theorem exists_diskBoundary_eq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ s : ℝ, (diskBoundary (s : loopCircle) : ℂ) = z := by
  let c : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  obtain ⟨θ, hθ⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective c
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  refine ⟨s, ?_⟩
  have hc := congrArg (fun x : Circle => (x : ℂ)) hθ
  simpa only [AddCircle.homeomorphCircle_apply] using! hc

open DifferentialGeometry.Topology.PeriodicCurve
  (exists_compactly_supported_ambient_isotopy_of_increasing_lift) in
theorem exists_disk_diffeomorph_of_increasing_lift {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hp : ∀ x, g (x + 1) = g x + 1) (hder : ∀ x, 0 < deriv g x) :
    ∃ D : ℂ ≃ₘ[ℝ] ℂ,
      (∀ t : ℝ, D (diskBoundary (t : loopCircle) : ℂ) = (diskBoundary (g t : loopCircle) : ℂ)) ∧
      D '' Metric.closedBall (0 : ℂ) 1 = Metric.closedBall 0 1 := by
  let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
  let A := AddCircle.diffeomorphCircle
  let f : AddCircle (1 : ℝ) → ℂ := fun θ => A θ
  have hA : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) (𝓡 1) ∞ A :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_isLocalDiffeomorph_of_injective
      A.isLocalDiffeomorph A.injective
  have hf : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ f :=
    (isSmoothEmbedding_coe_sphere (E := ℂ) (n := 1)).comp_of_boundarylessManifold hA (by simp)
  obtain ⟨Φ, _, _, _, htrack, K, _, hK, hfix⟩ :=
    exists_compactly_supported_ambient_isotopy_of_increasing_lift
      hf hg hp hder isOpen_compl_singleton
      (show range f ⊆ ({0} : Set ℂ)ᶜ from by
        rintro _ ⟨θ, rfl⟩
        exact ne_zero_of_mem_unit_sphere (A θ))
  have hΦzero : Φ 1 0 = 0 := (hfix 1).1 (by
    intro hz
    exact hK hz rfl)
  have htrack1 (x : ℝ) : Φ 1 (f (x : AddCircle (1 : ℝ))) = f (g x : AddCircle (1 : ℝ)) := by
    simpa only [sub_self, zero_mul, one_mul, zero_add] using htrack 1 ⟨zero_le_one, le_rfl⟩ x
  have hA' (x : loopCircle) : (A x : ℂ) = (diskBoundary x : ℂ) := by
    congr 1
    exact AddCircle.homeomorphCircle_apply one_ne_zero x
  have hbd (t : ℝ) : Φ 1 (diskBoundary (t : loopCircle) : ℂ) =
      (diskBoundary (g t : loopCircle) : ℂ) := by
    rw [← hA', ← hA']
    exact htrack1 t
  refine ⟨Φ 1, hbd, ?_⟩
  have hsurj := surjective_of_periodic_lift hg.continuous hp
  apply (Φ 1).toHomeomorph.image_closedBall_of_image_sphere_eq_of_map_center
    zero_lt_one zero_lt_one ?_ hΦzero
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, rfl⟩ := exists_diskBoundary_eq_of_norm_eq_one (mem_sphere_zero_iff_norm.mp hx)
    change (Φ 1) _ ∈ Metric.sphere (0 : ℂ) 1
    rw [hbd s, mem_sphere_zero_iff_norm]
    exact diskBoundary_norm_coe _
  · intro hz
    obtain ⟨y, rfl⟩ := exists_diskBoundary_eq_of_norm_eq_one (mem_sphere_zero_iff_norm.mp hz)
    obtain ⟨s, rfl⟩ := hsurj y
    exact ⟨_, mem_sphere_zero_iff_norm.mpr (diskBoundary_norm_coe _), hbd s⟩

theorem conj_diskBoundary (s : ℝ) :
    starRingEnd ℂ (diskBoundary (s : loopCircle) : ℂ) =
      (diskBoundary ((-s : ℝ) : loopCircle) : ℂ) := by
  rw [diskBoundary_coe, diskBoundary_coe, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem exists_disk_diffeomorph_of_lift {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hder : ∀ t, deriv ψ t ≠ 0)
    (hsign : (Monotone ψ ∧ ∀ t, ψ (t + 1) = ψ t + 1) ∨
      (Antitone ψ ∧ ∀ t, ψ (t + 1) = ψ t - 1)) :
    ∃ Φ : ℂ ≃ₘ[ℝ] ℂ,
      (∀ t : ℝ, Φ (diskBoundary (t : loopCircle) : ℂ) = (diskBoundary (ψ t : loopCircle) : ℂ)) ∧
      Φ '' Metric.closedBall (0 : ℂ) 1 = Metric.closedBall 0 1 := by
  rcases hsign with ⟨hm, hp⟩ | ⟨hm, hp⟩
  · exact exists_disk_diffeomorph_of_increasing_lift hψ hp
      (fun t => lt_of_le_of_ne hm.deriv_nonneg (Ne.symm (hder t)))
  · have hm' : Monotone fun t => -ψ t := hm.neg
    obtain ⟨D, hD, hDB⟩ := exists_disk_diffeomorph_of_increasing_lift (g := fun t => -ψ t)
      hψ.neg (fun t => by simp only [hp]; ring)
      (fun t => by
        have h1 : deriv (fun t => -ψ t) t = -deriv ψ t := deriv.fun_neg
        rw [h1]
        have h2 : 0 ≤ deriv (fun t => -ψ t) t := hm'.deriv_nonneg
        rw [h1] at h2
        exact lt_of_le_of_ne (by linarith) (by have := hder t; intro h; apply this; linarith))
    refine ⟨D.trans Complex.conjCLE.toDiffeomorph, fun t => ?_, ?_⟩
    · change starRingEnd ℂ (D (diskBoundary (t : loopCircle) : ℂ)) = _
      rw [hD, conj_diskBoundary, neg_neg]
    · rw [Diffeomorph.coe_trans, Set.image_comp, hDB]
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
      · intro hz
        exact ⟨starRingEnd ℂ z, by simpa using hz, by simp⟩

end DifferentialGeometry.Geometry.MinimalSurface
