module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.FoldCompetitorSeam
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.TowerEngine
public import DifferentialGeometry.Geometry.MinimalSurface.ConormalScaling
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Field.Basic
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Torsion.Free
import all Mathlib.Algebra.NoZeroSMulDivisors.Basic
import all Mathlib.Algebra.NoZeroSMulDivisors.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.FunLike.IsApply
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.DedekindDomain.Basic
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Separation.Regular

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.ImmersedDiskDivergence.Within
open DifferentialGeometry.Geometry.ImmersedDiskDivergence.HalfDisk
open scoped Topology Manifold ContDiff NNReal ENNReal ComplexConjugate Pointwise

namespace DifferentialGeometry.Geometry

def homCLE (c : ℝ) (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.equivOfInverse (c • ContinuousLinearMap.id ℝ ℂ)
    (c⁻¹ • ContinuousLinearMap.id ℝ ℂ)
    (fun z => by simp [hc]) (fun z => by simp [hc])

theorem homCLE_apply (c : ℝ) (hc : c ≠ 0) (z : ℂ) : homCLE c hc z = (c : ℂ) * z := by
  simp [homCLE, Complex.real_smul]

def homPD (c : ℝ) (hc : c ≠ 0) : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ :=
  (homCLE c hc).toDiffeomorph.toPartialDiffeomorph

theorem homPD_apply (c : ℝ) (hc : c ≠ 0) (z : ℂ) : (homPD c hc : ℂ → ℂ) z = (c : ℂ) * z :=
  homCLE_apply c hc z

theorem homPD_source (c : ℝ) (hc : c ≠ 0) : (homPD c hc).source = univ := by
  ext x
  rfl

private theorem inv_smul_closedHalfDisk {p R c : ℝ} (hc : 0 < c) :
    c⁻¹ • closedHalfDisk p R = closedHalfDisk (p / c) (R / c) := by
  ext z
  constructor
  · intro hz
    rw [Set.mem_smul_set] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    constructor
    · change 0 ≤ (c⁻¹ • y).im
      have him : (c⁻¹ • y).im = c⁻¹ * y.im := by
        simp [Complex.real_smul, Complex.mul_im]
      rw [him]
      exact mul_nonneg (inv_nonneg.mpr hc.le) hy.1
    · have hy' := hy.2
      rw [Metric.mem_closedBall, dist_eq_norm] at hy'
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : c⁻¹ • y - ((p / c : ℝ) : ℂ) = c⁻¹ • (y - (p : ℂ)) := by
        rw [smul_sub]
        congr 1
        rw [Complex.real_smul]
        push_cast
        ring
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
      calc c⁻¹ * ‖y - (p : ℂ)‖ ≤ c⁻¹ * R :=
            mul_le_mul_of_nonneg_left hy' (inv_nonneg.mpr hc.le)
        _ = R / c := by field_simp
  · intro hz
    refine ⟨c • z, ?_, ?_⟩
    · constructor
      · change 0 ≤ (c • z).im
        have him : (c • z).im = c * z.im := by
          simp [Complex.real_smul, Complex.mul_im]
        rw [him]
        exact mul_nonneg hc.le hz.1
      · have hz' := hz.2
        rw [Metric.mem_closedBall, dist_eq_norm] at hz'
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : c • z - (p : ℂ) = c • (z - ((p / c : ℝ) : ℂ)) := by
          rw [smul_sub]
          congr 1
          rw [Complex.real_smul]
          push_cast
          field_simp [hc.ne']
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
        calc c * ‖z - ((p / c : ℝ) : ℂ)‖ ≤ c * (R / c) :=
              mul_le_mul_of_nonneg_left hz' hc.le
          _ = R := by field_simp
    · change c⁻¹ • (c • z) = z
      rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

section Deriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem mfderiv_homPD (c : ℝ) (hc : c ≠ 0) (z v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (homPD c hc : ℂ → ℂ) z v = (c : ℂ) * v := by
  have h : (homPD c hc : ℂ → ℂ) = (homCLE c hc : ℂ →L[ℝ] ℂ) := rfl
  rw [h, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  exact homCLE_apply c hc v

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem partialWithin_comp_homPD {F : ℂ → M} {H H' : Set ℂ} (c : ℝ) (hc : c ≠ 0) {z : ℂ}
    (hF : MDifferentiableWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F H (homPD c hc z))
    (hmaps : MapsTo (homPD c hc : ℂ → ℂ) H' H) (hU : UniqueMDiffWithinAt 𝓘(ℝ, ℂ) H' z)
    (v : ℂ) :
    (partialWithin (E := E) (F ∘ (homPD c hc : ℂ → ℂ)) H' z v : E) =
      c • (partialWithin (E := E) F H (homPD c hc z) v : E) := by
  have hχ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (homPD c hc : ℂ → ℂ) z :=
    ((homPD c hc).contMDiffOn_toFun.contMDiffAt (by simp [homPD_source])).mdifferentiableAt
      (by simp)
  have hχw : MDifferentiableWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (homPD c hc : ℂ → ℂ) H' z :=
    hχ.mdifferentiableWithinAt
  unfold partialWithin
  rw [mfderivWithin_comp z hF hχw hmaps hU, mfderivWithin_eq_mfderiv hU hχ]
  have hv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (homPD c hc : ℂ → ℂ) z v = (c : ℂ) * v :=
    mfderiv_homPD c hc z v
  have hv' : ((c : ℂ) * v) = c • v := (Complex.real_smul).symm
  change (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F H (homPD c hc z))
    ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (homPD c hc : ℂ → ℂ) z) v) =
      c • (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F H (homPD c hc z)) v
  rw [hv, hv']
  exact map_smul (show ℂ →L[ℝ] E from mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F H (homPD c hc z)) c v

theorem conormal_formula_smul
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) (T N : TangentSpace 𝓘(ℝ, E) x) {c : ℝ}
    (hc : 0 < c) :
    (Real.sqrt (g.inner x (c • T) (c • T)) * tangentTwoJacobian g (c • T) (c • N))⁻¹ •
        (g.inner x (c • T) (c • T) • (c • N) - g.inner x (c • T) (c • N) • (c • T)) =
      (Real.sqrt (g.inner x T T) * tangentTwoJacobian g T N)⁻¹ •
        (g.inner x T T • N - g.inner x T N • T) :=
  conormal_scaling_formula g x T N hc

theorem inwardConormalWithin_comp_homPD
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {F : ℂ → M} {H H' : Set ℂ} {c : ℝ} (hc : 0 < c)
    {z : ℂ}
    (h1 : (partialWithin (E := E) (F ∘ (homPD c hc.ne' : ℂ → ℂ)) H' z 1 : E) =
      c • (partialWithin (E := E) F H (homPD c hc.ne' z) 1 : E))
    (hI : (partialWithin (E := E) (F ∘ (homPD c hc.ne' : ℂ → ℂ)) H' z Complex.I : E) =
      c • (partialWithin (E := E) F H (homPD c hc.ne' z) Complex.I : E)) :
    (inwardConormalWithin g (F ∘ (homPD c hc.ne' : ℂ → ℂ)) H' z : E) =
      (inwardConormalWithin g F H (homPD c hc.ne' z) : E) := by
  unfold inwardConormalWithin gramWithin densityWithin
  rw [h1, hI]
  exact conormal_formula_smul g _ _ _ hc

theorem inwardConormalWithin_comp_homPD_of_mdiff
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {F : ℂ → M} {H H' : Set ℂ} {c : ℝ} (hc : 0 < c)
    {z : ℂ} (hF : MDifferentiableWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F H (homPD c hc.ne' z))
    (hmaps : MapsTo (homPD c hc.ne' : ℂ → ℂ) H' H)
    (hU : UniqueMDiffWithinAt 𝓘(ℝ, ℂ) H' z) :
    (inwardConormalWithin g (F ∘ (homPD c hc.ne' : ℂ → ℂ)) H' z : E) =
      (inwardConormalWithin g F H (homPD c hc.ne' z) : E) :=
  inwardConormalWithin_comp_homPD g hc (partialWithin_comp_homPD c hc.ne' hF hmaps hU 1)
    (partialWithin_comp_homPD c hc.ne' hF hmaps hU Complex.I)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem mfderivWithin_comp_homPD {F : ℂ → M} {H H' : Set ℂ} {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hF : MDifferentiableWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F H (homPD c hc.ne' z))
    (hmaps : MapsTo (homPD c hc.ne' : ℂ → ℂ) H' H)
    (hU : UniqueMDiffWithinAt 𝓘(ℝ, ℂ) H' z) (v : ℂ) :
    (show ℂ →L[ℝ] E from mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (F ∘ (homPD c hc.ne' : ℂ → ℂ)) H' z) v =
      c • (show ℂ →L[ℝ] E from
        mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F H (homPD c hc.ne' z)) v :=
  partialWithin_comp_homPD c hc.ne' hF hmaps hU v

end Deriv

section HalfDisk

theorem hom_mem_closedHalfDisk {c : ℝ} (hc : 0 < c) {p R : ℝ} {z : ℂ}
    (hz : z ∈ closedHalfDisk (p / c) (R / c)) : (c : ℂ) * z ∈ closedHalfDisk p R := by
  obtain ⟨him, hd⟩ := hz
  have him' : 0 ≤ z.im := him
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have e : (c : ℂ) * z - (p : ℂ) = (c : ℂ) * (z - ((p / c : ℝ) : ℂ)) := by
    push_cast
    field_simp
  refine ⟨?_, ?_⟩
  · change 0 ≤ ((c : ℂ) * z).im
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_nonneg hc.le him'
  · rw [Metric.mem_closedBall, dist_eq_norm, e, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc.le]
    have := Metric.mem_closedBall.mp hd
    rw [dist_eq_norm] at this
    calc c * ‖z - ((p / c : ℝ) : ℂ)‖ ≤ c * (R / c) := mul_le_mul_of_nonneg_left this hc.le
      _ = R := by field_simp

theorem hom_mem_openHalfDisk {c : ℝ} (hc : 0 < c) {p R : ℝ} {z : ℂ}
    (hz : z ∈ (openHalfDisk (p / c) (R / c) : Set ℂ)) :
    (c : ℂ) * z ∈ (openHalfDisk p R : Set ℂ) := by
  obtain ⟨him, hd⟩ := hz
  have him' : 0 < z.im := him
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have e : (c : ℂ) * z - (p : ℂ) = (c : ℂ) * (z - ((p / c : ℝ) : ℂ)) := by
    push_cast
    field_simp
  refine ⟨?_, ?_⟩
  · change 0 < ((c : ℂ) * z).im
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos hc him'
  · rw [Metric.mem_ball, dist_eq_norm, e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    have := Metric.mem_ball.mp hd
    rw [dist_eq_norm] at this
    calc c * ‖z - ((p / c : ℝ) : ℂ)‖ < c * (R / c) := mul_lt_mul_of_pos_left this hc
      _ = R := by field_simp

end HalfDisk

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem contMDiff_homPD (c : ℝ) (hc : c ≠ 0) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (homPD c hc : ℂ → ℂ) :=
  (homCLE c hc).contDiff.contMDiff

theorem bijective_mfderiv_homPD (c : ℝ) (hc : c ≠ 0) (z : ℂ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (homPD c hc : ℂ → ℂ) z) := by
  have h : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (homPD c hc : ℂ → ℂ) z : ℂ → ℂ) =
      (homCLE c hc : ℂ → ℂ) := by
    funext v
    exact (mfderiv_homPD c hc z v).trans (homCLE_apply c hc v).symm
  have hb : Function.Bijective (homCLE c hc : ℂ → ℂ) := (homCLE c hc).bijective
  rw [← h] at hb
  exact hb

theorem homPD_conj (c : ℝ) (hc : c ≠ 0) (z : ℂ) :
    (homPD c hc : ℂ → ℂ) (conj z) = conj ((homPD c hc : ℂ → ℂ) z) := by
  rw [homPD_apply, homPD_apply, map_mul, Complex.conj_ofReal]

theorem inwardConormalWithin_congr_fun
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U V : ℂ → M}
    (S : Set ℂ) (z : ℂ) (h : U = V) :
    (inwardConormalWithin g U S z : E) = (inwardConormalWithin g V S z : E) := by
  subst h
  rfl

theorem inwardConormalWithin_congr_pt
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M)
    (S : Set ℂ) {z w : ℂ} (h : z = w) :
    (inwardConormalWithin g U S z : E) = (inwardConormalWithin g U S w : E) := by
  subst h
  rfl

end Main

section Adapter

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M]

theorem injective_mfderivWithin_comp_homPD {F : ℂ → M} {c : ℝ} (hc : 0 < c) {p R : ℝ}
    (hR : 0 < R) (hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 F (closedHalfDisk p R))
    (hiF : ∀ z ∈ closedHalfDisk p R, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F (closedHalfDisk p R) z)) :
    ∀ z ∈ closedHalfDisk (p / c) (R / c), Function.Injective
      (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (F ∘ (homPD c hc.ne' : ℂ → ℂ))
        (closedHalfDisk (p / c) (R / c)) z) := by
  have hmapsC : MapsTo (homPD c hc.ne' : ℂ → ℂ) (closedHalfDisk (p / c) (R / c))
      (closedHalfDisk p R) := fun z hz => by
    rw [homPD_apply]
    exact hom_mem_closedHalfDisk hc hz
  intro z hz v w hvw
  have hFd : MDifferentiableWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F (closedHalfDisk p R)
      (homPD c hc.ne' z) := (hF.mdifferentiableOn (by simp)) _ (hmapsC hz)
  have hU := uniqueMDiffOn_closedHalfDisk (p / c) (div_pos hR hc) z hz
  have e1 := mfderivWithin_comp_homPD (F := F) hc hFd hmapsC hU v
  have e2 := mfderivWithin_comp_homPD (F := F) hc hFd hmapsC hU w
  have hvw' : (show ℂ →L[ℝ] E from mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E)
      (F ∘ (homPD c hc.ne' : ℂ → ℂ)) (closedHalfDisk (p / c) (R / c)) z) v =
      (show ℂ →L[ℝ] E from mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E)
      (F ∘ (homPD c hc.ne' : ℂ → ℂ)) (closedHalfDisk (p / c) (R / c)) z) w := hvw
  rw [e1, e2] at hvw'
  exact hiF _ (hmapsC hz) (smul_right_injective E hc.ne' hvw')

omit [ChartedSpace E M] in
theorem bijective_mfderiv_comp_homPD {c : ℝ} (hc : 0 < c) {p R : ℝ} {ψ : ℂ → ℂ}
    (hψ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ (openHalfDisk p R))
    (hbψ : ∀ z ∈ (openHalfDisk p R : Set ℂ),
      Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z)) :
    ∀ z ∈ (openHalfDisk (p / c) (R / c) : Set ℂ), Function.Bijective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ ∘ (homPD c hc.ne' : ℂ → ℂ)) z) := by
  intro z hz
  have hmem : (homPD c hc.ne' : ℂ → ℂ) z ∈ (openHalfDisk p R : Set ℂ) := by
    rw [homPD_apply]
    exact hom_mem_openHalfDisk hc hz
  have hdψ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (homPD c hc.ne' z) :=
    (hψ.contMDiffAt ((openHalfDisk p R).isOpen.mem_nhds hmem)).mdifferentiableAt (by simp)
  have hdχ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (homPD c hc.ne' : ℂ → ℂ) z :=
    (contMDiff_homPD c hc.ne').contMDiffAt.mdifferentiableAt (by simp)
  rw [mfderiv_comp z hdψ hdχ]
  exact (hbψ _ hmem).comp (bijective_mfderiv_homPD c hc.ne' z)

variable [IsManifold 𝓘(ℝ, E) ∞ M]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem fold_sum_ne_zero_of_eq {x y x' y' : M} (u : TangentSpace 𝓘(ℝ, E) x)
    (v : TangentSpace 𝓘(ℝ, E) y) (u' : TangentSpace 𝓘(ℝ, E) x') (v' : TangentSpace 𝓘(ℝ, E) y')
    (hu : (u' : E) = (u : E)) (hv : (v' : E) = (v : E))
    (h : u + tangentSpaceCast 𝓘(ℝ, E) y x v ≠ 0) :
    u' + tangentSpaceCast 𝓘(ℝ, E) y' x' v' ≠ 0 := by
  intro h0
  apply h
  have h1 : (show E from u') + (show E from v') = 0 := h0
  have h2 : (show E from u) + (show E from v) = 0 := by
    rw [← hu, ← hv]
    exact h1
  exact h2

theorem conormal_comp_homPD_one (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {F : ℂ → M} {c : ℝ}
    (hc : 0 < c) {p R : ℝ}
    (hR : 0 < R) (hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 F (closedHalfDisk p R)) :
    (inwardConormalWithin g (F ∘ (homPD c hc.ne' : ℂ → ℂ))
      (closedHalfDisk (p / c) (R / c)) ((p / c : ℝ) : ℂ) : E) =
      (inwardConormalWithin g F (closedHalfDisk p R) (p : ℂ) : E) := by
  have hRc : 0 < R / c := div_pos hR hc
  have hχp' : (homPD c hc.ne' : ℂ → ℂ) ((p / c : ℝ) : ℂ) = (p : ℂ) := by
    rw [homPD_apply]
    push_cast
    field_simp [hc.ne']
  have hχfun : (homPD c hc.ne' : ℂ → ℂ) = fun w : ℂ => c • w := by
    funext w
    rw [homPD_apply, Complex.real_smul]
  have hscale_pt : c • (((p / c : ℝ) : ℂ)) = (p : ℂ) := by
    simpa only [hχfun] using hχp'
  have hp'H : ((p / c : ℝ) : ℂ) ∈ closedHalfDisk (p / c) (R / c) :=
    ⟨by simp, by simpa using hRc.le⟩
  have hmem : c • (((p / c : ℝ) : ℂ)) ∈ closedHalfDisk p R := by
    rw [hscale_pt]
    exact ⟨by simp, by simpa using hR.le⟩
  have hFd : MDifferentiableWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F (closedHalfDisk p R)
      (c • (((p / c : ℝ) : ℂ))) :=
    (hF.mdifferentiableOn (by simp)) _ hmem
  have hU : UniqueMDiffWithinAt 𝓘(ℝ, ℂ) (c⁻¹ • closedHalfDisk p R)
      (((p / c : ℝ) : ℂ)) := by
    rw [inv_smul_closedHalfDisk hc]
    exact uniqueMDiffOn_closedHalfDisk (p / c) hRc _ hp'H
  have hmain := inwardConormalWithin_comp_smul (g := g) hc hFd hU
  rw [inv_smul_closedHalfDisk hc, hscale_pt, ← hχfun] at hmain
  exact hmain

theorem fold_ne_zero_comp_homPD (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {a : C(closedDisk, M)}
    {c : ℝ} (hc : 0 < c) {p R : ℝ} (hR : 0 < R)
    (hs1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension a) (closedHalfDisk p R))
    (hs2 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension a ∘ conj) (closedHalfDisk p R))
    (hfd : inwardConormalWithin g (diskExtension a) (closedHalfDisk p R) (p : ℂ) +
      tangentSpaceCast 𝓘(ℝ, E) ((diskExtension a ∘ conj) (p : ℂ)) (diskExtension a (p : ℂ))
        (inwardConormalWithin g (diskExtension a ∘ conj) (closedHalfDisk p R) (p : ℂ)) ≠ 0) :
    inwardConormalWithin g (diskExtension a ∘ (homPD c hc.ne' : ℂ → ℂ))
        (closedHalfDisk (p / c) (R / c)) ((p / c : ℝ) : ℂ) +
      tangentSpaceCast 𝓘(ℝ, E)
        ((diskExtension a ∘ (homPD c hc.ne' : ℂ → ℂ) ∘ conj) ((p / c : ℝ) : ℂ))
        ((diskExtension a ∘ (homPD c hc.ne' : ℂ → ℂ)) ((p / c : ℝ) : ℂ))
        (inwardConormalWithin g (diskExtension a ∘ (homPD c hc.ne' : ℂ → ℂ) ∘ conj)
          (closedHalfDisk (p / c) (R / c)) ((p / c : ℝ) : ℂ)) ≠ 0 := by
  have hfun : diskExtension a ∘ (homPD c hc.ne' : ℂ → ℂ) ∘ conj =
      (diskExtension a ∘ conj) ∘ (homPD c hc.ne' : ℂ → ℂ) := by
    funext z
    simp only [Function.comp_apply, homPD_conj]
  have h1 := conormal_comp_homPD_one g hc hR hs1
  have h2 := inwardConormalWithin_congr_fun g (closedHalfDisk (p / c) (R / c))
    ((p / c : ℝ) : ℂ) hfun
  have h3 := conormal_comp_homPD_one g hc hR hs2
  exact fold_sum_ne_zero_of_eq _ _ _ _ h1 (h2.trans h3) hfd

theorem reparametrized_fold_competitor [FiniteDimensional ℝ E] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {U₀ : ℂ → M} (hU₀ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U₀ (Metric.ball (0 : ℂ) 1))
    (hconf₀ : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g U₀ z)
    (htension₀ : ∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension g U₀ z = 0)
    (a : C(closedDisk, M))
    (haLip : ∃ L : ℝ≥0, ∀ z w : closedDisk,
      riemannianEDistOf g (a z) (a w) ≤ (L : ℝ≥0∞) * edist z w)
    (hfold : HasReparametrizedFold g a U₀) :
    ∃ v : C(closedDisk, M),
      (∃ K : ℝ≥0, ∀ z w : closedDisk, riemannianEDistOf g (v z) (v w) ≤ (K : ℝ≥0∞) * edist z w) ∧
      diskTrace v = diskTrace a ∧ riemannianDiskArea g v < riemannianDiskArea g a := by
  have hlc : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have h3 : T3Space M := inferInstance
  obtain ⟨L, hL⟩ := haLip
  obtain ⟨p, R, ψ₁, ψ₂, hR, hpR, hs1, hs2, hi1, hi2, hψ₁, hψ₂, hm₁, hm₂, hb₁, hb₂, he₁, he₂,
    hfd⟩ := hfold
  have hs0 : 0 < ‖(p : ℂ)‖ + R := add_pos_of_nonneg_of_pos (norm_nonneg _) hR
  obtain ⟨c, hsc, hc1⟩ : ∃ c : ℝ, ‖(p : ℂ)‖ + R < c ∧ c < 1 :=
    ⟨(‖(p : ℂ)‖ + R + 1) / 2, by linarith, by linarith⟩
  have hc : 0 < c := hs0.trans hsc
  have hmapsC : MapsTo (homPD c hc.ne' : ℂ → ℂ) (closedHalfDisk (p / c) (R / c))
      (closedHalfDisk p R) := fun z hz => by
    rw [homPD_apply]
    exact hom_mem_closedHalfDisk hc hz
  have hmapsO : MapsTo (homPD c hc.ne' : ℂ → ℂ) (openHalfDisk (p / c) (R / c))
      (openHalfDisk p R) := fun z hz => by
    rw [homPD_apply]
    exact hom_mem_openHalfDisk hc hz
  have hχsm := contMDiff_homPD c hc.ne'
  have hχsm1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (homPD c hc.ne' : ℂ → ℂ) Set.univ :=
    (hχsm.of_le (by simp)).contMDiffOn
  have hfun : diskExtension a ∘ (homPD c hc.ne' : ℂ → ℂ) ∘ conj =
      (diskExtension a ∘ conj) ∘ (homPD c hc.ne' : ℂ → ℂ) := by
    funext z
    simp only [Function.comp_apply, homPD_conj]
  have hU' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension a ∘ (homPD c hc.ne' : ℂ → ℂ))
      (closedHalfDisk (p / c) (R / c)) := hs1.comp (hχsm1.mono (subset_univ _)) hmapsC
  have hUr' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1
      (diskExtension a ∘ (homPD c hc.ne' : ℂ → ℂ) ∘ conj) (closedHalfDisk (p / c) (R / c)) := by
    rw [hfun]
    exact hs2.comp (hχsm1.mono (subset_univ _)) hmapsC
  have hi' := injective_mfderivWithin_comp_homPD hc hR hs1 hi1
  have hir' : ∀ z ∈ closedHalfDisk (p / c) (R / c), Function.Injective
      (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension a ∘ (homPD c hc.ne' : ℂ → ℂ) ∘ conj)
        (closedHalfDisk (p / c) (R / c)) z) := by
    rw [hfun]
    exact injective_mfderivWithin_comp_homPD hc hR hs2 hi2
  have hψ₁' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ψ₁ ∘ (homPD c hc.ne' : ℂ → ℂ))
      (openHalfDisk (p / c) (R / c)) := hψ₁.comp hχsm.contMDiffOn hmapsO
  have hψ₂' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ψ₂ ∘ (homPD c hc.ne' : ℂ → ℂ))
      (openHalfDisk (p / c) (R / c)) := hψ₂.comp hχsm.contMDiffOn hmapsO
  have he₁' : EqOn (diskExtension a ∘ (homPD c hc.ne' : ℂ → ℂ))
      (U₀ ∘ (ψ₁ ∘ (homPD c hc.ne' : ℂ → ℂ))) (openHalfDisk (p / c) (R / c)) :=
    fun z hz => he₁ (hmapsO hz)
  have he₂' : EqOn (diskExtension a ∘ (homPD c hc.ne' : ℂ → ℂ) ∘ conj)
      (U₀ ∘ (ψ₂ ∘ (homPD c hc.ne' : ℂ → ℂ))) (openHalfDisk (p / c) (R / c)) := by
    intro z hz
    have h := he₂ (hmapsO hz)
    change diskExtension a (conj ((homPD c hc.ne' : ℂ → ℂ) z)) = _ at h
    change diskExtension a ((homPD c hc.ne' : ℂ → ℂ) (conj z)) = _
    rw [homPD_conj]
    exact h
  have hsrc : Metric.closedBall (0 : ℂ) 1 ⊆ (homPD c hc.ne').source := fun z _ => by
    rw [homPD_source]
    exact mem_univ z
  have hinside : (homPD c hc.ne' : ℂ → ℂ) '' Metric.closedBall (0 : ℂ) 1 ⊆
      Metric.ball (0 : ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    rw [homPD_apply, Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc.le]
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz
    nlinarith [norm_nonneg z]
  have hpR' : ‖((p / c : ℝ) : ℂ)‖ + R / c < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hc, ← add_div,
      div_lt_one hc]
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hsc
  obtain ⟨v, K, -, -, -, -, -, -, hvL, hvtr, -, hvA⟩ :=
    exists_better_competitor_of_fold_seam g a hL (W := Set.univ) (Set.subset_univ _)
      (homPD c hc.ne') hsrc hinside U₀ (ψ₁ ∘ (homPD c hc.ne' : ℂ → ℂ))
      (ψ₂ ∘ (homPD c hc.ne' : ℂ → ℂ)) hU₀ hconf₀ htension₀ (div_pos hR hc) hpR' hU' hUr'
      hi' hir' hψ₁' hψ₂' (hm₁.comp hmapsO) (hm₂.comp hmapsO)
      (bijective_mfderiv_comp_homPD hc hψ₁ hb₁) (bijective_mfderiv_comp_homPD hc hψ₂ hb₂)
      he₁' he₂' (by rw [interior_univ]; exact Set.mem_univ _)
      (fold_ne_zero_comp_homPD g hc hR hs1 hs2 hfd)
  exact ⟨v, ⟨K, hvL⟩, hvtr, hvA⟩

end Adapter

end DifferentialGeometry.Geometry
