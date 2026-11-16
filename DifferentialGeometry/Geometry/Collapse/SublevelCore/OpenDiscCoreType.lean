module

public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphInterior
public import DifferentialGeometry.Topology.VectorBundle.DiscRadiusDiffeomorph
public import DifferentialGeometry.Topology.VectorBundle.DiscBundle
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology.VectorBundle

variable {EB F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [IsContMDiffRiemannianBundle IB ∞ F V]

variable (IB) in
include IB in
theorem continuous_fiberNorm : Continuous (fun z : TotalSpace F V => ‖z.2‖) := by
  have h := (contMDiff_fiberRadiusSquared (IB := IB) (F := F) (V := V)).continuous.sqrt
  simpa only [fiberRadiusSquared, ← norm_eq_sqrt_real_inner] using h

variable (IB) in
include IB in
theorem interior_closedDisc_eq_openDisc {T : ℝ} (hT : 0 < T) :
    interior {z : TotalSpace F V | ‖z.2‖ ≤ T} = {z | ‖z.2‖ < T} :=
  DifferentialGeometry.VectorBundle.interior_closedDisc_eq_openDisc
    (continuous_fiberNorm IB (F := F) (V := V)) hT

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

theorem exists_partialDiffeomorph_discCore_interior
    (e : Diffeomorph (IB.prod 𝓘(ℝ, F)) IN (TotalSpace F V) N ∞) {T : ℝ} (hT : 0 < T) :
    ∃ Ψ : PartialDiffeomorph IN (IB.prod 𝓘(ℝ, F)) N (TotalSpace F V) ∞,
      Ψ.source = interior {x : N | ‖(e.symm x).2‖ ≤ T} ∧ Ψ.target = univ := by
  let Q : TotalSpace F V → ℝ := fun z => (T⁻¹) ^ 2 * fiberRadiusSquared z
  have hQ : ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞ Q :=
    contMDiff_const.mul (contMDiff_fiberRadiusSquared (IB := IB) (F := F) (V := V))
  have hQ0 : ∀ z, 0 ≤ Q z := fun z =>
    mul_nonneg (sq_nonneg _) (real_inner_self_nonneg (x := z.2))
  have hQsmul : ∀ (c : ℝ) (z : TotalSpace F V), Q ⟨z.proj, c • z.snd⟩ = c ^ 2 * Q z := by
    intro c z
    change (T⁻¹) ^ 2 * inner ℝ (c • z.2) (c • z.2) = c ^ 2 * ((T⁻¹) ^ 2 * inner ℝ z.2 z.2)
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  obtain ⟨Ψ₀, hΨ₀s, hΨ₀t, -, -⟩ := VectorBundle.exists_openDisk_partialDiffeomorph Q hQ hQ0 hQsmul
  have hQdisc : {z : TotalSpace F V | Q z < 1} = {z | ‖z.2‖ < T} := by
    ext z
    change (T⁻¹) ^ 2 * inner ℝ z.2 z.2 < 1 ↔ ‖z.2‖ < T
    rw [real_inner_self_eq_norm_sq, ← mul_pow, inv_mul_eq_div]
    constructor
    · intro h
      have h1 : ‖z.2‖ / T < 1 := by
        by_contra hge
        push Not at hge
        nlinarith
      rwa [div_lt_one hT] at h1
    · intro h
      have h1 : ‖z.2‖ / T < 1 := (div_lt_one hT).mpr h
      have h0 : 0 ≤ ‖z.2‖ / T := div_nonneg (norm_nonneg _) hT.le
      nlinarith
  set O : Set N := interior {x : N | ‖(e.symm x).2‖ ≤ T} with hOdef
  have hOimg : e.symm '' O = {z : TotalSpace F V | ‖z.2‖ < T} := by
    have hpre : {x : N | ‖(e.symm x).2‖ ≤ T} = e.symm ⁻¹' {z : TotalSpace F V | ‖z.2‖ ≤ T} :=
      rfl
    have hint : interior (e.symm ⁻¹' {z : TotalSpace F V | ‖z.2‖ ≤ T}) =
        e.symm ⁻¹' interior {z : TotalSpace F V | ‖z.2‖ ≤ T} :=
      (e.symm.toHomeomorph.preimage_interior _).symm
    rw [hOdef, hpre, hint, interior_closedDisc_eq_openDisc IB hT]
    exact image_preimage_eq _ e.symm.surjective
  obtain ⟨Φ₀, hΦ₀s, hΦ₀t, hΦ₀⟩ := Topology.Manifold.exists_partialDiffeomorph_restrict
    e.symm.toPartialDiffeomorph isOpen_interior (subset_univ O)
  refine ⟨Φ₀.trans Ψ₀, ?_, ?_⟩
  · rw [PartialDiffeomorph.trans_source, hΦ₀s, hΨ₀s, hQdisc]
    refine inter_eq_left.mpr fun x hx => ?_
    change Φ₀ x ∈ {z : TotalSpace F V | ‖z.2‖ < T}
    rw [hΦ₀, ← hOimg]
    exact ⟨x, hx, rfl⟩
  · apply eq_univ_of_forall
    intro w
    have hw : w ∈ Ψ₀.target := by rw [hΨ₀t]; exact mem_univ w
    refine ⟨hw, ?_⟩
    change Ψ₀.symm w ∈ Φ₀.target
    have h1 : Ψ₀.symm w ∈ Ψ₀.source := Ψ₀.toPartialEquiv.map_target hw
    have hOimg' : e.symm.toPartialDiffeomorph '' O = {z : TotalSpace F V | ‖z.2‖ < T} := hOimg
    rw [hΦ₀t, hOimg', ← hQdisc, ← hΨ₀s]
    exact h1

end DifferentialGeometry.Geometry.Collapse
