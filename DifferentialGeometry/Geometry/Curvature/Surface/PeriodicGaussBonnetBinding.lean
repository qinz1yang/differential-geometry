module

public import DifferentialGeometry.Geometry.Curvature.Surface.PeriodicGaussBonnet
public import DifferentialGeometry.Geometry.Exponential.Flat.TorusType
public import Mathlib.RingTheory.TotallySplit
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.TotallySplit
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Function
open scoped Manifold ContDiff Topology

namespace Bundle.ContMDiffRiemannianMetric

section Cover

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] {n : ℕ∞ω}

end Cover

section Torus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem linearIndependent_standard_preimages (T : E ≃L[ℝ] ℝ × ℝ) :
    LinearIndependent ℝ ![T.symm (1, 0), T.symm (0, 1)] := by
  refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
  have h := congrArg T hst
  rw [map_add, map_smul, map_smul, T.apply_symm_apply, T.apply_symm_apply, map_zero] at h
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero,
    zero_add, Prod.mk_eq_zero] at h
  exact h

private theorem addCircle_pair_standard_periods (T : E ≃L[ℝ] ℝ × ℝ) (y : E) :
    (((((T (y + T.symm (1, 0))).1 : ℝ) : AddCircle (1 : ℝ)),
        (((T (y + T.symm (1, 0))).2 : ℝ) : AddCircle (1 : ℝ))) =
      ((((T y).1 : ℝ) : AddCircle (1 : ℝ)), (((T y).2 : ℝ) : AddCircle (1 : ℝ)))) ∧
    (((((T (y + T.symm (0, 1))).1 : ℝ) : AddCircle (1 : ℝ)),
        (((T (y + T.symm (0, 1))).2 : ℝ) : AddCircle (1 : ℝ))) =
      ((((T y).1 : ℝ) : AddCircle (1 : ℝ)), (((T y).2 : ℝ) : AddCircle (1 : ℝ)))) := by
  constructor <;>
    simp only [map_add, T.apply_symm_apply, Prod.fst_add, Prod.snd_add, add_zero,
      AddCircle.coe_add_period]

private theorem injective_mfderiv_addCircle_pair (T : E ≃L[ℝ] ℝ × ℝ) (y : E)
    (h₁ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
      (fun z => (((T z).1 : ℝ) : AddCircle (1 : ℝ))) y)
    (h₂ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
      (fun z => (((T z).2 : ℝ) : AddCircle (1 : ℝ))) y) :
    Injective (mfderiv 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (fun z => ((((T z).1 : ℝ) : AddCircle (1 : ℝ)),
        (((T z).2 : ℝ) : AddCircle (1 : ℝ)))) y) := by
  intro u u' h
  rw [mfderiv_prodMk h₁ h₂] at h
  have e1 := DifferentialGeometry.Geometry.Exponential.Flat.eq_of_mfderiv_addCircle_coe_eq
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (T : E →L[ℝ] ℝ × ℝ)) y u u'
    (congrArg Prod.fst h)
  have e2 := DifferentialGeometry.Geometry.Exponential.Flat.eq_of_mfderiv_addCircle_coe_eq
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (T : E →L[ℝ] ℝ × ℝ)) y u u'
    (congrArg Prod.snd h)
  exact T.injective (Prod.ext e1 e2)

variable [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ∞ω}

theorem sectionalCurvature_eq_zero_of_diffeomorph_addCircle_prod (hE : Module.finrank ℝ E = 2)
    (k : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (hn : (2 : ℕ∞ω) ≤ n)
    (Φ : (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ≃ₘ⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ), I⟯ M)
    (hK : ∀ x v w, 0 ≤ k.sectionalCurvature x v w) :
    ∀ x v w, k.sectionalCurvature x v w = 0 := by
  have : IsManifold I 3 M := IsManifold.of_le (n := ∞) (by decide)
  let T : E ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  let L₁ : E →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (T : E →L[ℝ] ℝ × ℝ)
  let L₂ : E →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (T : E →L[ℝ] ℝ × ℝ)
  let pair : E → AddCircle (1 : ℝ) × AddCircle (1 : ℝ) := fun z =>
    ((((T z).1 : ℝ) : AddCircle (1 : ℝ)), (((T z).2 : ℝ) : AddCircle (1 : ℝ)))
  have h₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun z => (((T z).1 : ℝ) : AddCircle (1 : ℝ))) :=
    AddCircle.contMDiff_coe.comp L₁.contDiff.contMDiff
  have h₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun z => (((T z).2 : ℝ) : AddCircle (1 : ℝ))) :=
    AddCircle.contMDiff_coe.comp L₂.contDiff.contMDiff
  have hpair : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ pair := h₁.prodMk h₂
  let cov : E → M := fun z => Φ (pair z)
  have hcovs : ContMDiff 𝓘(ℝ, E) I ∞ cov := Φ.contMDiff.comp hpair
  have hpair_inj : ∀ y, Injective (mfderiv 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) pair y) :=
    fun y => injective_mfderiv_addCircle_pair T y
      (h₁.mdifferentiableAt (by decide)) (h₂.mdifferentiableAt (by decide))
  have hcov_inj : ∀ y, Injective (mfderiv 𝓘(ℝ, E) I cov y) := by
    intro y
    have hcomp : mfderiv 𝓘(ℝ, E) I cov y =
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I Φ (pair y)).comp
          (mfderiv 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) pair y) :=
      mfderiv_comp (f := pair) (g := Φ) y (Φ.contMDiff.mdifferentiable (by decide) (pair y))
        (hpair.mdifferentiable (by decide) y)
    rw [hcomp, ContinuousLinearMap.coe_comp]
    exact ((Φ.mfderivToContinuousLinearEquiv (by decide) (pair y)).injective).comp
      (hpair_inj y)
  have hcov : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ cov :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv cov hcovs
      hcov_inj rfl
  have hsurj : Surjective cov := by
    intro x
    obtain ⟨⟨a, b⟩, hab⟩ := Φ.toEquiv.surjective x
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective b
    refine ⟨T.symm (s, t), ?_⟩
    simp only [cov, pair, ContinuousLinearEquiv.apply_symm_apply]
    exact hab
  have hT₁ : T (T.symm (1, 0)) = (1, 0) := T.apply_symm_apply _
  have hT₂ : T (T.symm (0, 1)) = (0, 1) := T.apply_symm_apply _
  have hli : LinearIndependent ℝ ![T.symm (1, 0), T.symm (0, 1)] :=
    linearIndependent_standard_preimages T
  have hper₁ : ∀ y, cov (y + T.symm (1, 0)) = cov y := by
    intro y
    exact congrArg Φ (addCircle_pair_standard_periods T y).1
  have hper₂ : ∀ y, cov (y + T.symm (0, 1)) = cov y := by
    intro y
    exact congrArg Φ (addCircle_pair_standard_periods T y).2
  exact sectionalCurvature_eq_zero_of_periodic_cover hE k hn hcov hsurj hli hper₁ hper₂ hK

end Torus

end Bundle.ContMDiffRiemannianMetric
