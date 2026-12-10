module

public import DifferentialGeometry.Geometry.Hyperbolic.CkRigidity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CompGeometry
public import DifferentialGeometry.Geometry.Metric.CkCloseness
public import DifferentialGeometry.Topology.Manifold.Diffeomorph
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

public section

section

open DifferentialGeometry.Geometry.Metric

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Metric.Convergence
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem fixedPullback_inverse_eq (H : FiniteVolumeHyperbolicModel.{u})
    (e : H.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ H.Carrier) (U : Opens H.Carrier)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (e.symm : H.Carrier → H.Carrier)
      (diffImage H e U))
    (hinj : ∀ y ∈ diffImage H e U,
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) (e.symm : H.Carrier → H.Carrier) y)) :
    Convergence.fixedDomainPullbackMetric e U (diffImage H e U) (subset_diffImage H e U)
        (pullbackRestrict H (scaleMetric (I := 𝓡 3) 1 one_pos H.metric)
          (e.symm : H.Carrier → H.Carrier) (diffImage H e U) hf hinj) =
      H.metric.restrictOpen U := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Convergence.fixedDomainPullbackMetric_inner]
  have hR := SmoothRiemannianMetric.pullbackOfImmersion_inner (I := 𝓡 3)
    (scaleMetric (I := 𝓡 3) 1 one_pos H.metric)
    (fun z : diffImage H e U => (e.symm : H.Carrier → H.Carrier) z)
    (Pullback.contMDiff_restrict _ _ hf)
    (fun z => immersion_restrict_inj H _ _ hf hinj z) ⟨e x, x, x.2, rfl⟩
    (mfderiv (𝓡 3) (𝓡 3) (e : H.Carrier → H.Carrier) x v)
    (mfderiv (𝓡 3) (𝓡 3) (e : H.Carrier → H.Carrier) x w)
  have e1 := Pullback.mfderiv_comp_val (e.symm : H.Carrier → H.Carrier) (diffImage H e U) hf
    ⟨e x, x, x.2, rfl⟩ (mfderiv (𝓡 3) (𝓡 3) (e : H.Carrier → H.Carrier) x v)
  have e2 := Pullback.mfderiv_comp_val (e.symm : H.Carrier → H.Carrier) (diffImage H e U) hf
    ⟨e x, x, x.2, rfl⟩ (mfderiv (𝓡 3) (𝓡 3) (e : H.Carrier → H.Carrier) x w)
  refine hR.trans ((congrArg₂ (fun a b => (scaleMetric (I := 𝓡 3) 1 one_pos H.metric).inner
    (e.symm (e x)) a b) e1 e2).trans ?_)
  have hv : mfderiv (𝓡 3) (𝓡 3) (e.symm : H.Carrier → H.Carrier) (e x)
      (mfderiv (𝓡 3) (𝓡 3) (e : H.Carrier → H.Carrier) x v) = v := by
    exact DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.mfderiv_symm_self e (x : H.Carrier) v
  have hw : mfderiv (𝓡 3) (𝓡 3) (e.symm : H.Carrier → H.Carrier) (e x)
      (mfderiv (𝓡 3) (𝓡 3) (e : H.Carrier → H.Carrier) x w) = w := by
    exact DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.mfderiv_symm_self e (x : H.Carrier) w
  rw [scaleMetric_inner, one_mul, SmoothRiemannianMetric.restrictOpen_inner]
  change H.metric.inner (e.symm (e x))
    (mfderiv (𝓡 3) (𝓡 3) (e.symm : H.Carrier → H.Carrier) (e x)
      (mfderiv (𝓡 3) (𝓡 3) (e : H.Carrier → H.Carrier) x v))
    (mfderiv (𝓡 3) (𝓡 3) (e.symm : H.Carrier → H.Carrier) (e x)
      (mfderiv (𝓡 3) (𝓡 3) (e : H.Carrier → H.Carrier) x w)) =
    H.metric.inner (x : H.Carrier) v w
  rw [hv, hw, Diffeomorph.symm_apply_apply]

theorem ckErr_inverse (H : FiniteVolumeHyperbolicModel.{u}) (U : Opens H.Carrier) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : H.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ H.Carrier,
      (∀ j : ℕ, j ≤ m → ∀ y ∈ e '' (U : Set H.Carrier),
        Geometry.Hyperbolic.ckErr H H.metric 1 (e.symm : H.Carrier → H.Carrier) j y < δ) →
      ∀ j : ℕ, j ≤ m → ∀ x ∈ (U : Set H.Carrier),
        Geometry.Hyperbolic.ckErr H H.metric 1 (e : H.Carrier → H.Carrier) j x < ε := by
  obtain ⟨δ, hδ, h3⟩ := three_metric_closeness (M := U) m ε hε
  refine ⟨δ, hδ, fun e hF j hj x hx => ?_⟩
  have he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (e : H.Carrier → H.Carrier) U :=
    e.contMDiff.contMDiffOn
  have hinje : ∀ y ∈ (U : Set H.Carrier),
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) (e : H.Carrier → H.Carrier) y) :=
    fun y _ => Diffeomorph.injective_mfderiv e y
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (e.symm : H.Carrier → H.Carrier)
      (diffImage H e U) := e.symm.contMDiff.contMDiffOn
  have hinjf : ∀ y ∈ diffImage H e U,
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) (e.symm : H.Carrier → H.Carrier) y) :=
    fun y _ => Diffeomorph.injective_mfderiv e.symm y
  have hid := fixedPullback_inverse_eq H e U hf hinjf
  have hK := pullbackRestrict_self_eq_fixed H e U he hinje
  have key := h3 (H.metric.restrictOpen U) (H.metric.restrictOpen U)
    (pullbackRestrict H (scaleMetric (I := 𝓡 3) 1 one_pos H.metric)
      (e : H.Carrier → H.Carrier) U he hinje)
    (fun y r _ => by
      have h0 : metricDerivNorm (I := 𝓡 3) r (H.metric.restrictOpen U) (H.metric.restrictOpen U)
          (H.metric.restrictOpen U) y = 0 := by
        unfold metricDerivNorm metricDiffCovDerivAt
        rw [sub_self]
        have hz : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := 𝓡 3)
            (H.metric.restrictOpen U) y (r + 2) 0 = 0 :=
          ((DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SMetricData (I := 𝓡 3)
            (H.metric.restrictOpen U) y (r + 2)).inner_self_eq_zero_iff 0).2 rfl
        rw [hz, Real.sqrt_zero]
      rw [h0]; exact hδ)
    (fun y r hr => by
      rw [← hid, hK, Convergence.metricDerivNorm_fixedDomainPullback e U (diffImage H e U)
        (subset_diffImage H e U) _ _ _ r y,
        ← metricPullbackError_eq_metricDerivNorm H H.metric 1 one_pos (e.symm : H.Carrier → H.Carrier)
          (diffImage H e U) hf hinjf r ⟨e y, y, y.2, rfl⟩]
      exact hF r hr (e y) ⟨y, y.2, rfl⟩) ⟨x, hx⟩ j hj
  rw [metricPullbackError_eq_metricDerivNorm H H.metric 1 one_pos (e : H.Carrier → H.Carrier) U he hinje
    j ⟨x, hx⟩]
  exact key

end DifferentialGeometry.RicciFlow.LongTime

end

open DifferentialGeometry.Geometry.Metric.Convergence

open DifferentialGeometry.Geometry.Exponential

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem ckErr_of_chartJets (H : FiniteVolumeHyperbolicModel.{u})
    (hchart : ∀ (A : CkAtlas (𝓡 3) H.Carrier) (D : Set H.Carrier) (k : ℕ) (ε : ℝ),
      IsCompact D → D ⊆ A.cover → 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (F : H.Carrier → H.Carrier) (O : Set H.Carrier), IsOpen O → D ⊆ O →
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ F O → CkCloseInAtlas A D (k + 1) δ F →
          ∀ j : ℕ, j ≤ k → ∀ q ∈ D, Geometry.Hyperbolic.ckErr H H.metric 1 F j q ≤ ε)
    (A : CkAtlas (𝓡 3) H.Carrier) (D D' : Set H.Carrier) (B : Opens H.Carrier)
    (hD'c : IsCompact D') (hD'D : D' ⊆ interior D) (hD'A : D' ⊆ A.cover) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (Ψ : ℝ → ℝ → H.Carrier → H.Carrier) (W : ℝ → H.Carrier → H.Carrier),
      ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞
        (fun q : (ℝ × ℝ) × H.Carrier => Ψ q.1.1 q.1.2 q.2) →
      (∀ s y, Ψ s s y = y) → (∀ s t u y, Ψ t u (Ψ s t y) = Ψ s u y) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D, Ψ 0 t x = W t x) →
      (∀ t ∈ Icc (0 : ℝ) 1, CkCloseInAtlas A D (k + 1) ε₀ (W t)) →
      (∀ μ ∈ Icc (0 : ℝ) 1, ∀ p ∈ (B : Set H.Carrier), Ψ μ 0 p ∈ D') →
      ∀ μ ∈ Icc (0 : ℝ) 1, ∀ j : ℕ, j ≤ k → ∀ p ∈ (B : Set H.Carrier),
        Geometry.Hyperbolic.ckErr H H.metric 1 (fun x => Ψ μ 0 x) j p ≤ ε := by
  obtain ⟨δi, hδi, hinv⟩ := ckErr_inverse H B k hε
  obtain ⟨δc, hδc, hfwd⟩ := hchart A D' k (δi / 2) hD'c hD'A (by positivity)
  refine ⟨δc, hδc, fun Ψ W hΨ hself hcoc hW hjets hloc μ hμ j hj p hp => ?_⟩
  have hsm : ∀ a b : ℝ, ContMDiff (𝓡 3) (𝓡 3) ∞ (fun x : H.Carrier => Ψ a b x) := fun a b =>
    hΨ.comp (contMDiff_const (c := ((a, b) : ℝ × ℝ)).prodMk contMDiff_id)
  let e : H.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ H.Carrier :=
    { toEquiv :=
        { toFun := fun x => Ψ μ 0 x
          invFun := fun y => Ψ 0 μ y
          left_inv := fun x => by
            change Ψ 0 μ (Ψ μ 0 x) = x
            rw [hcoc μ 0 μ x, hself]
          right_inv := fun y => by
            change Ψ μ 0 (Ψ 0 μ y) = y
            rw [hcoc 0 μ 0 y, hself] }
      contMDiff_toFun := hsm μ 0
      contMDiff_invFun := hsm 0 μ }
  have hsymm : (e.symm : H.Carrier → H.Carrier) = fun y => Ψ 0 μ y := rfl
  have hone : ∀ j ≤ k, ∀ y ∈ e '' (B : Set H.Carrier),
      Geometry.Hyperbolic.ckErr H H.metric 1 (e.symm : H.Carrier → H.Carrier) j y < δi := by
    rintro j' hj' y ⟨p', hp', rfl⟩
    have hDcl : CkCloseInAtlas A D' (k + 1) δc (fun y => Ψ 0 μ y) :=
      CkCloseInAtlas_congr (O := interior D) isOpen_interior hD'D
        (fun z hz => (hW μ hμ z (interior_subset hz)).symm)
        (fun i x hx hxD => hjets μ hμ i x hx (interior_subset (hD'D hxD)))
    have := hfwd (fun y => Ψ 0 μ y) (interior D) isOpen_interior hD'D (hsm 0 μ).contMDiffOn hDcl
      j' hj' (e p') (hloc μ hμ p' hp')
    rw [hsymm]
    exact lt_of_le_of_lt this (by linarith)
  exact (hinv e hone j hj p hp).le

end DifferentialGeometry.RicciFlow.LongTime
