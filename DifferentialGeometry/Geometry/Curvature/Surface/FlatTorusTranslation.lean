module

public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DifferentialGeometry.Geometry.Comparison.Toponogov.ComparisonAngle
public import DifferentialGeometry.Geometry.Comparison.Distortion
public import Mathlib.Algebra.Order.Star.Real
public import DifferentialGeometry.Analysis.InnerProductSpace.OneAddInner
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceFactorGeometry
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceTopology
public import DifferentialGeometry.Geometry.Curvature.Surface.FlatQuotientShift
public import DifferentialGeometry.Geometry.Curvature.Surface.FlatTorusDistance
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.CourantLebesgueCircle
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import DifferentialGeometry.Geometry.Curvature.Surface.PeriodicGaussBonnetBinding
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Int.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Convex.Uniform
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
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
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Function Metric
open scoped Manifold ContDiff Topology

namespace Bundle.ContMDiffRiemannianMetric

section Cover

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_periodic_cover_of_diffeomorph_addCircle_prod (hE : Module.finrank ℝ E = 2)
    (Φ : (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ≃ₘ⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ), I⟯ M) :
    ∃ (cov : E → M) (v₁ v₂ : E), IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ cov ∧ Surjective cov ∧
      LinearIndependent ℝ ![v₁, v₂] ∧ (∀ y, cov (y + v₁) = cov y) ∧
      (∀ y, cov (y + v₂) = cov y) ∧
      ∀ y y', cov y = cov y' → ∃ n₁ n₂ : ℤ, y' = y + (n₁ • v₁ + n₂ • v₂) := by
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
  have hpair_inj : ∀ y, Injective (mfderiv 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) pair y) := by
    intro y u u' h
    rw [mfderiv_prodMk (h₁.mdifferentiableAt (by decide)) (h₂.mdifferentiableAt (by decide))]
      at h
    have e1 := DifferentialGeometry.Geometry.Exponential.Flat.eq_of_mfderiv_addCircle_coe_eq L₁ y u u' (congrArg Prod.fst h)
    have e2 := DifferentialGeometry.Geometry.Exponential.Flat.eq_of_mfderiv_addCircle_coe_eq L₂ y u u' (congrArg Prod.snd h)
    exact T.injective (Prod.ext e1 e2)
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
  have hli : LinearIndependent ℝ ![T.symm (1, 0), T.symm (0, 1)] := by
    refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
    have h := congrArg T hst
    rw [map_add, map_smul, map_smul, hT₁, hT₂, map_zero] at h
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero,
      zero_add, Prod.mk_eq_zero] at h
    exact h
  have hper₁ : ∀ y, cov (y + T.symm (1, 0)) = cov y := by
    intro y
    simp only [cov, pair, map_add, hT₁, Prod.fst_add, Prod.snd_add, add_zero,
      AddCircle.coe_add_period]
  have hper₂ : ∀ y, cov (y + T.symm (0, 1)) = cov y := by
    intro y
    simp only [cov, pair, map_add, hT₂, Prod.fst_add, Prod.snd_add, add_zero,
      AddCircle.coe_add_period]
  refine ⟨cov, T.symm (1, 0), T.symm (0, 1), hcov, hsurj, hli, hper₁, hper₂,
    fun y y' h => ?_⟩
  have hp : pair y = pair y' := Φ.injective h
  obtain ⟨n₁, hn₁⟩ := DifferentialGeometry.Geometry.exists_int_of_coe_eq (congrArg Prod.fst hp)
  obtain ⟨n₂, hn₂⟩ := DifferentialGeometry.Geometry.exists_int_of_coe_eq (congrArg Prod.snd hp)
  refine ⟨n₁, n₂, T.injective ?_⟩
  rw [map_add, map_add, map_zsmul, map_zsmul, hT₁, hT₂]
  refine Prod.ext ?_ ?_
  · simp [hn₁]
  · simp [hn₂]

end Cover

section Producer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ∞ω}

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

theorem exists_isometryEquiv_shift_segment_of_flat_torus (hE : Module.finrank ℝ E = 2)
    (k : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (hn : (2 : ℕ∞ω) ≤ n)
    (hnorm : ∀ x (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (√(k.inner x w w)))
    (Φ : (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ≃ₘ⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ), I⟯ M)
    (hflat : ∀ x v w, k.sectionalCurvature x v w = 0)
    {γ : ℝ → M} {s : ℝ} (hs : 0 ≤ s)
    (hγ : ∀ t ∈ Icc 0 (2 * s), ∀ t' ∈ Icc 0 (2 * s), dist (γ t) (γ t') = |t - t'|) :
    ∃ τ : M ≃ᵢ M, τ (γ 0) = γ s ∧ τ (γ s) = γ (2 * s) := by
  obtain ⟨cov, v₁, v₂, hcov, hsurj, hli, hper₁, hper₂, hfib⟩ :=
    exists_periodic_cover_of_diffeomorph_addCircle_prod hE Φ
  obtain ⟨Ψ, Λ, hΨs, hinv, hfibΨ, hle, hreal⟩ :=
    exists_developing_cover_of_flat hE k hn hnorm hcov hsurj hli hper₁ hper₂ hfib hflat
  exact DifferentialGeometry.Geometry.Curvature.Surface.exists_isometryEquiv_shift_segment_of_quotient hΨs hinv
    hfibΨ hle hreal hs hγ

theorem false_of_flat_torus_of_almost_isometry_on_ball (hE : Module.finrank ℝ E = 2)
    (k : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (hn : (2 : ℕ∞ω) ≤ n)
    (hnorm : ∀ x (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (√(k.inner x w w)))
    (Φ : (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ≃ₘ⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ), I⟯ M)
    (hflat : ∀ x v w, k.sectionalCurvature x v w = 0)
    {z₀ : M} {q : M → ℝ} {δ : ℝ} (hq0 : q z₀ = 0) (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10, |dist (q y) (q y') - dist y y'| ≤ δ)
    (hδ : δ < 5 / 3) {γ : ℝ → M} (hγ0 : γ 0 = z₀)
    (hγ : ∀ t ∈ Icc 0 5, ∀ t' ∈ Icc 0 5, dist (γ t) (γ t') = |t - t'|) : False := by
  obtain ⟨τ, hτ0, hτs⟩ := exists_isometryEquiv_shift_segment_of_flat_torus (s := 5 / 2) hE k hn
    hnorm Φ hflat (γ := γ) (by norm_num) (by rw [show (2 : ℝ) * (5 / 2) = 5 by norm_num]; exact hγ)
  rw [hγ0] at hτ0
  rw [show (2 : ℝ) * (5 / 2) = 5 by norm_num] at hτs
  exact DifferentialGeometry.Geometry.Collapse.false_of_translation_of_lt hq0 hqnn hdist hδ hγ0
    hγ τ hτ0 hτs

theorem false_of_nonneg_sectionalCurvature_torus_of_almost_isometry_on_ball (hE : Module.finrank ℝ E = 2)
    (k : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (hn : (2 : ℕ∞ω) ≤ n)
    (hnorm : ∀ x (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (√(k.inner x w w)))
    (Φ : (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ≃ₘ⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ), I⟯ M)
    (hK : ∀ x v w, 0 ≤ k.sectionalCurvature x v w)
    {z₀ : M} {q : M → ℝ} {δ : ℝ} (hq0 : q z₀ = 0) (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10, |dist (q y) (q y') - dist y y'| ≤ δ)
    (hδ : δ < 5 / 3) {γ : ℝ → M} (hγ0 : γ 0 = z₀)
    (hγ : ∀ t ∈ Icc 0 5, ∀ t' ∈ Icc 0 5, dist (γ t) (γ t') = |t - t'|) : False :=
  false_of_flat_torus_of_almost_isometry_on_ball hE k hn hnorm Φ
    (sectionalCurvature_eq_zero_of_diffeomorph_addCircle_prod hE k hn Φ hK) hq0 hqnn hdist hδ
    hγ0 hγ

end Producer

end Bundle.ContMDiffRiemannianMetric

namespace Bundle.ContMDiffRiemannianMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ∞ω}

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

theorem exists_isometryEquiv_shift_segment_of_periodic_cover (hE : Module.finrank ℝ E = 2)
    (k : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (hn : (2 : ℕ∞ω) ≤ n)
    (hnorm : ∀ x (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (√(k.inner x w w)))
    {cov : E → M} (hcov : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ cov) (hsurj : Surjective cov)
    {v₁ v₂ : E} (hli : LinearIndependent ℝ ![v₁, v₂]) (hper₁ : ∀ y, cov (y + v₁) = cov y)
    (hper₂ : ∀ y, cov (y + v₂) = cov y)
    (hfib : ∀ y y', cov y = cov y' → ∃ n₁ n₂ : ℤ, y' = y + (n₁ • v₁ + n₂ • v₂))
    (hflat : ∀ x v w, k.sectionalCurvature x v w = 0)
    {γ : ℝ → M} {s : ℝ} (hs : 0 ≤ s)
    (hγ : ∀ t ∈ Icc 0 (2 * s), ∀ t' ∈ Icc 0 (2 * s), dist (γ t) (γ t') = |t - t'|) :
    ∃ τ : M ≃ᵢ M, τ (γ 0) = γ s ∧ τ (γ s) = γ (2 * s) := by
  obtain ⟨Ψ, Λ, hΨs, hinv, hfibΨ, hle, hreal⟩ :=
    exists_developing_cover_of_flat hE k hn hnorm hcov hsurj hli hper₁ hper₂ hfib hflat
  exact DifferentialGeometry.Geometry.Curvature.Surface.exists_isometryEquiv_shift_segment_of_quotient hΨs hinv
    hfibΨ hle hreal hs hγ

theorem exists_isometryEquiv_apply_eq_of_flat_torus (hE : Module.finrank ℝ E = 2)
    (k : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (hn : (2 : ℕ∞ω) ≤ n)
    (hnorm : ∀ x (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (√(k.inner x w w)))
    (Φ : (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ≃ₘ⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ), I⟯ M)
    (hflat : ∀ x v w, k.sectionalCurvature x v w = 0) (x x' : M) :
    ∃ τ : M ≃ᵢ M, τ x = x' := by
  obtain ⟨cov, v₁, v₂, hcov, hsurj, hli, hper₁, hper₂, hfib⟩ :=
    exists_periodic_cover_of_diffeomorph_addCircle_prod hE Φ
  obtain ⟨Ψ, Λ, hΨs, hinv, hfibΨ, hle, hreal⟩ :=
    exists_developing_cover_of_flat hE k hn hnorm hcov hsurj hli hper₁ hper₂ hfib hflat
  obtain ⟨w, rfl⟩ := hΨs x
  obtain ⟨w', rfl⟩ := hΨs x'
  obtain ⟨τ, hτ⟩ := DifferentialGeometry.Geometry.Curvature.Surface.exists_isometryEquiv_translate hΨs hinv hfibΨ
    hle hreal (w' - w)
  exact ⟨τ, by rw [hτ, add_sub_cancel]⟩

end Bundle.ContMDiffRiemannianMetric

namespace DifferentialGeometry.Geometry.Curvature.Surface

theorem complex_exists_isometryEquiv_shift_segment {γ : ℝ → ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hγ : ∀ t ∈ Set.Icc 0 (2 * s), ∀ t' ∈ Set.Icc 0 (2 * s), dist (γ t) (γ t') = |t - t'|) :
    ∃ τ : ℂ ≃ᵢ ℂ, τ (γ 0) = γ s ∧ τ (γ s) = γ (2 * s) :=
  exists_isometryEquiv_shift_segment_of_quotient (Ψ := id) (Λ := ⊥) Function.surjective_id
    (fun w l hl => by rw [(AddSubgroup.mem_bot).mp hl, add_zero])
    (fun w w' h => by rw [show w' = w from h.symm, sub_self]; exact zero_mem _)
    (fun _ _ => le_rfl) (fun _ w' => ⟨w', rfl, rfl⟩) hs hγ

end DifferentialGeometry.Geometry.Curvature.Surface
