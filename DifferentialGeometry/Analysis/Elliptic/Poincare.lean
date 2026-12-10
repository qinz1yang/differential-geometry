module

public import DifferentialGeometry.Analysis.Elliptic.Poisson
import DifferentialGeometry.Geometry.Operator.MetricComparison
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.MeasureTheory.Function.L2Space
import all Mathlib.MeasureTheory.Measure.OpenPos
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators lp
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Elliptic



open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green

section Poincare

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

private theorem inner_eigenbasis_eq_zero_of_eigenvalue_zero [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (q : Regularity.SmoothScalar g)
    (hq : (∫ x, q.toFun x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) = 0)
    (i : Σ μ : Spectral.Scalar.NonzeroResolventEigenvalue (I := I) (M := M) g,
      Fin (Module.finrank ℝ (Spectral.Scalar.Spectrum.resolventEigenspace (I := I) (M := M) g μ.val)))
    (hi : Spectral.Scalar.Spectrum.laplacianEigenvalueOf i.1.val = 0) :
    ⟪Spectral.Scalar.resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
      Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g q⟫_ℝ = 0 := by
  classical
  let b := Spectral.Scalar.resolventEigenbasisSigma (I := I) (M := M) g i
  have hbridge : b = Spectral.Scalar.resolventHilbertEigenbasisSigma (I := I) (M := M) g i := rfl
  have hμ1 : i.1.val = 1 := by
    have hne : i.1.val ≠ 0 := i.1.val_ne_zero
    unfold Spectral.Scalar.Spectrum.laplacianEigenvalueOf at hi
    rw [div_eq_zero_iff] at hi
    rcases hi with h | h
    · linarith
    · exact absurd h hne
  have hmem : b ∈ Spectral.Scalar.Spectrum.resolventEigenspace (I := I) (M := M) g i.1.val := by
    rw [hbridge]
    simpa only [Spectral.Scalar.resolventHilbertEigenbasisSigma_apply] using
      Spectral.Scalar.resolventEigenbasisVec_mem (I := I) (M := M) g i
  have hRu : Spectral.Scalar.resolventL2 (I := I) (M := M) g b = b := by
    have h := (Spectral.Scalar.mem_resolventEigenspace_iff (I := I) (M := M) g i.1.val b).mp hmem
    rw [hμ1, one_smul] at h
    exact h
  let v : Operator.laplacianDomain (I := I) (M := M) g :=
    ⟨Operator.resolvent (I := I) (M := M) g b,
      (Operator.laplacianDomain_mem_iff (I := I) (M := M) g).mpr ⟨b, rfl⟩⟩
  have hv : (v : Regularity.H1Compl (I := I) (M := M) g) = Operator.resolvent (I := I) (M := M) g b := rfl
  have hpre : Operator.laplacianDomain.preimage (I := I) (M := M) g v = b := by
    apply Operator.resolvent_injective (I := I) (M := M) g
    rw [Operator.resolvent_laplacianDomain_preimage_eq (I := I) (M := M) g v, hv]
  have hlap : Operator.laplacianOp (I := I) (M := M) g v = 0 := by
    rw [Operator.laplacianOp_apply, hpre, hv, ← Spectral.Scalar.resolventL2_apply, hRu, sub_self]
  obtain ⟨f, hfΔ, hfcls⟩ := Poisson.exists_smooth_representative_of_laplacianOp_eq_smoothToLp
    (I := I) (M := M) g (0 : Regularity.SmoothScalar g) v (by rw [hlap, map_zero])
  have hfΔzero : ∀ x : M, ΔG (I := I) g (⟨f.toFun, f.smooth⟩ : C^∞⟮I, M; ℝ⟯) x = 0 := by
    intro x
    have := hfΔ x
    simpa using this
  obtain ⟨c, hc⟩ := exists_eq_const_of_laplacian_eq_zero (I := I) (M := M) g
    (⟨f.toFun, f.smooth⟩ : C^∞⟮I, M; ℝ⟯) hfΔzero
  have hfconst : f = (⟨(fun _ : M => c), contMDiff_const⟩ : Regularity.SmoothScalar g) := by
    apply Regularity.SmoothScalar.ext
    funext x
    exact hc x
  have hcls : Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g f = b := by
    rw [← Regularity.LaplacianDomain.H1ComplToLp_smoothToH1Compl (I := I) (M := M) g f]
    rw [hfcls, hv, ← Spectral.Scalar.resolventL2_apply, hRu]
  have hb : Spectral.Scalar.resolventHilbertEigenbasisSigma (I := I) (M := M) g i =
      Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g
        (⟨(fun _ : M => c), contMDiff_const⟩ : Regularity.SmoothScalar g) := by
    rw [← hbridge, ← hcls, hfconst]
  rw [hb, Poisson.inner_smoothToLp_eq_integral_mul]
  have hint : (∫ x, (fun _ : M => c) x * q.toFun x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) = c * ∫ x, q.toFun x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    have hfun : (fun x : M => (fun _ : M => c) x * q.toFun x) =
        (fun x : M => c * q.toFun x) := rfl
    rw [hfun, integral_const_mul]
  rw [hint, hq, mul_zero]
theorem exists_poincare_constant [ConnectedSpace M] (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : C^∞⟮I, M; ℝ⟯,
      (∫ x, u x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) = 0 →
        (∫ x, u x ^ 2 ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
          C * ∫ x, g.inner x ((gradG (I := I) g u :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  obtain ⟨c₀, hc₀, hgap⟩ := Spectral.Scalar.exists_pos_le_nonzeroLaplacianEigenvalueSet (I := I) (M := M) g
  refine ⟨c₀⁻¹, inv_pos.2 hc₀, fun u hu => ?_⟩
  set ū : Regularity.SmoothScalar g := ⟨fun x => u x, u.contMDiff⟩ with hū
  set U := Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g ū with hU
  set uh : Operator.laplacianDomain (I := I) (M := M) g :=
    ⟨Regularity.smoothToH1Compl (I := I) (M := M) g ū,
      Operator.smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) ū⟩ with huh
  have hHU : Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g (uh : Regularity.H1Compl g) = U :=
    Regularity.LaplacianDomain.H1ComplToLp_smoothToH1Compl (I := I) (M := M) g ū
  have hLU : Operator.laplacianOp (I := I) (M := M) g uh = Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g ū.laplacian :=
    Operator.laplacianOp_smoothToH1Compl_eq_smoothToLp_laplacian (I := I) (M := M) ū
  set b := Spectral.Scalar.resolventHilbertEigenbasisSigma (I := I) (M := M) g with hb
  have hcoef := fun i => Spectral.Scalar.laplacianOp_inner_eigenbasis (I := I) (M := M) g uh i
  have hP1 := b.hasSum_inner_mul_inner U U
  have hP2 := b.hasSum_inner_mul_inner U (Operator.laplacianOp (I := I) (M := M) g uh)
  have hterm : ∀ i, c₀ * (⟪U, b i⟫_ℝ * ⟪b i, U⟫_ℝ) ≤
      -(⟪U, b i⟫_ℝ * ⟪b i, Operator.laplacianOp (I := I) (M := M) g uh⟫_ℝ) := by
    intro i
    rw [hcoef i, hHU, real_inner_comm U (b i)]
    by_cases hi : Spectral.Scalar.Spectrum.laplacianEigenvalueOf i.1.val = 0
    · have h0 := inner_eigenbasis_eq_zero_of_eigenvalue_zero (I := I) (M := M) g ū hu i hi
      rw [← hU] at h0
      have h0' : ⟪U, b i⟫_ℝ = 0 := by rw [real_inner_comm]; exact h0
      simp [h0']
    · have := hgap _ (Spectral.Scalar.mem_nonzeroLaplacianEigenvalueSet_of_laplacianEigenvalueOf_ne_zero
        (I := I) (M := M) i.1 hi)
      have := sq_nonneg ⟪b i, U⟫_ℝ
      nlinarith
  have hle := hasSum_le hterm (hP1.mul_left c₀) hP2.neg
  have hUU : ⟪U, U⟫_ℝ = ∫ x, u x ^ 2 ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [hU, Poisson.inner_smoothToLp_eq_integral_mul]
    congr 1
    funext x
    simp [hū, sq]
  have hUL : ⟪U, Operator.laplacianOp (I := I) (M := M) g uh⟫_ℝ =
      -∫ x, g.inner x ((gradG (I := I) g u :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ((gradG (I := I) g u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [hLU, hU, Poisson.inner_smoothToLp_eq_integral_mul]
    have hgreen := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
      (I := I) g u.contMDiff u.contMDiff (HasCompactSupport.of_compactSpace _)
    rw [show (⟨_, u.contMDiff⟩ : C^∞⟮I, M; ℝ⟯) = u from rfl] at hgreen
    rw [hgreen, neg_neg]
    congr 1
  rw [hUU, hUL, neg_neg] at hle
  rw [inv_mul_eq_div, le_div_iff₀ hc₀]
  linarith
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem gradFun_sub_const (g : SmoothRiemannianMetric I M) {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (c : ℝ) :
    gradFun (I := I) g (fun y => f y - c) x = gradFun (I := I) g f x := by
  have h2 := (hf.hasMFDerivAt.sub (hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, ℝ)) c x)).mfderiv
  have h3 : mfderiv I 𝓘(ℝ, ℝ) (fun y => f y - c) x = mfderiv I 𝓘(ℝ, ℝ) f x :=
    h2.trans (sub_zero _)
  simp only [gradFun_def, h3]
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem integral_le_of_volumeDensity (g₀ g : SmoothRiemannianMetric I M) {Q : ℝ}
    (hQ : 0 < Q) (hcomp : ∀ x : M, ∀ v : TangentSpace I x, g.inner x v v ≤ Q * g₀.inner x v v)
    {F : M → ℝ} (hF : Continuous F) (hF0 : ∀ x, 0 ≤ F x) :
    (∫ x, F x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
      Real.sqrt (Q ^ Module.finrank ℝ E) *
        ∫ x, F x ∂(riemannianVolumeMeasure (I := I) (M := M) g₀) := by
  have hfmc : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g₀
  rw [Integration.Measure.integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul (I := I) g₀ g F,
    ← integral_const_mul]
  refine integral_mono ?_ ?_ fun x => ?_
  · exact ((Integration.Measure.riemannianVolumeDensity_contMDiff (I := I) g₀ g).continuous.smul
      hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact (continuous_const.mul hF).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · simp only [smul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (Integration.Measure.riemannianVolumeDensity_le_of_inner_le (I := I) g₀ g hQ x (hcomp x)) (hF0 x)
theorem exists_poincare_const_of_uniformly_equivalent [ConnectedSpace M]
    (g₀ : SmoothRiemannianMetric I M) (Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : SmoothRiemannianMetric I M,
      (∀ x : M, ∀ v : TangentSpace I x,
        Λ⁻¹ * g₀.inner x v v ≤ g.inner x v v ∧ g.inner x v v ≤ Λ * g₀.inner x v v) →
      ∀ u : C^∞⟮I, M; ℝ⟯,
        (∫ x, u x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) = 0 →
        (∫ x, u x ^ 2 ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
          C * ∫ x, g.inner x ((gradG (I := I) g u :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  obtain ⟨P, hP, hPo⟩ := exists_poincare_constant (I := I) (M := M) g₀
  set Λ' : ℝ := max Λ 1 with hΛ'
  have hΛ'1 : 1 ≤ Λ' := le_max_right _ _
  have hΛ'0 : 0 < Λ' := lt_of_lt_of_le one_pos hΛ'1
  set D : ℝ := Real.sqrt (Λ' ^ Module.finrank ℝ E) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  refine ⟨D * P * Λ' * D + 1,
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (mul_nonneg hD0 hP.le) hΛ'0.le) hD0) zero_lt_one,
    fun g hg u hu => ?_⟩
  have hnn : ∀ (q : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x),
      0 ≤ q.inner x v v := by
    intro q x v
    by_cases hv : v = 0
    · subst hv; simp
    · exact (q.pos x v hv).le
  have hup : ∀ x : M, ∀ v : TangentSpace I x, g.inner x v v ≤ Λ' * g₀.inner x v v :=
    fun x v => (hg x v).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hnn g₀ x v))
  have hdown : ∀ x : M, ∀ v : TangentSpace I x, g₀.inner x v v ≤ Λ' * g.inner x v v := by
    intro x v
    by_cases hv : v = 0
    · subst hv; simp
    have hg0 := g₀.pos x v hv
    have hg1 := g.pos x v hv
    have hΛpos : 0 < Λ :=
      (mul_pos_iff_of_pos_right hg0).mp (hg1.trans_le (hg x v).2)
    have h1 := (hg x v).1
    rw [inv_mul_le_iff₀ hΛpos] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hg1.le)
  have hfmc : ∀ q : SmoothRiemannianMetric I M,
      IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) q) :=
    fun q => riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) q
  have : ∀ q : SmoothRiemannianMetric I M,
      IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) q) :=
    fun q => riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) q
  have hint : ∀ (q : SmoothRiemannianMetric I M) {F : M → ℝ}, Continuous F →
      Integrable F (riemannianVolumeMeasure (I := I) (M := M) q) :=
    fun q F hF => hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set μ := riemannianVolumeMeasure (I := I) (M := M) g with hμ
  set μ₀ := riemannianVolumeMeasure (I := I) (M := M) g₀ with hμ₀
  set c : ℝ := (∫ x, u x ∂μ₀) / (μ₀.real Set.univ) with hc
  have huc : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => u y - c) := u.contMDiff.sub contMDiff_const
  set u' : C^∞⟮I, M; ℝ⟯ := ⟨fun y => u y - c, huc⟩ with hu'
  have hu'mean : (∫ x, u' x ∂μ₀) = 0 := by
    change (∫ x, (u x - c) ∂μ₀) = 0
    rw [integral_sub (hint g₀ u.contMDiff.continuous) (integrable_const c), integral_const,
      smul_eq_mul]
    rcases isEmpty_or_nonempty M with hM | hM
    · have h0 : riemannianVolumeMeasure (I := I) (M := M) g₀ = 0 :=
        Measure.eq_zero_of_isEmpty _
      simp [h0]
    · have : (riemannianVolumeMeasure (I := I) (M := M) g₀).IsOpenPosMeasure :=
        riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g₀
      have hpos : 0 < μ₀.real Set.univ := by
        rw [measureReal_def]
        exact ENNReal.toReal_pos (Measure.IsOpenPosMeasure.open_pos _ isOpen_univ univ_nonempty)
          (measure_ne_top _ _)
      have hcancel : μ₀.real Set.univ * c = ∫ x, u x ∂μ₀ := by
        rw [hc, mul_comm]
        exact div_mul_cancel₀ _ (ne_of_gt hpos)
      exact sub_eq_zero.mpr hcancel.symm
  have hstep1 : (∫ x, u x ^ 2 ∂μ) ≤ ∫ x, (u x - c) ^ 2 ∂μ := by
    have hexp : (fun x : M => (u x - c) ^ 2) =
        (fun x : M => u x ^ 2 - 2 * c * u x + c ^ 2) := by
      funext x
      ring
    rw [hexp]
    have hI1 : Integrable (fun x => u x ^ 2) μ := hint g (u.contMDiff.continuous.pow 2)
    have hI2 : Integrable (fun x => 2 * c * u x) μ :=
      (hint g u.contMDiff.continuous).const_mul (2 * c)
    rw [integral_add (f := fun x => u x ^ 2 - 2 * c * u x) (g := fun _ => c ^ 2)
      (hI1.sub hI2) (integrable_const _),
      integral_sub (f := fun x => u x ^ 2) (g := fun x => 2 * c * u x) hI1 hI2,
      integral_const_mul, hu, integral_const, smul_eq_mul]
    rw [mul_zero, sub_zero]
    exact le_add_of_nonneg_right (mul_nonneg measureReal_nonneg (sq_nonneg c))
  have hstep2 : (∫ x, (u x - c) ^ 2 ∂μ) ≤ D * ∫ x, (u x - c) ^ 2 ∂μ₀ :=
    integral_le_of_volumeDensity (I := I) g₀ g hΛ'0 hup
      ((u.contMDiff.continuous.sub continuous_const).pow 2) (fun x => sq_nonneg _)
  let energy (q : SmoothRiemannianMetric I M) (x : M) : ℝ := q.inner x
    ((gradG (I := I) q u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
    ((gradG (I := I) q u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
  have hstep3 : (∫ x, (u x - c) ^ 2 ∂μ₀) ≤ P * ∫ x, energy g₀ x ∂μ₀ := by
    have h := hPo u' hu'mean
    have hgr : (gradG (I := I) g₀ u' : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) =
        (gradG (I := I) g₀ u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) := by
      apply DFunLike.ext
      intro x
      simp only [grad_g_apply]
      exact gradFun_sub_const (I := I) g₀ (u.contMDiff.mdifferentiableAt (by simp)) c
    rw [hgr] at h
    exact h
  have hgcont : ∀ q : SmoothRiemannianMetric I M, Continuous fun x => energy q x := by
    intro q
    have h := (tangentSectionAction_contMDiff (I := I) (gradG (I := I) q u)
      u.contMDiff).continuous
    refine h.congr fun x => ?_
    exact tangentSectionAction_eq_inner_grad_g (I := I) q u (gradG (I := I) q u) x
  have hgnn : ∀ (q : SmoothRiemannianMetric I M) (x : M), 0 ≤ energy q x :=
    fun q x => hnn q x _
  have hcont' : Continuous fun x => energy g x := hgcont g
  have hstep4 : (∫ x, energy g₀ x ∂μ₀) ≤
      Λ' * ∫ x, energy g x ∂μ₀ := by
    rw [← integral_const_mul]
    refine integral_mono (hint g₀ (hgcont g₀)) (hint g₀ (continuous_const.mul hcont'))
      fun x => ?_
    simp only [energy, grad_g_apply]
    exact DifferentialGeometry.Geometry.Operator.inner_gradFun_le_of_metric_lower_bound
      g g₀ u x Λ' (hup x)
  have hstep5 : (∫ x, energy g x ∂μ₀) ≤
      D * ∫ x, energy g x ∂μ :=
    integral_le_of_volumeDensity (I := I) g g₀ hΛ'0 hdown hcont' (hgnn g)
  have hJ0 : 0 ≤ ∫ x, energy g x ∂μ :=
    integral_nonneg (hgnn g)
  have : 0 ≤ D * P := mul_nonneg hD0 hP.le
  calc (∫ x, u x ^ 2 ∂μ) ≤ D * (P * (Λ' * (D * ∫ x, energy g x ∂μ))) := by
        refine hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left
          (hstep3.trans (mul_le_mul_of_nonneg_left (hstep4.trans
            (mul_le_mul_of_nonneg_left hstep5 hΛ'0.le)) hP.le)) hD0))
    _ ≤ (D * P * Λ' * D + 1) * ∫ x, energy g x ∂μ := by
        simp only [add_mul, one_mul, mul_assoc]
        exact le_add_of_nonneg_right hJ0

end Poincare



end DifferentialGeometry.Analysis.Elliptic
