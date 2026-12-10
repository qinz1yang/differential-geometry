module

public import DifferentialGeometry.Analysis.Elliptic.HarmonicRigidity
public import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Powers.Regularity
public import DifferentialGeometry.Analysis.Heat.Smoothing.Regularity.SmoothRepresentative
public import DifferentialGeometry.Analysis.Heat.Smoothing.Spectral.IteratedDomain
public import DifferentialGeometry.Analysis.Spectral.Scalar.EigenIdx
public import DifferentialGeometry.Analysis.Spectral.Scalar.PoissonSolvability
public import DifferentialGeometry.Analysis.Spectral.Scalar.Enumeration
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Commute
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.MeasureTheory.Function.L2Space
import all Mathlib.MeasureTheory.Measure.OpenPos
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
public import DifferentialGeometry.Analysis.Elliptic.Regularity.Bochner.Polarised

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators lp
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Elliptic.Poisson



open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Operator

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [I.Boundaryless] in
private theorem integral_one_ne_zero [Nonempty M]
    (g : SmoothRiemannianMetric I M) :
    (∫ _x : M, (1 : ℝ) ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≠ 0 := by
  have hvolpos : (riemannianVolumeMeasure (I := I) (M := M) g).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g
  have hfin : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hne : (riemannianVolumeMeasure (I := I) (M := M) g) Set.univ ≠ 0 :=
    isOpen_univ.measure_ne_zero _ Set.univ_nonempty
  have htop : (riemannianVolumeMeasure (I := I) (M := M) g) Set.univ ≠ ⊤ :=
    measure_ne_top _ _
  rw [integral_const, smul_eq_mul, mul_one]
  exact (ENNReal.toReal_pos hne htop).ne'

omit [T2Space M] [CompactSpace M] in
private theorem ΔG_sub_eq (g : SmoothRiemannianMetric I M) {f₁ f₂ : M → ℝ}
    (h₁ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₁) (h₂ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₂) (x : M) :
    ΔG (I := I) g (⟨(fun y : M => f₁ y - f₂ y),
        h₁.sub h₂⟩ : C^∞⟮I, M; ℝ⟯) x =
      ΔG (I := I) g (⟨f₁, h₁⟩ : C^∞⟮I, M; ℝ⟯) x -
        ΔG (I := I) g (⟨f₂, h₂⟩ : C^∞⟮I, M; ℝ⟯) x :=
  Regularity.Bochner.Δ_g_sub (I := I) (M := M) g (f := f₁) (h := f₂) h₁ h₂ (h₁.sub h₂) x

theorem eq_of_laplacian_eq_of_integral_eq [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) {f₁ f₂ : C^∞⟮I, M; ℝ⟯}
    (hΔ : ∀ x : M, ΔG (I := I) g f₁ x = ΔG (I := I) g f₂ x)
    (hint : (∫ x, f₁ x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ x, f₂ x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) :
    f₁ = f₂ := by
  classical
  have hvolpos : (riemannianVolumeMeasure (I := I) (M := M) g).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g
  have hfin : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  set h : C^∞⟮I, M; ℝ⟯ := ⟨fun y : M => f₁ y - f₂ y,
    f₁.contMDiff.sub f₂.contMDiff⟩ with hh
  have hΔ' : ∀ x : M,
      ΔG (I := I) g (⟨(f₁ : M → ℝ), f₁.contMDiff⟩ : C^∞⟮I, M; ℝ⟯) x =
        ΔG (I := I) g (⟨(f₂ : M → ℝ), f₂.contMDiff⟩ : C^∞⟮I, M; ℝ⟯) x := hΔ
  have hΔzero : ∀ x : M, ΔG (I := I) g h x = 0 := by
    intro x
    have hsub := ΔG_sub_eq g f₁.contMDiff f₂.contMDiff x
    rw [← hh] at hsub
    rw [hsub, hΔ' x, sub_self]
  obtain ⟨c, hc⟩ := exists_eq_const_of_laplacian_eq_zero (I := I) (M := M) g h hΔzero
  have hf₁int : Integrable (fun x : M => f₁ x)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    f₁.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf₂int : Integrable (fun x : M => f₂ x)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    f₂.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub_int : (∫ x, h x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) = 0 := by
    have hfun : (fun x : M => h x) = (fun y : M => f₁ y - f₂ y) := by
      rw [hh]; rfl
    rw [hfun, integral_sub hf₁int hf₂int, hint, sub_self]
  have hcint : (∫ x, h x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      c * ∫ _x : M, (1 : ℝ) ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    have hfun : (fun x : M => h x) = fun _ : M => c := by
      funext x
      exact hc x
    rw [hfun]
    calc (∫ _x : M, (fun _ : M => c) _x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g))
        = ∫ _x : M, c * (1 : ℝ) ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by simp
      _ = c * ∫ _x : M, (1 : ℝ) ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
          integral_const_mul _ _
  have hczero : c = 0 := by
    have hone := integral_one_ne_zero (I := I) (M := M) g
    have hprod : c * (∫ _x : M, (1 : ℝ)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) = 0 := hcint.symm.trans hsub_int
    rcases mul_eq_zero.mp hprod with h' | h'
    · exact h'
    · exact absurd h' hone
  apply Subtype.ext
  funext x
  have hx : f₁ x - f₂ x = 0 := by
    have hthis := hc x
    rw [hczero, hh] at hthis
    simpa using hthis
  exact sub_eq_zero.mp hx

end Uniqueness

section Existence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

private def toSmoothScalar (g : SmoothRiemannianMetric I M) (q : C^∞⟮I, M; ℝ⟯) :
    Regularity.SmoothScalar g :=
  ⟨(fun x : M => q x), q.contMDiff⟩

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [CompactSpace M] in
private theorem smoothScalar_coe_toContMDiffMap (g : SmoothRiemannianMetric I M)
    (f : Regularity.SmoothScalar g) :
    (⟨f.toFun, f.smooth⟩ : C^∞⟮I, M; ℝ⟯) = f.toContMDiffMap := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem inner_smoothToLp_eq_integral_mul
    (g : SmoothRiemannianMetric I M) (f h : Regularity.SmoothScalar g) :
    ⟪Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g f, Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g h⟫_ℝ =
      ∫ x, f.toFun x * h.toFun x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (p := (2 : ℝ≥0∞))
      (μ := riemannianVolumeMeasure (I := I) (M := M) g) f.memLp_two,
    MemLp.coeFn_toLp (p := (2 : ℝ≥0∞))
      (μ := riemannianVolumeMeasure (I := I) (M := M) g) h.memLp_two] with x hx₁ hx₂
  rw [Regularity.LaplacianDomain.smoothToLp_apply, Regularity.LaplacianDomain.smoothToLp_apply, hx₁, hx₂, Real.inner_apply]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
private theorem ΔG_const (g : SmoothRiemannianMetric I M) (c : ℝ) (x : M) :
    ΔG (I := I) g (⟨(fun _ : M => c), contMDiff_const⟩ : C^∞⟮I, M; ℝ⟯) x = 0 := by
  convert Δ_g_const (I := I) g c x using 1
  rfl

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
theorem ΔG_sub_const (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (c : ℝ) (x : M) :
    ΔG (I := I) g (⟨(fun y : M => f y - c),
        hf.sub contMDiff_const⟩ : C^∞⟮I, M; ℝ⟯) x =
      ΔG (I := I) g (⟨f, hf⟩ : C^∞⟮I, M; ℝ⟯) x := by
  have h := Regularity.Bochner.Δ_g_sub (I := I) (M := M) g (f := f) (h := fun _ : M => c)
    hf contMDiff_const (hf.sub contMDiff_const) x
  have hc := ΔG_const (I := I) (M := M) g c x
  linarith [h, hc]

section LaplacianImageSmoothRepresentative

open DifferentialGeometry.Analysis.Spectral.Scalar

private theorem inner_oneSubLapClassical_eq (g : SmoothRiemannianMetric I M) (u : Regularity.SmoothScalar g)
    (i : EigenIdx (I := I) (M := M) g) :
    ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
        Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g u.oneSubLapClassical⟫_ℝ =
      (1 + EigenIdx.lambda (I := I) (M := M) i) *
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
          Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g u⟫_ℝ := by
  have h := laplacianOp_inner_eigenbasis (I := I) (M := M) g
    ⟨Regularity.smoothToH1Compl (I := I) (M := M) g u,
      Operator.smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) u⟩ i
  rw [Operator.laplacianOp_smoothToH1Compl (I := I) (M := M) u,
    Regularity.LaplacianDomain.H1ComplToLp_smoothToH1Compl] at h
  rw [inner_sub_right] at h
  linarith

private theorem inner_oneSubLapClassical_iterate (g : SmoothRiemannianMetric I M) (m : ℕ)
    (u : Regularity.SmoothScalar g) (i : EigenIdx (I := I) (M := M) g) :
    ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
        Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g
          ((Regularity.SmoothScalar.oneSubLapClassical (g := g))^[m] u)⟫_ℝ =
      (1 + EigenIdx.lambda (I := I) (M := M) i) ^ m *
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
          Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g u⟫_ℝ := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      rw [inner_oneSubLapClassical_eq]
      rw [ih, pow_succ]
      ring

private theorem summable_even_weighted_coeff_of_smooth (g : SmoothRiemannianMetric I M) (m : ℕ)
    (u : Regularity.SmoothScalar g) :
    Summable (fun i : EigenIdx (I := I) (M := M) g =>
      (1 + EigenIdx.lambda (I := I) (M := M) i) ^ (2 * m) *
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
          Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g u⟫_ℝ ^ 2) := by
  have h0 := DifferentialGeometry.Analysis.Heat.Semigroup.summable_basis_coeff_sq (I := I) (M := M) g
    (Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g
      ((Regularity.SmoothScalar.oneSubLapClassical (g := g))^[m] u))
  refine Summable.congr h0 (fun i => ?_)
  rw [inner_oneSubLapClassical_iterate, mul_pow, ← pow_mul, Nat.mul_comm m 2]

private theorem summable_coeff_of_laplacianOp_eq_smooth (g : SmoothRiemannianMetric I M)
    {u_h : Operator.laplacianDomain (I := I) (M := M) g} {q : Regularity.SmoothScalar g}
    (h : Operator.laplacianOp (I := I) (M := M) g u_h = Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g q)
    (k : ℕ) :
    Summable (fun i : EigenIdx (I := I) (M := M) g =>
      (1 + EigenIdx.lambda (I := I) (M := M) i) ^ (2 * k) *
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
          Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g
            (u_h : Regularity.H1Compl (I := I) (M := M) g)⟫_ℝ ^ 2) := by
  obtain ⟨c₀, hc₀pos, hgap⟩ :=
    exists_pos_le_nonzeroLaplacianEigenvalueSet (I := I) (M := M) g
  have hcoeff : ∀ i : EigenIdx (I := I) (M := M) g,
      ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
          Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g q⟫_ℝ =
        -EigenIdx.lambda (I := I) (M := M) i *
          ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
            Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g
              (u_h : Regularity.H1Compl (I := I) (M := M) g)⟫_ℝ := by
    intro i
    have h2 := laplacianOp_inner_eigenbasis (I := I) (M := M) g u_h i
    rw [h] at h2
    exact h2
  have hsum_q : Summable (fun i : EigenIdx (I := I) (M := M) g =>
      (1 + EigenIdx.lambda (I := I) (M := M) i) ^ (2 * k) *
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
          Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g q⟫_ℝ ^ 2) :=
    summable_even_weighted_coeff_of_smooth (I := I) (M := M) g k q
  have hsum_u : Summable (fun i : EigenIdx (I := I) (M := M) g =>
      ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
        Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g
          (u_h : Regularity.H1Compl (I := I) (M := M) g)⟫_ℝ ^ 2) :=
    DifferentialGeometry.Analysis.Heat.Semigroup.summable_basis_coeff_sq (I := I) (M := M) g _
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
    ((hsum_q.mul_left (c₀⁻¹ ^ 2)).add hsum_u)
  · exact mul_nonneg
      (pow_nonneg (by linarith [Heat.Semigroup.lambda_nonneg (I := I) (M := M) i]) _)
      (sq_nonneg _)
  · rcases eq_or_ne (EigenIdx.lambda (I := I) (M := M) i) 0 with h0 | h0
    · rw [h0]
      simp only [add_zero, one_pow, one_mul]
      exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · have hgap_i : c₀ ≤ EigenIdx.lambda (I := I) (M := M) i :=
        hgap _ (mem_nonzeroLaplacianEigenvalueSet_of_laplacianEigenvalueOf_ne_zero
          (I := I) (M := M) i.1 h0)
      have hA2 : c₀ ^ 2 ≤ EigenIdx.lambda (I := I) (M := M) i ^ 2 := by nlinarith
      have hb : ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
            Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g
              (u_h : Regularity.H1Compl (I := I) (M := M) g)⟫_ℝ =
          -(⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
            Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g q⟫_ℝ) /
            EigenIdx.lambda (I := I) (M := M) i := by
        rw [hcoeff i]
        field_simp
      have hstep : (⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
            Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g q⟫_ℝ) ^ 2 /
              EigenIdx.lambda (I := I) (M := M) i ^ 2 ≤
          c₀⁻¹ ^ 2 * (⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
            Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g q⟫_ℝ) ^ 2 := by
        have h1 : (EigenIdx.lambda (I := I) (M := M) i ^ 2)⁻¹ ≤ (c₀ ^ 2)⁻¹ := by
          rw [← one_div, ← one_div]
          exact one_div_le_one_div_of_le (by positivity) hA2
        have h2 : (⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
              Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g q⟫_ℝ) ^ 2 *
                (EigenIdx.lambda (I := I) (M := M) i ^ 2)⁻¹ ≤
            (⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
              Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g q⟫_ℝ) ^ 2 * (c₀ ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        rw [div_eq_mul_inv]
        calc (⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
              Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g q⟫_ℝ) ^ 2 *
                (EigenIdx.lambda (I := I) (M := M) i ^ 2)⁻¹
            ≤ (⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
              Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g q⟫_ℝ) ^ 2 * (c₀ ^ 2)⁻¹ := h2
          _ = c₀⁻¹ ^ 2 * (⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
              Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g q⟫_ℝ) ^ 2 := by
              rw [inv_pow]; ring
      rw [hb, neg_div, neg_sq, div_pow]
      calc (1 + EigenIdx.lambda (I := I) (M := M) i) ^ (2 * k) *
            ((⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
              Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g q⟫_ℝ) ^ 2 /
              EigenIdx.lambda (I := I) (M := M) i ^ 2)
          ≤ (1 + EigenIdx.lambda (I := I) (M := M) i) ^ (2 * k) *
              (c₀⁻¹ ^ 2 * (⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
                Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g q⟫_ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hstep
              (pow_nonneg (by linarith [Heat.Semigroup.lambda_nonneg (I := I) (M := M) i]) _)
        _ = c₀⁻¹ ^ 2 * ((1 + EigenIdx.lambda (I := I) (M := M) i) ^ (2 * k) *
              (⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
                Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g q⟫_ℝ) ^ 2) := by ring
        _ ≤ c₀⁻¹ ^ 2 * ((1 + EigenIdx.lambda (I := I) (M := M) i) ^ (2 * k) *
              (⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
                Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g q⟫_ℝ) ^ 2) +
              (⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
                Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g q⟫_ℝ) ^ 2 /
              EigenIdx.lambda (I := I) (M := M) i ^ 2 :=
            le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem mem_laplacianDomainPow_of_laplacianOp_eq_smooth (g : SmoothRiemannianMetric I M)
    {u_h : Operator.laplacianDomain (I := I) (M := M) g} {q : Regularity.SmoothScalar g}
    (h : Operator.laplacianOp (I := I) (M := M) g u_h = Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g q) :
    ∀ k : ℕ, (u_h : Regularity.H1Compl (I := I) (M := M) g) ∈
      Regularity.Iterated.laplacianDomainPow (I := I) (M := M) g k := by
  intro k
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · rw [hk0, Regularity.Iterated.laplacianDomainPow_zero]
    exact Submodule.mem_top
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [hj]
    obtain ⟨u_h', hu_h'_mem, hu_h'_eq⟩ :=
      Heat.Smoothing.Spectral.exists_laplacianDomainPow_succ_lift_of_weighted_coeff_summable
        (I := I) (M := M) g
        (Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g (u_h : Regularity.H1Compl (I := I) (M := M) g)) j
        (summable_coeff_of_laplacianOp_eq_smooth (I := I) (M := M) g h (j + 1))
    have h_eq : u_h' = (u_h : Regularity.H1Compl (I := I) (M := M) g) :=
      H1ComplToLp_injective_on_laplacianDomain (I := I) (M := M) g
        (u := ⟨u_h', Regularity.Iterated.laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g j hu_h'_mem⟩)
        (v := u_h) hu_h'_eq
    rwa [h_eq] at hu_h'_mem

theorem exists_smooth_representative_of_laplacianOp_eq_smoothToLp
    (g : SmoothRiemannianMetric I M) (q : Regularity.SmoothScalar g)
    (u_h : Operator.laplacianDomain (I := I) (M := M) g)
    (h : Operator.laplacianOp (I := I) (M := M) g u_h = Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g q) :
    ∃ f : Regularity.SmoothScalar g,
      (∀ x : M, ΔG (I := I) g (⟨f.toFun, f.smooth⟩ : C^∞⟮I, M; ℝ⟯) x = q.toFun x) ∧
        Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g
            (Regularity.smoothToH1Compl (I := I) (M := M) g f) =
          Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g (u_h : Regularity.H1Compl (I := I) (M := M) g) := by
  have hmem := mem_laplacianDomainPow_of_laplacianOp_eq_smooth (I := I) (M := M) g h
  have hreg : ∀ k : ℕ, DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
      (I := I) (M := M) (2 * k) 2
      ((Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g (u_h : Regularity.H1Compl (I := I) (M := M) g) :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) :=
    fun k => Regularity.LaplacianDomain.Powers.memWkpChart_two_k_of_laplacianDomainPow
      (I := I) (M := M) g k (hmem k)
  obtain ⟨f_fun, hf_smooth, hf_ae⟩ :=
    DifferentialGeometry.Analysis.Heat.Smoothing.Regularity.smooth_representative_of_memWkpChart_forall
      (I := I) (M := M) g _ hreg
  let f : Regularity.SmoothScalar (I := I) g := ⟨f_fun, hf_smooth⟩
  have hclass : Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g (Regularity.smoothToH1Compl (I := I) (M := M) g f) =
      Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g (u_h : Regularity.H1Compl (I := I) (M := M) g) := by
    rw [Regularity.LaplacianDomain.H1ComplToLp_smoothToH1Compl]
    apply Lp.ext
    exact (MemLp.coeFn_toLp f.memLp_two).trans hf_ae.symm
  refine ⟨f, ?_, hclass⟩
  have hsub : (⟨Regularity.smoothToH1Compl (I := I) (M := M) g f,
      Operator.smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) f⟩ :
        Operator.laplacianDomain (I := I) (M := M) g) = u_h :=
    Subtype.ext (H1ComplToLp_injective_on_laplacianDomain (I := I) (M := M) g hclass)
  have hfq : f.laplacian = q :=
    Regularity.LaplacianDomain.smoothToLp_injective (I := I) (M := M) g (by
      rw [← Operator.laplacianOp_smoothToH1Compl_eq_smoothToLp_laplacian (I := I) (M := M) f, hsub, h])
  intro x
  rw [← Regularity.SmoothScalar.laplacian_toFun]
  exact congrFun (congrArg Regularity.SmoothScalar.toFun hfq) x

end LaplacianImageSmoothRepresentative

theorem exists_mean_zero_smooth_poisson
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (q : Regularity.SmoothScalar g)
    (hq : (∫ x, q.toFun x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) = 0) :
    ∃ f : Regularity.SmoothScalar g,
      (∫ x, f.toFun x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) = 0 ∧
        ∀ x : M, ΔG (I := I) g (⟨f.toFun, f.smooth⟩ : C^∞⟮I, M; ℝ⟯) x = q.toFun x := by
  classical
  have hvolpos : (riemannianVolumeMeasure (I := I) (M := M) g).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g
  have hfmc : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  have hfin : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have horth : ∀ i : Σ μ : Spectral.Scalar.NonzeroResolventEigenvalue (I := I) (M := M) g,
      Fin (Module.finrank ℝ (Spectral.Scalar.Spectrum.resolventEigenspace (I := I) (M := M) g μ.val)),
      Spectral.Scalar.Spectrum.laplacianEigenvalueOf i.1.val = 0 →
      ⟪Spectral.Scalar.resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
        Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g q⟫_ℝ = 0 := by
    intro i hi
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
    obtain ⟨f, hfΔ, hfcls⟩ := exists_smooth_representative_of_laplacianOp_eq_smoothToLp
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
    rw [hb, inner_smoothToLp_eq_integral_mul]
    have hint : (∫ x, (fun _ : M => c) x * q.toFun x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) = c * ∫ x, q.toFun x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
      have hfun : (fun x : M => (fun _ : M => c) x * q.toFun x) =
          (fun x : M => c * q.toFun x) := rfl
      rw [hfun, integral_const_mul]
    rw [hint, hq, mul_zero]
  obtain ⟨c₀, hc₀, hgap⟩ := Spectral.Scalar.exists_pos_le_nonzeroLaplacianEigenvalueSet (I := I) (M := M) g
  obtain ⟨u_h, hlap_u⟩ := Spectral.Scalar.exists_laplacianDomain_laplacianOp_eq_of_inner_eigenbasis_eq_zero
    (I := I) (M := M) g hc₀ hgap (Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g q) horth
  obtain ⟨f₀, hf₀Δ, _⟩ := exists_smooth_representative_of_laplacianOp_eq_smoothToLp
    (I := I) (M := M) g q u_h hlap_u
  have hf₀int : Integrable (fun x : M => f₀.toFun x)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    f₀.smooth.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set c : ℝ := (∫ x, f₀.toFun x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) /
    (∫ _x : M, (1 : ℝ) ∂(riemannianVolumeMeasure (I := I) (M := M) g)) with hcdef
  refine ⟨⟨fun x : M => f₀.toFun x - c, f₀.smooth.sub contMDiff_const⟩, ⟨?_, ?_⟩⟩
  · have hci : Integrable (fun _ : M => c) (riemannianVolumeMeasure (I := I) (M := M) g) :=
      integrable_const c
    rw [integral_sub hf₀int hci]
    have hone : (∫ _x : M, (fun _ : M => c) _x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
        c * ∫ _x : M, (1 : ℝ) ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
      calc (∫ _x : M, (fun _ : M => c) _x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g))
          = ∫ _x : M, c * (1 : ℝ) ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
            simp
        _ = c * ∫ _x : M, (1 : ℝ) ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
            integral_const_mul _ _
    rw [hone, hcdef, div_mul_cancel₀ _ (integral_one_ne_zero (I := I) (M := M) g), sub_self]
  · intro x
    have hsub := ΔG_sub_const g f₀.smooth c x
    have hq' : ΔG (I := I) g (⟨f₀.toFun, f₀.smooth⟩ : C^∞⟮I, M; ℝ⟯) x = q.toFun x := hf₀Δ x
    rw [hsub, hq']

theorem existsUnique_meanZero_smooth_poisson
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (q : C^∞⟮I, M; ℝ⟯)
    (hq : (∫ x, q x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) = 0) :
    ∃! f : C^∞⟮I, M; ℝ⟯,
      (∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) = 0 ∧
        ∀ x : M, ΔG (I := I) g f x = q x := by
  obtain ⟨f, hfint, hfΔ⟩ := exists_mean_zero_smooth_poisson (I := I) (M := M) g
    (toSmoothScalar (I := I) (M := M) g q) (by simpa [toSmoothScalar] using hq)
  refine ⟨f.toContMDiffMap, ⟨?_, ?_⟩, ?_⟩
  · simpa [Regularity.SmoothScalar.coe_toContMDiffMap] using hfint
  · intro x
    simpa [toSmoothScalar, smoothScalar_coe_toContMDiffMap] using hfΔ x
  · intro y hy
    refine eq_of_laplacian_eq_of_integral_eq (I := I) (M := M) g ?_ ?_
    · intro x
      exact (hy.2 x).trans (by
        simpa [toSmoothScalar, smoothScalar_coe_toContMDiffMap] using (hfΔ x).symm)
    · rw [hy.1]
      simpa [Regularity.SmoothScalar.coe_toContMDiffMap] using hfint.symm

end Existence



end DifferentialGeometry.Analysis.Elliptic.Poisson

end
