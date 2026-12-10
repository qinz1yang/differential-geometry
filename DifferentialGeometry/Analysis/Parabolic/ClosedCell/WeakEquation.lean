module

public import DifferentialGeometry.Analysis.Calculus.AffineComposition
public import DifferentialGeometry.Analysis.Elliptic.MetricExtension.ClosedCellCoefficients
public import DifferentialGeometry.Analysis.Integration.Measure.Affine
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Affine
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Calculus

variable {n : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin n)

theorem weighted_weak_equation_comp_add_smul
    (μ : Measure ℝ) (J : Set ℝ) (Ω : Set V)
    (ρ U F : ℝ × V → ℝ) (A : Fin n → Fin n → ℝ × V → ℝ)
    (K : Fin n → ℝ × V → ℝ)
    (hweak : ∀ φ : ℝ × V → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ J ×ˢ Ω →
      (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂μ.prod (volume.restrict Ω)) =
        (∑ j, ∫ p, (∑ i, A i j p * K i p) *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ.prod (volume.restrict Ω)) -
        ∫ p, F p * φ p ∂μ.prod (volume.restrict Ω))
    (b : V) {r : ℝ} (hr : r ≠ 0) :
    let S : ℝ × V → ℝ × V := fun p => (p.1, b + r • p.2)
    let δ := |r ^ n|
    ∀ φ : ℝ × V → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ J ×ˢ ((fun x => b + r • x) ⁻¹' Ω) →
      (∫ p, (δ * ρ (S p)) * U (S p) * fderiv ℝ φ p (1, 0)
        ∂μ.prod (volume.restrict ((fun x => b + r • x) ⁻¹' Ω))) =
        (∑ j, ∫ p, (∑ i, (δ / r ^ 2 * A i j (S p)) * (r * K i (S p))) *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1)
            ∂μ.prod (volume.restrict ((fun x => b + r • x) ⁻¹' Ω))) -
        ∫ p, (δ * F (S p)) * φ p
          ∂μ.prod (volume.restrict ((fun x => b + r • x) ⁻¹' Ω)) := by
  intro S δ φ hφ hφc hφs
  let ψ : ℝ × V → ℝ := fun p => φ (p.1, r⁻¹ • (p.2 - b))
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    contDiff_comp_spatial_affine_inverse b r hφ
  have hψc : HasCompactSupport ψ :=
    hasCompactSupport_comp_spatial_affine_inverse b hr hφc
  have hψs : tsupport ψ ⊆ J ×ˢ Ω :=
    tsupport_comp_spatial_affine_inverse_subset_of_preimage b hr hφs
  have hvalue (p : ℝ × V) : ψ (S p) = φ p := by
    simp only [ψ, S]
    congr 1
    simp [smul_smul, hr, sub_eq_add_neg, add_assoc]
  have htime (p : ℝ × V) :
      fderiv ℝ ψ (S p) (1, 0) = fderiv ℝ φ p (1, 0) :=
    fderiv_comp_spatial_affine_inverse_time_at_image b hr
      ((hφ.differentiable (by simp)) p)
  have hspace (j : Fin n) (p : ℝ × V) :
      fderiv ℝ ψ (S p) (0, EuclideanSpace.single j 1) =
        r⁻¹ * fderiv ℝ φ p (0, EuclideanSpace.single j 1) :=
    fderiv_comp_spatial_affine_inverse_spatial_at_image b hr
      ((hφ.differentiable (by simp)) p) (EuclideanSpace.single j 1)
  have hchange (f : ℝ × V → ℝ) :
      (∫ p, δ * f (S p)
        ∂μ.prod (volume.restrict ((fun x => b + r • x) ⁻¹' Ω))) =
        ∫ p, f p ∂μ.prod (volume.restrict Ω) := by
    simpa only [S, δ, finrank_euclideanSpace_fin, smul_eq_mul] using
      integral_prod_abs_pow_smul_comp_add_smul μ volume f b hr Ω
  have hleft :
      (∫ p, (δ * ρ (S p)) * U (S p) * fderiv ℝ φ p (1, 0)
        ∂μ.prod (volume.restrict ((fun x => b + r • x) ⁻¹' Ω))) =
        ∫ p, ρ p * U p * fderiv ℝ ψ p (1, 0) ∂μ.prod (volume.restrict Ω) := by
    rw [← hchange (fun p => ρ p * U p * fderiv ℝ ψ p (1, 0))]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p => by dsimp only; rw [htime]; ring
  have hright (j : Fin n) :
      (∫ p, (∑ i, (δ / r ^ 2 * A i j (S p)) * (r * K i (S p))) *
        fderiv ℝ φ p (0, EuclideanSpace.single j 1)
          ∂μ.prod (volume.restrict ((fun x => b + r • x) ⁻¹' Ω))) =
        ∫ p, (∑ i, A i j p * K i p) *
          fderiv ℝ ψ p (0, EuclideanSpace.single j 1) ∂μ.prod (volume.restrict Ω) := by
    rw [← hchange (fun p => (∑ i, A i j p * K i p) *
      fderiv ℝ ψ p (0, EuclideanSpace.single j 1))]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun p => ?_
    dsimp only
    rw [hspace]
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hr]
  have hforcing :
      (∫ p, (δ * F (S p)) * φ p
        ∂μ.prod (volume.restrict ((fun x => b + r • x) ⁻¹' Ω))) =
        ∫ p, F p * ψ p ∂μ.prod (volume.restrict Ω) := by
    rw [← hchange (fun p => F p * ψ p)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p => by dsimp only; rw [hvalue]; ring
  rw [hleft, hforcing]
  simp only [hright]
  exact hweak ψ hψ hψc hψs

end DifferentialGeometry.Analysis.Parabolic
end
end

section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Parabolic

variable {n : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin n)

theorem exists_lp_weighted_weak_equation_comp_add_smul
    (μ : Measure ℝ) (J : Set ℝ) (Ω : Set V)
    (ρ : ℝ × V → ℝ) (A : Fin n → Fin n → ℝ × V → ℝ)
    {p : ℝ≥0∞} (U F : Lp ℝ p (μ.prod (volume.restrict Ω)))
    (K : Fin n → Lp ℝ p (μ.prod (volume.restrict Ω)))
    (hspatial : ∀ k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => K k (t, x)) (fun x => U (t, x)) Ω)
    (hweak : ∀ φ : ℝ × V → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ J ×ˢ Ω →
      (∫ q, ρ q * U q * fderiv ℝ φ q (1, 0) ∂μ.prod (volume.restrict Ω)) =
        (∑ j, ∫ q, (∑ i, A i j q * K i q) *
          fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂μ.prod (volume.restrict Ω)) -
        ∫ q, F q * φ q ∂μ.prod (volume.restrict Ω))
    (b : V) {r : ℝ} (hr : r ≠ 0) :
    let ν := μ.prod (volume.restrict ((fun x => b + r • x) ⁻¹' Ω))
    let S : ℝ × V → ℝ × V := fun q => (q.1, b + r • q.2)
    let δ := |r ^ n|
    ∃ Uh Fh : Lp ℝ p ν, ∃ Kh : Fin n → Lp ℝ p ν,
      (Uh =ᵐ[ν] fun q => U (S q)) ∧
      (Fh =ᵐ[ν] fun q => δ * F (S q)) ∧
      (∀ i, Kh i =ᵐ[ν] fun q => r * K i (S q)) ∧
      (∀ k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
        (fun x => Kh k (t, x)) (fun x => Uh (t, x))
        ((fun x => b + r • x) ⁻¹' Ω)) ∧
      ∀ φ : ℝ × V → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
        HasCompactSupport φ → tsupport φ ⊆ J ×ˢ ((fun x => b + r • x) ⁻¹' Ω) →
        (∫ q, (δ * ρ (S q)) * Uh q * fderiv ℝ φ q (1, 0) ∂ν) =
          (∑ j, ∫ q, (∑ i, (δ / r ^ 2 * A i j (S q)) * Kh i q) *
            fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂ν) -
          ∫ q, Fh q * φ q ∂ν := by
  intro ν S δ
  have hU : MemLp (fun q => U (S q)) p ν :=
    (Lp.memLp U).comp_prod_add_smul μ volume b hr
  have hF : MemLp (fun q => δ * F (S q)) p ν :=
    ((Lp.memLp F).comp_prod_add_smul μ volume b hr).const_mul δ
  have hK (i : Fin n) : MemLp (fun q => r * K i (S q)) p ν :=
    ((Lp.memLp (K i)).comp_prod_add_smul μ volume b hr).const_mul r
  let Uh := hU.toLp (fun q => U (S q))
  let Fh := hF.toLp (fun q => δ * F (S q))
  let Kh := fun i => (hK i).toLp (fun q => r * K i (S q))
  have hUh : Uh =ᵐ[ν] fun q => U (S q) := hU.coeFn_toLp
  have hFh : Fh =ᵐ[ν] fun q => δ * F (S q) := hF.coeFn_toLp
  have hKh (i : Fin n) : Kh i =ᵐ[ν] fun q => r * K i (S q) := (hK i).coeFn_toLp
  refine ⟨Uh, Fh, Kh, hUh, hFh, hKh, ?_, ?_⟩
  · intro k
    filter_upwards [hspatial k, Measure.ae_ae_of_ae_prod hUh,
      Measure.ae_ae_of_ae_prod (hKh k)] with t ht hUt hKt
    exact (ht.comp_add_smul b hr).congr_ae
      (Filter.EventuallyEq.symm hUt) (Filter.EventuallyEq.symm hKt)
  · intro φ hφ hφc hφs
    have hraw := weighted_weak_equation_comp_add_smul μ J Ω ρ U F A
      (fun i => K i) hweak b hr φ hφ hφc hφs
    calc
      _ = ∫ q, (δ * ρ (S q)) * U (S q) * fderiv ℝ φ q (1, 0) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hUh] with q hq
        rw [hq]
      _ = (∑ j, ∫ q, (∑ i, (δ / r ^ 2 * A i j (S q)) * (r * K i (S q))) *
            fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂ν) -
          ∫ q, (δ * F (S q)) * φ q ∂ν := hraw
      _ = _ := by
        apply congrArg₂ (fun x y : ℝ => x - y)
        · apply Finset.sum_congr rfl
          intro j _
          apply integral_congr_ae
          filter_upwards [ae_all_iff.mpr hKh] with q hq
          simp only [hq]
        · apply integral_congr_ae
          filter_upwards [hFh] with q hq
          rw [hq]

end DifferentialGeometry.Analysis.Parabolic
end
end

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Matrix Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Handle

local instance ClosedCell.WeakEquation.instChartedSpaceEuclideanHalfSpaceHAddNatOfNatClosedCell (m : ℕ) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  closedCellChartedSpaceSucc m

local instance instIsManifoldWeakEquation (m : ℕ) :
    IsManifold (𝓡∂ (m + 1)) ∞ (ClosedCell (m + 1)) :=
  closedCellIsManifold m

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "V" => EuclideanSpace ℝ (Fin (m + 1))
local notation "W" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

theorem exists_closedCell_lp_weighted_weak_equation
    (D : TimeInterval.RealTimeInterval) (g : ℝ → SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph (𝓡 (m + 1)) I V M ∞)
    (c : V) {r : ℝ} (hr : 0 < r)
    (hsource : Metric.closedBall c r ⊆ Φ.source)
    (α : ClosedCell (m + 1)) (hα : ‖α.val‖ < 1)
    (μ : Measure ℝ) (J : Set ℝ) (Ω : Set W) :
    let b : W := (toEuclidean (E := V)) c -
      r • (toEuclidean (E := V)) (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0)
    let Ψ : W → M := fun z => Φ ((toEuclidean (E := V)).symm z)
    let Q : ℝ × W → Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
      fun q => Matrix.of (fun i j => pullbackMetricCoefficients (g q.1) Ψ q.2
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    ((fun x => b + r • x) ⁻¹' Ω ⊆
      toEuclidean (E := V) '' interior (extChartAt (𝓡∂ (m + 1)) α).target) →
    ∀ {p : ℝ≥0∞} (U F : Lp ℝ p (μ.prod (volume.restrict Ω)))
      (K : Fin (Module.finrank ℝ V) → Lp ℝ p (μ.prod (volume.restrict Ω))),
      (∀ k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
        (fun x => K k (t, x)) (fun x => U (t, x)) Ω) →
      (∀ φ : ℝ × W → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
        HasCompactSupport φ → tsupport φ ⊆ J ×ˢ Ω →
        (∫ q, Real.sqrt (Q q).det * U q * fderiv ℝ φ q (1, 0)
          ∂μ.prod (volume.restrict Ω)) =
          (∑ j, ∫ q, (∑ i, (Real.sqrt (Q q).det * (Q q)⁻¹ i j) * K i q) *
            fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂μ.prod (volume.restrict Ω)) -
          ∫ q, F q * φ q ∂μ.prod (volume.restrict Ω)) →
      let ν := μ.prod (volume.restrict ((fun x => b + r • x) ⁻¹' Ω))
      ∃ Uh Fh : Lp ℝ p ν, ∃ Kh : Fin (Module.finrank ℝ V) → Lp ℝ p ν,
        (Uh =ᵐ[ν] fun q => U (q.1, b + r • q.2)) ∧
        (Fh =ᵐ[ν] fun q => r ^ Module.finrank ℝ V * F (q.1, b + r • q.2)) ∧
        (∀ i, Kh i =ᵐ[ν] fun q => r * K i (q.1, b + r • q.2)) ∧
        (∀ k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
          (fun x => Kh k (t, x)) (fun x => Uh (t, x))
          ((fun x => b + r • x) ⁻¹' Ω)) ∧
        ∀ φ : ℝ × W → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
          HasCompactSupport φ → tsupport φ ⊆ J ×ˢ ((fun x => b + r • x) ⁻¹' Ω) →
          (∫ q, Elliptic.densityOnEuclid
              ((DifferentialGeometry.Geometry.Metric.Family.closedCellPullbackMetricFamily D g Φ c hr hsource).metric q.1) α q.2 *
            Uh q * fderiv ℝ φ q (1, 0) ∂ν) =
            (∑ j, ∫ q, (∑ i, Elliptic.weightedInvGramOnEuclid
                ((DifferentialGeometry.Geometry.Metric.Family.closedCellPullbackMetricFamily D g Φ c hr hsource).metric q.1) α i j q.2 *
              Kh i q) * fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂ν) -
            ∫ q, Fh q * φ q ∂ν := by
  intro b Ψ Q hΩ p U F K hspatial hweak ν
  let ρ : ℝ × W → ℝ := fun q => Real.sqrt (Q q).det
  let A := fun i j (q : ℝ × W) => Real.sqrt (Q q).det * (Q q)⁻¹ i j
  let S : ℝ × W → ℝ × W := fun q => (q.1, b + r • q.2)
  let δ := |r ^ Module.finrank ℝ V|
  have hδ : δ = r ^ Module.finrank ℝ V := abs_of_pos (pow_pos hr _)
  obtain ⟨Uh, Fh, Kh, hU, hF, hK, hspatialH, hweakH⟩ :=
    exists_lp_weighted_weak_equation_comp_add_smul μ J Ω ρ A U F K
      hspatial hweak b hr.ne'
  refine ⟨Uh, Fh, Kh, hU, ?_, hK, hspatialH, ?_⟩
  · simpa only [abs_of_pos (pow_pos hr _)] using hF
  · intro φ hφ hφc hφs
    have hρ (q : ℝ × W) (hq : q.2 ∈ (fun x => b + r • x) ⁻¹' Ω) :
        Elliptic.densityOnEuclid
            ((DifferentialGeometry.Geometry.Metric.Family.closedCellPullbackMetricFamily D g Φ c hr hsource).metric q.1) α q.2 =
          δ * ρ (S q) := by
      rw [hδ]
      exact MetricExtension.densityOnEuclid_closedCellPullbackMetricFamily_affine
        D g Φ c hr hsource q.1 α hα (hΩ hq)
    have hA (q : ℝ × W) (hq : q.2 ∈ (fun x => b + r • x) ⁻¹' Ω)
        (i j : Fin (Module.finrank ℝ V)) :
        Elliptic.weightedInvGramOnEuclid
            ((DifferentialGeometry.Geometry.Metric.Family.closedCellPullbackMetricFamily D g Φ c hr hsource).metric q.1) α i j q.2 =
          (δ / r ^ 2) * A i j (S q) := by
      rw [hδ]
      exact MetricExtension.weightedInvGramOnEuclid_closedCellPullbackMetricFamily_affine
        D g Φ c hr hsource q.1 α hα (hΩ hq) i j
    have hzero (q : ℝ × W) (hq : q.2 ∉ (fun x => b + r • x) ⁻¹' Ω)
        (v : ℝ × W) : fderiv ℝ φ q v = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun x : ℝ × W => fderiv ℝ φ x v)
        (fun h => hq (hφs ((tsupport_fderiv_apply_subset ℝ v) h)).2)
    have hleft :
        (∫ q, Elliptic.densityOnEuclid
            ((DifferentialGeometry.Geometry.Metric.Family.closedCellPullbackMetricFamily D g Φ c hr hsource).metric q.1) α q.2 *
          Uh q * fderiv ℝ φ q (1, 0) ∂ν) =
          ∫ q, (δ * ρ (S q)) * Uh q * fderiv ℝ φ q (1, 0) ∂ν := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun q => ?_
      dsimp only
      by_cases hq : q.2 ∈ (fun x => b + r • x) ⁻¹' Ω
      · rw [hρ q hq]
      · simp only [hzero q hq (1, 0), mul_zero]
    have hright (j : Fin (Module.finrank ℝ V)) :
        (∫ q, (∑ i, Elliptic.weightedInvGramOnEuclid
            ((DifferentialGeometry.Geometry.Metric.Family.closedCellPullbackMetricFamily D g Φ c hr hsource).metric q.1) α i j q.2 *
          Kh i q) * fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂ν) =
          ∫ q, (∑ i, (δ / r ^ 2 * A i j (S q)) * Kh i q) *
            fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂ν := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun q => ?_
      dsimp only
      by_cases hq : q.2 ∈ (fun x => b + r • x) ⁻¹' Ω
      · simp only [hA q hq]
      · simp only [hzero q hq (0, EuclideanSpace.single j 1), mul_zero]
    rw [hleft]
    simp only [hright]
    exact hweakH φ hφ hφc hφs

end DifferentialGeometry.Analysis.Parabolic
