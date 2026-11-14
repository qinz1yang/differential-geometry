module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DefectJetTower
public import DifferentialGeometry.Geometry.Comparison.LandauStep

@[expose] public section

open DifferentialGeometry.Geometry.Comparison

set_option autoImplicit false

noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.LongTime

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

def stepConst (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (Nord : ℕ) (ℓ : ℝ) : ℝ :=
  4 * (Module.finrank ℝ E : ℝ) ^ (Nord + 3) * (1 + 1 / ℓ)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem one_le_stepConst (Nord : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    1 ≤ stepConst E Nord ℓ := by
  have hn : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h1 : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ (Nord + 3) := one_le_pow₀ hn
  have h2 : (1 : ℝ) ≤ 1 + 1 / ℓ := by
    have : 0 ≤ 1 / ℓ := by positivity
    linarith
  unfold stepConst
  nlinarith

theorem defectJet_step_bound {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (h : SmoothRiemannianMetric I M) (K : ℕ → Set M) (Nord : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hgeo : ∀ j < Nord, ∀ x ∈ K (j + 1), ∀ e : Fin (Module.finrank ℝ E) → TangentSpace I x,
      (∀ i k, h.inner x (e i) (e k) = if i = k then 1 else 0) →
      ∀ a : Fin (Module.finrank ℝ E), ∃ (γ : ℝ → M) (hγ0 : γ 0 = x)
        (P : Fin (Module.finrank ℝ E) → (r : ℝ) → TangentSpace I (γ r)),
        (∀ i, P i 0 = hγ0.symm ▸ e i) ∧
        (∀ t ∈ Icc 0 ℓ, γ t ∈ K j ∧ ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t ∧
          HasGeodesicEquationAt (I := I) h γ t ∧
          (∀ i, DifferentiableAt ℝ (chartRepAt (I := I) γ (P i) t) t) ∧
          (∀ i, covDerivAlong (I := I) h γ (P i) t = 0) ∧
          (∀ i k, h.inner (γ t) (P i t) (P k t) = if i = k then 1 else 0) ∧
          (mfderiv 𝓘(ℝ, ℝ) I γ t) (1 : ℝ) = P a t)) :
    ∀ j, j < Nord → ∀ r : ℝ, ∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
      (∀ x ∈ K j, Real.sqrt (normSq0S h x (j + 2) (defectJet S h j r x)) ≤ α) →
      (∀ x ∈ K j, Real.sqrt (normSq0S h x (j + 2 + 2) (defectJet S h (j + 2) r x)) ≤ β) →
      ∀ x ∈ K (j + 1),
        Real.sqrt (normSq0S h x (j + 1 + 2) (defectJet S h (j + 1) r x)) ≤
          stepConst E Nord ℓ * (Real.sqrt (α * β) + α) := by
  intro j hj r α β hα0 hβ0 hα hβ x hx
  have hstep := norm_nabla_sq_le_of_norm_le_and_norm_nabla_sq_le (I := I) (s := j + 2) h
    (defectJetField (S.base.metric r) h j r)
    (defectJetField (S.base.metric r) h (j + 1) r)
    (defectJetField (S.base.metric r) h (j + 2) r)
    (fun y => defectJetField_succ_apply (S.base.metric r) h j r y)
    (fun y => defectJetField_succ_apply (S.base.metric r) h (j + 1) r y)
    (K (j + 1)) (K j) hℓ (hgeo j hj)
    (fun y hy => by rw [← defectJet_eq_field]; exact hα y hy)
    (fun y hy => by rw [← defectJet_eq_field]; exact hβ y hy) x hx
  rw [← defectJet_eq_field] at hstep
  have hN : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ (j + 2 + 1) := by
    have hn : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    exact one_le_pow₀ hn
  have h1 := sqrt_step_bound hα0 hℓ hN hstep
  refine h1.trans ?_
  have hn : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hpow : (Module.finrank ℝ E : ℝ) ^ (j + 2 + 1) ≤ (Module.finrank ℝ E : ℝ) ^ (Nord + 3) :=
    pow_le_pow_right₀ hn (by omega)
  have hs : 0 ≤ Real.sqrt (α * β) + α := by positivity
  have hl : 0 ≤ 1 + 1 / ℓ := by positivity
  unfold stepConst
  apply mul_le_mul_of_nonneg_right _ hs
  nlinarith [mul_le_mul_of_nonneg_right hpow hl]

end DifferentialGeometry.RicciFlow.LongTime
