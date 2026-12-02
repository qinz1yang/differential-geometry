module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MetricPullbackError
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DefectJetTower
public import DifferentialGeometry.Geometry.Comparison.LandauStep
public import DifferentialGeometry.Analysis.Calculus.LandauUniform
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

section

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
end

end


open DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open Set TopologicalSpace Manifold
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

def wbEta (k : ℕ) (ℓ B ε : ℝ) : ℝ :=
  landauEta (stepConst (EuclideanSpace ℝ (Fin 3)) k ℓ) B (ε / 2) k

theorem wbEta_pos (k : ℕ) {ℓ B ε : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) :
    0 < wbEta k ℓ B ε :=
  landauEta_pos (B := B) (one_le_stepConst (E := EuclideanSpace ℝ (Fin 3)) k hℓ)
    (half_pos hε) k

theorem wbCore (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (g : ℝ → SmoothRiemannianMetric (𝓡 3) N) (f : H.Carrier → N) (U : Opens H.Carrier)
    (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y))
    (k : ℕ) (K : ℕ → Set U) (hKm : ∀ j, K (j + 1) ⊆ K j) {ℓ B ε t : ℝ} (hℓ : 0 < ℓ) (hB : 1 ≤ B)
    (hε : 0 < ε) (ht : 0 < t)
    {D : RealTimeInterval} (S' : SolutionOn (I := 𝓡 3) (M := U) D) (hS : IsSolutionOn S')
    (hreg : Icc t (2 * t) ⊆ D.regular)
    (hgram : ∀ (x₀ : U) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × U => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
          (S'.base.metric p.1) x₀ p.2 i j)
        (Icc t (2 * t) ×ˢ (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) x₀).baseSet))
    (hmet : ∀ r ∈ Icc t (2 * t), S'.base.metric r = pullbackRestrict H (g r) f U hF hinj)
    (hRef : ∀ j ≤ k + 1, ∀ r ∈ Ioo t (2 * t), ∀ x ∈ K 0,
      Real.sqrt (normSq0S (H.metric.restrictOpen U) x (j + 2)
        (defectJet S' (H.metric.restrictOpen U) j r x)) ≤ B * r)
    (hgeo : ∀ j < k, ∀ x ∈ K (j + 1),
      ∀ e : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) → TangentSpace (𝓡 3) x,
      (∀ i m, (H.metric.restrictOpen U).inner x (e i) (e m) = if i = m then 1 else 0) →
      ∀ a : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))),
        ∃ (γ : ℝ → U) (hγ0 : γ 0 = x)
          (P : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) → (r : ℝ) → TangentSpace (𝓡 3) (γ r)),
          (∀ i, P i 0 = hγ0.symm ▸ e i) ∧
          (∀ s ∈ Icc (0 : ℝ) ℓ, γ s ∈ K j ∧ ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 2 γ s ∧
            HasGeodesicEquationAt (I := 𝓡 3) (H.metric.restrictOpen U) γ s ∧
            (∀ i, DifferentiableAt ℝ (chartRepAt (I := 𝓡 3) γ (P i) s) s) ∧
            (∀ i, covDerivAlong (I := 𝓡 3) (H.metric.restrictOpen U) γ (P i) s = 0) ∧
            (∀ i m, (H.metric.restrictOpen U).inner (γ s) (P i s) (P m s) = if i = m then 1 else 0) ∧
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s) (1 : ℝ) = P a s))
    (hdef0 : ∀ r ∈ Ioo t (2 * t), ∀ x ∈ K 0,
      Real.sqrt (normSq0S (H.metric.restrictOpen U) x (0 + 2)
        (defectJet S' (H.metric.restrictOpen U) 0 r x)) ≤ wbEta k ℓ B ε * r)
    (h0 : ∀ j ≤ k, ∀ x ∈ K k, Geometry.Hyperbolic.ckErr H (g t) t⁻¹ f j x < ε / 2) :
    ∀ j ≤ k, ∀ s ∈ Icc t (2 * t), ∀ x ∈ K k, Geometry.Hyperbolic.ckErr H (g s) s⁻¹ f j x < ε := by
  have hC := one_le_stepConst (E := EuclideanSpace ℝ (Fin 3)) k hℓ
  have hdefs := landau_small_uniform
    (fun j r x => Real.sqrt (normSq0S (H.metric.restrictOpen U) x (j + 2)
      (defectJet S' (H.metric.restrictOpen U) j r x)))
    (Ioo t (2 * t)) (fun r hr => ht.trans hr.1) K hKm k hC hB
    (fun j hj r _ α β hα0 hβ0 hα hβ =>
      defectJet_step_bound S' (H.metric.restrictOpen U) K k hℓ hgeo j hj r α β hα0 hβ0 hα hβ)
    hRef (half_pos hε) hdef0
  exact ckErr_window_lt H g f U hF hinj S' hS ht (by linarith) (le_refl _) hreg hgram hmet k
    (K k) (half_pos hε).le (by linarith) h0 hdefs

end DifferentialGeometry.RicciFlow.LongTime
