module

public import DifferentialGeometry.Geometry.Exponential.ChartAtlas
public import DifferentialGeometry.Geometry.Exponential.TransferField
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CkErrNaturalitySource
public import DifferentialGeometry.Geometry.Metric.PullbackCompleteness

@[expose] public section


open DifferentialGeometry.Geometry.Riemannian.Exponential

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
open Set
open Manifold DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem riemannianEDistOf_isometry (H H' : FiniteVolumeHyperbolicModel.{u})
    (e : H.Carrier ≃ H'.Carrier) (he : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (he' : ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm)
    (hiso : ∀ p, localPullInner H'.metric e p = H.metric.inner p) (p q : H.Carrier) :
    riemannianEDistOf H'.metric (e p) (e q) = riemannianEDistOf H.metric p q := by
  set Φ := isoDiffeo e he he'
  have hinner : ∀ (x : H.Carrier) (v w : TangentSpace (𝓡 3) x),
      (Diffeomorph.pullbackMetricCross H'.metric Φ).inner x v w = H.metric.inner x v w := by
    intro x v w
    rw [Diffeomorph.pullbackMetricCross_inner]
    have h := congrArg (fun L => L v w) (hiso x)
    simp only [localPullInner_apply] at h
    exact h
  have hmetric : Diffeomorph.pullbackMetricCross H'.metric Φ = H.metric := by
    ext x v w
    exact hinner x v w
  have h1 := riemannianEDistOf_pullbackMetricCross H'.metric Φ p q
  rw [← hmetric]
  exact h1.symm

theorem exists_isometric_equivalence_close_on_compact
    (hHG06 : ∀ (H : FiniteVolumeHyperbolicModel.{u}) (o : H.Carrier) (η : ℝ), 0 < η →
      ∃ ξ : ℝ, 0 < ξ ∧ ∃ n : ℕ, ξ = 1 / ((n : ℝ) + 1) ∧ η⁻¹ < ξ⁻¹ ∧
        ∀ (H' : FiniteVolumeHyperbolicModel.{u}) (Tr : HyperbolicTruncation H)
          (Tr' : HyperbolicTruncation H'), Tr.count ≤ Tr'.count →
        ∀ (U : TopologicalSpace.Opens H.Carrier) (f : H.Carrier → H'.Carrier),
          riemannianClosedBallOf H.metric o ξ⁻¹ ⊆ U →
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
          IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
          (∀ k : ℕ, k ≤ n + 1 → ∀ p ∈ riemannianClosedBallOf H.metric o ξ⁻¹,
            Geometry.Hyperbolic.ckErr H H'.metric 1 f k p < ξ / 3) →
          ∃ e : H.Carrier ≃ H'.Carrier, ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
            ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm ∧
            (∀ p, localPullInner H'.metric e p = H.metric.inner p) ∧
            ∀ p ∈ riemannianClosedBallOf H.metric o η⁻¹,
              riemannianEDistOf H'.metric (e p) (f p) < ENNReal.ofReal η)
    (hHPS01 : ∀ (H : FiniteVolumeHyperbolicModel.{u}) (o : H.Carrier)
      (A : CkAtlas (𝓡 3) H.Carrier) (D2 : Set H.Carrier), IsCompact D2 → D2 ⊆ A.cover →
      ∀ (k : ℕ) (ρ ε : ℝ), 0 < ρ → 0 < ε →
      ∃ R θ δ : ℝ, 0 < R ∧ 0 < θ ∧ 0 < δ ∧ ∃ m : ℕ, ∃ O : Set H.Carrier, IsOpen O ∧ D2 ⊆ O ∧
        O ⊆ riemannianBallOf H.metric o R ∧
        ∀ (H' : FiniteVolumeHyperbolicModel.{u}) (e : H.Carrier ≃ H'.Carrier),
          ContMDiff (𝓡 3) (𝓡 3) ∞ e → ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm →
          (∀ p, localPullInner H'.metric e p = H.metric.inner p) →
        ∀ (U : TopologicalSpace.Opens H.Carrier) (f : H.Carrier → H'.Carrier),
          riemannianBallOf H.metric o (2 * R) ⊆ U → ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
          IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
          (∀ j : ℕ, j ≤ m → ∀ p ∈ riemannianBallOf H.metric o (2 * R),
            Geometry.Hyperbolic.ckErr H H'.metric 1 f j p < δ) →
          (∀ p ∈ riemannianBallOf H.metric o R,
            riemannianEDistOf H'.metric (e p) (f p) < ENNReal.ofReal θ) →
          (∀ p ∈ O, riemannianEDistOf H.metric p (e.symm (f p)) < ENNReal.ofReal ρ) ∧
          CkCloseInAtlas A D2 k ε (fun p => e.symm (f p)) ∧
          e '' O ⊆ f '' (U : Set H.Carrier) ∧
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun p => Function.invFunOn f U (e p)) O ∧
          (∀ p ∈ O, riemannianEDistOf H.metric p (Function.invFunOn f U (e p)) <
            ENNReal.ofReal ρ) ∧
          CkCloseInAtlas A D2 k ε (fun p => Function.invFunOn f U (e p))) :
    ∀ (H : FiniteVolumeHyperbolicModel.{u}) (o : H.Carrier) (A : CkAtlas (𝓡 3) H.Carrier)
      (D2 : Set H.Carrier), IsCompact D2 → D2 ⊆ A.cover → ∀ (k : ℕ) (ρ ε : ℝ), 0 < ρ → 0 < ε →
      ∃ δ₀ R : ℝ, 0 < δ₀ ∧ 0 < R ∧ ∃ m : ℕ, ∃ O : Set H.Carrier, IsOpen O ∧ D2 ⊆ O ∧
        O ⊆ riemannianBallOf H.metric o R ∧
        ∀ (H' : FiniteVolumeHyperbolicModel.{u}) (Tr : HyperbolicTruncation H)
          (Tr' : HyperbolicTruncation H'), Tr.count ≤ Tr'.count →
        ∀ (U : TopologicalSpace.Opens H.Carrier) (f : H.Carrier → H'.Carrier),
          riemannianBallOf H.metric o (2 * R) ⊆ U →
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
          IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
          (∀ j : ℕ, j ≤ m → ∀ p ∈ riemannianBallOf H.metric o (2 * R),
            Geometry.Hyperbolic.ckErr H H'.metric 1 f j p < δ₀) →
          ∃ e : H.Carrier ≃ H'.Carrier, ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
            ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm ∧
            (∀ p, localPullInner H'.metric e p = H.metric.inner p) ∧
            ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun p => e.symm (f p)) O ∧
            (∀ p ∈ O, riemannianEDistOf H.metric p (e.symm (f p)) < ENNReal.ofReal ρ) ∧
            CkCloseInAtlas A D2 k ε (fun p => e.symm (f p)) ∧
            e '' O ⊆ f '' (U : Set H.Carrier) ∧
            ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun p => Function.invFunOn f U (e p)) O ∧
            (∀ p ∈ O, riemannianEDistOf H.metric p (Function.invFunOn f U (e p)) <
              ENNReal.ofReal ρ) ∧
            CkCloseInAtlas A D2 k ε (fun p => Function.invFunOn f U (e p)) := by
  intro H o A D2 hD2 hD2A k ρ ε hρ hε
  obtain ⟨R, θ, δ, hR, hθ, hδ, m, O, hO, hD2O, hOR, hP⟩ :=
    hHPS01 H o A D2 hD2 hD2A k ρ ε hρ hε
  set η : ℝ := min θ R⁻¹ with hη_def
  have hη : 0 < η := lt_min hθ (inv_pos.2 hR)
  obtain ⟨ξ, hξ, n, -, -, hG⟩ := hHG06 H o η hη
  have hξinv : 0 < ξ⁻¹ := inv_pos.2 hξ
  have hR1 : 0 < max R ξ⁻¹ := lt_max_of_lt_left hR
  refine ⟨min δ (ξ / 3), max R ξ⁻¹, lt_min hδ (by positivity), hR1, max m (n + 1), O, hO, hD2O,
    hOR.trans (riemannianBallOf_mono H.metric o (le_max_left _ _)), ?_⟩
  intro H' Tr Tr' hcount U f hU hf hemb herr
  have hcb : riemannianClosedBallOf H.metric o ξ⁻¹ ⊆
      riemannianBallOf H.metric o (2 * max R ξ⁻¹) :=
    riemannianClosedBallOf_subset_riemannianBallOf_of_lt H.metric o (by have := le_max_right R ξ⁻¹; linarith) (by positivity)
  obtain ⟨e, he, he', hiso, hclose⟩ := hG H' Tr Tr' hcount U f (hcb.trans hU) hf hemb
    (fun j hj p hp => (herr j (hj.trans (le_max_right _ _)) p (hcb hp)).trans_le
      (min_le_right _ _))
  have hball2 : riemannianBallOf H.metric o (2 * R) ⊆
      riemannianBallOf H.metric o (2 * max R ξ⁻¹) :=
    riemannianBallOf_mono H.metric o (by have := le_max_left R ξ⁻¹; linarith)
  have hRη : R ≤ η⁻¹ := (le_inv_comm₀ hR hη).2 (min_le_right _ _)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hP H' e he he' hiso U f (hball2.trans hU) hf hemb
    (fun j hj p hp => (herr j (hj.trans (le_max_left _ _)) p (hball2 hp)).trans_le
      (min_le_left _ _))
    (fun p hp => (hclose p (riemannianBallOf_subset_riemannianClosedBallOf_of_le H.metric o hRη hp)).trans_le
      (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  have hOU : O ⊆ (U : Set H.Carrier) :=
    hOR.trans ((riemannianBallOf_mono H.metric o (by linarith)).trans (hball2.trans hU))
  exact ⟨e, he, he', hiso, he'.comp_contMDiffOn (hf.mono hOU), h1, h2, h3, h4, h5, h6⟩

end DifferentialGeometry.RicciFlow.LongTime
