module

public import DifferentialGeometry.Geometry.Metric.Convergence.ReferenceChange
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CompBridge
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CompLocalDiffeo
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay

@[expose] public section


set_option autoImplicit false

noncomputable section

open Set Filter Topology DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open Manifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hcomp (H : FiniteVolumeHyperbolicModel.{u}) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold (𝓡 3) ∞ N] (g' : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ)
        (f : H.Carrier → N) (E : H.Carrier → H.Carrier) (R : ℝ),
        ContMDiff (𝓡 3) (𝓡 3) ∞ E →
        Set.InjOn E (riemannianBallOf H.metric H.basepoint R) →
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (E '' riemannianBallOf H.metric H.basepoint R) →
        (∀ i : ℕ, i ≤ k → ∀ p ∈ riemannianBallOf H.metric H.basepoint R,
          Geometry.Hyperbolic.ckErr H H.metric 1 E i p ≤ δ) →
        (∀ i : ℕ, i ≤ k → ∀ q ∈ E '' riemannianBallOf H.metric H.basepoint R,
          Geometry.Hyperbolic.ckErr H g' c f i q ≤ δ) →
        ∀ p ∈ riemannianBallOf H.metric H.basepoint R, Geometry.Hyperbolic.ckErr H g' c (f ∘ E) k p < ε := by
  obtain ⟨δa, hδa, habs⟩ := Geometry.Metric.Convergence.ckComp_abstract (E := EuclideanSpace ℝ (Fin 3)) (I := 𝓡 3) k
    (half_pos hε)
  refine ⟨min δa (1 / 2), lt_min hδa (by norm_num), ?_⟩
  intro N _ _ _ g' c f E R hEs hinjE hf hE hF p hp
  let U : TopologicalSpace.Opens H.Carrier :=
    ⟨riemannianBallOf H.metric H.basepoint R, Geometry.Metric.isOpen_riemannianBallOf H.metric H.basepoint R⟩
  have h0 : ∀ y ∈ (U : Set H.Carrier), Geometry.Hyperbolic.ckErr H H.metric 1 E 0 y < 1 := fun y hy =>
    lt_of_le_of_lt ((hE 0 (Nat.zero_le k) y hy).trans (min_le_right _ _)) (by norm_num)
  obtain ⟨Φ, hsrc, hΦE, hmf⟩ := exists_partialDiffeomorph_of_ckErr0 H E hEs U hinjE h0
  subst hΦE
  have hU : (U : Set H.Carrier) ⊆ Φ.source := hsrc.symm.subset
  have hlt : ∀ y ∈ (Φ : H.Carrier → H.Carrier) '' (U : Set H.Carrier),
      Geometry.Hyperbolic.ckErr H g' c f 0 y < 1 := by
    intro y hy
    exact lt_of_le_of_lt ((hF 0 (Nat.zero_le k) y hy).trans (min_le_right _ _))
      (by norm_num)
  have hc : 0 < c := (ckErr0_immersion H g' c f (Φ p) (hlt (Φ p) ⟨p, hp, rfl⟩)).1
  have hinj : ∀ y ∈ (Φ : H.Carrier → H.Carrier) '' (U : Set H.Carrier),
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y) :=
    fun y hy => (ckErr0_immersion H g' c f y (hlt y hy)).2
  have habs' : ∀ A gHat gBase : SmoothRiemannianMetric (𝓡 3) U,
      (∀ x : U, ∀ q : ℕ, q ≤ k →
        CheegerGromovCompactness.metricDerivNorm (I := 𝓡 3) q gHat gBase gBase x ≤
          min δa (1 / 2)) →
      (∀ x : U, ∀ q : ℕ, q ≤ k →
        CheegerGromovCompactness.metricDerivNorm (I := 𝓡 3) q A gHat gHat x ≤
          min δa (1 / 2)) →
      ∀ x : U, ∀ q : ℕ, q ≤ k →
        CheegerGromovCompactness.metricDerivNorm (I := 𝓡 3) q A gBase gBase x ≤ ε / 2 :=
    fun A gHat gBase h1 h2 x q hq =>
      habs (N := U) isOpen_univ A gHat gBase
        (fun y _ r hr => (h1 y r hr).trans (min_le_left _ _))
        (fun y _ r hr => (h2 y r hr).trans (min_le_left _ _)) x (mem_univ x) q hq
  have := ckErr_comp_bridge H g' c hc f Φ U hU hmf hf hinj habs' hE hF k le_rfl p hp
  linarith

end DifferentialGeometry.RicciFlow.LongTime
