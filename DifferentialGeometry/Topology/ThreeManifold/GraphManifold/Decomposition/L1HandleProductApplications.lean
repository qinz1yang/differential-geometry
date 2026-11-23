module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CertificateParts

public import DifferentialGeometry.Topology.Connected.ProductBoundary
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimRounding
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.BallHandleCycleOfBallAndHandle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1HandleProduct

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

attribute [local instance] diskCharts diskSmooth

theorem BallHandleCycle.exists_handleReparams_of_product {W : CompactCarrier.{u}}
    (C : BallHandleCycle W) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (N : Fin C.len → Bool → PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) W.model
      (EuclideanSpace ℝ (Fin 2) × ℝ) W.Carrier ∞)
    (hprodN : ∀ k, ∃ A : Bool → EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      LinearMap.det (A false).toLinearMap = LinearMap.det (A true).toLinearMap ∧
      ∃ P T : Bool → ℝ → ℝ, (∀ b, ContDiff ℝ ∞ (P b)) ∧ (∀ b, ContDiff ℝ ∞ (T b)) ∧
        (∀ b, P b 1 = 1) ∧ (∀ b s, 0 ≤ s → s ≤ 1 → 0 < P b s) ∧
        (∀ b r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P b (r ^ 2)) r) ∧
        (∀ b, T b 0 = 0) ∧ (∀ b s, 0 ≤ s → s ≤ 2 * ε → 0 < deriv (T b) s) ∧
        T false (2 * ε) < 1 - T true (2 * ε) ∧
        ∀ b (z : ClosedCell 2) (τ : ℝ) (w : ClosedCell 2) (t : Icc (0 : ℝ) 1),
          0 ≤ τ → τ < 2 * ε →
          (w : EuclideanSpace ℝ (Fin 2)) =
            A b (P b (‖(z : EuclideanSpace ℝ (Fin 2))‖ ^ 2) • z) →
          (t : ℝ) = endCoord b (T b τ) →
          N k b ((z : EuclideanSpace ℝ (Fin 2)), τ) = (C.handle k).map (w, t)) :
    ∃ h : Fin C.len → ClosedCell 2 × Icc (0 : ℝ) 1 → W.Carrier, ∀ k,
      ContMDiff ((𝓡∂ 2).prod (𝓡∂ 1)) W.model ∞ (h k) ∧
      (∀ q, Bijective (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) W.model (h k) q)) ∧ Injective (h k) ∧
      range (h k) = range (C.handle k).map ∧
      (∀ b, h k '' {q | q.2 = iccEnd b} = (C.handle k).endDisk b) ∧
      ∀ b (q : ClosedCell 2 × Icc (0 : ℝ) 1), |(q.2 : ℝ) - (iccEnd b : ℝ)| < 2 * ε →
        h k q = N k b (handleEnd b q) := by
  have hH : ∀ k, ∃ h : ClosedCell 2 × Icc (0 : ℝ) 1 → W.Carrier,
      ContMDiff ((𝓡∂ 2).prod (𝓡∂ 1)) W.model ∞ h ∧
      (∀ q, Bijective (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) W.model h q)) ∧ Injective h ∧
      range h = range (C.handle k).map ∧
      (∀ b, h '' {q | q.2 = iccEnd b} = (C.handle k).endDisk b) ∧
      ∀ b (q : ClosedCell 2 × Icc (0 : ℝ) 1), |(q.2 : ℝ) - (iccEnd b : ℝ)| < 2 * ε →
        h q = N k b (handleEnd b q) := fun k => by
    obtain ⟨A, hA, P, T, hP, hT, hP1, hPpos, hPmono, hT0, hTmono, hTsep, heq⟩ := hprodN k
    exact (C.handle k).exists_reparam_eq_necks_of_product hε hε' (N k) A hA P T hP hT hP1 hPpos
      hPmono hT0 hTmono hTsep heq
  choose h hh using hH
  exact ⟨h, hh⟩

theorem exists_handleProductProfiles {ε : ℝ} (hε' : ε ≤ 1 / 8) :
    ∃ P T : Bool → ℝ → ℝ, (∀ b, ContDiff ℝ ∞ (P b)) ∧ (∀ b, ContDiff ℝ ∞ (T b)) ∧
      (∀ b, P b 1 = 1) ∧ (∀ b s, 0 ≤ s → s ≤ 1 → 0 < P b s) ∧
      (∀ b r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P b (r ^ 2)) r) ∧
      (∀ b, T b 0 = 0) ∧ (∀ b s, 0 ≤ s → s ≤ 2 * ε → 0 < deriv (T b) s) ∧
      T false (2 * ε) < 1 - T true (2 * ε) := by
  refine ⟨fun _ _ => 1, fun _ s => s, fun _ => contDiff_const, fun _ => contDiff_id,
    fun _ => rfl, fun _ _ _ _ => one_pos, fun _ r _ _ => ?_, fun _ => rfl, fun _ s _ _ => ?_,
    by linarith⟩
  · simp
  · simp

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
