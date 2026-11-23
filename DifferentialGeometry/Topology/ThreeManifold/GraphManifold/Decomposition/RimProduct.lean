module

public import DifferentialGeometry.Topology.Connected.ProductBoundary
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimRounding
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.BallHandleCycleOfBallAndHandle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Certificate
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1Standard

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

attribute [local instance] DifferentialGeometry.Topology.ThreeManifold.GraphManifold.diskCharts

def RimProductAt {W : CompactCarrier.{u}}
    (χ : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) W.model (Circle × (ℝ × ℝ)) W.Carrier ∞)
    (H : EdgeHandle W) (b : Bool) : Prop :=
  ∃ a : ℝ, 3 / 4 < a ∧ a ≤ 2 ∧
  ∃ A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
  ∃ ρ τ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ τ ∧ ρ 0 = 1 ∧ τ 0 = 0 ∧
    (∀ x ∈ Ioc (-a) 0, 0 < ρ x ∧ 0 < deriv ρ x) ∧ (∀ y ∈ Ico 0 a, 0 < deriv τ y) ∧
    ∀ (θ : Circle) (x y : ℝ) (w : ClosedCell 2) (t : Icc (0 : ℝ) 1),
      -a < x → x ≤ 0 → 0 ≤ y → y < a →
      (w : EuclideanSpace ℝ (Fin 2)) = ρ x • A (planeOfCircle θ) →
      (t : ℝ) = endCoord b (τ y) →
      χ (θ, (x, y)) = H.map (w, t)

def BallHandleCycle.RimProduct {W : CompactCarrier.{u}} (C : BallHandleCycle W) : Prop :=
  ∀ k b, RimProductAt (C.rimChart k b) (C.handle k) b

def DecompositionCertificate.RimProduct {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}
    (D : DecompositionCertificate W E) : Prop :=
  ∀ h b, RimProductAt (D.rimChart h b) (D.handle h) b

theorem endCoord_not (b : Bool) (s : ℝ) : endCoord (!b) s = 1 - endCoord b s := by
  cases b <;> simp [endCoord]

theorem RimProductAt.of_reverse {W : CompactCarrier.{u}}
    {χ : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) W.model (Circle × (ℝ × ℝ)) W.Carrier ∞}
    {H H' : EdgeHandle W} {b : Bool}
    (hrev : ∀ w (t t' : Icc (0 : ℝ) 1), (t' : ℝ) = 1 - t → H'.map (w, t) = H.map (w, t'))
    (h : RimProductAt χ H (!b)) : RimProductAt χ H' b := by
  obtain ⟨a, ha, ha', A, ρ, τ, hρ, hτ, hρ0, hτ0, hρd, hτd, heq⟩ := h
  refine ⟨a, ha, ha', A, ρ, τ, hρ, hτ, hρ0, hτ0, hρd, hτd, ?_⟩
  intro θ x y w t hx hx' hy hy' hw ht
  have ht' : (1 - (t : ℝ)) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
  rw [hrev w t ⟨1 - t, ht'⟩ rfl]
  exact heq θ x y w ⟨1 - t, ht'⟩ hx hx' hy hy' hw (by simp [ht, endCoord_not])

theorem BallHandleCycle.rimProduct_ofLoop {W : CompactCarrier.{u}} (C : BallHandleCycle W)
    (χ : Bool → PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) W.model (Circle × (ℝ × ℝ))
      W.Carrier ∞) (H : EdgeHandle W)
    (hχ : ∀ k b, C.rimChart k b = χ b) (hH : ∀ k, C.handle k = H)
    (hprod : ∀ b, RimProductAt (χ b) H b) : C.RimProduct := by
  intro k b
  rw [hχ k b, hH k]
  exact hprod b

theorem RimProductAt.of_orient {W : CompactCarrier.{u}}
    {χ : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) W.model (Circle × (ℝ × ℝ)) W.Carrier ∞}
    {H H' : EdgeHandle W} (σ b : Bool)
    (hH' : σ = false → H' = H)
    (hrev : σ = true → ∀ w (t t' : Icc (0 : ℝ) 1), (t' : ℝ) = 1 - t → H'.map (w, t) = H.map (w, t'))
    (h : RimProductAt χ H (xor b σ)) : RimProductAt χ H' b := by
  cases σ
  · rw [hH' rfl]
    simpa using h
  · exact RimProductAt.of_reverse (hrev rfl) (by simpa using h)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
