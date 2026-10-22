import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarHeightGeometry

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
  {X : Set W.Carrier}

theorem CuspEmbedding.exists_smooth_height_bcp01_differential (e : CuspEmbedding W g K δ X)
    (hK : 1 ≤ K) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) :
    ∃ η : W.Carrier → ℝ, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ η ∧
      ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
        |η (e.toFun p) - p.2.val 0| < ε ∧
        (∀ u : TangentSpace W.model (e.toFun p),
          |mvfderiv W.model (fun y => η y - (invFunOn e.toFun cuspDomain y).2.val 0)
              (e.toFun p) u| ≤ ε * (1 - δ)⁻¹ * Real.sqrt (g.inner (e.toFun p) u u)) ∧
        (∀ u w : TangentSpace W.model (e.toFun p),
          |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (LeviCivita g)
              (fun y => η y - (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p) u w| ≤
            ε * (1 - δ)⁻¹ * Real.sqrt (g.inner (e.toFun p) u u) *
              Real.sqrt (g.inner (e.toFun p) w w)) ∧
        (∀ u : TangentSpace W.model (e.toFun p),
          |mvfderiv W.model η (e.toFun p) u| ≤
            (1 + 1 / 200) * Real.sqrt (g.inner (e.toFun p) u u)) ∧
        (∃ u : TangentSpace W.model (e.toFun p), 0 < mvfderiv W.model η (e.toFun p) u ∧
          199 / 200 * Real.sqrt (g.inner (e.toFun p) u u) ≤ mvfderiv W.model η (e.toFun p) u) ∧
        99 / 100 < (show ℝ from mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ e.toFun) p
            ((0, 0), EuclideanSpace.single 0 1)) ∧
          (show ℝ from mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ e.toFun) p
            ((0, 0), EuclideanSpace.single 0 1)) < 101 / 100 := by
  obtain ⟨η, hη, -, hb⟩ := e.exists_smooth_height_C2 hK hε
  refine ⟨η, hη, fun p hp h2 h98 => ?_⟩
  obtain ⟨h0, h1, h2'⟩ := hb p hp h2 h98
  obtain ⟨ha1, ha2⟩ := e.bcp01a_of_contract hδ0 (by linarith) hη hε.le hp h1 h2'
  obtain ⟨hb1, hb2, hb3⟩ := e.bcp01b_differential_of_contract hδ hη hε.le hε1 hp h1
  exact ⟨h0, ha1, ha2, hb1, hb2, hb3⟩

theorem NearlyCuspidalBoundary.exists_smooth_height_bcp01_differential
    (B : NearlyCuspidalBoundary W g K δ) (i : Fin B.count) (hK : 1 ≤ K) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 1000) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) :
    ∃ η : W.Carrier → ℝ, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ η ∧
      ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
        |η ((B.collar i).toFun p) - p.2.val 0| < ε ∧
        (∀ u : TangentSpace W.model ((B.collar i).toFun p),
          |mvfderiv W.model η ((B.collar i).toFun p) u| ≤
            (1 + 1 / 200) * Real.sqrt (g.inner ((B.collar i).toFun p) u u)) ∧
        ∃ u : TangentSpace W.model ((B.collar i).toFun p),
          0 < mvfderiv W.model η ((B.collar i).toFun p) u ∧
          199 / 200 * Real.sqrt (g.inner ((B.collar i).toFun p) u u) ≤
            mvfderiv W.model η ((B.collar i).toFun p) u := by
  obtain ⟨η, hη, hb⟩ := (B.collar i).exists_smooth_height_bcp01_differential hK hδ0 hδ hε hε1
  exact ⟨η, hη, fun p hp h2 h98 =>
    ⟨(hb p hp h2 h98).1, (hb p hp h2 h98).2.2.2.1, (hb p hp h2 h98).2.2.2.2.1⟩⟩

end DifferentialGeometry.Geometry.Collapse
