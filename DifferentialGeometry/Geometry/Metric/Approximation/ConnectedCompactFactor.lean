module

public import DifferentialGeometry.Geometry.Metric.Approximation.BoundedDiameterLimit
public import DifferentialGeometry.Geometry.Metric.Approximation.MidpointTransfer

public section

set_option autoImplicit false

open Set Filter Metric
open scoped Topology

namespace DifferentialGeometry.Geometry.Metric.Approximation

theorem pathConnectedSpace_of_curves {Y : Type*} [MetricSpace Y] [Nonempty Y]
    (hcurves : ∀ a b : Y, ∃ c : unitInterval → Y, Continuous c ∧ c 0 = a ∧ c 1 = b) :
    PathConnectedSpace Y := by
  refine ⟨inferInstance, fun a b => ?_⟩
  obtain ⟨c, hc, h0, h1⟩ := hcurves a b
  exact ⟨⟨⟨c, hc⟩, h0, h1⟩⟩

theorem connectedSpace_l2_product_factor {Y E W : Type*} [MetricSpace Y] [MetricSpace E]
    [MetricSpace W] [ConnectedSpace Y] [Nonempty E] (e : Y ≃ᵢ WithLp 2 (E × W)) :
    ConnectedSpace W := by
  obtain ⟨a⟩ := ‹Nonempty E›
  have hLip : LipschitzWith 1 (fun y : Y => (e y).snd) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [NNReal.coe_one, one_mul]
    exact (WithLp.dist_snd_le (e x) (e y)).trans (e.dist_eq x y).le
  refine Function.Surjective.connectedSpace (f := fun y : Y => (e y).snd) (fun w => ?_)
    hLip.continuous
  refine ⟨e.symm (WithLp.toLp 2 (a, w)), ?_⟩
  simp

namespace PointedGHConverges

universe u v w z
variable {X : ℕ → Type u} [∀ n, MetricSpace (X n)] {Y : Type v} [MetricSpace Y]
variable {p : ∀ n, X n} {q : Y} {D : ℝ}

theorem connectedSpace_of_short_curves (h : PointedGHConverges p q)
    (hcurves : ∀ n, ∀ a b : X n, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X n, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε)) :
    ConnectedSpace Y := by
  have : Nonempty Y := ⟨q⟩
  have hY := h.arbitrarily_short_curves hcurves
  have : PathConnectedSpace Y := pathConnectedSpace_of_curves fun a b => by
    obtain ⟨c, hc, h0, h1, -⟩ := hY a b 1 one_pos
    exact ⟨c, hc, h0, h1⟩
  infer_instance

variable {E : Type w} {Z : ℕ → Type z} [MetricSpace E] [∀ i, MetricSpace (Z i)]
variable [ProperSpace E] [ProperSpace Y]
variable {a : E} {b : ∀ i, Z i} {δ : ℕ → ℝ}

theorem exists_connected_compact_factor_of_approximate_products
    (h : PointedGHConverges p q)
    (hcurves : ∀ n, ∀ a b : X n, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X n, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (f : ∀ i, KleinerLottApproximation.KleinerLottApprox (p i) (WithLp.toLp 2 (a, b i)) (δ i))
    (hδ : Tendsto δ atTop (𝓝 0)) (hD : ∀ i, ∀ x y : Z i, dist x y ≤ D) :
    ∃ (W : Type) (m : MetricSpace W), letI := m
      ∃ (w : W) (φ : ℕ → ℕ), StrictMono φ ∧ ProperSpace W ∧ CompleteSpace W ∧
        CompactSpace W ∧ ConnectedSpace W ∧ (∀ x y : W, dist x y ≤ D) ∧
        PointedGHConverges (fun i => b (φ i)) w ∧
        PointedGHConverges (fun i => p (φ i)) q ∧
        ∃ e : Y ≃ᵢ WithLp 2 (E × W), e q = WithLp.toLp 2 (a, w) := by
  obtain ⟨W, m, w, φ, hφ, hp, hc, hcpt, hdiam, hb, hx, e, he⟩ :=
    h.exists_compact_factor_of_approximate_products f hδ hD
  let := m
  have : ConnectedSpace Y := h.connectedSpace_of_short_curves hcurves
  have : Nonempty E := ⟨a⟩
  exact ⟨W, m, w, φ, hφ, hp, hc, hcpt, connectedSpace_l2_product_factor e, hdiam, hb, hx, e, he⟩

end PointedGHConverges

end DifferentialGeometry.Geometry.Metric.Approximation
