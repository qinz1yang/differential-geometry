module

public import DifferentialGeometry.Geometry.Metric.Approximation.ConnectedCompactFactor
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianExtraction

public section

set_option autoImplicit false

open Set Metric Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Comparison

namespace DifferentialGeometry.Geometry.Metric.Approximation

universe u

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : ℕ → Type u} [∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, IsManifold I ∞ (X i)] [∀ i, T2Space (TangentBundle I (X i))]
  [∀ i, SigmaCompactSpace (X i)] [∀ i, CompleteSpace (X i)]

theorem exists_connected_compact_factor_of_growing_sectional_lower_bound
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i) {κ ρ : ℕ → ℝ}
    (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0)) (hρ : Tendsto ρ atTop atTop)
    (hsec : ∀ i, ∀ y ∈ ball (p i) (ρ i), SectionalBoundedBelowAt (g i) y (-κ i))
    {Z : ℕ → Type*} [∀ i, MetricSpace (Z i)] (b : ∀ i, Z i) {δ : ℕ → ℝ}
    (f : ∀ i, KleinerLottApproximation.KleinerLottApprox (p i) (WithLp.toLp 2 ((0 : ℝ), b i)) (δ i))
    (hδ : Tendsto δ atTop (𝓝 0)) {D : ℝ} (hD : ∀ i, ∀ x y : Z i, dist x y ≤ D) :
    ∃ (Y W : Type) (mY : MetricSpace Y) (mW : MetricSpace W), letI := mY; letI := mW
      ∃ (q : Y) (w : W) (φ : ℕ → ℕ), StrictMono φ ∧ CompleteSpace Y ∧ ProperSpace Y ∧
        ConnectedSpace Y ∧ PointedGHConverges (fun i => p (φ i)) q ∧
        CompactSpace W ∧ ConnectedSpace W ∧ (∀ x y : W, dist x y ≤ D) ∧
        PointedGHConverges (fun i => b (φ i)) w ∧
        ∃ e : Y ≃ᵢ WithLp 2 (ℝ × W), e q = WithLp.toLp 2 ((0 : ℝ), w) := by
  obtain ⟨Y, mY, q, φ, hφ, hcY, hpY, hconv, -⟩ :=
    exists_pointed_limit_of_growing_sectional_lower_bound (E := E) (H := H) (I := I) (X := X)
      g hmetric p hκ hκzero hρ hsec
  let := mY
  have hcurves := fun (n : ℕ) (a c : X (φ n)) (_ε : ℝ) (hε : 0 < _ε) =>
    DifferentialGeometry.Geometry.Metric.exists_arbitrarily_short_riemannian_curve
      (E := E) (H := H) (I := I) (M := X (φ n)) (g (φ n)) (hmetric (φ n)) a c hε
  obtain ⟨W, mW, w, ψ, hψ, -, -, hcpt, hconnW, hdiam, hb, hx, e, he⟩ :=
    hconv.exists_connected_compact_factor_of_approximate_products
      (E := ℝ) (X := fun n => X (φ n)) (Y := Y) (p := fun i => p (φ i)) (q := q)
      hcurves (fun i => f (φ i)) (hδ.comp hφ.tendsto_atTop) (fun i => hD (φ i))
  let := mW
  exact ⟨Y, W, mY, mW, q, w, φ ∘ ψ, hφ.comp hψ, hcY, hpY,
    hconv.connectedSpace_of_short_curves (X := fun n => X (φ n)) (Y := Y) hcurves,
    hx, hcpt, hconnW, hdiam, hb, e, he⟩

end DifferentialGeometry.Geometry.Metric.Approximation
