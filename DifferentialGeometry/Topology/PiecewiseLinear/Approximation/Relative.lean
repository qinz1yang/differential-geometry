import DifferentialGeometry.Topology.Engulfing.Local.Charts.LocalOptimalApproximation

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Set Metric _root_.Geometry DifferentialGeometry.Topology.Engulfing
open scoped _root_.Topology ContinuousMap

theorem exists_piecewise_linear_approximation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [PseudoMetricSpace M] {n d : ℕ}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (L : SimplicialComplex ℝ E) (hLK : L.faces ⊆ K.faces)
    (hd : ∀ s ∈ K.faces, s.card ≤ d + 1)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (g : C(K.space, M)) (c : EuclideanSpace ℝ (Fin n)) {r R ε : ℝ}
    (hrR : r < R) (hR : closedBall c R ⊆ e.target) (hε : 0 < ε)
    {A U : Set E} (hA : IsCompact A) (hAK : A ⊆ K.space) (hU : IsOpen U) (hAU : A ⊆ U)
    (hgsource : ∀ x : K.space, x.1 ∈ U → g x ∈ e.source)
    (hgrange : ∀ x : K.space, x.1 ∈ U → e (g x) ∈ closedBall c r)
    (hPL : ∀ s ∈ L.faces, ∃ T : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x : K.space, x.1 ∈ convexHull ℝ (s : Set E) → x.1 ∈ U → e (g x) = T x.1)
    (hinj : InjOn (fun x : K.space => e (g x)) (Subtype.val ⁻¹' (L.space ∩ U))) :
    ∃ (G : C(K.space, M)) (P : SimplicialComplex ℝ E) (hP : P.faces.Finite)
      (κ : C(P.space, K.space)) (B : Set K.space)
      (w : E → EuclideanSpace ℝ (Fin n))
      (H : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)),
      simplicialRefines P K ∧ (∀ s ∈ P.faces, s.card ≤ d + 1) ∧
      A ⊆ P.space ∧ P.space ⊆ U ∧ (∀ x : P.space, (κ x).1 = x.1) ∧
      IsClosed B ∧ (Subtype.val ⁻¹' A : Set K.space) ⊆ interior B ∧
      (∀ s : Finset E, (s : Set E) ⊆ P.vertices → s.card ≤ n + 1 →
        AffineIndependent ℝ (fun a : s => w a)) ∧
      (∀ x : K.space, x.1 ∉ U → G x = g x) ∧
      (∀ x : K.space, x.1 ∈ L.space → G x = g x) ∧
      (∀ x, dist (G x) (g x) < ε) ∧
      (∀ x : P.space, G (κ x) ∈ e.source) ∧
      (∀ x : P.space, κ x ∈ B → e (G (κ x)) = correctedInterpolant P hP w H x) ∧
      ∃ Q : SimplicialComplex ℝ E, Q.faces.Finite ∧ Q.space = P.space ∧
        simplicialRefines Q P ∧ (∀ s ∈ Q.faces, s.card ≤ d + 1) ∧
        ∀ s ∈ Q.faces, (∀ x : P.space, x.1 ∈ convexHull ℝ (s : Set E) → κ x ∈ B) →
          ∃ T : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
            ∀ x : P.space, x.1 ∈ convexHull ℝ (s : Set E) → e (G (κ x)) = T x.1 :=
  exists_local_optimal_approximation K hK L hLK hd e g c hrR hR hε hA hAK hU hAU
    hgsource hgrange hPL hinj

end DifferentialGeometry.Topology.PiecewiseLinear
