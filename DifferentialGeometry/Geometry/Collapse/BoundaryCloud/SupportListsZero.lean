import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.SupportListsCollar

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

namespace BoundaryCollarPacket

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
  {K : ℕ} {A : ℝ → ℝ} {w₀ ε : ℝ}

theorem disjoint_referenceDomain_of_disjoint_enlargedCollar_BCG1
    (P : BoundaryCollarPacket W g K A w₀ ε) (hε : ε ≤ 1 / 4)
    {ρ : W.Carrier → ℝ} (hρ : ∀ x, 0 < ρ x) {Λ r C L : ℝ} (hΛ : 0 ≤ Λ)
    (hlip : ∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y)
    (hsmall : ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) < r)
    (hL : 0 < L) (hC : C ≤ 95 / 100 * L) (hΛC : Λ * C ≤ 1 / 2) (hr : r * (1000 * L) < 1)
    {p : W.Carrier} {b : Fin P.cusp.count}
    (hmeet : ∃ x ∈ tsupport (P.block b), riemannianEDistOf g p x < ENNReal.ofReal (C * ρ p))
    {Z : Set W.Carrier}
    (hZ : Disjoint Z ((P.cusp.collar b).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) :
    Disjoint (riemannianBallOf g p (C * ρ p)) Z := by
  rw [Set.disjoint_left]
  intro y hy hyZ
  obtain ⟨q, -, hqy, -, hq91, -⟩ :=
    (P.bcg01_reference_domain hε hρ hΛ hlip hsmall hL hC hΛC hr hmeet).2 y hy
  exact Set.disjoint_left.mp hZ hyZ ⟨q, show q.2.val 0 < 92 by linarith, hqy⟩

theorem bcg01_zero_exclusion_BCG1 (P : BoundaryCollarPacket W g K A w₀ ε) (hε : ε ≤ 1 / 4)
    {ρ : W.Carrier → ℝ} (hρ : ∀ x, 0 < ρ x) {Λ r C L : ℝ} (hΛ : 0 ≤ Λ)
    (hlip : ∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y)
    (hsmall : ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) < r)
    (hL : 0 < L) (hC : C ≤ 95 / 100 * L) (hΛC : Λ * C ≤ 1 / 2) (hr : r * (1000 * L) < 1)
    {p : W.Carrier} {b : Fin P.cusp.count}
    (hmeet : ∃ x ∈ tsupport (P.block b), riemannianEDistOf g p x < ENNReal.ofReal (C * ρ p))
    {ι : Type*} (c : ι → W.Carrier) (R : ι → ℝ)
    (hsep : ∀ k, Disjoint (riemannianBallOf g (c k) (R k))
      ((P.cusp.collar b).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) :
    ρ p < 2 * r ∧
      (∀ y ∈ riemannianBallOf g p (C * ρ p), ∃ q ∈ cuspDomain, (P.cusp.collar b).toFun q = y ∧
        19 < q.2.val 0 ∧ q.2.val 0 < 91 ∧ 19 < P.height b y ∧ P.height b y < 91) ∧
      ∀ k, Disjoint (riemannianBallOf g p (C * ρ p)) (riemannianBallOf g (c k) (R k)) := by
  obtain ⟨h1, h2⟩ := P.bcg01_reference_domain hε hρ hΛ hlip hsmall hL hC hΛC hr hmeet
  exact ⟨h1, fun y hy => h2 y hy, fun k =>
    P.disjoint_referenceDomain_of_disjoint_enlargedCollar_BCG1 hε hρ hΛ hlip hsmall hL hC hΛC hr
      hmeet (hsep k)⟩

end BoundaryCollarPacket

theorem bcg01_parameters_BCG1 {Λ Δ β₁ C ρc : ℝ} (hΛ : 0 < Λ) (hΔ : 0 < Δ) (hβ₁ : 0 < β₁)
    (hΛΔ : 100 * Δ * Λ ≤ 1 / 1000000) (hC : C ≤ 95 / 100 * (1000000 * Δ))
    (hreq : β₁ ^ 3 * (1000000 * Δ) < 1) (hρc : ρc ≤ β₁ ^ 3 / 2000) :
    0 < 1000000 * Δ ∧ Λ * C ≤ 1 / 2 ∧ β₁ ^ 3 / 1000 * (1000 * (1000000 * Δ)) < 1 ∧
      ρc < β₁ ^ 3 / 1000 := by
  have hβ3 : 0 < β₁ ^ 3 := pow_pos hβ₁ 3
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rcases le_or_gt C 0 with hC0 | hC0
    · have : Λ * C ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hΛ.le hC0
      linarith
    · have h1 : Λ * C ≤ Λ * (95 / 100 * (1000000 * Δ)) := mul_le_mul_of_nonneg_left hC hΛ.le
      nlinarith
  · have h : β₁ ^ 3 / 1000 * (1000 * (1000000 * Δ)) = β₁ ^ 3 * (1000000 * Δ) := by ring
    rw [h]
    exact hreq
  · linarith

end DifferentialGeometry.Geometry.Collapse
