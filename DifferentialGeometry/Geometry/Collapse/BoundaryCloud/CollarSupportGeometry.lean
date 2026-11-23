module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollar
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightSupport
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option autoImplicit false

noncomputable section

section SupportListsZero

open Set
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

namespace BoundaryCollar

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
  {K : ℕ} {A : ℝ → ℝ} {w₀ ε : ℝ}

theorem disjoint_referenceDomain_of_disjoint_enlargedCollar
    (P : BoundaryCollar W g K A w₀ ε) (hε : ε ≤ 1 / 4)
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
    (P.reference_domain hε hρ hΛ hlip hsmall hL hC hΛC hr hmeet).2 y hy
  exact Set.disjoint_left.mp hZ hyZ ⟨q, show q.2.val 0 < 92 by linarith, hqy⟩

theorem zero_exclusion (P : BoundaryCollar W g K A w₀ ε) (hε : ε ≤ 1 / 4)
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
  obtain ⟨h1, h2⟩ := P.reference_domain hε hρ hΛ hlip hsmall hL hC hΛC hr hmeet
  exact ⟨h1, fun y hy => h2 y hy, fun k =>
    P.disjoint_referenceDomain_of_disjoint_enlargedCollar hε hρ hΛ hlip hsmall hL hC hΛC hr
      hmeet (hsep k)⟩

end BoundaryCollar

theorem parameters_of_cusp_scale {Λ Δ β₁ C ρc : ℝ} (hΛ : 0 < Λ) (hΔ : 0 < Δ) (hβ₁ : 0 < β₁)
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

end SupportListsZero

section TorusCollar

open Set

namespace DifferentialGeometry.Geometry.Collapse.BoundaryCloud

theorem height_sub_forty_lt_of_marked {u v η ζ ε : ℝ} (hu : |u - η * ζ| < ε) (hv : |v - ζ| < ε)
    (hv9 : 9 / 10 ≤ v) (hε : ε < 9 / 10) (hle : u ≤ 40 * v) :
    η - 40 < 41 * ε / (9 / 10 - ε) := by
  have hζ : 9 / 10 - ε < ζ := by linarith [(abs_lt.mp hv).2]
  have hden : 0 < 9 / 10 - ε := by linarith
  have hε0 : 0 < ε := (abs_nonneg _).trans_lt hu
  have hkey : (η - 40) * ζ < 41 * ε := by
    have : (η - 40) * ζ = (η * ζ - u) + (u - 40 * v) + 40 * (v - ζ) := by ring
    rw [this]
    linarith [(abs_lt.mp hu).1, (abs_lt.mp hv).2]
  rw [lt_div_iff₀ hden]
  by_cases hη : η - 40 ≤ 0
  · nlinarith
  · have : (η - 40) * (9 / 10 - ε) ≤ (η - 40) * ζ :=
      mul_le_mul_of_nonneg_left hζ.le (le_of_not_ge hη)
    linarith

theorem abs_height_sub_forty_lt_of_frontier {u v η ζ ε : ℝ} (hu : |u - η * ζ| < ε)
    (hv : |v - ζ| < ε) (hv9 : 9 / 10 ≤ v) (hε : ε < 9 / 10) (heq : u = 40 * v) :
    |η - 40| < 41 * ε / (9 / 10 - ε) := by
  have hζ : 9 / 10 - ε < ζ := by linarith [(abs_lt.mp hv).2]
  have hden : 0 < 9 / 10 - ε := by linarith
  have hζ0 : 0 < ζ := by linarith
  have hkey : |η - 40| * ζ < 41 * ε := by
    have h1 : (η - 40) * ζ = (η * ζ - u) + 40 * (v - ζ) := by rw [heq]; ring
    have h2 : |(η - 40) * ζ| ≤ |η * ζ - u| + 40 * |v - ζ| := by
      rw [h1]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40)]
    rw [abs_mul, abs_of_pos hζ0, abs_sub_comm (η * ζ) u] at h2
    linarith
  rw [lt_div_iff₀ hden]
  have : |η - 40| * (9 / 10 - ε) ≤ |η - 40| * ζ :=
    mul_le_mul_of_nonneg_left hζ.le (abs_nonneg _)
  linarith

theorem height_frontier_bound {ε : ℝ} (hε : ε < 1 / 1000000) :
    41 * ε / (9 / 10 - ε) < 1 / 1000 := by
  rw [div_lt_iff₀ (by linarith)]
  linarith

theorem apply_gt_of_norm_sub_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (dη du : E →L[ℝ] ℝ) (X : E) {c₃ : ℝ} (hX : dη X = 1) (hXn : ‖X‖ ≤ 1.02)
    (herr : ‖du - dη‖ < c₃) (hc : c₃ ≤ 1 / 100000) : 99 / 100 < du X := by
  have h1 : |(du - dη) X| ≤ ‖du - dη‖ * ‖X‖ := by
    simpa [Real.norm_eq_abs] using (du - dη).le_opNorm X
  have h2 : ‖du - dη‖ * ‖X‖ ≤ c₃ * 1.02 :=
    mul_le_mul herr.le hXn (norm_nonneg _) ((norm_nonneg _).trans herr.le)
  have h3 : (du - dη) X = du X - 1 := by
    rw [sub_apply, hX]
  rw [h3] at h1
  linarith [(abs_le.mp (h1.trans h2)).1]

theorem existsUnique_crossing {g : ℝ → ℝ} {ε : ℝ} (hg : ContinuousOn g (Icc 38 42))
    (hmono : StrictMonoOn g (Icc 38 42)) (hclose : ∀ t ∈ Icc (38 : ℝ) 42, |g t - t| < ε)
    (hε : ε ≤ 1 / 100) :
    ∃ t ∈ Ioo (40 - ε) (40 + ε), g t = 40 ∧ ∀ s ∈ Icc (38 : ℝ) 42, g s = 40 → s = t := by
  have h38 : (38 : ℝ) ∈ Icc (38 : ℝ) 42 := ⟨le_refl _, by norm_num⟩
  have h42 : (42 : ℝ) ∈ Icc (38 : ℝ) 42 := ⟨by norm_num, le_refl _⟩
  have hlo : g 38 ≤ 40 := by linarith [(abs_lt.mp (hclose 38 h38)).2]
  have hhi : 40 ≤ g 42 := by linarith [(abs_lt.mp (hclose 42 h42)).1]
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (by norm_num : (38 : ℝ) ≤ 42) hg ⟨hlo, hhi⟩
  have hc := abs_lt.mp (hclose t ht)
  refine ⟨t, ⟨by linarith [hc.2], by linarith [hc.1]⟩, hgt, fun s hs hgs => ?_⟩
  exact hmono.injOn hs ht (hgs.trans hgt.symm)

theorem height_lt_of_marker_ne_one {η v : ℝ} (hband : 32 ≤ η → η ≤ 78 → v = 1) (hη : η < 41)
    (hv : v ≠ 1) : η < 32 := by
  by_contra h
  exact hv (hband (le_of_not_gt h) (by linarith))

end DifferentialGeometry.Geometry.Collapse.BoundaryCloud

end TorusCollar
