module

public import DifferentialGeometry.Geometry.Collapse.EdgeModelDirectionTransfer
public import DifferentialGeometry.Geometry.Metric.Approximation.HeightConvergence
public import DifferentialGeometry.Geometry.Metric.Approximation.CoarseBorderEnclosure
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Riemannian.Geodesic

theorem eventually_edgeSourceSlab_mem_image
    {N : Type*} [MetricSpace N] {M : ℕ → Type*} [∀ i, MetricSpace (M i)]
    {W : Type*} [MetricSpace W] (j : ∀ i, N → M i) (q : N)
    (hdist : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball q R, ∀ y ∈ ball q R,
      |dist (j i x) (j i y) - dist x y| < ε)
    (hcovx : ∀ a b : ℝ, 0 < a → a < b → ∀ᶠ i in atTop, ball (j i q) a ⊆ j i '' ball q b)
    (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) {z₀ : W} (hΦq : Φ q = WithLp.toLp 2 ((0 : ℝ), z₀))
    {Δ μ τ h l : ℝ} {Λ : ℝ≥0} (hΔ : 0 < Δ) (hμ1 : μ ≤ 1 / 1000) (hτ : 0 ≤ τ)
    (hτ1 : τ ≤ 1 / 10000) (hl1 : l ≤ 1 / 1000) (hh : 20 * Real.sqrt τ < h)
    (hh1 : h ≤ 1 / 10) (hΛ : 100 * Δ * (Λ : ℝ) ≤ l)
    (Q : ∀ i, M i → WithLp 2 (ℝ × ℝ)) (A : ∀ i, Set (M i)) (F f ρ : ∀ i, M i → ℝ)
    (hQp : ∀ i, Q i (j i q) = 0)
    (hQdist : ∀ i, ∀ x ∈ ball (j i q) (200 * Δ),
      ∀ y ∈ ball (j i q) (200 * Δ), |dist (Q i x) (Q i y) - dist x y| ≤ τ * Δ)
    (hheight : ∀ i, ∀ x ∈ ball (j i q) (200 * Δ), 0 ≤ (Q i x).snd)
    (hcoord : TendstoUniformlyOn (fun i x => (Q i (j i x)).fst)
      (fun x => (Φ x).fst) atTop (closedBall q (100 * Δ)))
    (hpA : ∀ i, j i q ∈ A i)
    (hborder : ∀ i, ∀ a ∈ A i ∩ ball (j i q) (190 * Δ), (Q i a).snd ≤ τ * Δ)
    (hbordercover : ∀ i, ∀ t : ℝ, |t| ≤ 100 * Δ →
      ∃ a ∈ A i ∩ ball (j i q) (190 * Δ),
        dist (Q i a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ)
    (hF : ∀ i x, |F i x - infDist x (A i)| ≤ μ * Δ)
    (hf : ∀ i, ∀ x ∈ ball (j i q) (100 * Δ), |f i x - (Q i x).fst| ≤ μ * Δ)
    (hρ : ∀ i, LipschitzWith Λ (ρ i)) (hρp : ∀ i, ρ i (j i q) = 1) :
    ∀ᶠ i in atTop, ∀ y ∈ ball (j i q) (100 * Δ), |f i y| ≤ 4 * Δ → F i y / ρ i y ≤ 4 * Δ →
      ∃ x ∈ ball q (13 / 2 * Δ), j i x = y ∧ |(Φ x).fst| < 5 * Δ ∧
        dist (Φ x).snd z₀ < 5 * Δ := by
  have hτ1' : τ ≤ 1 := by linarith only [hτ1]
  have hheightTail := eventually_abs_height_sub_axisDist_le j q hdist Φ hΦq hΔ hτ hτ1' Q hQp
    hQdist hheight hcoord h hh
  filter_upwards [hcovx (6 * Δ) (13 / 2 * Δ) (by positivity) (by linarith only [hΔ]), hheightTail,
    Metric.tendstoUniformlyOn_iff.mp hcoord (Δ / 1000) (by positivity)] with i hci hhi hco
  intro y hy hfy hηy
  have hρy : ∀ x ∈ ball (j i q) (100 * Δ), 0 < ρ i x ∧ ρ i x ≤ 1 + l := by
    intro x hx
    have h1 := (hρ i).dist_le_mul x (j i q)
    rw [Real.dist_eq, hρp i] at h1
    have hx' : dist x (j i q) < 100 * Δ := hx
    have h2 : (Λ : ℝ) * dist x (j i q) ≤ Λ * (100 * Δ) :=
      mul_le_mul_of_nonneg_left hx'.le Λ.coe_nonneg
    have h3 : (Λ : ℝ) * (100 * Δ) = 100 * Δ * Λ := by ring
    have h4 := abs_le.mp (h1.trans (h2.trans (h3.le.trans hΛ)))
    constructor
    · linarith only [h4.1, hl1]
    · linarith only [h4.2]
  have hy6 : dist y (j i q) < 6 * Δ :=
    coarseBorder_source_slab_subset_ball hΔ hτ1 (by linarith only [hμ1])
      (by linarith only [hl1]) (hQp i) (hQdist i)
      (hheight i) (hpA i) (hborder i) (hf i) (fun x _ => hF i x) (hρy) hy hfy hηy
  obtain ⟨x, hx, hxy⟩ := hci (mem_ball.mpr hy6)
  subst hxy
  have hxq : dist x q < 13 / 2 * Δ := hx
  have hx100 : x ∈ ball q (100 * Δ) := mem_ball.mpr (by linarith only [hxq, hΔ])
  refine ⟨x, hx, rfl, ?_, ?_⟩
  · have hc := hco x (mem_closedBall.mpr (by linarith only [hxq, hΔ]))
    rw [Real.dist_eq] at hc
    have h1 := abs_le.mp (hf i (j i x) hy)
    have h2 := abs_le.mp hfy
    have hμΔ : μ * Δ ≤ Δ / 1000 := by
      calc
        μ * Δ ≤ (1 / 1000) * Δ := mul_le_mul_of_nonneg_right hμ1 hΔ.le
        _ = Δ / 1000 := by ring
    have h3 := abs_lt.mp hc
    rw [abs_lt]
    constructor <;>
      linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hμΔ, hΔ]
  · have hht := abs_le.mp (hhi x hx100)
    have hy70 : j i x ∈ ball (j i q) (70 * Δ) :=
      mem_ball.mpr (by linarith only [hy6, hΔ])
    have hdb := abs_le.mp (coarseBorder_abs_infDist_sub_height_le hΔ hτ1' (hQp i) (hQdist i)
      (hheight i) (hpA i) (hborder i) (hbordercover i) hy70)
    obtain ⟨hρ0, hρ1⟩ := hρy (j i x) hy
    have hFy : F i (j i x) ≤ 4 * Δ * (1 + l) := by
      rw [div_le_iff₀ hρ0] at hηy
      exact hηy.trans (mul_le_mul_of_nonneg_left hρ1 (by positivity))
    have hFA := abs_le.mp (hF i (j i x))
    have hμΔ : μ * Δ ≤ Δ / 1000 := by
      calc
        μ * Δ ≤ (1 / 1000) * Δ := mul_le_mul_of_nonneg_right hμ1 hΔ.le
        _ = Δ / 1000 := by ring
    have hτΔ : τ * Δ ≤ Δ / 10000 := by
      calc
        τ * Δ ≤ (1 / 10000) * Δ := mul_le_mul_of_nonneg_right hτ1 hΔ.le
        _ = Δ / 10000 := by ring
    have hhΔ : h * Δ ≤ Δ / 10 := by
      calc
        h * Δ ≤ (1 / 10) * Δ := mul_le_mul_of_nonneg_right hh1 hΔ.le
        _ = Δ / 10 := by ring
    have hlΔ : 4 * Δ * l ≤ 4 * Δ / 1000 := by
      calc
        4 * Δ * l ≤ 4 * Δ * (1 / 1000) :=
          mul_le_mul_of_nonneg_left hl1 (by positivity)
        _ = 4 * Δ / 1000 := by ring
    rw [mul_add, mul_one] at hFy
    linarith only [hht.1, hht.2, hdb.1, hdb.2, hFA.1, hFA.2, hFy,
      hμΔ, hτΔ, hhΔ, hlΔ, hΔ]

theorem isCompact_slab_preimage_of_subset_compact {X : Type*} [TopologicalSpace X] [T2Space X]
    {O : TopologicalSpace.Opens X} {C : Set X} (hC : IsCompact C) (hCO : C ⊆ O)
    {f H : X → ℝ} (hf : ContinuousOn f C) (hH : ContinuousOn H C) {β e : ℝ}
    (hsub : ∀ y ∈ O, |f y| < β → H y ≤ e → y ∈ C) :
    ∀ K : Set ℝ, IsCompact K → K ⊆ Ioo (-β) β →
      IsCompact ((fun y : O => f y) ⁻¹' K ∩ {y : O | 0 ≤ e - H y}) := by
  intro K hK hKβ
  have h1 : IsClosed (C ∩ f ⁻¹' K) := hf.preimage_isClosed_of_isClosed hC.isClosed hK.isClosed
  have h2 : IsClosed ((C ∩ f ⁻¹' K) ∩ H ⁻¹' Iic e) :=
    (hH.mono inter_subset_left).preimage_isClosed_of_isClosed h1 isClosed_Iic
  have hT : IsCompact ((C ∩ f ⁻¹' K) ∩ H ⁻¹' Iic e) :=
    hC.of_isClosed_subset h2 (fun y hy => hy.1.1)
  rw [Subtype.isCompact_iff]
  convert hT using 1
  ext y
  constructor
  · rintro ⟨y', ⟨hyK, hyH⟩, rfl⟩
    have hβ := hKβ hyK
    refine ⟨⟨hsub y' y'.2 (abs_lt.mpr ⟨hβ.1, hβ.2⟩) (by linarith [show 0 ≤ e - H y' from hyH]),
      hyK⟩, ?_⟩
    change H y' ≤ e
    linarith [show 0 ≤ e - H y' from hyH]
  · rintro ⟨⟨hyC, hyK⟩, hyH⟩
    refine ⟨⟨y, hCO hyC⟩, ⟨hyK, ?_⟩, rfl⟩
    change 0 ≤ e - H y
    have : H y ≤ e := hyH
    linarith

end DifferentialGeometry.Geometry.Collapse
