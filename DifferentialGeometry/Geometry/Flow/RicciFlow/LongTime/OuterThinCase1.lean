module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BufferedCores
public import DifferentialGeometry.Geometry.Hyperbolic.OuterThinStatic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TruncationBallInputs

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem volumeCollapsed_of_not_covered {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} (B : BufferedPersistentCores F K) {w : ℝ}
    (hw : 0 < w) :
    ∃ T : ℝ, ∀ t (ht : B.start ≤ t), T ≤ t →
      ∀ x : (postStage F.observation t).Carrier,
        x ∉ ⋃ i : Fin B.count, B.map i t ht ''
          riemannianBallOf (B.model i).metric (B.model i).basepoint (B.accuracy t)⁻¹ →
        Geometry.Riemannian.volumeCollapsedAtCurvatureScale
          (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
            (postMetric F.observation t)) w x := by
  obtain ⟨T, hT⟩ := B.accuracy_decay w hw
  refine ⟨T, fun t ht hTt x hx r hr hcr => ?_⟩
  by_contra hcon
  have hlt : ENNReal.ofReal (w * r ^ 3) < ballVolume
      (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht)) (postMetric F.observation t))
        x r := not_le.mp hcon
  have hacc : B.accuracy t ≤ w := (hT t hTt).le
  have hle : ENNReal.ofReal (B.accuracy t * r ^ 3) ≤ ballVolume
      (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht)) (postMetric F.observation t))
        x r :=
    le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hacc (by positivity))) hlt.le
  obtain ⟨i, hi⟩ := B.thick_covered t ht x r hr hcr hle
  exact hx (Set.mem_iUnion.mpr ⟨i, hi⟩)

end DifferentialGeometry.RicciFlow.LongTime
end
end

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem outerThin_ambient {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} (B : BufferedPersistentCores F K)
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i))
    (hTrans : ∃ T₁ : ℝ, ∀ t (ht : B.start ≤ t), T₁ ≤ t → ∀ i : Fin B.count,
      ∀ y ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint (B.accuracy t)⁻¹,
      ∀ r : ℝ, 0 < r →
        curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
          (postMetric F.observation t)) (B.map i t ht y) = ENNReal.ofReal r →
        1 ≤ r ∧ ballVolume (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
          (postMetric F.observation t)) (B.map i t ht y) r ≤
          ENNReal.ofReal 2 * ballVolume (B.model i).metric y 3) :
    ∀ w : ℝ, 0 < w → ∃ T : ℝ, ∀ t (ht : B.start ≤ t), T ≤ t →
      ∀ trunc : (i : Fin B.count) → HyperbolicTruncation (B.model i),
        (∀ i, riemannianClosedBallOf (B.model i).metric (B.model i).basepoint
            ((B.accuracy t)⁻¹ / 2) ⊆ Set.range (trunc i).inclusion) →
        ∀ x : (postStage F.observation t).Carrier,
          x ∉ ⋃ i : Fin B.count, B.map i t ht '' Set.range (trunc i).inclusion →
          Geometry.Riemannian.volumeCollapsedAtCurvatureScale
            (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
              (postMetric F.observation t)) w x := by
  intro w hw
  obtain ⟨T₁, hT₁⟩ := hTrans
  obtain ⟨Tc, hTc⟩ := volumeCollapsed_of_not_covered B hw
  choose n₀ hn₀pos hn₀ using fun i : Fin B.count =>
    outer_thin_static (base i) (B.model i).basepoint (ρ := 3) (by norm_num)
  set N : ℝ := max (max (∑ i, n₀ i) 1) (8 / w) with hN
  have hNn : ∀ i, n₀ i ≤ N := fun i =>
    ((Finset.single_le_sum (f := n₀) (fun j _ => (hn₀pos j).le) (Finset.mem_univ i)).trans
      (le_max_left _ _)).trans (le_max_left _ _)
  have hN1 : 0 < N := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _))
  have hNw : 8 / w ≤ N := le_max_right _ _
  obtain ⟨T₀, -, hT₀⟩ := eventually_accuracy_inv_large B N
  refine ⟨max (max Tc T₁) T₀, fun t ht hTt trunc hcl x hx => ?_⟩
  have hTc' : Tc ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans hTt)
  have hT₁' : T₁ ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans hTt)
  have hT₀' : T₀ ≤ t := (le_max_right _ _).trans hTt
  have hn : N ≤ (B.accuracy t)⁻¹ := hT₀ t hT₀'
  by_cases hcov : x ∈ ⋃ i : Fin B.count, B.map i t ht ''
      riemannianBallOf (B.model i).metric (B.model i).basepoint (B.accuracy t)⁻¹
  · obtain ⟨i, hiy⟩ := Set.mem_iUnion.mp hcov
    obtain ⟨y, hy, rfl⟩ := hiy
    have hyn : y ∉ Set.range (trunc i).inclusion := fun hr => hx (Set.mem_iUnion.mpr
      ⟨i, ⟨y, hr, rfl⟩⟩)
    have hyc : y ∉ riemannianClosedBallOf (B.model i).metric (B.model i).basepoint
        ((B.accuracy t)⁻¹ / 2) := fun h => hyn (hcl i h)
    have hthin := hn₀ i ((B.accuracy t)⁻¹) ((hNn i).trans hn) y hyc
    intro r hr hcr
    obtain ⟨hr1, hvol⟩ := hT₁ t ht hT₁' i y hy r hr hcr
    have hnpos : 0 < (B.accuracy t)⁻¹ := lt_of_lt_of_le hN1 hn
    have h8 : 8 / (B.accuracy t)⁻¹ ≤ w := by
      rw [div_le_iff₀ hnpos]
      have h8N : (8 : ℝ) ≤ N * w := by
        rw [div_le_iff₀ hw] at hNw
        exact hNw
      calc (8 : ℝ) ≤ N * w := h8N
        _ ≤ (B.accuracy t)⁻¹ * w := mul_le_mul_of_nonneg_right hn hw.le
        _ = w * (B.accuracy t)⁻¹ := mul_comm _ _
    calc _ ≤ ENNReal.ofReal 2 * ballVolume (B.model i).metric y 3 := hvol
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (4 / (B.accuracy t)⁻¹) :=
          mul_le_mul' le_rfl hthin.le
      _ = ENNReal.ofReal (8 / (B.accuracy t)⁻¹) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (w * r ^ 3) := by
          apply ENNReal.ofReal_le_ofReal
          calc 8 / (B.accuracy t)⁻¹ ≤ w := h8
            _ = w * 1 := (mul_one w).symm
            _ ≤ w * r ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hr1) hw.le
  · exact hTc t ht hTc' x hcov

end DifferentialGeometry.RicciFlow.LongTime
