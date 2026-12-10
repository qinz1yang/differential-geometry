module

public import DifferentialGeometry.Geometry.Neck.RecenteringBounds
public import DifferentialGeometry.Geometry.Neck.RoundCylinderVertical
public import DifferentialGeometry.Topology.Manifold.ContMDiff.OpenSubtype
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.LensCarrierProductModel

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Bundle Manifold MeasureTheory DifferentialGeometry
  DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Neck.StaticCap
  DifferentialGeometry.Geometry.Metric.Convergence
open scoped Manifold ContDiff ENNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Neck

def collarCurve (δ : ℝ) (hδ : 0 < δ) (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (z : ℝ) (hz : z < δ⁻¹) :
    ℝ → neckCentralDomain δ := fun t =>
  ⟨⟨(y, max 0 (min t z)), by
    have h0 : 0 < δ⁻¹ := inv_pos.mpr hδ
    have h1 : 0 ≤ max 0 (min t z) := le_max_left _ _
    have h2 : max 0 (min t z) < δ⁻¹ := max_lt h0 (lt_of_le_of_lt (min_le_right _ _) hz)
    change -δ⁻¹ - 1 < max 0 (min t z) ∧ max 0 (min t z) < δ⁻¹ + 1
    constructor <;> linarith⟩, by
    have h0 : 0 < δ⁻¹ := inv_pos.mpr hδ
    have h1 : 0 ≤ max 0 (min t z) := le_max_left _ _
    have h2 : max 0 (min t z) < δ⁻¹ := max_lt h0 (lt_of_le_of_lt (min_le_right _ _) hz)
    change -δ⁻¹ < max 0 (min t z) ∧ max 0 (min t z) < δ⁻¹
    constructor <;> linarith⟩

theorem collarCurve_val (δ : ℝ) (hδ : 0 < δ) (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (z : ℝ) (hz : z < δ⁻¹) (t : ℝ) :
    (((collarCurve δ hδ y z hz t).1 : neckBuffer δ) : NeckCylinder) =
      (y, max 0 (min t z)) := rfl

theorem collarCurve_val_of_mem (δ : ℝ) (hδ : 0 < δ) (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) {z : ℝ} (hz : z < δ⁻¹)
    {t : ℝ} (ht : t ∈ Icc 0 z) :
    (((collarCurve δ hδ y z hz t).1 : neckBuffer δ) : NeckCylinder) = (y, t) := by
  rw [collarCurve_val, min_eq_left ht.2, max_eq_right ht.1]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem collar_length_le {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
    {h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M} {δ : ℝ} {k : ℕ} (N : NormalizedNeck h δ k)
    (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) {z : ℝ} (hzδ : z < δ⁻¹) :
    Geometry.Metric.CurveVariation.riemannianCurveLength h
      (fun t => N.chart (collarCurve δ N.delta_pos y z hzδ t).1) 0 z ≤
      ENNReal.ofReal (Real.sqrt (2 / N.scale) * z) := by
  classical
  set γ := collarCurve δ N.delta_pos y z hzδ
  have hq := N.scale_pos
  let : IsManifold NeckCylinderModel ∞ NeckCylinder := inferInstance
  let : IsManifold NeckCylinderModel ∞ (neckBuffer δ) := inferInstance
  let : T2Space (neckBuffer δ) := inferInstance
  let : VectorBundle ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)
      (TangentSpace NeckCylinderModel : NeckCylinder → Type _) := inferInstance
  let : TopologicalSpace (TotalSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel : M → Type _)) :=
    inferInstance
  have hσ : ContMDiff 𝓘(ℝ, ℝ) NeckCylinderModel ∞ (fun t : ℝ => ((y, t) : NeckCylinder)) :=
    contMDiff_const.prodMk contMDiff_id
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) NeckCylinderModel 1
      (fun t => (((γ t).1 : neckBuffer δ) : NeckCylinder)) (Icc 0 z) :=
    (hσ.of_le (by simp)).contMDiffOn.congr
      (fun t ht => collarCurve_val_of_mem δ N.delta_pos y hzδ ht)
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ) NeckCylinderModel 1 (fun t => ((γ t).1 : neckBuffer δ)) (Icc 0 z) :=
    (DifferentialGeometry.Manifold.contMDiffOn_subtypeVal_comp_iff (neckBuffer δ)
      (fun t => (γ t).1) _).mp h1
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (fun t => N.chart (γ t).1) (Icc 0 z) :=
    (N.chart_smooth.contMDiff.of_le (by simp)).comp_contMDiffOn h2
  let : RiemannianBundle (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel : M → Type _) := ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel : M → Type _) :=
    ⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩
  have hle := Geometry.Metric.CurveVariation.riemannianCurveLength_le_pathELength h hc
  refine hle.trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  have hspeed : ∀ t ∈ Ioo (0 : ℝ) z,
      ‖mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun t => N.chart (γ t).1) t 1‖ₑ ≤
        ENNReal.ofReal (Real.sqrt (2 / N.scale)) := by
    intro t ht
    have htI : t ∈ Icc 0 z := Ioo_subset_Icc_self ht
    have hγt : ContMDiffAt 𝓘(ℝ, ℝ) NeckCylinderModel 1 (fun t => ((γ t).1 : neckBuffer δ)) t :=
      (h2 t htI).contMDiffAt (Icc_mem_nhds ht.1 ht.2)
    have hchart : MDifferentiableAt NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel N.chart (γ t).1 :=
      (N.chart_smooth.contMDiff (γ t).1).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp t hchart (hγt.mdifferentiableAt one_ne_zero)
    have hV : mfderiv 𝓘(ℝ, ℝ) NeckCylinderModel (fun t => ((γ t).1 : neckBuffer δ)) t 1 =
        ((0 : TangentSpace (𝓡 2) y), (1 : ℝ)) := by
      have e1 := DifferentialGeometry.mfderiv_subtypeVal_comp
        (I := 𝓘(ℝ, ℝ)) (J := NeckCylinderModel) (U := neckBuffer δ) (fun t => (γ t).1) t
      have hev : (fun t => (((γ t).1 : neckBuffer δ) : NeckCylinder)) =ᶠ[nhds t]
          (fun t : ℝ => ((y, t) : NeckCylinder)) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact collarCurve_val_of_mem δ N.delta_pos y hzδ (Ioo_subset_Icc_self hs)
      have e2 := hev.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := NeckCylinderModel)
      have e3 : mfderiv 𝓘(ℝ, ℝ) NeckCylinderModel (fun t : ℝ => ((y, t) : NeckCylinder)) t =
          ContinuousLinearMap.inr ℝ (TangentSpace (𝓡 2) y) (TangentSpace 𝓘(ℝ, ℝ) t) :=
        mfderiv_prod_right
      rw [← e1, e2, e3]
      rfl
    have hD : mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun t => N.chart (γ t).1) t 1 =
        mfderiv NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel N.chart (γ t).1
          (mfderiv 𝓘(ℝ, ℝ) NeckCylinderModel (fun t => ((γ t).1 : neckBuffer δ)) t 1) :=
      congrArg (fun L => L (1 : ℝ)) hcomp
    have hxK : (γ t).1 ∈ neckClosedTest δ := by
      have h0 : 0 < δ⁻¹ := inv_pos.mpr N.delta_pos
      have h1 : 0 ≤ max 0 (min t z) := le_max_left _ _
      have h2 : max 0 (min t z) ≤ δ⁻¹ := max_le h0.le ((min_le_right _ _).trans hzδ.le)
      change -δ⁻¹ ≤ max 0 (min t z) ∧ max 0 (min t z) ≤ δ⁻¹
      exact ⟨(neg_nonpos.mpr h0.le).trans h1, h2⟩
    have hsmall : metricDerivNorm 0 N.normalizedMetric
        (roundCylinderMetric.restrictOpen (neckBuffer δ))
        (roundCylinderMetric.restrictOpen (neckBuffer δ)) (γ t).1 ≤ δ :=
      (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup (isCompact_neckClosedTest δ) (Nat.zero_le k) _ _ _ hxK).trans
        N.closeness.le
    set V : TangentSpace NeckCylinderModel ((γ t).1 : neckBuffer δ) :=
      ((0 : TangentSpace (𝓡 2) y), (1 : ℝ))
    have hone : (roundCylinderMetric.restrictOpen (neckBuffer δ)).inner (γ t).1 V V = 1 := by
      rw [SmoothRiemannianMetric.restrictOpen_inner]
      exact DifferentialGeometry.Geometry.roundCylinder_vertical ((γ t).1 : NeckCylinder) V rfl rfl
    have hb := (DifferentialGeometry.Geometry.Metric.inner_bounds_of_metricDerivNorm_le (roundCylinderMetric.restrictOpen (neckBuffer δ))
      N.normalizedMetric (γ t).1 hsmall V).2
    have hN := N.normalized_inner (γ t).1 V V
    have hδ1 := N.delta_lt_one
    have hin : h.inner (N.chart (γ t).1) (mfderiv NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel N.chart (γ t).1 V)
        (mfderiv NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel N.chart (γ t).1 V) ≤ 2 / N.scale := by
      have h3 : h.inner (N.chart (γ t).1) (mfderiv NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel N.chart (γ t).1 V)
          (mfderiv NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel N.chart (γ t).1 V) =
          N.scale⁻¹ * N.normalizedMetric.inner (γ t).1 V V := by
        rw [hN, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hq), one_mul]
      rw [hone, mul_one] at hb
      rw [h3, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left
        (hb.trans (by linarith only [hδ1])) (inv_nonneg.mpr hq.le)
    rw [hD, hV]
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hin)
  calc ∫⁻ t in Ioo (0 : ℝ) z, ‖mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun t => N.chart (γ t).1) t 1‖ₑ
      ≤ ∫⁻ _ in Ioo (0 : ℝ) z, ENNReal.ofReal (Real.sqrt (2 / N.scale)) :=
        setLIntegral_mono' measurableSet_Ioo hspeed
    _ = ENNReal.ofReal (Real.sqrt (2 / N.scale)) * ENNReal.ofReal (z - 0) := by
        rw [setLIntegral_const, Real.volume_Ioo]
    _ = ENNReal.ofReal (Real.sqrt (2 / N.scale) * z) := by
        rw [sub_zero, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

end DifferentialGeometry.Geometry.Neck
