module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.FarRegion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongWindowSpliceCyl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongWindowSpliceFrame
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardMetricReference
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Metric.Convergence DifferentialGeometry.Geometry.Curvature

private local instance s16j_cylOpensSigma (V : Opens DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) : SigmaCompactSpace V :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel V.isOpen)

section CylinderIsometry

def cylIso (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (a σ : ℝ)
    (hσ : σ ^ 2 = 1) : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel⟯
      DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder :=
  (cylinderAxialDiffeomorph (I := 𝓡 2) a σ hσ).trans (roundCylinderDiffeomorph (n := 2) e 0)

theorem cylIso_apply (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (a σ : ℝ) (hσ : σ ^ 2 = 1) (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) :
    cylIso e a σ hσ x = (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) e x.1, a + σ * x.2) := by
  change roundCylinderDiffeomorph (n := 2) e 0 (cylinderAxialDiffeomorph (I := 𝓡 2) a σ hσ x) = _
  rw [roundCylinderDiffeomorph_apply, cylinderAxialDiffeomorph_apply, zero_add]

theorem cylIso_mfderiv (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (a σ : ℝ) (hσ : σ ^ 2 = 1) (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder)
    (v : TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x) :
    mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel (cylIso e a σ hσ) x v =
      (mfderiv (𝓡 2) (𝓡 2) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) e) x.1 v.1, σ * v.2) := by
  let A := cylinderAxialDiffeomorph (I := 𝓡 2) (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    a σ hσ
  let R := roundCylinderDiffeomorph (n := 2) e 0
  change mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel (R ∘ A) x v = _
  rw [mfderiv_comp_apply x (R.contMDiff.mdifferentiableAt (by decide))
    (A.contMDiff.mdifferentiableAt (by decide)), cylinderAxialDiffeomorph_mfderiv]
  exact roundCylinderDiffeomorph_mfderiv (n := 2) e 0 (A x) _

private theorem s16j_round_inv (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (a b : TangentSpace (𝓡 2) p) :
    (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) e p)
        (mfderiv (𝓡 2) (𝓡 2) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) e) p a)
        (mfderiv (𝓡 2) (𝓡 2) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) e) p b) =
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner p a b := by
  rw [roundMetric_inner, roundMetric_inner, mfderiv_incl_sphereDiffeo,
    mfderiv_incl_sphereDiffeo, e.inner_map_map]

theorem localPullMetric_cylFam_cylIso {τ : ℝ} (hτ : τ < 1)
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (a σ : ℝ)
    (hσ : σ ^ 2 = 1) :
    localPullMetric (cylFam τ) (cylIso e a σ hσ)
      (cylIso e a σ hσ).isLocalDiffeomorph = cylFam τ := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [localPullMetric_inner, cylFam_inner hτ, cylFam_inner hτ, cylIso_mfderiv,
    cylIso_mfderiv]
  have h1 : (cylIso e a σ hσ x).1 = DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) e x.1 := by
    rw [cylIso_apply]
  rw [h1]
  erw [s16j_round_inv e x.1 v.1 w.1]
  linear_combination (v.2 * w.2) * hσ

end CylinderIsometry

section FarWindow

def cylBand (L : ℝ) : Opens DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder :=
  ⟨univ ×ˢ Ioo (-(L + 1)) (L + 1), isOpen_univ.prod isOpen_Ioo⟩

private theorem s16j_far_window_core {Θ : ℝ} (hΘ0 : 0 ≤ Θ) (hΘ : Θ < 1) (p : ℕ)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) (L : ℝ) :
    ∃ εc : ℝ, 0 < εc ∧ ∃ D₁ : ℝ, 0 < D₁ ∧
    ∀ (Q : StandardSolution) (T : ℝ), T ∈ Icc 0 Θ → ∀ x : EuclideanSpace ℝ (Fin 3), D₁ ≤ ‖x‖ →
    ∀ Dwin : ℝ, ‖x‖ + L + 1 ≤ Dwin + 1 →
    ∃ (f : cylBand L → Neck.StaticCap.standardCapWindow Dwin)
      (hf : IsLocalDiffeomorph DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f),
      (∀ z, (f z).val = (‖x‖ + z.val.2) • Neck.StandardCap.pointedInitialRotation x z.val.1.val) ∧
      ∀ g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Neck.StaticCap.standardCapWindow Dwin),
        (∀ i ≤ p, ∀ v, metricDerivNorm i g
          ((Q.val.metric T).restrictOpen (Neck.StaticCap.standardCapWindow Dwin))
          (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (Neck.StaticCap.standardCapWindow Dwin)) v < εc) →
        ∀ q ≤ p, ∀ z, metricDerivNorm q (localPullMetric g f hf)
          ((cylFam T).restrictOpen (cylBand L))
          ((cylFam T).restrictOpen (cylBand L)) z ≤ ε₁ := by
  obtain ⟨Dref, hDref, hbound⟩ := exists_uniform_standard_metric_deriv_norm_reference_bound
    Θ hΘ0 hΘ p
  obtain ⟨δA, hδA, hδA1, hδAdim, hδAbud⟩ :=
    Convergence.CovariantDerivative.Norm.exists_metric_reference_change_delta (E := EuclideanSpace ℝ (Fin 2) × ℝ) p hε₁
  obtain ⟨δB, hδB, hδB1, hδBdim, hδBbud⟩ :=
    Convergence.CovariantDerivative.Norm.exists_metric_reference_change_delta (E := EuclideanSpace ℝ (Fin 2) × ℝ) p hδA
  obtain ⟨Dg, hDg, hfar⟩ := StandardSolution.exists_far_radial_cylinder_close hΘ p hδB (L + 1)
  have hεc : 0 < δA / ((Dref + 1) * ((p : ℝ) + 1)) := by positivity
  refine ⟨_, hεc, max Dg (|L| + 2), lt_of_lt_of_le hDg (le_max_left _ _), ?_⟩
  intro Q T hT x hx Dwin hfit
  have hxL : |L| + 2 ≤ ‖x‖ := (le_max_right _ _).trans hx
  have hLabs := le_abs_self L
  obtain ⟨F, G, U, hF, -, hKU, hUs, hGU, hclose⟩ := hfar Q T hT x ((le_max_left _ _).trans hx)
  set Φ := Neck.StandardCap.initialPolarDiffeomorph (Neck.StandardCap.pointedInitialRotation x) ‖x‖ with hΦdef
  have hFΦ : (F : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder → EuclideanSpace ℝ (Fin 3)) = Φ := funext fun z => by
    rw [hF, hΦdef, Neck.StandardCap.initialPolarDiffeomorph_apply]
  have hpos : ∀ z : cylBand L, 0 < ‖x‖ + z.val.2 := fun z => by
    have h := z.2.2.1
    linarith
  have hsrc : ∀ z : cylBand L, z.val ∈ Φ.source := fun z => by
    rw [hΦdef, Neck.StandardCap.initialPolarDiffeomorph_source]
    exact hpos z
  have hf0 : IsLocalDiffeomorph DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (fun z : cylBand L => Φ z.val) :=
    isLocalDiffeomorph_restrict_open (cylBand L) fun z =>
      PartialDiffeomorph.isLocalDiffeomorphAt DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ (hsrc z)
  have hmem : ∀ z : cylBand L, Φ z.val ∈ Neck.StaticCap.standardCapWindow Dwin := fun z => by
    change ‖Φ z.val‖ < Dwin + 1
    rw [hΦdef, Neck.StandardCap.initialPolarDiffeomorph_norm _ _ (hpos z)]
    linarith [z.2.2.2]
  let f : cylBand L → Neck.StaticCap.standardCapWindow Dwin := fun z => ⟨Φ z.val, hmem z⟩
  have hf : IsLocalDiffeomorph DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f :=
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.isLocalDiffeomorph_codRestrict (Neck.StaticCap.standardCapWindow Dwin) hf0 hmem
  refine ⟨f, hf, fun z => Neck.StandardCap.initialPolarDiffeomorph_apply _ _ _, ?_⟩
  intro g hg q hq z
  set Qw := (Q.val.metric T).restrictOpen (Neck.StaticCap.standardCapWindow Dwin) with hQw
  have hVK : ∀ y : cylBand L,
      y.val ∈ (univ : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere) ×ˢ Icc (-(L + 1)) (L + 1) :=
    fun y => ⟨mem_univ _, y.2.2.1.le, y.2.2.2.le⟩
  have hQV : localPullMetric Qw f hf = G.restrictOpen (cylBand L) := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    have hd (a : TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel y) :
        mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f y a =
          mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel (𝓡 3) F y.val a := by
      have h1 := mfderiv_comp_apply (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel) (I' := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (I'' := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) y ((isLocalDiffeomorph_subtype_val (Neck.StaticCap.standardCapWindow Dwin)
          (f y)).mdifferentiableAt (by decide)) (hf.mdifferentiable (by decide) y) a
      have h2 : ((Subtype.val : Neck.StaticCap.standardCapWindow Dwin → EuclideanSpace ℝ (Fin 3)) ∘ f) =
          (F : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder → EuclideanSpace ℝ (Fin 3)) ∘ Subtype.val := by
        rw [hFΦ]
        rfl
      rw [mfderiv_subtype_val_apply] at h1
      rw [← h1, h2, mfderiv_comp_apply y ((F.mdifferentiableAt (by decide) (hUs (hKU (hVK y)))))
        ((isLocalDiffeomorph_subtype_val (cylBand L) y).mdifferentiableAt (by decide)),
        mfderiv_subtype_val_apply]
    rw [localPullMetric_inner, SmoothRiemannianMetric.restrictOpen_inner,
      SmoothRiemannianMetric.restrictOpen_inner, hd, hd, hGU y.val (hKU (hVK y)) v w]
    rw [hFΦ]
  have ha : ∀ y : cylBand L, ∀ k ≤ p, metricDerivNorm k (localPullMetric g f hf)
      (localPullMetric Qw f hf) (localPullMetric Qw f hf) y ≤ δA := by
    intro y k hk
    rw [DerivativeNorm.metricDerivNorm_localPullMetric]
    have hsum : (∑ i ∈ Finset.range (p + 1), metricDerivNorm i g Qw
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (Neck.StaticCap.standardCapWindow Dwin)) (f y)) ≤
          ((p : ℝ) + 1) * (δA / ((Dref + 1) * ((p : ℝ) + 1))) := by
      calc _ ≤ ∑ _i ∈ Finset.range (p + 1), δA / ((Dref + 1) * ((p : ℝ) + 1)) :=
            Finset.sum_le_sum fun i hi =>
              (hg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) (f y)).le
        _ = _ := by simp
    have hfin : Dref * (((p : ℝ) + 1) * (δA / ((Dref + 1) * ((p : ℝ) + 1)))) ≤ δA := by
      rw [show ((p : ℝ) + 1) * (δA / ((Dref + 1) * ((p : ℝ) + 1))) = δA / (Dref + 1) by
        field_simp]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    exact (hbound (Neck.StaticCap.standardCapWindow Dwin) Q T hT g Qw k hk (f y)).trans
      ((mul_le_mul_of_nonneg_left hsum hDref).trans hfin)
  set CV := (cylFam T).restrictOpen (cylBand L) with hCV
  have hb : ∀ y : cylBand L, ∀ k ≤ p,
      metricDerivNorm k (localPullMetric Qw f hf) CV CV y ≤ δB := by
    intro y k hk
    rw [hQV, hCV, DerivativeNorm.Restriction.metricDerivNorm_restrictOpen]
    exact (hclose k hk y.val (hVK y)).le
  have hc : ∀ y : cylBand L, ∀ k ≤ p, metricDerivNorm k CV
      (localPullMetric Qw f hf) (localPullMetric Qw f hf) y ≤ δA := fun y k hk =>
    Convergence.CovariantDerivative.Norm.metric_deriv_norm_reference_change_le isOpen_univ CV (localPullMetric Qw f hf) CV p hδB.le
      hδB1.le hδBdim hδBbud
      (fun y' _ k' _ => by rw [DerivativeNorm.metricDerivNorm_self]; exact hδB.le)
      (fun y' _ k' hk' => hb y' k' hk') y (mem_univ _) k hk
  exact Convergence.CovariantDerivative.Norm.metric_deriv_norm_reference_change_le isOpen_univ (localPullMetric g f hf)
    CV (localPullMetric Qw f hf) p hδA.le hδA1.le hδAdim hδAbud
    (fun y' _ k' hk' => ha y' k' hk') (fun y' _ k' hk' => hc y' k' hk') z (mem_univ _) q hq

theorem exists_far_window_cylinder_close {Θ : ℝ} (hΘ0 : 0 ≤ Θ) (hΘ : Θ < 1) (p : ℕ)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) {L : ℝ} (hL : 0 ≤ L) :
    ∃ εc : ℝ, 0 < εc ∧ ∃ D₁ : ℝ, 0 < D₁ ∧
    ∀ (Q : StandardSolution) (T : ℝ), T ∈ Icc 0 Θ → ∀ x : EuclideanSpace ℝ (Fin 3), D₁ ≤ ‖x‖ →
    ∀ Dwin : ℝ, ‖x‖ + L + 1 ≤ Dwin + 1 →
    ∃ (f : cylBand L → Neck.StaticCap.standardCapWindow Dwin)
      (hf : IsLocalDiffeomorph DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f),
      (∀ z, (f z).val = (‖x‖ + z.val.2) • Neck.StandardCap.pointedInitialRotation x z.val.1.val) ∧
      ∀ g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Neck.StaticCap.standardCapWindow Dwin),
        (∀ i ≤ max p 2, ∀ v, metricDerivNorm i g
          ((Q.val.metric T).restrictOpen (Neck.StaticCap.standardCapWindow Dwin))
          (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (Neck.StaticCap.standardCapWindow Dwin)) v < εc) →
        (∀ q ≤ p, ∀ z, metricDerivNorm q (localPullMetric g f hf)
          ((cylFam T).restrictOpen (cylBand L))
          ((cylFam T).restrictOpen (cylBand L)) z ≤ ε₁) ∧
        ∀ hx : x ∈ Neck.StaticCap.standardCapWindow Dwin, |metricScalarAt g ⟨x, hx⟩ - (1 - T)⁻¹| ≤ ε₁ := by
  set c₀ := (2 * (1 - Θ))⁻¹ with hc₀
  have hc₀pos : 0 < c₀ := inv_pos.mpr (by linarith)
  set ε' := min (1 / 2) (ε₁ / (6 * (720 + c₀))) with hε'
  have hε'pos : 0 < ε' := lt_min (by norm_num) (by positivity)
  have hε'half : ε' ≤ 1 / 2 := min_le_left _ _
  have hε'ε : ε' ≤ ε₁ / (6 * (720 + c₀)) := min_le_right _ _
  have hε'1 : ε' ≤ ε₁ := hε'ε.trans (div_le_self hε₁.le (by nlinarith))
  obtain ⟨εc, hεc, D₁, hD₁, hcore⟩ := s16j_far_window_core hΘ0 hΘ (max p 2) hε'pos L
  refine ⟨εc, hεc, D₁, hD₁, fun Q T hT x hx Dwin hfit => ?_⟩
  obtain ⟨f, hf, hform, hcl⟩ := hcore Q T hT x hx Dwin hfit
  refine ⟨f, hf, hform, fun g hg => ⟨fun q hq z =>
    (hcl g hg q (le_max_of_le_left hq) z).trans hε'1, fun hxw => ?_⟩⟩
  have hT1 : T < 1 := hT.2.trans_lt hΘ
  let z0 : cylBand L :=
    ⟨(DifferentialGeometry.Geometry.Neck.spherePoint, 0), mem_univ _, by linarith, by linarith⟩
  have hfz : f z0 = ⟨x, hxw⟩ := by
    apply Subtype.ext
    rw [hform]
    exact (Neck.StandardCap.initialPolarDiffeomorph_apply _ _ _).symm.trans (Neck.StandardCap.pointedInitialRotation_center x)
  have hsc := abs_scalar_sub_le_of_cylFam_close hT1 (cylBand L)
    (localPullMetric g f hf) z0 hε'half fun m hm => hcl g hg m (le_max_of_le_right hm) z0
  rw [metricScalarAt_localPull, hfz] at hsc
  refine hsc.trans ?_
  have hc : (2 * (1 - T))⁻¹ ≤ c₀ := by
    rw [hc₀]
    exact inv_anti₀ (by linarith) (by linarith [hT.2])
  have hc0 : 0 ≤ (2 * (1 - T))⁻¹ := inv_nonneg.mpr (by linarith)
  have h1 : (240 * 3 * ε' + ε' * (2 * (1 - T))⁻¹) / (1 - ε') ≤ 2 * (ε' * (720 + c₀)) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hc hε'pos.le, mul_nonneg hε'pos.le hc0]
  have h2 : ε' * (6 * (720 + c₀)) ≤ ε₁ := (le_div_iff₀ (by positivity)).mp hε'ε
  nlinarith

end FarWindow

end DifferentialGeometry.RicciFlow.LongTime
