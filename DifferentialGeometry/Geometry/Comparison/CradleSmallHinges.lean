module

public import DifferentialGeometry.Geometry.Comparison.EndpointHingeComparison
public import DifferentialGeometry.Geometry.Comparison.HingeSuccessor
public import DifferentialGeometry.Geometry.Comparison.SegmentGermAngle
public import DifferentialGeometry.Topology.MetricSpace.CradleStep

public section

section

set_option autoImplicit false

open Set Real

namespace DifferentialGeometry.Geometry.Comparison

private theorem hyperbolic_cosine_extension_identity {A H B C : ℝ}
    (hA : sinh A ≠ 0) (hH : sinh H ≠ 0) (hC : sinh C ≠ 0) :
    cosh A * cosh B - sinh A * sinh B *
      ((cosh A * cosh H - cosh C) / (sinh A * sinh H)) =
    cosh C * cosh (B - H) + sinh C * sinh (B - H) *
      ((cosh C * cosh H - cosh A) / (sinh C * sinh H)) := by
  rw [show B = (B - H) + H by ring, cosh_add, sinh_add]
  have heq : B - H + H - H = B - H := by ring
  rw [heq]
  field_simp
  ring_nf
  rw [cosh_sq]
  ring

theorem modelSideNegCurvature_extension_identity {κ a b h c : ℝ}
    (hκ : 0 ≤ κ) (ha : 0 < a) (hh : 0 < h) (hc : 0 < c) (hhb : h < b)
    (hlower : |a - h| ≤ c) (hupper : c ≤ a + h) :
    modelSideNegCurvature κ a b (comparisonAngleNegCurvature κ a h c) =
      modelSideNegCurvature κ c (b - h)
        (Real.pi - comparisonAngleNegCurvature κ c h a) := by
  have hb : 0 < b := hh.trans hhb
  have hbh : 0 < b - h := sub_pos.mpr hhb
  have hlow := abs_le.mp hlower
  have hrotate : |c - h| ≤ a := abs_le.mpr ⟨by linarith, by linarith⟩
  have hrotate' : a ≤ c + h := by linarith
  by_cases hk : κ = 0
  · subst κ
    apply (sq_eq_sq₀ (modelSideNegCurvature_nonneg ha.le hb.le)
      (modelSideNegCurvature_nonneg hc.le hbh.le)).mp
    rw [modelSideNegCurvature_zero_sq ha.le hb.le,
      modelSideNegCurvature_zero_sq hc.le hbh.le,
      comparisonAngleNegCurvature_zero, comparisonAngleNegCurvature_zero,
      cos_pi_sub, Toponogov.cos_comparisonAngle ha hh hlower hupper,
      Toponogov.cos_comparisonAngle hc hh hrotate hrotate']
    field_simp
    ring
  · have hkpos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hk)
    have hs : 0 < sqrt κ := sqrt_pos.mpr hkpos
    apply mul_left_cancel₀ hs.ne'
    apply cosh_injOn
      (mul_nonneg hs.le (modelSideNegCurvature_nonneg ha.le hb.le))
      (mul_nonneg hs.le (modelSideNegCurvature_nonneg hc.le hbh.le))
    rw [cosh_sqrt_mul_modelSideNegCurvature hkpos ha.le hb.le,
      cosh_sqrt_mul_modelSideNegCurvature hkpos hc.le hbh.le,
      cos_pi_sub, cos_comparisonAngleNegCurvature_of_pos hkpos ha hh hlower hupper,
      cos_comparisonAngleNegCurvature_of_pos hkpos hc hh hrotate hrotate', mul_sub]
    have hA : sinh (sqrt κ * a) ≠ 0 := (sinh_pos_iff.mpr (mul_pos hs ha)).ne'
    have hH : sinh (sqrt κ * h) ≠ 0 := (sinh_pos_iff.mpr (mul_pos hs hh)).ne'
    have hC : sinh (sqrt κ * c) ≠ 0 := (sinh_pos_iff.mpr (mul_pos hs hc)).ne'
    simpa only [mul_neg, sub_neg_eq_add] using
      hyperbolic_cosine_extension_identity (B := sqrt κ * b) hA hH hC

theorem modelSideNegCurvature_le_of_adjacent_comparisons {κ a b h c α β : ℝ}
    (hκ : 0 ≤ κ) (ha : 0 < a) (hh : 0 < h) (hc : 0 < c) (hhb : h < b)
    (hlower : |a - h| ≤ c) (hupper : c ≤ a + h)
    (hα : α ∈ Icc (0 : ℝ) Real.pi) (hβ : β ∈ Icc (0 : ℝ) Real.pi)
    (hfirst : comparisonAngleNegCurvature κ a h c ≤ α)
    (hsecond : β + comparisonAngleNegCurvature κ c h a ≤ Real.pi) :
    modelSideNegCurvature κ c (b - h) β ≤ modelSideNegCurvature κ a b α := by
  have hθ := comparisonAngleNegCurvature_mem_Icc κ c h a
  calc
    modelSideNegCurvature κ c (b - h) β ≤ modelSideNegCurvature κ c (b - h)
        (Real.pi - comparisonAngleNegCurvature κ c h a) :=
      modelSideNegCurvature_mono_angle hκ hc.le (sub_nonneg.mpr hhb.le)
        hβ.1 (by linarith [hθ.1]) (by linarith)
    _ = modelSideNegCurvature κ a b (comparisonAngleNegCurvature κ a h c) :=
      (modelSideNegCurvature_extension_identity hκ ha hh hc hhb hlower hupper).symm
    _ ≤ modelSideNegCurvature κ a b α := modelSideNegCurvature_mono_angle hκ ha.le
      (hh.trans hhb).le (comparisonAngleNegCurvature_mem_Icc κ a h c).1 hα.2 hfirst

end DifferentialGeometry.Geometry.Comparison

end

section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Comparison

theorem modelSideNegCurvature_le_of_segment_germ_comparisons
    {X : Type*} [MetricSpace X] {κ a b h c : ℝ} (hκ : 0 ≤ κ)
    (ha : 0 < a) (hh : 0 < h) (hhb : h < b) (hc : 0 < c)
    {σ : Icc (0 : ℝ) b → X} (hσ : Isometry σ)
    {γ β : ℝ → X} {Ω : Set X} (hΩ : IsOpen Ω)
    (hcomp : fourPointComparison κ Ω)
    (hp : σ ⟨h, ⟨hh.le, hhb.le⟩⟩ ∈ Ω)
    (hβrad : ∀ s ∈ Ioc (0 : ℝ) c,
      dist (σ ⟨h, ⟨hh.le, hhb.le⟩⟩) (β s) = s)
    (hβmin : ∀ s ∈ Ioc (0 : ℝ) c, ∀ t ∈ Ioc (0 : ℝ) c,
      dist (β s) (β t) = |s - t|)
    (hlower : |a - h| ≤ c) (hupper : c ≤ a + h)
    (hfirst : comparisonAngleNegCurvature κ a h c ≤
      germComparisonAngle κ γ (IccExtend (hh.le.trans hhb.le) σ))
    (hsecond : comparisonAngleNegCurvature κ c h a ≤
      germComparisonAngle κ β (fun t => IccExtend (hh.le.trans hhb.le) σ (h - t))) :
    modelSideNegCurvature κ c (b - h)
      (germComparisonAngle κ β (fun t => IccExtend (hh.le.trans hhb.le) σ (h + t))) ≤
    modelSideNegCurvature κ a b
      (germComparisonAngle κ γ (IccExtend (hh.le.trans hhb.le) σ)) := by
  have hadj := germComparisonAngle_IccExtend_adjacent_sum_le_pi
    hκ hh hhb hc hσ hΩ hcomp hp hβrad hβmin
  apply modelSideNegCurvature_le_of_adjacent_comparisons hκ ha hh hc hhb hlower hupper
    (germComparisonAngle_mem_Icc _ _ _) (germComparisonAngle_mem_Icc _ _ _) hfirst
  linarith

end DifferentialGeometry.Geometry.Comparison

namespace DifferentialGeometry.Geometry.Comparison

theorem modelSideNegCurvature_cradle_step_le
    {X : Type*} [MetricSpace X] {κ h : ℝ} (hκ : 0 ≤ κ)
    {x u v : X} (ha : 0 < dist x u) (hh : 0 < h) (hhb : h < dist x v)
    (σ : Icc (0 : ℝ) (dist x v) → X) (hσ : Isometry σ)
    (hσ0 : σ ⟨0, ⟨le_rfl, dist_nonneg⟩⟩ = x)
    (hσv : σ ⟨dist x v, ⟨dist_nonneg, le_rfl⟩⟩ = v)
    (hc : 0 < dist (σ ⟨h, ⟨hh.le, hhb.le⟩⟩) u)
    {γ β : ℝ → X} {Ω : Set X} (hΩ : IsOpen Ω)
    (hcomp : fourPointComparison κ Ω)
    (hp : σ ⟨h, ⟨hh.le, hhb.le⟩⟩ ∈ Ω)
    (hβrad : ∀ s ∈ Ioc (0 : ℝ) (dist (σ ⟨h, ⟨hh.le, hhb.le⟩⟩) u),
      dist (σ ⟨h, ⟨hh.le, hhb.le⟩⟩) (β s) = s)
    (hβmin : ∀ s ∈ Ioc (0 : ℝ) (dist (σ ⟨h, ⟨hh.le, hhb.le⟩⟩) u),
      ∀ t ∈ Ioc (0 : ℝ) (dist (σ ⟨h, ⟨hh.le, hhb.le⟩⟩) u),
      dist (β s) (β t) = |s - t|)
    (hfirst : comparisonAngleNegCurvature κ (dist x u) h
      (dist (σ ⟨h, ⟨hh.le, hhb.le⟩⟩) u) ≤
      germComparisonAngle κ γ (IccExtend dist_nonneg σ))
    (hsecond : comparisonAngleNegCurvature κ
      (dist (σ ⟨h, ⟨hh.le, hhb.le⟩⟩) u) h (dist x u) ≤
      germComparisonAngle κ β (fun t => IccExtend dist_nonneg σ (h - t))) :
    modelSideNegCurvature κ (dist (σ ⟨h, ⟨hh.le, hhb.le⟩⟩) u)
      (dist (σ ⟨h, ⟨hh.le, hhb.le⟩⟩) v)
      (germComparisonAngle κ β (fun t => IccExtend dist_nonneg σ (h + t))) ≤
    modelSideNegCurvature κ (dist x u) (dist x v)
      (germComparisonAngle κ γ (IccExtend dist_nonneg σ)) := by
  let z := σ ⟨h, ⟨hh.le, hhb.le⟩⟩
  have hxz : dist x z = h := by
    have he := hσ.dist_eq (⟨0, ⟨le_rfl, dist_nonneg⟩⟩ : Icc (0 : ℝ) (dist x v))
      ⟨h, ⟨hh.le, hhb.le⟩⟩
    rw [hσ0] at he
    simpa only [z, Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hh] using he
  have hzv : dist z v = dist x v - h := by
    have he := hσ.dist_eq (⟨h, ⟨hh.le, hhb.le⟩⟩ : Icc (0 : ℝ) (dist x v))
      ⟨dist x v, ⟨dist_nonneg, le_rfl⟩⟩
    rw [hσv] at he
    change dist z v = |h - dist x v| at he
    rw [abs_of_neg (sub_neg.mpr hhb)] at he
    linarith
  have ht₁ := dist_triangle x z u
  have ht₂ := dist_triangle x u z
  have ht₃ := dist_triangle z x u
  rw [hxz] at ht₁ ht₂
  rw [dist_comm u z] at ht₂
  rw [dist_comm z x, hxz] at ht₃
  change modelSideNegCurvature κ (dist z u) (dist z v) _ ≤ _
  rw [hzv]
  exact modelSideNegCurvature_le_of_segment_germ_comparisons hκ ha hh hhb hc hσ
    hΩ hcomp hp hβrad hβmin (abs_le.mpr ⟨by linarith, by linarith⟩)
    (by linarith) hfirst hsecond

theorem dist_le_modelSideNegCurvature_of_between
    {X : Type*} [MetricSpace X] {κ θ : ℝ} (hκ : 0 ≤ κ)
    {x u v : X} (hθ : θ ∈ Icc (0 : ℝ) Real.pi)
    (hbetween : dist x u + dist u v = dist x v) :
    dist u v ≤ modelSideNegCurvature κ (dist x u) (dist x v) θ := by
  have heq : |dist x u - dist x v| = dist u v := by
    rw [← hbetween, show dist x u - (dist x u + dist u v) = -dist u v by ring,
      abs_neg, abs_of_nonneg dist_nonneg]
  rw [← heq]
  exact (modelSideNegCurvature_mem_Icc hκ dist_nonneg dist_nonneg hθ).1

end DifferentialGeometry.Geometry.Comparison

end

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Comparison

theorem endpointHingeComparison.cradle_modelSide_le
    {X : Type*} [MetricSpace X] {κ r h : ℝ} (hκ : 0 ≤ κ)
    {x u v : X} (hsmall : endpointHingeComparison κ u r)
    (ha : 0 < dist x u) (hh : 0 < h) (hhb : h < dist x v)
    (η : Icc (0 : ℝ) (dist x u) → X) (hη : Isometry η)
    (hη0 : η ⟨0, ⟨le_rfl, dist_nonneg⟩⟩ = x)
    (hηu : η ⟨dist x u, ⟨dist_nonneg, le_rfl⟩⟩ = u)
    (σ : Icc (0 : ℝ) (dist x v) → X) (hσ : Isometry σ)
    (hσ0 : σ ⟨0, ⟨le_rfl, dist_nonneg⟩⟩ = x)
    (hσv : σ ⟨dist x v, ⟨dist_nonneg, le_rfl⟩⟩ = v)
    (hc : 0 < dist (σ ⟨h, ⟨hh.le, hhb.le⟩⟩) u)
    (τ : Icc (0 : ℝ) (dist (σ ⟨h, ⟨hh.le, hhb.le⟩⟩) u) → X)
    (hτ : Isometry τ)
    (hτ0 : τ ⟨0, ⟨le_rfl, dist_nonneg⟩⟩ = σ ⟨h, ⟨hh.le, hhb.le⟩⟩)
    (hτu : τ ⟨dist (σ ⟨h, ⟨hh.le, hhb.le⟩⟩) u, ⟨dist_nonneg, le_rfl⟩⟩ = u)
    (hshort₁ : dist x u + h < r)
    (hshort₂ : dist (σ ⟨h, ⟨hh.le, hhb.le⟩⟩) u + h < r)
    {Ω : Set X} (hΩ : IsOpen Ω) (hcomp : fourPointComparison κ Ω)
    (hp : σ ⟨h, ⟨hh.le, hhb.le⟩⟩ ∈ Ω) :
    modelSideNegCurvature κ (dist (σ ⟨h, ⟨hh.le, hhb.le⟩⟩) u)
      (dist (σ ⟨h, ⟨hh.le, hhb.le⟩⟩) v)
      (germComparisonAngle κ (IccExtend dist_nonneg τ)
        (fun t => IccExtend dist_nonneg σ (h + t))) ≤
    modelSideNegCurvature κ (dist x u) (dist x v)
      (germComparisonAngle κ (IccExtend dist_nonneg η) (IccExtend dist_nonneg σ)) := by
  let z := σ ⟨h, ⟨hh.le, hhb.le⟩⟩
  have hηrad : ∀ s ∈ Ioc (0 : ℝ) (dist x u), dist x (IccExtend dist_nonneg η s) = s := by
    intro s hs
    have ht := hη.IccExtend_forward_radial (h := 0) ⟨le_rfl, dist_nonneg⟩
      (s := s) (show s ∈ Icc (0 : ℝ) (dist x u - 0) by simpa using (show s ∈ Icc (0 : ℝ) (dist x u) from ⟨hs.1.le, hs.2⟩))
    simpa only [zero_add, hη0] using ht
  have hσrad : ∀ s ∈ Ioc (0 : ℝ) h, dist x (IccExtend dist_nonneg σ s) = s := by
    intro s hs
    have ht := hσ.IccExtend_forward_radial (h := 0) ⟨le_rfl, dist_nonneg⟩
      (s := s) (show s ∈ Icc (0 : ℝ) (dist x v - 0) by
        simpa only [sub_zero] using (show s ∈ Icc (0 : ℝ) (dist x v) from ⟨hs.1.le, hs.2.trans hhb.le⟩))
    simpa only [zero_add, hσ0] using ht
  have hτrad : ∀ s ∈ Ioc (0 : ℝ) (dist z u), dist z (IccExtend dist_nonneg τ s) = s := by
    intro s hs
    have ht := hτ.IccExtend_forward_radial (h := 0) ⟨le_rfl, dist_nonneg⟩
      (s := s) (show s ∈ Icc (0 : ℝ) (dist z u - 0) by simpa using (show s ∈ Icc (0 : ℝ) (dist z u) from ⟨hs.1.le, hs.2⟩))
    simpa only [zero_add, hτ0, z] using ht
  have hτmin : ∀ s ∈ Ioc (0 : ℝ) (dist z u), ∀ t ∈ Ioc (0 : ℝ) (dist z u),
      dist (IccExtend dist_nonneg τ s) (IccExtend dist_nonneg τ t) = |s - t| := by
    intro s hs t ht
    exact hτ.dist_IccExtend dist_nonneg ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩
  have hfirst := hsmall x (dist x u) h (IccExtend dist_nonneg η)
    (IccExtend dist_nonneg σ) ha hh hshort₁ (by rw [IccExtend_right, hηu])
    hηrad hσrad
    (fun s hs t ht => hη.dist_IccExtend dist_nonneg ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩)
    (fun s hs t ht => hσ.dist_IccExtend dist_nonneg ⟨hs.1.le, hs.2.trans hhb.le⟩
      ⟨ht.1.le, ht.2.trans hhb.le⟩)
  rw [IccExtend_of_mem dist_nonneg σ ⟨hh.le, hhb.le⟩, dist_comm u] at hfirst
  have hbackrad : ∀ s ∈ Ioc (0 : ℝ) h,
      dist z (IccExtend dist_nonneg σ (h - s)) = s := by
    intro s hs
    exact hσ.IccExtend_backward_radial ⟨hh.le, hhb.le⟩
      (by simpa only [sub_zero] using (show s ∈ Icc (0 : ℝ) h from ⟨hs.1.le, hs.2⟩))
  have hbackmin : ∀ s ∈ Ioc (0 : ℝ) h, ∀ t ∈ Ioc (0 : ℝ) h,
      dist (IccExtend dist_nonneg σ (h - s)) (IccExtend dist_nonneg σ (h - t)) = |s - t| := by
    intro s hs t ht
    exact hσ.IccExtend_backward_dist ⟨hh.le, hhb.le⟩
      (by simpa only [sub_zero] using (show s ∈ Icc (0 : ℝ) h from ⟨hs.1.le, hs.2⟩))
      (by simpa only [sub_zero] using (show t ∈ Icc (0 : ℝ) h from ⟨ht.1.le, ht.2⟩))
  have hsecond := hsmall z (dist z u) h (IccExtend dist_nonneg τ)
    (fun t => IccExtend dist_nonneg σ (h - t)) hc hh hshort₂
    (by rw [IccExtend_right, hτu]) hτrad hbackrad hτmin hbackmin
  rw [sub_self, IccExtend_left, hσ0, dist_comm u x] at hsecond
  exact modelSideNegCurvature_cradle_step_le hκ ha hh hhb σ hσ hσ0 hσv hc
    hΩ hcomp hp hτrad hτmin hfirst hsecond

end DifferentialGeometry.Geometry.Comparison

section

set_option autoImplicit false

open Set

namespace Metric.MinimizingHinge


variable {X : Type*} [MetricSpace X] {p q : X}

theorem exists_cradle_successor_of_modelSide_lt (H : MinimizingHinge p q)
    {κ ℓ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ)
    (hsmall : DifferentialGeometry.Geometry.Comparison.endpointHingeComparison κ p (2 * ℓ / 3))
    (hjoins : ∀ z : X, dist z p + dist z q < ℓ →
      ∃ J : MinimizingHinge p q, J.center = z)
    (hlocal : ∀ z : X, dist z p + dist z q < ℓ →
      ∃ Ω : Set X, IsOpen Ω ∧ DifferentialGeometry.Geometry.Comparison.fourPointComparison κ Ω ∧ z ∈ Ω)
    (hsorted : dist H.center p ≤ dist H.center q)
    (hsum : dist H.center p + dist H.center q < ℓ)
    (hbad : H.modelSide κ < dist p q) :
    let h := (2 * ℓ / 3 - dist H.center p) / 3
    ∃ K : MinimizingHinge p q, K.center ∈ range H.right ∧
      dist H.center K.center = h ∧
      dist K.center p ≤ dist H.center p + h ∧
      dist K.center q = dist H.center q - h ∧
      dist K.center p + dist K.center q < ℓ ∧
      K.modelSide κ ≤ H.modelSide κ ∧
      DifferentialGeometry.Geometry.Comparison.comparisonAngleNegCurvature κ (dist H.center p) h (dist K.center p) ≤ H.germAngle κ := by
  dsimp only
  let h := (2 * ℓ / 3 - dist H.center p) / 3
  have ha : 0 < dist H.center p := by
    apply dist_pos.mpr
    intro heq
    rw [H.modelSide_of_center_eq_left hκ heq] at hbad
    exact (lt_irrefl _) hbad
  have hlower : 2 * ℓ / 3 ≤ dist H.center p + dist H.center q := by
    by_contra hn
    exact (not_le_of_gt hbad) (H.modelSide_ge_dist_of_endpoint_comparison hκ hsmall (lt_of_not_ge hn))
  obtain ⟨z, hzrange, hxz, hzq, hhlo, hhhi, hhb, hshort₁, hshort₂, hsumle, hzmem⟩ :=
    Metric.exists_cradle_step_on_segment hℓ hsorted hlower hsum H.right H.right_isometry
      H.right_zero H.right_end
  have hh : 0 < h := by change ℓ / 18 < h at hhlo; linarith
  have hhb' : h < dist H.center q := hhb
  have hz : z = H.right ⟨h, ⟨hh.le, hhb'.le⟩⟩ := by
    obtain ⟨t, ht⟩ := hzrange
    have hrad := H.right_radial t.property
    rw [IccExtend_val, ht] at hrad
    have heq : (t : ℝ) = h := hrad.symm.trans hxz
    exact ht.symm.trans (congrArg H.right (Subtype.ext heq))
  have hnewsum : dist z p + dist z q < ℓ := hsumle.trans_lt hsum
  have hc : 0 < dist z p := by
    apply dist_pos.mpr
    intro hzp
    have hbetween : dist H.center p + dist p q = dist H.center q := by
      have hx := hxz
      have hq := hzq
      rw [hzp] at hx hq
      linarith
    exact (not_le_of_gt hbad)
      (DifferentialGeometry.Geometry.Comparison.dist_le_modelSideNegCurvature_of_between hκ (H.germAngle_mem_Icc κ) hbetween)
  have hnewjoin : ∃ τ : Icc (0 : ℝ) (dist z p) → X,
      Isometry τ ∧ τ ⟨0, ⟨le_rfl, dist_nonneg⟩⟩ = z ∧
        τ ⟨dist z p, ⟨dist_nonneg, le_rfl⟩⟩ = p := by
    obtain ⟨J, hJ⟩ := hjoins z hnewsum
    rcases J with ⟨y, τ, ρ, hτ, hρ, hτ0, hρ0, hτp, hρq⟩
    change y = z at hJ
    subst y
    exact ⟨τ, hτ, hτ0, hτp⟩
  obtain ⟨Ω, hΩ, hcomp, hΩz⟩ := hlocal z hnewsum
  subst z
  obtain ⟨τ, hτ, hτ0, hτp⟩ := hnewjoin
  obtain ⟨K, hK, hKangle, hKside⟩ := H.exists_hinge_with_forward_right κ hh hhb' τ hτ hτ0 hτp
  have hside := hsmall.cradle_modelSide_le hκ ha hh hhb' H.left H.left_isometry
    H.left_zero H.left_end H.right H.right_isometry H.right_zero H.right_end hc
    τ hτ hτ0 hτp hshort₁ hshort₂ hΩ hcomp hΩz
  rw [hzq] at hside
  refine ⟨K, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hK]
    exact hzrange
  · rw [hK]
    exact hxz
  · rw [hK]
    have ht := dist_triangle (H.right ⟨h, ⟨hh.le, hhb'.le⟩⟩) H.center p
    rw [dist_comm _ H.center, hxz] at ht
    linarith
  · rw [hK]
    exact hzq
  · rwa [hK]
  · rw [hKside]
    exact hside
  · rw [hK]
    exact H.short_right_comparison hsmall ha hh hhb'.le hshort₁

end Metric.MinimizingHinge

end
