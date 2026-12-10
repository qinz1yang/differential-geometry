module

public import DifferentialGeometry.Geometry.Metric.Cylinder.CylinderAxialNormalization
public import DifferentialGeometry.Geometry.Manifold.MFDeriv.Subtype
public import DifferentialGeometry.Geometry.Neck.ScaleComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.NeckChartSideSeparation

@[expose] public section


set_option autoImplicit false

noncomputable section

open Set Bundle Manifold Function
open DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology ENNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold Background.ThreeModel ∞ M] [T2Space M]

def _root_.DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck.normalizedAxial {g : SmoothRiemannianMetric Background.ThreeModel M} {δ : ℝ} {k : ℕ}
    (N : Neck.StaticCap.NormalizedNeck g δ k) (x : Neck.StaticCap.neckBuffer δ) : ℝ :=
  (Real.sqrt N.scale)⁻¹ * x.1.2

def cylinderAxialAlignment {δ : ℝ}
    (gD : SmoothRiemannianMetric Neck.StaticCap.NeckCylinderModel (Neck.StaticCap.neckBuffer δ)) (A : Set (Neck.StaticCap.neckBuffer δ))
    (Φ : Neck.StaticCap.neckBuffer δ → Neck.StaticCap.NeckCylinder) (lam σ c C : ℝ) : Prop :=
  (σ = 1 ∨ σ = -1) ∧
  (∀ x ∈ A, |x.1.2 - σ * lam * (Φ x).2 - c| ≤ C) ∧
  (∀ x ∈ A, ∀ V : TangentSpace Neck.StaticCap.NeckCylinderModel x,
    |V.2 - σ * lam * (mfderiv Neck.StaticCap.NeckCylinderModel Neck.StaticCap.NeckCylinderModel Φ x V).2| ≤
      C * Real.sqrt (gD.inner x V V))

def neckOverlapC1Bound {g : SmoothRiemannianMetric Background.ThreeModel M}
    {δ₁ δ₂ : ℝ} {k₁ k₂ : ℕ}
    (N₁ : Neck.StaticCap.NormalizedNeck g δ₁ k₁) (N₂ : Neck.StaticCap.NormalizedNeck g δ₂ k₂)
    (Φ : Neck.StaticCap.neckBuffer δ₁ → Neck.StaticCap.neckBuffer δ₂) (A₁ : Set (Neck.StaticCap.neckBuffer δ₁))
    (σ c C : ℝ) : Prop :=
  cylinderAxialAlignment N₁.normalizedMetric A₁ (fun x => (Φ x).1)
    (Real.sqrt (N₁.scale / N₂.scale)) σ c C

omit [T2Space M] in
theorem neckOverlapC1Bound_mono {g : SmoothRiemannianMetric Background.ThreeModel M} {δ₁ δ₂ : ℝ}
    {k₁ k₂ : ℕ} {N₁ : Neck.StaticCap.NormalizedNeck g δ₁ k₁} {N₂ : Neck.StaticCap.NormalizedNeck g δ₂ k₂}
    {Φ : Neck.StaticCap.neckBuffer δ₁ → Neck.StaticCap.neckBuffer δ₂} {A₁ : Set (Neck.StaticCap.neckBuffer δ₁)} {σ c C C' : ℝ}
    (h : neckOverlapC1Bound N₁ N₂ Φ A₁ σ c C) (hCC : C ≤ C') :
    neckOverlapC1Bound N₁ N₂ Φ A₁ σ c C' := by
  obtain ⟨hσ, h0, h1⟩ := h
  refine ⟨hσ, fun x hx => (h0 x hx).trans hCC, fun x hx V => ?_⟩
  exact (h1 x hx V).trans (mul_le_mul_of_nonneg_right hCC (Real.sqrt_nonneg _))

theorem cylinderAxialAlignment_axialDiffeomorph {δ : ℝ} (A : Set (Neck.StaticCap.neckBuffer δ))
    (a σ : ℝ) (hσ : σ ^ 2 = 1) :
    cylinderAxialAlignment (Neck.StaticCap.roundCylinderMetric.restrictOpen (Neck.StaticCap.neckBuffer δ)) A
      ((Geometry.Metric.cylinderAxialDiffeomorph (I := 𝓡 2) a σ hσ) ∘ Subtype.val)
      1 σ (-(σ * a)) 0 := by
  have hd : ∀ x : Neck.StaticCap.neckBuffer δ, MDifferentiableAt Neck.StaticCap.NeckCylinderModel Neck.StaticCap.NeckCylinderModel
      (Geometry.Metric.cylinderAxialDiffeomorph (I := 𝓡 2) a σ hσ) x.1 := fun x =>
    (Geometry.Metric.cylinderAxialDiffeomorph (I := 𝓡 2) a σ hσ).contMDiff_toFun
      |>.mdifferentiableAt (by simp)
  have hσmul : σ * σ = 1 := by rw [← sq, hσ]
  refine ⟨?_, ?_, ?_⟩
  · rcases sq_eq_one_iff.mp hσ with h | h <;> simp [h]
  · intro x _
    have h2 : x.1.2 - σ * 1 *
        (((Geometry.Metric.cylinderAxialDiffeomorph (I := 𝓡 2) a σ hσ) ∘ Subtype.val :
          Neck.StaticCap.neckBuffer δ → Neck.StaticCap.NeckCylinder) x).2 - (-(σ * a)) = 0 := by
      simp only [Function.comp_apply, Geometry.Metric.cylinderAxialDiffeomorph_apply]
      have key : σ * (σ * x.1.2) = x.1.2 := by rw [← mul_assoc, hσmul, one_mul]
      calc x.1.2 - σ * 1 * (a + σ * x.1.2) - (-(σ * a))
          = x.1.2 - (σ * a + σ * (σ * x.1.2)) + σ * a := by ring
        _ = x.1.2 - (σ * a + x.1.2) + σ * a := by rw [key]
        _ = 0 := by ring
    rw [h2, abs_zero]
  · intro x _ V
    have hmf : (mfderiv Neck.StaticCap.NeckCylinderModel Neck.StaticCap.NeckCylinderModel
        ((Geometry.Metric.cylinderAxialDiffeomorph (I := 𝓡 2) a σ hσ) ∘ Subtype.val) x V).2 =
        σ * V.2 := by
      rw [DifferentialGeometry.mfderiv_subtypeVal_comp_opens _ hd x V]
      exact congrArg Prod.snd
        (Geometry.Metric.cylinderAxialDiffeomorph_mfderiv (I := 𝓡 2) a σ hσ x.1 V)
    rw [hmf]
    have hzero : V.2 - σ * 1 * (σ * V.2) = 0 := by
      have key : σ * (σ * V.2) = V.2 := by rw [← mul_assoc, hσmul, one_mul]
      calc V.2 - σ * 1 * (σ * V.2) = V.2 - σ * (σ * V.2) := by ring
        _ = V.2 - V.2 := by rw [key]
        _ = 0 := by ring
    rw [hzero, abs_zero, zero_mul]

private theorem abs_axial_le_sqrt_roundCylinderMetric_inner
    (x : Neck.StaticCap.NeckCylinder) (V : TangentSpace Neck.StaticCap.NeckCylinderModel x) :
    |V.2| ≤ Real.sqrt (Neck.StaticCap.roundCylinderMetric.inner x V V) := by
  have hval : Neck.StaticCap.roundCylinderMetric.inner x V V =
      2 * inner ℝ (dIncl (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2) x.1 V.1)
        (dIncl (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2) x.1 V.1) + V.2 * V.2 := by
    rw [Neck.roundCylinderMetric_eq_geometry]
    exact Geometry.Metric.roundCylinderMetric_inner x V V
  have hsq : V.2 * V.2 ≤ Neck.StaticCap.roundCylinderMetric.inner x V V := by
    rw [hval]
    exact le_add_of_nonneg_left
      (mul_nonneg (by norm_num) real_inner_self_nonneg)
  calc |V.2| = Real.sqrt (V.2 ^ 2) := (Real.sqrt_sq_eq_abs V.2).symm
    _ = Real.sqrt (V.2 * V.2) := by rw [sq]
    _ ≤ Real.sqrt (Neck.StaticCap.roundCylinderMetric.inner x V V) := Real.sqrt_le_sqrt hsq

private theorem abs_sub_mul_le_of_abs_le (c z b : ℝ) (hz : |z| ≤ b) :
    |z - c * z| ≤ |c - 1| * b := by
  calc
    |z - c * z| = |(1 - c) * z| := by rw [sub_mul, one_mul]
    _ = |c - 1| * |z| := by rw [abs_mul, abs_sub_comm (1 : ℝ) c]
    _ ≤ |c - 1| * b := mul_le_mul_of_nonneg_left hz (abs_nonneg _)

theorem cylinderAxialAlignment_axialScale {δ : ℝ} (A : Set (Neck.StaticCap.neckBuffer δ))
    {R : ℝ} (hR : ∀ x ∈ A, |x.1.2| ≤ R) (c₀ : ℝ) (hc₀ : c₀ ≠ 0) :
    cylinderAxialAlignment (Neck.StaticCap.roundCylinderMetric.restrictOpen (Neck.StaticCap.neckBuffer δ)) A
      ((Cylinder.cylinderAxialScale c₀ hc₀) ∘ Subtype.val) 1 1 0
      (|c₀ - 1| * max 1 R) := by
  have hd : ∀ x : Neck.StaticCap.neckBuffer δ, MDifferentiableAt Neck.StaticCap.NeckCylinderModel Neck.StaticCap.NeckCylinderModel
      (Cylinder.cylinderAxialScale c₀ hc₀) x.1 := fun x =>
    (Cylinder.cylinderAxialScale c₀ hc₀).contMDiff_toFun
      |>.mdifferentiableAt (by simp)
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · intro x hx
    simpa only [Function.comp_apply, Cylinder.cylinderAxialScale_apply,
      one_mul, sub_zero] using
      abs_sub_mul_le_of_abs_le c₀ x.1.2 (max 1 R)
        ((hR x hx).trans (le_max_right 1 R))
  · intro x _ V
    have hmf : (mfderiv Neck.StaticCap.NeckCylinderModel Neck.StaticCap.NeckCylinderModel
        ((Cylinder.cylinderAxialScale c₀ hc₀) ∘ Subtype.val) x V).2 =
        c₀ * V.2 :=
      (congrArg Prod.snd (DifferentialGeometry.mfderiv_subtypeVal_comp_opens _ hd x V)).trans
        (congrArg Prod.snd
          (Cylinder.cylinderAxialScale_mfderiv c₀ hc₀ x.1 V))
    have hV : |V.2| ≤ Real.sqrt (Neck.StaticCap.roundCylinderMetric.inner x.1 V V) :=
      abs_axial_le_sqrt_roundCylinderMetric_inner x.1 V
    have hm : |c₀ - 1| ≤ |c₀ - 1| * max 1 R := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (le_max_left (1 : ℝ) R) (abs_nonneg (c₀ - 1))
    simp only [one_mul]
    rw [hmf]
    exact (abs_sub_mul_le_of_abs_le c₀ V.2 _ hV).trans
      (mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg _))

theorem not_cylinderAxialAlignment_axialScale_zero {δ : ℝ} (A : Set (Neck.StaticCap.neckBuffer δ))
    {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₀ ≠ 1) (hne : ∃ x ∈ A, x.1.2 ≠ 0) :
    ¬ cylinderAxialAlignment (Neck.StaticCap.roundCylinderMetric.restrictOpen (Neck.StaticCap.neckBuffer δ)) A
      ((Cylinder.cylinderAxialScale c₀ hc₀) ∘ Subtype.val) 1 1 0 0 := by
  rintro ⟨-, h0, -⟩
  obtain ⟨x, hx, hxne⟩ := hne
  have h := h0 x hx
  have h3 : x.1.2 - 1 * 1 *
      (((Cylinder.cylinderAxialScale c₀ hc₀) ∘ Subtype.val :
        Neck.StaticCap.neckBuffer δ → Neck.StaticCap.NeckCylinder) x).2 - 0 = x.1.2 * (1 - c₀) := by
    simp only [Function.comp_apply, Cylinder.cylinderAxialScale_apply]
    ring
  rw [h3, abs_nonpos_iff] at h
  have hc : (1 : ℝ) - c₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hc₁)
  rcases mul_eq_zero.mp h with h' | h'
  · exact hxne h'
  · exact absurd h' hc

omit [T2Space M] in
theorem neckOverlapC1Bound_self {g : SmoothRiemannianMetric Background.ThreeModel M} {δ : ℝ} {k : ℕ}
    (N : Neck.StaticCap.NormalizedNeck g δ k) (A₁ : Set (Neck.StaticCap.neckBuffer δ)) :
    neckOverlapC1Bound N N id A₁ 1 0 0 := by
  have hlam : Real.sqrt (N.scale / N.scale) = 1 := by
    rw [div_self (ne_of_gt N.scale_pos), Real.sqrt_one]
  rw [neckOverlapC1Bound, hlam]
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · intro x _
    simp
  · intro x _ V
    have hfun : (fun y : Neck.StaticCap.neckBuffer δ => ((id y : Neck.StaticCap.neckBuffer δ) : Neck.StaticCap.NeckCylinder)) =
        (Subtype.val : Neck.StaticCap.neckBuffer δ → Neck.StaticCap.NeckCylinder) := rfl
    have hval : (mfderiv Neck.StaticCap.NeckCylinderModel Neck.StaticCap.NeckCylinderModel
        (fun y : Neck.StaticCap.neckBuffer δ => ((id y : Neck.StaticCap.neckBuffer δ) : Neck.StaticCap.NeckCylinder)) x V).2 = V.2 := by
      rw [hfun, mfderiv_subtype_val_apply (I := Neck.StaticCap.NeckCylinderModel) (Neck.StaticCap.neckBuffer δ) x V]
    rw [hval]
    simp

omit [T2Space M] in
theorem _root_.DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck.normalizedMetric_inner_of_common_chart
    {g : SmoothRiemannianMetric Background.ThreeModel M} {δ₁ δ₂ : ℝ} {k₁ k₂ : ℕ}
    (N₁ : Neck.StaticCap.NormalizedNeck g δ₁ k₁) (N₂ : Neck.StaticCap.NormalizedNeck g δ₂ k₂)
    {x₁ : Neck.StaticCap.neckBuffer δ₁} {x₂ : Neck.StaticCap.neckBuffer δ₂}
    (hcommon : N₂.chart x₂ = N₁.chart x₁)
    (V₁ W₁ : TangentSpace Neck.StaticCap.NeckCylinderModel x₁)
    (V₂ W₂ : TangentSpace Neck.StaticCap.NeckCylinderModel x₂)
    (hV : mfderiv Neck.StaticCap.NeckCylinderModel Background.ThreeModel (N₂.chart : Neck.StaticCap.neckBuffer δ₂ → M) x₂ V₂ =
      mfderiv Neck.StaticCap.NeckCylinderModel Background.ThreeModel (N₁.chart : Neck.StaticCap.neckBuffer δ₁ → M) x₁ V₁)
    (hW : mfderiv Neck.StaticCap.NeckCylinderModel Background.ThreeModel (N₂.chart : Neck.StaticCap.neckBuffer δ₂ → M) x₂ W₂ =
      mfderiv Neck.StaticCap.NeckCylinderModel Background.ThreeModel (N₁.chart : Neck.StaticCap.neckBuffer δ₁ → M) x₁ W₁) :
    N₂.normalizedMetric.inner x₂ V₂ W₂ =
      (N₂.scale / N₁.scale) * N₁.normalizedMetric.inner x₁ V₁ W₁ := by
  rw [N₂.normalized_inner, N₁.normalized_inner, hV, hW, hcommon]
  rw [← mul_assoc, div_mul_cancel₀ _ (ne_of_gt N₁.scale_pos)]

theorem _root_.DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck.normalizedMetric_inner_ratio_sub_one_le
    {g : SmoothRiemannianMetric Background.ThreeModel M} {δ₁ δ₂ : ℝ} {k₁ k₂ : ℕ}
    (N₁ : Neck.StaticCap.NormalizedNeck g δ₁ k₁) (N₂ : Neck.StaticCap.NormalizedNeck g δ₂ k₂)
    (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) (hd₁ : δ₁ ≤ 1 / 2) (hd₂ : δ₂ ≤ 1 / 2)
    {x₁ : Neck.StaticCap.neckBuffer δ₁} {x₂ : Neck.StaticCap.neckBuffer δ₂}
    (hx₁ : x₁ ∈ Neck.StaticCap.neckClosedTest δ₁) (hx₂ : x₂ ∈ Neck.StaticCap.neckClosedTest δ₂)
    (hcommon : N₂.chart x₂ = N₁.chart x₁)
    (hsmall : 4323 * max δ₁ δ₂ ≤ 1 / 2)
    (V₁ W₁ : TangentSpace Neck.StaticCap.NeckCylinderModel x₁)
    (V₂ W₂ : TangentSpace Neck.StaticCap.NeckCylinderModel x₂)
    (hV : mfderiv Neck.StaticCap.NeckCylinderModel Background.ThreeModel (N₂.chart : Neck.StaticCap.neckBuffer δ₂ → M) x₂ V₂ =
      mfderiv Neck.StaticCap.NeckCylinderModel Background.ThreeModel (N₁.chart : Neck.StaticCap.neckBuffer δ₁ → M) x₁ V₁)
    (hW : mfderiv Neck.StaticCap.NeckCylinderModel Background.ThreeModel (N₂.chart : Neck.StaticCap.neckBuffer δ₂ → M) x₂ W₂ =
      mfderiv Neck.StaticCap.NeckCylinderModel Background.ThreeModel (N₁.chart : Neck.StaticCap.neckBuffer δ₁ → M) x₁ W₁)
    (hne : N₂.normalizedMetric.inner x₂ V₂ W₂ ≠ 0) :
    |N₁.normalizedMetric.inner x₁ V₁ W₁
        / N₂.normalizedMetric.inner x₂ V₂ W₂ - 1| ≤ 17292 * max δ₁ δ₂ := by
  have hhom := Neck.StaticCap.NormalizedNeck.normalizedMetric_inner_of_common_chart N₁ N₂ hcommon
    V₁ W₁ V₂ W₂ hV hW
  have hratio := DifferentialGeometry.Geometry.Neck.scale_ratio_of_common_point N₁ N₂ hk₁ hk₂ hd₁ hd₂
    hx₁ hx₂ hcommon.symm hsmall
  rw [hhom]
  have hinner₁ : N₁.normalizedMetric.inner x₁ V₁ W₁ ≠ 0 := by
    intro h0
    exact hne (by rw [hhom, h0, mul_zero])
  have hdiv : N₁.normalizedMetric.inner x₁ V₁ W₁ /
      (N₂.scale / N₁.scale * N₁.normalizedMetric.inner x₁ V₁ W₁) =
      N₁.scale / N₂.scale := by
    field_simp
  rw [hdiv]
  exact hratio

theorem _root_.DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck.abs_sqrt_scale_ratio_sub_one_le
    {g : SmoothRiemannianMetric Background.ThreeModel M} {δ₁ δ₂ : ℝ} {k₁ k₂ : ℕ}
    (N₁ : Neck.StaticCap.NormalizedNeck g δ₁ k₁) (N₂ : Neck.StaticCap.NormalizedNeck g δ₂ k₂)
    (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) (hd₁ : δ₁ ≤ 1 / 2) (hd₂ : δ₂ ≤ 1 / 2)
    {x₁ : Neck.StaticCap.neckBuffer δ₁} {x₂ : Neck.StaticCap.neckBuffer δ₂}
    (hx₁ : x₁ ∈ Neck.StaticCap.neckClosedTest δ₁) (hx₂ : x₂ ∈ Neck.StaticCap.neckClosedTest δ₂)
    (hcommon : N₁.chart x₁ = N₂.chart x₂)
    (hsmall : 4323 * max δ₁ δ₂ ≤ 1 / 2) :
    |Real.sqrt (N₁.scale / N₂.scale) - 1| ≤ 17292 * max δ₁ δ₂ := by
  have hratio := DifferentialGeometry.Geometry.Neck.scale_ratio_of_common_point N₁ N₂ hk₁ hk₂ hd₁ hd₂
    hx₁ hx₂ hcommon hsmall
  have hpos : 0 ≤ Real.sqrt (N₁.scale / N₂.scale) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (N₁.scale / N₂.scale) * Real.sqrt (N₁.scale / N₂.scale) =
      N₁.scale / N₂.scale := by
    rw [← sq, Real.sq_sqrt (le_of_lt (div_pos N₁.scale_pos N₂.scale_pos))]
  rw [← hsq] at hratio
  have hfac : Real.sqrt (N₁.scale / N₂.scale) * Real.sqrt (N₁.scale / N₂.scale) - 1 =
      (Real.sqrt (N₁.scale / N₂.scale) - 1) * (Real.sqrt (N₁.scale / N₂.scale) + 1) := by
    ring
  rw [hfac, abs_mul] at hratio
  have hge : 1 ≤ |Real.sqrt (N₁.scale / N₂.scale) + 1| := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  nlinarith [abs_nonneg (Real.sqrt (N₁.scale / N₂.scale) - 1), hratio, hge]

end DifferentialGeometry.RicciFlow.Surgery.Topology
