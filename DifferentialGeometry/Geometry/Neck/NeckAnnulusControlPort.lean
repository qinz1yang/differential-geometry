module

public import DifferentialGeometry.Geometry.Neck.CapAnnulusCoordinates
public import DifferentialGeometry.Geometry.Neck.NeckBoundaryChord
public import DifferentialGeometry.Geometry.Metric.ConvexSourceLipschitz
public import DifferentialGeometry.Topology.Manifold.OpenFunctionExtension

@[expose] public section


set_option autoImplicit false
noncomputable section

open Set Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.Geometry.Neck

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

def capRadialDerivativeConstant : ℝ≥0 := Classical.choose Neck.exists_capRadialCoordinates_bound

theorem capRadialDerivativeConstant_bound (x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (hx : x ∈ Neck.capSeamAnnulus)
    (v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :
    Real.sqrt (StaticCap.roundCylinderMetric.inner (Neck.capRadialCoordinates x)
      (mfderiv Background.ThreeModel StaticCap.NeckCylinderModel Neck.capRadialCoordinates x v)
      (mfderiv Background.ThreeModel StaticCap.NeckCylinderModel Neck.capRadialCoordinates x v)) ≤
        capRadialDerivativeConstant * ‖v‖ :=
  (Classical.choose_spec Neck.exists_capRadialCoordinates_bound).2 x hx v

def capSeamOpen : TopologicalSpace.Opens DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace :=
  ⟨{x | |‖x‖ - DifferentialGeometry.Geometry.Neck.standardCapL| < 2 * Neck.capSeamWidth},
    isOpen_lt ((continuous_norm.sub continuous_const).abs) continuous_const⟩

theorem capSeamOpen_subset_annulus : (capSeamOpen : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ⊆ Neck.capSeamAnnulus := by
  intro x hx
  obtain ⟨hlo, hhi⟩ := abs_lt.mp
    (show |‖x‖ - DifferentialGeometry.Geometry.Neck.standardCapL| < 2 * Neck.capSeamWidth from hx)
  constructor <;> linarith

theorem capSeamBall_subset {x₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} (hx₀ : ‖x₀‖ = DifferentialGeometry.Geometry.Neck.standardCapL) :
    Metric.ball x₀ Neck.capSeamWidth ⊆ (capSeamOpen : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := by
  intro x hx
  change |‖x‖ - DifferentialGeometry.Geometry.Neck.standardCapL| < 2 * Neck.capSeamWidth
  rw [← hx₀]
  have h := (abs_norm_sub_norm_le x x₀).trans_lt
    (by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hx))
  linarith [Neck.capSeamWidth_pos]

namespace StaticCap.NormalizedNeck

variable {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold Background.ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric Background.ThreeModel M} {δ : ℝ} {k : ℕ}
  (N : NormalizedNeck g δ k)

omit [T2Space M] [SigmaCompactSpace M] in
include N in
private theorem capRadialCoordinates_mem_closedTest (x : capSeamOpen) :
    -δ⁻¹ ≤ (Neck.capRadialCoordinates x.val).2 ∧
      (Neck.capRadialCoordinates x.val).2 ≤ δ⁻¹ := by
  have hinv : 1 < δ⁻¹ := (one_lt_inv₀ N.delta_pos).mpr N.delta_lt_one
  have hx := abs_lt.mp
    (show |‖x.val‖ - DifferentialGeometry.Geometry.Neck.standardCapL| < 2 * Neck.capSeamWidth from x.property)
  have ha := Neck.capSeamWidth_le_one
  change -δ⁻¹ ≤ ‖x.val‖ - DifferentialGeometry.Geometry.Neck.standardCapL ∧ ‖x.val‖ - DifferentialGeometry.Geometry.Neck.standardCapL ≤ δ⁻¹
  constructor <;> linarith

def annulusLift (x : capSeamOpen) : neckBuffer δ :=
  ⟨Neck.capRadialCoordinates x.val, by
    have h := N.capRadialCoordinates_mem_closedTest x
    constructor <;> linarith [h.1, h.2]⟩

omit [T2Space M] [SigmaCompactSpace M] in
theorem annulusLift_smooth : ContMDiff Background.ThreeModel NeckCylinderModel ∞ N.annulusLift := by
  apply (ContMDiff.subtypeVal_comp_iff (neckBuffer δ) N.annulusLift).mp
  intro x
  have hx := Neck.capSeamAnnulus_ne_zero (capSeamOpen_subset_annulus x.property)
  exact ((Neck.capRadialCoordinates_smooth x.val hx).contMDiffAt
    (isOpen_compl_singleton.mem_nhds hx)).comp x contMDiff_subtype_val.contMDiffAt

def annulusPoint : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → M :=
  Function.extend (Subtype.val : capSeamOpen → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
    (N.chart ∘ N.annulusLift) (fun _ => N.center)

omit [T2Space M] [SigmaCompactSpace M] in
theorem annulusPoint_apply (x : capSeamOpen) :
    N.annulusPoint x.val = N.chart (N.annulusLift x) :=
  Subtype.val_injective.extend_apply _ _ x

omit [T2Space M] [SigmaCompactSpace M] in
theorem annulusPoint_boundary (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
    N.annulusPoint (DifferentialGeometry.Geometry.Neck.standardCapL • (y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) = N.boundaryPoint y := by
  have hL : 0 < DifferentialGeometry.Geometry.Neck.standardCapL := by
    rw [DifferentialGeometry.Geometry.Neck.standardCapL_eq_transitionEnd]
    exact Neck.transitionEnd_pos
  have hx : DifferentialGeometry.Geometry.Neck.standardCapL • (y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ capSeamOpen := by
    change |‖DifferentialGeometry.Geometry.Neck.standardCapL • (y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ - DifferentialGeometry.Geometry.Neck.standardCapL| < 2 * Neck.capSeamWidth
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL, norm_eq_of_mem_sphere y,
      mul_one, sub_self, abs_zero]
    exact mul_pos (by norm_num) Neck.capSeamWidth_pos
  rw [N.annulusPoint_apply ⟨_, hx⟩]
  apply congrArg N.chart
  apply Subtype.ext
  have h := Neck.capRadialCoordinates_pos_smul y hL
  simp only [sub_self] at h
  exact h

omit [T2Space M] [SigmaCompactSpace M] in
theorem annulusPoint_retained (x : neckRetainedCollar δ)
    (hx : (DifferentialGeometry.Geometry.Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ capSeamOpen)
    (hbuffer : x.val ∈ neckBuffer δ) :
    N.annulusPoint ((DifferentialGeometry.Geometry.Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) =
      N.chart ⟨x.val, hbuffer⟩ := by
  have hL : 0 < DifferentialGeometry.Geometry.Neck.standardCapL := by
    rw [DifferentialGeometry.Geometry.Neck.standardCapL_eq_transitionEnd]
    exact Neck.transitionEnd_pos
  rw [N.annulusPoint_apply ⟨_, hx⟩]
  apply congrArg N.chart
  apply Subtype.ext
  have h := Neck.capRadialCoordinates_pos_smul x.val.1
    (add_pos_of_pos_of_nonneg hL x.property.1)
  simp only [add_sub_cancel_left] at h
  exact h

omit [T2Space M] [SigmaCompactSpace M] in
theorem annulusPoint_smooth :
    ContMDiffOn Background.ThreeModel Background.ThreeModel ∞ N.annulusPoint capSeamOpen := by
  have h := contMDiffOn_extend_from_open capSeamOpen (N.chart ∘ N.annulusLift)
    (fun _ => N.center) isOpen_univ
    (N.chart_smooth.contMDiff.comp N.annulusLift_smooth).contMDiffOn
  apply h.mono
  intro x hx
  exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩

omit [T2Space M] [SigmaCompactSpace M] in
private theorem annulusLift_mfderiv (x : capSeamOpen) (v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :
    (mfderiv Background.ThreeModel NeckCylinderModel N.annulusLift x v :
      EuclideanSpace ℝ (Fin 2) × ℝ) =
        mfderiv Background.ThreeModel NeckCylinderModel Neck.capRadialCoordinates x.val v := by
  have hsub := mfderiv_comp_apply x
    ((contMDiff_subtype_val (I := NeckCylinderModel) (U := neckBuffer δ)
      (n := ∞)).mdifferentiableAt (x := N.annulusLift x) (by decide))
    (N.annulusLift_smooth.mdifferentiableAt (x := x) (by decide)) v
  rw [mfderiv_subtype_val_apply] at hsub
  have hrestrict := congrArg (fun D : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ) => D v)
    (mfderiv_restrict_open (I := Background.ThreeModel) (J := NeckCylinderModel)
      Neck.capRadialCoordinates capSeamOpen x)
  have heq := hsub.symm.trans hrestrict
  simpa only using! heq

omit [T2Space M] [SigmaCompactSpace M] in
private theorem annulusPoint_mfderiv (x : capSeamOpen) (v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :
    mfderiv Background.ThreeModel Background.ThreeModel N.annulusPoint x.val v =
      mfderiv NeckCylinderModel Background.ThreeModel N.chart (N.annulusLift x)
        (mfderiv Background.ThreeModel NeckCylinderModel N.annulusLift x v) := by
  have hrestrict : (fun y : capSeamOpen => N.annulusPoint y.val) =
      N.chart ∘ N.annulusLift := funext N.annulusPoint_apply
  have h := mfderiv_comp_apply x
    (N.chart_smooth.contMDiff.mdifferentiableAt (x := N.annulusLift x) (by decide))
    (N.annulusLift_smooth.mdifferentiableAt (x := x) (by decide)) v
  rw [← hrestrict, mfderiv_restrict_open] at h
  simpa only using! h

def annulusDerivativeConstant : ℝ≥0 :=
  ⟨Real.sqrt 2 * capRadialDerivativeConstant / Real.sqrt N.scale,
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) capRadialDerivativeConstant.coe_nonneg)
      (Real.sqrt_nonneg _)⟩

omit [T2Space M] [SigmaCompactSpace M] in
theorem annulusPoint_speed_le (x : capSeamOpen) (v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :
    Real.sqrt (g.inner (N.annulusPoint x.val)
      (mfderiv Background.ThreeModel Background.ThreeModel N.annulusPoint x.val v)
      (mfderiv Background.ThreeModel Background.ThreeModel N.annulusPoint x.val v)) ≤
        N.annulusDerivativeConstant * ‖v‖ := by
  let : IsManifold NeckCylinderModel ∞ (neckBuffer δ) := inferInstance
  let : IsManifold NeckCylinderModel 1 (neckBuffer δ) :=
    IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold Background.ThreeModel 1 M := IsManifold.of_le (n := ∞) (by decide)
  let V := mfderiv Background.ThreeModel NeckCylinderModel N.annulusLift x v
  let W := mfderiv Background.ThreeModel NeckCylinderModel Neck.capRadialCoordinates x.val v
  let Z := mfderiv Background.ThreeModel Background.ThreeModel N.annulusPoint x.val v
  let rδ := roundCylinderMetric.restrictOpen (neckBuffer δ)
  have hcore : N.annulusLift x ∈ neckClosedTest δ :=
    N.capRadialCoordinates_mem_closedTest x
  have herr := metricDerivNorm_lt_of_sup_lt (isCompact_neckClosedTest δ)
    (Nat.zero_le k) N.normalizedMetric rδ rδ N.closeness hcore
  have hb := (Geometry.Metric.inner_bounds_of_metricDerivNorm_le rδ N.normalizedMetric
    (N.annulusLift x) herr.le V).2
  have href : rδ.inner (N.annulusLift x) V V =
      roundCylinderMetric.inner (Neck.capRadialCoordinates x.val) W W := by
    dsimp only [rδ, V, W]
    change roundCylinderMetric.inner (Neck.capRadialCoordinates x.val)
      (mfderiv Background.ThreeModel NeckCylinderModel N.annulusLift x v)
      (mfderiv Background.ThreeModel NeckCylinderModel N.annulusLift x v) = _
    erw [N.annulusLift_mfderiv x v]
  rw [href, N.normalized_inner] at hb
  dsimp only [V, W] at hb
  erw [← N.annulusPoint_mfderiv x v, ← N.annulusPoint_apply x] at hb
  have hρ := capRadialDerivativeConstant_bound x.val
    (capSeamOpen_subset_annulus x.property) v
  have hρnn := metric_inner_self_nonneg roundCylinderMetric (Neck.capRadialCoordinates x.val) W
  dsimp only [W] at hρnn
  have hρsq := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg
    capRadialDerivativeConstant.coe_nonneg (norm_nonneg v))).mpr hρ
  rw [Real.sq_sqrt hρnn] at hρsq
  have hconstant : N.scale * (N.annulusDerivativeConstant * ‖v‖) ^ 2 =
      2 * (capRadialDerivativeConstant * ‖v‖) ^ 2 := by
    change N.scale * ((Real.sqrt 2 * (capRadialDerivativeConstant : ℝ) /
      Real.sqrt N.scale) * ‖v‖) ^ 2 = 2 * ((capRadialDerivativeConstant : ℝ) * ‖v‖) ^ 2
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt N.scale_pos.le]
    rw [← mul_assoc, mul_div_cancel₀ _ N.scale_pos.ne', mul_pow, mul_assoc]
  have hupper : g.inner (N.annulusPoint x.val) Z Z ≤
        (N.annulusDerivativeConstant * ‖v‖) ^ 2 := by
    apply (mul_le_mul_iff_right₀ N.scale_pos).mp
    rw [hconstant]
    have hδ : 1 + δ ≤ (2 : ℝ) := by linarith only [N.delta_lt_one]
    exact hb.trans ((mul_le_mul_of_nonneg_right hδ hρnn).trans
      (mul_le_mul_of_nonneg_left hρsq (by norm_num)))
  exact (Real.sqrt_le_sqrt hupper).trans_eq
    (Real.sqrt_sq (mul_nonneg N.annulusDerivativeConstant.coe_nonneg (norm_nonneg v)))

omit [T2Space M] [SigmaCompactSpace M] in
theorem annulusPoint_edist_le {x₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} (hx₀ : ‖x₀‖ = DifferentialGeometry.Geometry.Neck.standardCapL)
    {x y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} (hx : x ∈ Metric.ball x₀ Neck.capSeamWidth)
    (hy : y ∈ Metric.ball x₀ Neck.capSeamWidth) :
    riemannianEDistOf g (N.annulusPoint x) (N.annulusPoint y) ≤
      (N.annulusDerivativeConstant : ℝ≥0∞) * edist x y := by
  apply riemannian_edist_le_on_convex_source g capSeamOpen.isOpen
    (N.annulusPoint_smooth.of_le (by decide)) (capSeamBall_subset hx₀)
    (convex_ball x₀ Neck.capSeamWidth) _ hx hy
  intro p hp v
  exact N.annulusPoint_speed_le ⟨p, capSeamBall_subset hx₀ hp⟩ v

end StaticCap.NormalizedNeck
end DifferentialGeometry.Geometry.Neck
