module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ExteriorDiskFlow
public import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery

public section


set_option autoImplicit false

noncomputable section
open DifferentialGeometry
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.Surgery.Topology Set Filter
open Manifold DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {Hm : FiniteVolumeHyperbolicModel.{u}} {st : ℝ} {acc : ℝ → ℝ}
  {dom : ℝ → TopologicalSpace.Opens Hm.Carrier}
  {mp : (t : ℝ) → st ≤ t → Hm.Carrier → (postStage F.observation t).Carrier}

theorem bufferedMap_localDiffeo (hD : ((∀ t (ht : st ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mp t ht) (dom t)) ∧
      (∀ t (ht : st ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : dom t => mp t ht x)) ∧
      (∀ t, st ≤ t → riemannianBallOf Hm.metric Hm.basepoint (2 * (acc t)⁻¹) ⊆ dom t) ∧
      (∀ t (ht : st ≤ t),
        let h := Hm.metric; let error := fun p : Hm.Carrier =>
          ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) p) ℝ).symm.toContinuousLinearMap.comp
            ((t⁻¹ : ℝ) • localPullInner (postMetric F.observation t) (mp t ht) p - h.inner p)).uncurryLeft;
        ∀ k : ℕ, k ≤ max K ⌈(acc t)⁻¹⌉₊ →
          ∀ p ∈ riemannianBallOf h Hm.basepoint (2 * (acc t)⁻¹),
            tensor0SFiberNorm h p (2 + k) (iteratedMetricCovariantDerivative h 2 error k p) < acc t) ∧
      (∀ t, st ≤ t → 0 < acc t) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → acc t < ε)))
    (t : ℝ) (ht : st ≤ t) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun x : dom t => mp t ht x) ∧
      Function.Injective (fun x : dom t => mp t ht x) := by
  have hemb := hD.2.1 t ht
  refine ⟨?_, hemb.isEmbedding.injective⟩
  exact isLocalDiffeomorph_of_injective_mfderiv _ hemb.contMDiff
    (fun q => injective_mfderiv_of_isImmersionAt _ _ _ q
      (hemb.isImmersion.isImmersionAt q)) rfl

theorem ambient_ball_subset_image (hD : ((∀ t (ht : st ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mp t ht) (dom t)) ∧
      (∀ t (ht : st ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : dom t => mp t ht x)) ∧
      (∀ t, st ≤ t → riemannianBallOf Hm.metric Hm.basepoint (2 * (acc t)⁻¹) ⊆ dom t) ∧
      (∀ t (ht : st ≤ t),
        let h := Hm.metric; let error := fun p : Hm.Carrier =>
          ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) p) ℝ).symm.toContinuousLinearMap.comp
            ((t⁻¹ : ℝ) • localPullInner (postMetric F.observation t) (mp t ht) p - h.inner p)).uncurryLeft;
        ∀ k : ℕ, k ≤ max K ⌈(acc t)⁻¹⌉₊ →
          ∀ p ∈ riemannianBallOf h Hm.basepoint (2 * (acc t)⁻¹),
            tensor0SFiberNorm h p (2 + k) (iteratedMetricCovariantDerivative h 2 error k p) < acc t) ∧
      (∀ t, st ≤ t → 0 < acc t) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → acc t < ε)))
    (t : ℝ) (ht : st ≤ t)
    (gb : SmoothRiemannianMetric (𝓡 3) (postStage F.observation t).Carrier)
    (y : (Hm).Carrier) (hy : y ∈ dom t) {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hsource : riemannianClosedBallOf (Hm).metric y R ⊆ (dom t : Set _))
    (hlower : ∀ x ∈ riemannianClosedBallOf (Hm).metric y R,
      ∀ v : TangentSpace (𝓡 3) x, (Hm).metric.inner x v v ≤
        L ^ 2 * gb.inner (mp t ht x) (mfderiv (𝓡 3) (𝓡 3) (mp t ht) x v)
          (mfderiv (𝓡 3) (𝓡 3) (mp t ht) x v)) :
    riemannianBallOf gb (mp t ht y) (R / L) ⊆
      mp t ht '' riemannianClosedBallOf (Hm).metric y R := by
  obtain ⟨hf, hinj⟩ := bufferedMap_localDiffeo hD t ht
  have hcap := DifferentialGeometry.Geometry.Comparison.ball_subset_image_of_metric_lower_on_opens gb (Hm).metric (dom t)
    (fun x : dom t => mp t ht x) hf hinj ⟨y, hy⟩ hR hL
    ((Hm).complete.closedEBall_isCompact y R) hsource (fun x hx v => by
      have hmd : MDifferentiableAt (𝓡 3) (𝓡 3) (mp t ht) x.val :=
        ((hD.1 t ht).mdifferentiableOn (by simp) x.val x.2).mdifferentiableAt
          ((dom t).isOpen.mem_nhds x.2)
      have hcomp : mfderiv (𝓡 3) (𝓡 3) (fun x : dom t => mp t ht x) x =
          (mfderiv (𝓡 3) (𝓡 3) (mp t ht) x.val).comp
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : dom t → _) x) :=
        mfderiv_comp x hmd (hasMFDerivAt_subtype_val (I := 𝓡 3) (dom t) x).mdifferentiableAt
      rw [hcomp]
      simp only [ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply]
      exact hlower x.val hx v)
  intro z hz
  obtain ⟨x, hx, rfl⟩ := hcap hz
  exact ⟨x.val, hx, rfl⟩

theorem bufferedMap_metric_abs_le (hst : 0 < st) (hD : ((∀ t (ht : st ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mp t ht) (dom t)) ∧
      (∀ t (ht : st ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : dom t => mp t ht x)) ∧
      (∀ t, st ≤ t → riemannianBallOf Hm.metric Hm.basepoint (2 * (acc t)⁻¹) ⊆ dom t) ∧
      (∀ t (ht : st ≤ t),
        let h := Hm.metric; let error := fun p : Hm.Carrier =>
          ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) p) ℝ).symm.toContinuousLinearMap.comp
            ((t⁻¹ : ℝ) • localPullInner (postMetric F.observation t) (mp t ht) p - h.inner p)).uncurryLeft;
        ∀ k : ℕ, k ≤ max K ⌈(acc t)⁻¹⌉₊ →
          ∀ p ∈ riemannianBallOf h Hm.basepoint (2 * (acc t)⁻¹),
            tensor0SFiberNorm h p (2 + k) (iteratedMetricCovariantDerivative h 2 error k p) < acc t) ∧
      (∀ t, st ≤ t → 0 < acc t) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → acc t < ε)))
    (t : ℝ) (ht : st ≤ t) (p : (Hm).Carrier)
    (hp : p ∈ riemannianBallOf (Hm).metric (Hm).basepoint
      (2 * (acc t)⁻¹))
    (v : TangentSpace (𝓡 3) p) :
    |(scaleMetric t⁻¹ (inv_pos.mpr (hst.trans_le ht)) (postMetric F.observation t)).inner
        (mp t ht p) (mfderiv (𝓡 3) (𝓡 3) (mp t ht) p v)
        (mfderiv (𝓡 3) (𝓡 3) (mp t ht) p v) - (Hm).metric.inner p v v| ≤
      acc t * (Hm).metric.inner p v v := by
  rw [scaleMetric_inner, ← localPullInner_apply]
  have herr := hD.2.2.2.1 t ht 0 (Nat.zero_le _) p hp
  generalize hE : (fun q : Hm.Carrier =>
      (((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) q) ℝ).symm.toContinuousLinearMap.comp
        ((t⁻¹ : ℝ) • localPullInner (postMetric F.observation t) (mp t ht) q -
          (Hm).metric.inner q)).uncurryLeft : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 (𝓡 3) q)) = error at herr
  let E : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 (𝓡 3) p := error p
  have hbound := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.abs_apply_le_sqrt_normSq_mul_prod (Hm).metric p 2 E (fun _ => v)
  have heval : E (fun _ => v) =
      t⁻¹ * localPullInner (postMetric F.observation t) (mp t ht) p v v -
        (Hm).metric.inner p v v := by
    dsimp only [E]
    rw [← hE]
    refine (ContinuousLinearMap.uncurryLeft_apply _ _).trans ?_
    simp [smul_eq_mul,
      continuousMultilinearCurryFin1_symm_apply, Fin.tail]
  have hprod : (∏ _a : Fin 2, Real.sqrt ((Hm).metric.inner p v v)) =
      (Hm).metric.inner p v v := by
    rw [Fin.prod_univ_two, Real.mul_self_sqrt (metric_inner_self_nonneg _ _ _)]
  rw [heval, hprod] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right herr.le (metric_inner_self_nonneg _ _ _))

theorem bufferedMap_metric_lower (hst : 0 < st) (hD : ((∀ t (ht : st ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mp t ht) (dom t)) ∧
      (∀ t (ht : st ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : dom t => mp t ht x)) ∧
      (∀ t, st ≤ t → riemannianBallOf Hm.metric Hm.basepoint (2 * (acc t)⁻¹) ⊆ dom t) ∧
      (∀ t (ht : st ≤ t),
        let h := Hm.metric; let error := fun p : Hm.Carrier =>
          ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) p) ℝ).symm.toContinuousLinearMap.comp
            ((t⁻¹ : ℝ) • localPullInner (postMetric F.observation t) (mp t ht) p - h.inner p)).uncurryLeft;
        ∀ k : ℕ, k ≤ max K ⌈(acc t)⁻¹⌉₊ →
          ∀ p ∈ riemannianBallOf h Hm.basepoint (2 * (acc t)⁻¹),
            tensor0SFiberNorm h p (2 + k) (iteratedMetricCovariantDerivative h 2 error k p) < acc t) ∧
      (∀ t, st ≤ t → 0 < acc t) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → acc t < ε)))
    (t : ℝ) (ht : st ≤ t) (p : (Hm).Carrier)
    (hp : p ∈ riemannianBallOf (Hm).metric (Hm).basepoint
      (2 * (acc t)⁻¹))
    (v : TangentSpace (𝓡 3) p) :
    (1 - acc t) * (Hm).metric.inner p v v ≤
      (scaleMetric t⁻¹ (inv_pos.mpr (hst.trans_le ht)) (postMetric F.observation t)).inner
        (mp t ht p) (mfderiv (𝓡 3) (𝓡 3) (mp t ht) p v)
        (mfderiv (𝓡 3) (𝓡 3) (mp t ht) p v) := by
  have h := (abs_le.mp (bufferedMap_metric_abs_le hst hD t ht p hp v)).1
  linarith only [h]

theorem bufferedMap_metric_upper (hst : 0 < st) (hD : ((∀ t (ht : st ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mp t ht) (dom t)) ∧
      (∀ t (ht : st ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : dom t => mp t ht x)) ∧
      (∀ t, st ≤ t → riemannianBallOf Hm.metric Hm.basepoint (2 * (acc t)⁻¹) ⊆ dom t) ∧
      (∀ t (ht : st ≤ t),
        let h := Hm.metric; let error := fun p : Hm.Carrier =>
          ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) p) ℝ).symm.toContinuousLinearMap.comp
            ((t⁻¹ : ℝ) • localPullInner (postMetric F.observation t) (mp t ht) p - h.inner p)).uncurryLeft;
        ∀ k : ℕ, k ≤ max K ⌈(acc t)⁻¹⌉₊ →
          ∀ p ∈ riemannianBallOf h Hm.basepoint (2 * (acc t)⁻¹),
            tensor0SFiberNorm h p (2 + k) (iteratedMetricCovariantDerivative h 2 error k p) < acc t) ∧
      (∀ t, st ≤ t → 0 < acc t) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → acc t < ε)))
    (t : ℝ) (ht : st ≤ t) (p : (Hm).Carrier)
    (hp : p ∈ riemannianBallOf (Hm).metric (Hm).basepoint
      (2 * (acc t)⁻¹))
    (v : TangentSpace (𝓡 3) p) :
    (scaleMetric t⁻¹ (inv_pos.mpr (hst.trans_le ht)) (postMetric F.observation t)).inner
        (mp t ht p) (mfderiv (𝓡 3) (𝓡 3) (mp t ht) p v)
        (mfderiv (𝓡 3) (𝓡 3) (mp t ht) p v) ≤
      (1 + acc t) * (Hm).metric.inner p v v := by
  have h := (abs_le.mp (bufferedMap_metric_abs_le hst hD t ht p hp v)).2
  linarith only [h]

theorem closedBall_subset_buffer (hD : ((∀ t (ht : st ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mp t ht) (dom t)) ∧
      (∀ t (ht : st ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : dom t => mp t ht x)) ∧
      (∀ t, st ≤ t → riemannianBallOf Hm.metric Hm.basepoint (2 * (acc t)⁻¹) ⊆ dom t) ∧
      (∀ t (ht : st ≤ t),
        let h := Hm.metric; let error := fun p : Hm.Carrier =>
          ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) p) ℝ).symm.toContinuousLinearMap.comp
            ((t⁻¹ : ℝ) • localPullInner (postMetric F.observation t) (mp t ht) p - h.inner p)).uncurryLeft;
        ∀ k : ℕ, k ≤ max K ⌈(acc t)⁻¹⌉₊ →
          ∀ p ∈ riemannianBallOf h Hm.basepoint (2 * (acc t)⁻¹),
            tensor0SFiberNorm h p (2 + k) (iteratedMetricCovariantDerivative h 2 error k p) < acc t) ∧
      (∀ t, st ≤ t → 0 < acc t) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → acc t < ε)))
    (t : ℝ) (ht : st ≤ t) (y : (Hm).Carrier)
    (hy : y ∈ riemannianBallOf (Hm).metric (Hm).basepoint (acc t)⁻¹)
    {R : ℝ} (hRn : R ≤ (acc t)⁻¹) :
    riemannianClosedBallOf (Hm).metric y R ⊆
      riemannianBallOf (Hm).metric (Hm).basepoint (2 * (acc t)⁻¹) := by
  intro x hx
  have hnpos : 0 < (acc t)⁻¹ := inv_pos.mpr (hD.2.2.2.2.1 t ht)
  have h1 : riemannianEDistOf (Hm).metric (Hm).basepoint y <
      ENNReal.ofReal (acc t)⁻¹ := hy
  have h2 : riemannianEDistOf (Hm).metric y x ≤ ENNReal.ofReal R := hx
  have h3 := (riemannianEDistOf_triangle (Hm).metric (Hm).basepoint y x).trans_lt
    (ENNReal.add_lt_add_of_lt_of_le (h2.trans_lt ENNReal.ofReal_lt_top).ne h1 (h2.trans (ENNReal.ofReal_le_ofReal hRn)))
  rw [← ENNReal.ofReal_add hnpos.le hnpos.le] at h3
  have : (acc t)⁻¹ + (acc t)⁻¹ = 2 * (acc t)⁻¹ := by ring
  rwa [this] at h3

theorem bufferedMap_ball_subset_image (hst : 0 < st) (hD : ((∀ t (ht : st ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mp t ht) (dom t)) ∧
      (∀ t (ht : st ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : dom t => mp t ht x)) ∧
      (∀ t, st ≤ t → riemannianBallOf Hm.metric Hm.basepoint (2 * (acc t)⁻¹) ⊆ dom t) ∧
      (∀ t (ht : st ≤ t),
        let h := Hm.metric; let error := fun p : Hm.Carrier =>
          ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) p) ℝ).symm.toContinuousLinearMap.comp
            ((t⁻¹ : ℝ) • localPullInner (postMetric F.observation t) (mp t ht) p - h.inner p)).uncurryLeft;
        ∀ k : ℕ, k ≤ max K ⌈(acc t)⁻¹⌉₊ →
          ∀ p ∈ riemannianBallOf h Hm.basepoint (2 * (acc t)⁻¹),
            tensor0SFiberNorm h p (2 + k) (iteratedMetricCovariantDerivative h 2 error k p) < acc t) ∧
      (∀ t, st ≤ t → 0 < acc t) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → acc t < ε)))
    (t : ℝ) (ht : st ≤ t) (y : (Hm).Carrier)
    (hy : y ∈ riemannianBallOf (Hm).metric (Hm).basepoint (acc t)⁻¹)
    {R : ℝ} (hR : 0 < R) (hRn : R ≤ (acc t)⁻¹) (hδ : acc t < 1) :
    riemannianBallOf
        (scaleMetric t⁻¹ (inv_pos.mpr (hst.trans_le ht)) (postMetric F.observation t))
        (mp t ht y) (R * Real.sqrt (1 - acc t)) ⊆
      mp t ht '' riemannianClosedBallOf (Hm).metric y R := by
  have hsub := closedBall_subset_buffer hD t ht y hy hRn
  have hpos : 0 < 1 - acc t := sub_pos.mpr hδ
  have hsq : 0 < Real.sqrt (1 - acc t) := Real.sqrt_pos.mpr hpos
  have hnpos : 0 < (acc t)⁻¹ := inv_pos.mpr (hD.2.2.2.2.1 t ht)
  have hy2 : y ∈ riemannianBallOf (Hm).metric (Hm).basepoint
      (2 * (acc t)⁻¹) := by
    refine riemannianBallOf_mono _ _ ?_ hy
    linarith only [hnpos]
  have hcap := ambient_ball_subset_image hD t ht
    (scaleMetric t⁻¹ (inv_pos.mpr (hst.trans_le ht)) (postMetric F.observation t)) y
    (hD.2.2.1 t ht hy2) hR (inv_pos.mpr hsq : 0 < (Real.sqrt (1 - acc t))⁻¹)
    (fun x hx => hD.2.2.1 t ht (hsub hx))
    (fun x hx v => by
      have hlow := bufferedMap_metric_lower hst hD t ht x (hsub hx) v
      have hnn := metric_inner_self_nonneg (Hm).metric x v
      have hL : ((Real.sqrt (1 - acc t))⁻¹) ^ 2 = (1 - acc t)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt hpos.le]
      rw [hL]
      rw [inv_mul_eq_div, le_div_iff₀ hpos]
      linarith only [hlow])
  have hRL : R / (Real.sqrt (1 - acc t))⁻¹ = R * Real.sqrt (1 - acc t) := by
    rw [div_inv_eq_mul]
  rwa [hRL] at hcap

theorem bufferedMap_image_volume_le (hst : 0 < st) (hD : ((∀ t (ht : st ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mp t ht) (dom t)) ∧
      (∀ t (ht : st ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : dom t => mp t ht x)) ∧
      (∀ t, st ≤ t → riemannianBallOf Hm.metric Hm.basepoint (2 * (acc t)⁻¹) ⊆ dom t) ∧
      (∀ t (ht : st ≤ t),
        let h := Hm.metric; let error := fun p : Hm.Carrier =>
          ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) p) ℝ).symm.toContinuousLinearMap.comp
            ((t⁻¹ : ℝ) • localPullInner (postMetric F.observation t) (mp t ht) p - h.inner p)).uncurryLeft;
        ∀ k : ℕ, k ≤ max K ⌈(acc t)⁻¹⌉₊ →
          ∀ p ∈ riemannianBallOf h Hm.basepoint (2 * (acc t)⁻¹),
            tensor0SFiberNorm h p (2 + k) (iteratedMetricCovariantDerivative h 2 error k p) < acc t) ∧
      (∀ t, st ≤ t → 0 < acc t) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → acc t < ε)))
    (t : ℝ) (ht : st ≤ t) (y : (Hm).Carrier)
    (hy : y ∈ riemannianBallOf (Hm).metric (Hm).basepoint (acc t)⁻¹)
    {R : ℝ} (hRn : R ≤ (acc t)⁻¹) (hδ : acc t ≤ 1 / 4) :
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) (postStage F.observation t).Carrier
        (scaleMetric t⁻¹ (inv_pos.mpr (hst.trans_le ht)) (postMetric F.observation t))
        (mp t ht '' riemannianClosedBallOf (Hm).metric y R) ≤
      ENNReal.ofReal 2 *
        DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) (Hm).Carrier
          (Hm).metric (riemannianClosedBallOf (Hm).metric y R) := by
  classical
  let U : Set (Hm).Carrier :=
    riemannianBallOf (Hm).metric (Hm).basepoint (2 * (acc t)⁻¹)
  have hU : IsOpen U := by
    dsimp only [U]
    exact Geometry.Metric.isOpen_riemannianBallOf (Hm).metric (Hm).basepoint (2 * (acc t)⁻¹)
  have hsub : riemannianClosedBallOf (Hm).metric y R ⊆ U := by
    dsimp only [U]
    exact closedBall_subset_buffer hD t ht y hy hRn
  have hAU : U ⊆ (dom t : Set _) := by
    dsimp only [U]
    exact hD.2.2.1 t ht
  obtain ⟨hf, hinj⟩ := bufferedMap_localDiffeo hD t ht
  have hloc : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (mp t ht) U := by
    intro z
    have hz : (z : (Hm).Carrier) ∈ dom t := hAU z.2
    exact DifferentialGeometry.isLocalDiffeomorphAt_of_comp
      (f := (Subtype.val : dom t → (Hm).Carrier)) (g := mp t ht)
      (x := ⟨z, hz⟩) (hf ⟨z, hz⟩)
      ((DifferentialGeometry.isLocalDiffeomorph_subtype_val (dom t)) ⟨z, hz⟩)
  have hinjU : InjOn (mp t ht) U := by
    intro x hx y hy hxy
    have hx' : x ∈ dom t := hAU hx
    have hy' : y ∈ dom t := hAU hy
    have heq : (⟨x, hx'⟩ : dom t) = ⟨y, hy'⟩ := by
      exact hinj hxy
    exact congrArg Subtype.val heq
  obtain ⟨Φ, hΦsrc, _, hΦfun⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_of_injOn
      (f := mp t ht) (S := U) hU hloc hinjU
  have hK : IsCompact (riemannianClosedBallOf (Hm).metric y R) :=
    (Hm).complete.closedEBall_isCompact y R
  have hpos : 0 < 1 - acc t := by linarith only [hδ]
  have hs :=
    Geometry.Neck.riemannianVolumeMeasure_image_sandwich
      (k := (Hm).metric)
      (g := scaleMetric t⁻¹ (inv_pos.mpr (hst.trans_le ht)) (postMetric F.observation t))
      Φ hU (by rw [hΦsrc]) hK hsub
      (inv_pos.mpr hpos) (by norm_num : (0 : ℝ) < 5 / 4)
      (fun z hz v => by
        rw [hΦfun]
        rw [le_inv_mul_iff₀ hpos]
        exact bufferedMap_metric_lower hst hD t ht z (by simpa only [U] using hz) v)
      (fun z hz v => by
        rw [hΦfun]
        have hup := bufferedMap_metric_upper hst hD t ht z (by simpa only [U] using hz) v
        have hnn := metric_inner_self_nonneg (Hm).metric z v
        have hδ' : 1 + acc t ≤ 5 / 4 := by linarith only [hδ]
        exact hup.trans (mul_le_mul_of_nonneg_right hδ' hnn))
  rw [hΦfun] at hs
  refine hs.2.trans (mul_le_mul' ?_ le_rfl)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  rw [hdim]
  norm_num

theorem bufferedMap_ballVolume_le (hst : 0 < st) (hD : ((∀ t (ht : st ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mp t ht) (dom t)) ∧
      (∀ t (ht : st ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : dom t => mp t ht x)) ∧
      (∀ t, st ≤ t → riemannianBallOf Hm.metric Hm.basepoint (2 * (acc t)⁻¹) ⊆ dom t) ∧
      (∀ t (ht : st ≤ t),
        let h := Hm.metric; let error := fun p : Hm.Carrier =>
          ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) p) ℝ).symm.toContinuousLinearMap.comp
            ((t⁻¹ : ℝ) • localPullInner (postMetric F.observation t) (mp t ht) p - h.inner p)).uncurryLeft;
        ∀ k : ℕ, k ≤ max K ⌈(acc t)⁻¹⌉₊ →
          ∀ p ∈ riemannianBallOf h Hm.basepoint (2 * (acc t)⁻¹),
            tensor0SFiberNorm h p (2 + k) (iteratedMetricCovariantDerivative h 2 error k p) < acc t) ∧
      (∀ t, st ≤ t → 0 < acc t) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → acc t < ε)))
    (t : ℝ) (ht : st ≤ t) (y : (Hm).Carrier)
    (hy : y ∈ riemannianBallOf (Hm).metric (Hm).basepoint (acc t)⁻¹)
    (hδ : acc t ≤ 1 / 4) {r : ℝ} (hr : 0 < r) (hr8 : r ^ 2 ≤ 8) :
    DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹ (inv_pos.mpr (hst.trans_le ht)) (postMetric F.observation t))
        (mp t ht y) r ≤ ENNReal.ofReal 2 * DifferentialGeometry.Geometry.Measure.ballVolume (Hm).metric y 4 := by
  have hδpos := hD.2.2.2.2.1 t ht
  have hpos : 0 < 1 - acc t := by linarith only [hδ]
  have hsq : 0 < Real.sqrt (1 - acc t) := Real.sqrt_pos.mpr hpos
  have hn4 : 4 ≤ (acc t)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδpos]
    norm_num
    exact hδ
  set R : ℝ := r / Real.sqrt (1 - acc t) with hR
  have hRr : R * Real.sqrt (1 - acc t) = r := by
    exact div_mul_cancel₀ r hsq.ne'
  have hRpos : 0 < R := div_pos hr hsq
  have hR2 : R ^ 2 * (1 - acc t) = r ^ 2 := by
    rw [← hRr, mul_pow, Real.sq_sqrt hpos.le]
  have hR4 : R < 4 := by
    rw [hR, div_lt_iff₀ hsq]
    nlinarith only [hr8, hδ, Real.sq_sqrt hpos.le, hsq]
  have hcap := bufferedMap_ball_subset_image hst hD t ht y hy hRpos (hR4.le.trans hn4)
    (by linarith only [hδ])
  rw [hRr] at hcap
  have hvol := bufferedMap_image_volume_le hst hD t ht y hy (hR4.le.trans hn4) hδ
  have hclosed : riemannianClosedBallOf (Hm).metric y R ⊆
      riemannianBallOf (Hm).metric y 4 := by
    intro x hx
    exact lt_of_le_of_lt hx ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hR4)
  unfold DifferentialGeometry.Geometry.Measure.ballVolume
  calc _ ≤ _ := MeasureTheory.measure_mono hcap
    _ ≤ _ := hvol
    _ ≤ _ := mul_le_mul' le_rfl (MeasureTheory.measure_mono hclosed)

end DifferentialGeometry.RicciFlow.LongTime
