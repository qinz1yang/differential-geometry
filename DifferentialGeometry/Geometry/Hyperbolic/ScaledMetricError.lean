module

public import DifferentialGeometry.Geometry.Hyperbolic.CkMetricError

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Curvature
open Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Hyperbolic
universe u

def scaledMetricError (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (g' : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ) (f : H.Carrier → N) (p : H.Carrier) :
    TensorField.Tensor0SSpace 2 (𝓡 3) p :=
  ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) p) ℝ).symm.toContinuousLinearMap.comp
    (c • localPullInner g' f p - H.metric.inner p)).uncurryLeft

theorem scaledMetricError_apply_vec2 (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (g' : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ) (f : H.Carrier → N) (p : H.Carrier)
    (v w : TangentSpace (𝓡 3) p) :
    scaledMetricError H g' c f p (vec2 v w) =
      c * g'.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p v) (mfderiv (𝓡 3) (𝓡 3) f p w) -
        H.metric.inner p v w := by
  rw [← localPullInner_apply (I := 𝓡 3) (J := 𝓡 3) g' f p v w]
  rfl

theorem pullback_inner_le_of_ckErr (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (g' : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ) (f : H.Carrier → N) (p : H.Carrier) {δ : ℝ}
    (h0 : Geometry.Hyperbolic.ckErr H g' c f 0 p < δ) (w : TangentSpace (𝓡 3) p) :
    c * g'.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p w) (mfderiv (𝓡 3) (𝓡 3) f p w) ≤
      (1 + δ) * H.metric.inner p w w := by
  change DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SFiberNorm H.metric p 2 (scaledMetricError H g' c f p) < δ at h0
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (I := 𝓡 3) H.metric p
  have hb := abs_apply_le_sqrt_normSq0S (I := 𝓡 3) H.metric p 2 basis hON
    (scaledMetricError H g' c f p) (vec2 w w)
  rw [scaledMetricError_apply_vec2, Fin.prod_univ_two] at hb
  simp only [vec2, Fin.isValue, ↓reduceIte, one_ne_zero] at hb
  rw [Real.mul_self_sqrt (metric_inner_self_nonneg _ _ _)] at hb
  have h1 := (abs_le.mp (hb.trans (mul_le_mul_of_nonneg_right h0.le
    (metric_inner_self_nonneg _ _ _)))).2
  linarith


theorem abs_pullbackErr_basis_le (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (g' : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ) (f : H.Carrier → N) (p : H.Carrier) {e : ℝ}
    (hq : ∀ w : TangentSpace (𝓡 3) p,
      |c * g'.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p w) (mfderiv (𝓡 3) (𝓡 3) f p w) -
          H.metric.inner p w w| ≤ e * H.metric.inner p w w)
    {ι : Type} [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace (𝓡 3) p))
    (hON : ∀ i j : ι, H.metric.inner p (b i) (b j) = if i = j then (1 : ℝ) else 0) (i j : ι) :
    |c * g'.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p (b i)) (mfderiv (𝓡 3) (𝓡 3) f p (b j)) -
        H.metric.inner p (b i) (b j)| ≤ e := by
  set L := mfderiv (𝓡 3) (𝓡 3) f p with hL
  let B : TangentSpace (𝓡 3) p → TangentSpace (𝓡 3) p → ℝ := fun v w =>
    c * g'.inner (f p) (L v) (L w) - H.metric.inner p v w
  have hBpp : ∀ u v, B (u + v) (u + v) = B u u + 2 * B u v + B v v := fun u v => by
    simp only [B, map_add, add_apply]; rw [g'.symm (f p) (L v) (L u), H.metric.symm p v u]; ring
  have hBmm : ∀ u v, B (u - v) (u - v) = B u u - 2 * B u v + B v v := fun u v => by
    simp only [B, map_sub, sub_apply]; rw [g'.symm (f p) (L v) (L u), H.metric.symm p v u]; ring
  change |B (b i) (b j)| ≤ e
  by_cases hij : i = j
  · subst hij
    have h := hq (b i)
    have gii : H.metric.inner p (b i) (b i) = 1 := by simp [hON]
    change |B (b i) (b i)| ≤ e * H.metric.inner p (b i) (b i) at h
    rw [gii, mul_one] at h
    exact h
  · have gij : H.metric.inner p (b i) (b j) = 0 := by simp [hON, hij]
    have gji : H.metric.inner p (b j) (b i) = 0 := by rw [H.metric.symm p, gij]
    have gii : H.metric.inner p (b i) (b i) = 1 := by simp [hON]
    have gjj : H.metric.inner p (b j) (b j) = 1 := by simp [hON]
    have gp : H.metric.inner p (b i + b j) (b i + b j) = 2 := by
      simp [gij, gji, gii, gjj]; norm_num
    have gm : H.metric.inner p (b i - b j) (b i - b j) = 2 := by
      simp [gij, gji, gii, gjj]; norm_num
    have h1 := hq (b i + b j)
    have h2 := hq (b i - b j)
    change |B (b i + b j) (b i + b j)| ≤ e * H.metric.inner p (b i + b j) (b i + b j) at h1
    change |B (b i - b j) (b i - b j)| ≤ e * H.metric.inner p (b i - b j) (b i - b j) at h2
    rw [gp, hBpp] at h1
    rw [gm, hBmm] at h2
    rw [abs_le] at h1 h2 ⊢
    constructor
    · linarith only [h1.1, h2.2]
    · linarith only [h1.2, h2.1]

theorem ckErr_zero_le_of_quad (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (g' : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ) (f : H.Carrier → N) (p : H.Carrier) {e : ℝ}
    (he : 0 ≤ e)
    (hq : ∀ w : TangentSpace (𝓡 3) p,
      |c * g'.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p w) (mfderiv (𝓡 3) (𝓡 3) f p w) -
          H.metric.inner p w w| ≤ e * H.metric.inner p w w) :
    Geometry.Hyperbolic.ckErr H g' c f 0 p ≤ 3 * e := by
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (I := 𝓡 3) H.metric p
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 3) p) = 3 := finrank_euclideanSpace_fin
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := 𝓡 3) H.metric p basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace (𝓡 3) p)))) := by
    intro i j
    constructor <;> simp [identityInvMetric, diagonalInvMetric, hON]
  have h := sqrt_normSq0S_le_card_of_component_bound (I := 𝓡 3) H.metric p 2 basis hinv
    (scaledMetricError H g' c f p) e he (fun slots => by
      rw [TensorField.Coordinates.component0S_apply]
      have e1 : (fun a : Fin 2 => basis (slots a)) = vec2 (basis (slots 0)) (basis (slots 1)) := by
        funext a; fin_cases a <;> rfl
      rw [e1, scaledMetricError_apply_vec2]
      exact abs_pullbackErr_basis_le H g' c f p hq basis hON _ _)
  have hcard : (Fintype.card (Fin 2 → Fin (Module.finrank ℝ (TangentSpace (𝓡 3) p))) : ℝ) = 9 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hdim]; norm_num
  rw [hcard] at h
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h9] at h
  exact h

end DifferentialGeometry.Geometry.Hyperbolic
