import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz
import DifferentialGeometry.Geometry.Metric.CurveVariation.Comparison
import DifferentialGeometry.Geometry.Metric.Variation.TimeDerivativeBounds
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.Paths

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable (H : ObservedHistory.{u}) (i : Fin H.eventCount)

structure IncomingBackwardNeckDeep_C12X {δ : ℝ} {k : ℕ}
    (neck : NormalizedNeck (H.event i).terminal.metric δ k) (r θ : ℝ)
    extends IncomingBackwardNeck H i neck r where
  one_le_depth : 1 ≤ θ
  deep_left_nonneg : 0 ≤ H.time i.succ - θ * r ^ 2
  deepChart : (j : Fin H.eventCount) → j.val ≤ i.val →
    H.time i.succ - θ * r ^ 2 < H.time j.succ →
    C(neckBuffer δ, (H.stage j.castSucc).Carrier)
  deepChart_smooth : ∀ j hj ha,
    IsSmoothEmbedding NeckCylinderModel ThreeModel ∞ (deepChart j hj ha)
  deepChart_eq : ∀ j hj ha ha', deepChart j hj ha' = stageChart j hj ha
  deep_crossing : ∀ (j : Fin H.eventCount) (hj : j.val < i.val),
    let next : Fin H.eventCount := ⟨j.val + 1, by omega⟩
    ∀ ha : H.time i.succ - θ * r ^ 2 < H.time j.succ,
    ∀ hn : H.time i.succ - θ * r ^ 2 < H.time next.succ,
    ∀ x : neckBuffer δ,
      (H.event j).RegularCrossing (deepChart j hj.le ha x)
        (deepChart next (by change j.val + 1 ≤ i.val; omega) hn x)
  deep_metric_on_slab : ∀ (j : Fin H.eventCount) hj ha, ∀ v ∈ Ico (-θ) 0,
    H.time j.castSucc ≤ H.time i.succ + r ^ 2 * v →
    H.time i.succ + r ^ 2 * v < H.time j.succ → ∀ x V W,
      (metric v).inner x V W = (r ^ 2)⁻¹ *
        ((H.event j).incoming.flow.base.metric (H.time i.succ + r ^ 2 * v)).inner
          (deepChart j hj ha x)
          (mfderiv NeckCylinderModel ThreeModel (deepChart j hj ha) x V)
          (mfderiv NeckCylinderModel ThreeModel (deepChart j hj ha) x W)
  deepJet : (b : ℕ) → (v : Icc (-θ) 0) →
    Tensor0SField (I := NeckCylinderModel) (M := neckBuffer δ) ∞ 2
  deepJet_eq : ∀ b v x,
    deepJet b v x =
      iteratedDerivWithin b (fun t =>
        (metricTensorField (metric t) x) -
          (metricTensorField ((shrinkingCylinderMetric
            ⟨min t 0, lt_of_le_of_lt (min_le_right (t : ℝ) 0)
              (show (0 : ℝ) < 1 by norm_num)⟩).restrictOpen
              (neckBuffer δ)) x)) (Icc (-θ) 0) v.1
  deep_closeness : ∃ η : ℝ, η < δ ∧ ∀ a b : ℕ, a + 2 * b ≤ k →
    ∀ v : Icc (-θ) 0, ∀ x ∈ neckClosedTest δ,
      let g := (shrinkingCylinderMetric
        ⟨v.1, lt_of_le_of_lt v.2.2 (show (0 : ℝ) < 1 by norm_num)⟩).restrictOpen
        (neckBuffer δ)
      Real.sqrt (normSq0S g x (a + 2)
        (cylinderTensorCovDeriv g (deepJet b v) a x)) ≤ η
  deep_metric_smooth : ∀ p : neckBuffer δ, ∀ t ∈ Icc (-θ) 0,
    ∃ U : Set (neckBuffer δ), IsOpen U ∧ p ∈ U ∧
      U ⊆ (trivializationAt (EuclideanSpace ℝ (Fin 2) × ℝ)
        (TangentSpace NeckCylinderModel) p).baseSet ∧
    ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧
    ∃ A : ℝ × neckBuffer δ → (EuclideanSpace ℝ (Fin 2) × ℝ) →
        (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ,
      (∀ v w, ContMDiffOn (𝓘(ℝ, ℝ).prod NeckCylinderModel) 𝓘(ℝ, ℝ) ∞
        (fun z => A z v w) (V ×ˢ U)) ∧
      ∀ s ∈ V ∩ Icc (-θ) 0, ∀ x ∈ U, ∀ v w,
        A (s, x) v w = (metric s).inner x
          ((trivializationAt (EuclideanSpace ℝ (Fin 2) × ℝ)
            (TangentSpace NeckCylinderModel) p).symmL ℝ x v)
          ((trivializationAt (EuclideanSpace ℝ (Fin 2) × ℝ)
            (TangentSpace NeckCylinderModel) p).symmL ℝ x w)

variable {H i}

def IncomingBackwardNeck.toDeepOne_C12X {δ : ℝ} {k : ℕ}
    {neck : NormalizedNeck (H.event i).terminal.metric δ k} {r : ℝ}
    (N : IncomingBackwardNeck H i neck r) : IncomingBackwardNeckDeep_C12X H i neck r 1 where
  toIncomingBackwardNeck := N
  one_le_depth := le_rfl
  deep_left_nonneg := by simpa only [one_mul] using N.left_nonneg
  deepChart j hj ha := N.stageChart j hj (by simpa only [one_mul] using ha)
  deepChart_smooth j hj ha := N.stageChart_smooth j hj _
  deepChart_eq _ _ _ _ := rfl
  deep_crossing j hj ha hn x :=
    N.crossing j hj (by simpa only [one_mul] using ha) (by simpa only [one_mul] using hn) x
  deep_metric_on_slab j hj ha v hv := N.metric_on_slab j hj _ v hv
  deepJet := N.timeDifferenceJet
  deepJet_eq := N.timeDifferenceJet_eq
  deep_closeness := N.parabolic_closeness
  deep_metric_smooth := N.metric_smooth

namespace IncomingBackwardNeckDeep_C12X

variable {δ : ℝ} {k : ℕ} {neck : NormalizedNeck (H.event i).terminal.metric δ k} {r θ : ℝ}

theorem start_le (D : IncomingBackwardNeckDeep_C12X H i neck r θ) :
    H.time i.succ - θ * r ^ 2 ≤ H.time i.succ - r ^ 2 := by
  have h1 := D.one_le_depth
  have h2 : r ^ 2 ≤ θ * r ^ 2 := le_mul_of_one_le_left (sq_nonneg r) h1
  linarith

theorem deepChart_apply (D : IncomingBackwardNeckDeep_C12X H i neck r θ) (j : Fin H.eventCount)
    (hj : j.val ≤ i.val) (ha : H.time i.succ - r ^ 2 < H.time j.succ) (x : neckBuffer δ) :
    D.deepChart j hj (lt_of_le_of_lt D.start_le ha) x = D.stageChart j hj ha x := by
  rw [D.deepChart_eq j hj ha]

end IncomingBackwardNeckDeep_C12X

theorem GeometricCutoffRecord.nominalRadius_sq_eq_inv_scalar_C12X {p : CutoffParameters}
    (R : GeometricCutoffRecord H i p) (α : (H.event i).transition.trace.tubes.Index) :
    (R.nominalRadius ⟨α⟩) ^ 2 =
      (metricScalarAt (H.event i).terminal.metric (R.neck α).center)⁻¹ := by
  exact (inv_inv _).symm.trans
    (congrArg (fun x : ℝ => x⁻¹)
      ((R.scale_eq α).symm.trans (R.neck α).scale_scalar))

theorem window_fits_of_depth_C12X {t₀ t r R θ : ℝ} (hR : 0 < R) (ht : t₀ ≤ t)
    (hθ : 1 ≤ θ * R * r ^ 2) : t₀ - θ * r ^ 2 ≤ t - R⁻¹ := by
  have hinv : R⁻¹ ≤ θ * r ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hθ (inv_pos.mpr hR).le
    have hc : R⁻¹ * (θ * R * r ^ 2) = θ * r ^ 2 := by
      field_simp
    linarith
  linarith

theorem window_fits_two_C12X {t₀ t r R : ℝ} (hR : 0 < R) (ht : t₀ ≤ t)
    (hhalf : 1 / 2 ≤ R * r ^ 2) : t₀ - 2 * r ^ 2 ≤ t - R⁻¹ :=
  window_fits_of_depth_C12X hR ht (by nlinarith)

theorem window_starts_before_of_lt_C12X {t₀ t r R : ℝ} (ht : t - t₀ < R⁻¹ - r ^ 2) :
    t - R⁻¹ < t₀ - r ^ 2 := by
  linarith

end DifferentialGeometry.RicciFlow.Surgery.Topology
