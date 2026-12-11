module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Volume
public import DifferentialGeometry.Geometry.Metric.FlatTorus.Net
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.AreaFormula
public import DifferentialGeometry.Geometry.Measure.RiemannianBallVolume

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function _root_.Metric MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Geometry.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.FlatTorus

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

private def torusPeriods (Λ : LatticePeriods) : TorusPeriods where
  L := Λ.L
  pos := Λ.pos
  X := Tor Λ
  metric := torusMetricSpace Λ
  π := torPi Λ
  surj := torPi_surjective Λ
  period := by
    intro x n
    exact (torPi_eq_iff.mpr ⟨TorusGroup.ofInts Λ n, rfl⟩).symm
  fiber := by
    intro x y
    rw [torPi_eq_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n.toInts, hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨TorusGroup.ofInts Λ n, hn⟩
  dist_le := by
    intro x y
    simpa only [TorusPeriods.dist] using dist_torPi_le Λ x y
  dist_ge := by
    intro x y r _ h
    refine le_dist_of_ofReal_le Λ _ _ r (le_edist_torPi Λ x y r ?_)
    intro n
    exact h n.toInts

private theorem exists_lift_of_dist_lt' (Λ : LatticePeriods) (x : E3) (q : Tor Λ) {r : ℝ}
    (h : dist (torPi Λ x) q < r) : ∃ y, torPi Λ y = q ∧ ‖x - y‖ < r := by
  have h' : (torusPeriods Λ).dist ((torusPeriods Λ).π x) q < r := by
    dsimp only [torusPeriods, TorusPeriods.dist]
    exact h
  obtain ⟨y, hy, hyr⟩ := TorusPeriods.exists_lift_of_dist_lt (T := torusPeriods Λ) h'
  exact ⟨y, by simpa only [torusPeriods] using hy, hyr⟩

theorem ballVolume_torMetric_ge (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (x : E3) {r t : ℝ} (hr : 0 < r)
    (ht : 0 < t) (htr : t ≤ r) (h0 : 9 / 10 * r < Λ.L 0) (h1 : 9 / 10 * r < Λ.L 1)
    (h2 : 9 / 10 * t < Λ.L 2) :
    729 / 1000 * t * r ^ 2 ≤
      (ballVolume (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torPi Λ x) r).toReal := by
  have hs0 : (0 : ℝ) ≤ 9 / 10 * r := by positivity
  have hs2 : (0 : ℝ) ≤ 9 / 10 * t := by positivity
  have hb := ballVolume_torMetric_ge_box Λ x ![9 / 10 * r, 9 / 10 * r, 9 / 10 * t]
    (fun i => by fin_cases i; exacts [hs0, hs0, hs2])
    (fun i => by fin_cases i; exacts [h0, h1, h2]) hr (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      nlinarith)
  have hfin : IsFiniteMeasure (riemannianVolumeMeasure 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor Λ) (DifferentialGeometry.FlatTorus.torMetric Λ)) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := 𝓘(ℝ, E3)) (M := DifferentialGeometry.FlatTorus.Tor Λ) (DifferentialGeometry.FlatTorus.torMetric Λ)
  have hne : ballVolume (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torPi Λ x) r ≠ ⊤ := by
    change (riemannianVolumeMeasure 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor Λ) (DifferentialGeometry.FlatTorus.torMetric Λ))
      (riemannianBallOf (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torPi Λ x) r) ≠ ⊤
    exact @measure_ne_top (DifferentialGeometry.FlatTorus.Tor Λ) _ (riemannianVolumeMeasure 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor Λ) (DifferentialGeometry.FlatTorus.torMetric Λ)) hfin _
  have := ENNReal.toReal_mono hne hb
  rw [ENNReal.toReal_ofReal (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; positivity)] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at this
  nlinarith

section Slab

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

theorem ballVolume_torMetric_toReal_le_slab (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (p : DifferentialGeometry.FlatTorus.Tor Λ)
    {r : ℝ} (hr : 0 < r) :
    (ballVolume (DifferentialGeometry.FlatTorus.torMetric Λ) p r).toReal ≤ 4 * r ^ 2 * Λ.L 2 := by
  obtain ⟨x, rfl⟩ := DifferentialGeometry.FlatTorus.torPi_surjective Λ p
  have hf := Λ.pos 2
  let s : Fin 3 → ℝ := ![2 * r, 2 * r, Λ.L 2]
  have hsub : riemannianBallOf (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torPi Λ x) r ⊆
      DifferentialGeometry.FlatTorus.torPi Λ '' torBox x s := by
    intro q hq
    have hq' : riemannianEDistOf (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torPi Λ x) q <
        ENNReal.ofReal r := hq
    rw [DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist Λ] at hq'
    have hd : dist (DifferentialGeometry.FlatTorus.torPi Λ x) q < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp hq'
    obtain ⟨y, rfl, hy⟩ := exists_lift_of_dist_lt' Λ x q hd
    let k : ℤ := ⌊(y 2 - x 2) / Λ.L 2 + 1 / 2⌋
    let n : DifferentialGeometry.FlatTorus.TorusGroup Λ := DifferentialGeometry.FlatTorus.TorusGroup.ofInts Λ ![0, 0, -k]
    refine ⟨y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n, ?_, (DifferentialGeometry.FlatTorus.torPi_eq_iff.mpr ⟨n, rfl⟩).symm⟩
    have hcoord : ∀ i, |y i - x i| ≤ ‖x - y‖ := fun i => by
      have h := PiLp.norm_apply_le (x - y) i
      rw [Real.norm_eq_abs, PiLp.sub_apply, abs_sub_comm] at h
      exact h
    have h1 := Int.floor_le ((y 2 - x 2) / Λ.L 2 + 1 / 2)
    have h2 := Int.lt_floor_add_one ((y 2 - x 2) / Λ.L 2 + 1 / 2)
    have e2 : (y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n) 2 = y 2 - (k : ℝ) * Λ.L 2 := by
      simp [DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec_apply, n, DifferentialGeometry.FlatTorus.toInts_ofInts]
      ring
    have e0 : (y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n) 0 = y 0 := by
      simp [DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec_apply, n, DifferentialGeometry.FlatTorus.toInts_ofInts]
    have e1 : (y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n) 1 = y 1 := by
      simp [DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec_apply, n, DifferentialGeometry.FlatTorus.toInts_ofInts]
    have hs0 : s 0 = 2 * r := rfl
    have hs1 : s 1 = 2 * r := rfl
    have hs2 : s 2 = Λ.L 2 := rfl
    have ha : (y 2 - x 2) / Λ.L 2 * Λ.L 2 = y 2 - x 2 := div_mul_cancel₀ _ hf.ne'
    have h1' := mul_le_mul_of_nonneg_right h1 hf.le
    have h2' := mul_lt_mul_of_pos_right h2 hf
    intro i
    fin_cases i
    · have := abs_le.mp ((hcoord 0).trans hy.le)
      change x 0 - s 0 / 2 ≤ (y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n) 0 ∧
        (y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n) 0 ≤ x 0 + s 0 / 2
      rw [e0, hs0]
      constructor <;> linarith only [this.1, this.2]
    · have := abs_le.mp ((hcoord 1).trans hy.le)
      change x 1 - s 1 / 2 ≤ (y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n) 1 ∧
        (y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n) 1 ≤ x 1 + s 1 / 2
      rw [e1, hs1]
      constructor <;> linarith only [this.1, this.2]
    · change x 2 - s 2 / 2 ≤ (y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n) 2 ∧
        (y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n) 2 ≤ x 2 + s 2 / 2
      rw [e2, hs2]
      constructor <;> nlinarith only [h1', h2', ha]
  have hle : ballVolume (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torPi Λ x) r ≤
      ENNReal.ofReal (2 * r) * ENNReal.ofReal (2 * r) * ENNReal.ofReal (Λ.L 2) :=
    (measure_mono hsub).trans ((torVolume_image_le Λ (isCompact_torBox x s)).trans
      (le_of_eq (volume_box x s)))
  have h3 := ENNReal.toReal_mono (by finiteness) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hf.le, show 2 * r * (2 * r) * Λ.L 2 = 4 * r ^ 2 * Λ.L 2 by ring]
    at h3


end Slab

end DifferentialGeometry.FlatTorus
