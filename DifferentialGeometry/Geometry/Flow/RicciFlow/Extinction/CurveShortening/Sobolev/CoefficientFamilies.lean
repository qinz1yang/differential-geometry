module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Sobolev.ParameterSolutions
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Sobolev.Regularity
import all DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.AddCircleShiftedCoefficients
import all DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.CoefficientFamilies
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Sobolev.InitialState
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Sobolev.ParameterSolutions
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Sobolev.ReferenceSolutions
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Sobolev.Regularity

@[expose] public section

open DifferentialGeometry.Analysis.Parabolic (reference_exists_h2_coefficients_timeShift reference_h2_coefficients_eval_timeShift_ae reference_selected_h2_coefficients_tendsto_timeShift reference_seed_state_projection reference_high_coefficients_eval_timeShift_ae reference_h2_time_first_jet_ae reference_shifted_successor_timeFirstJet reference_exists_successor_coefficients_timeShift reference_scalarHsTimeFirstJet_projection reference_exists_h2_coefficients_of_timeFirstJet reference_selected_coefficients_tendsto_timeShift reference_shifted_timeFirstJet_h2 reference_exists_successor_coefficients_of_timeFirstJet reference_shifted_coefficients_continuousOn circleFirstJet circle_firstJetHs_normalized)

open DifferentialGeometry.Analysis.Parabolic.QuasiLinear (CircleHsPi circleHsPiInclusion)
open DifferentialGeometry.Analysis.Parabolic (extendClosedBall circleHsPiCongr circleHsPiCongr_apply)
open DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion (ScalarVectorTimeCoefficients)
open DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion.ScalarVectorTimeCoefficients (radius radius_pos diffusion reaction)
open DifferentialGeometry.Analysis.Parabolic (referenceCircleCoefficientFacts reference_jet_add_correction_eq)
open DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion (reference_coefficients_eq_at_translated_state fixedAmbientSobolev continuous_fixedAmbientSobolev)
open DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion (circle_firstJetHs_eq_of_projection scalarVectorTimeCoefficients_successor_order)
open DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion (referenceCircleSymmetricCoefficientFacts)

noncomputable section

open Set Filter
open scoped Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem reference_firstJet_exists_compact_range
    {X : Type*} {n : ℕ} {l : Filter X}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (T : ℝ)
    (fcenter : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    (P : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2) →L[ℝ]
      CircleHsPi g₀ (Fin n ⊕ Fin n) 1)
    (J : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) →L[ℝ]
      CircleHsPi g₀ (Fin n ⊕ Fin n) 1)
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    {S : Set (Option (Fin n ⊕ Fin n) → ℝ)} (hS : IsOpen S)
    {δ ρ : ℝ} (hTρ : T ≤ ρ)
    (alpha : Metric.closedBall fcenter δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g₀ 0 0 1)
    (reaction : Metric.closedBall fcenter δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g₀ (Fin n) 1)
    (hcoeff : referenceCircleCoefficientFacts g₀ fcenter P J F G S δ ρ alpha reaction)
    (f : X → Metric.closedBall fcenter δ) (f₀ : Metric.closedBall fcenter δ)
    (w : X → ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1))
    (w₀ : ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1))
    (hf : Tendsto (fun x => (f x).val) l (𝓝 f₀.val))
    (hw₀ : ContinuousOn w₀ (Icc 0 T))
    (hw : TendstoUniformlyOn w w₀ l (Icc 0 T))
    (hbound : ∀ t ∈ Icc 0 T, ‖w₀ t‖ ≤ ρ) :
    let q := fun x t => scalarH1PiToContinuous g₀
      (scalarH1TimeCoordinate g₀ (t, P (f x).val + J (w x t)))
    let q₀ := fun t => scalarH1PiToContinuous g₀
      (scalarH1TimeCoordinate g₀ (t, P f₀.val + J (w₀ t)))
    ∃ K : Set (Option (Fin n ⊕ Fin n) → ℝ), IsCompact K ∧ K ⊆ S ∧
      (∀ t ∈ Icc 0 T, range (q₀ t) ⊆ K) ∧
      ∀ᶠ x in l, ∀ t ∈ Icc 0 T, range (q x t) ⊆ K := by
  intro q q₀
  obtain ⟨hq₀, hq⟩ := reference_firstJet_tendstoUniformlyOn g₀ T P J
    (fun x => (f x).val) f₀.val w w₀ hf hw₀ hw
  have hmap : ∀ t ∈ Icc 0 T, ∀ z, q₀ t z ∈ S := by
    intro t ht z
    exact hcoeff.1 f₀ t ⟨ht.1, ht.2.trans hTρ⟩ (w₀ t) (hbound t ht)
      (mem_range_self z)
  obtain ⟨K, hK, hKS, hlim, hevent⟩ :=
    hq.exists_isCompact_eventually_forall_eval_mem isCompact_Icc hq₀ hS hmap
  refine ⟨K, hK, hKS, ?_, ?_⟩
  · intro t ht z hz
    obtain ⟨a, rfl⟩ := hz
    exact interior_subset (hlim t ht a)
  · filter_upwards [hevent] with x hx
    intro t ht z hz
    obtain ⟨a, rfl⟩ := hz
    exact hx t ht a

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TimeSobolev QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem coefficientFamily_shifted_state_ae (T : ℝ) {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : A →L[ℝ] B) (v : A) (z : timeL2 A T) (w : ℝ → B)
    (hw : w =ᵐ[timeMeasure T] fun t => L (z t)) :
    (fun t => L v + w t) =ᵐ[timeMeasure T]
      (fun t => L (((Lp.constL 2 (timeMeasure T) ℝ) v + z) t)) := by
  have hc : (Lp.constL 2 (timeMeasure T) ℝ) v =ᵐ[timeMeasure T] fun _ => v :=
    Lp.coeFn_const _ _ _
  filter_upwards [Lp.coeFn_add ((Lp.constL 2 (timeMeasure T) ℝ) v) z,
    hc, hw] with t ht hc hw
  change ((Lp.constL 2 (timeMeasure T) ℝ) v + z) t =
    ((Lp.constL 2 (timeMeasure T) ℝ) v) t + z t at ht
  rw [ht, hc, map_add, hw]

private theorem coefficientFamily_compLpL_projection_ae (T : ℝ) {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (N : A →L[ℝ] B) (P : B →L[ℝ] C) (Q : A →L[ℝ] C)
    (h : ∀ v, P (N v) = Q v) (a : timeL2 A T) (w : ℝ → C)
    (ha : (fun t => Q (a t)) =ᵐ[timeMeasure T] w) :
    (fun t => P (N.compLpL 2 (timeMeasure T) a t)) =ᵐ[timeMeasure T] w := by
  filter_upwards [N.coeFn_compLpL a, ha] with t ht ha
  exact (congrArg P ht).trans ((h _).trans ha)

open scoped _root_.Topology in
private theorem coefficientFamily_tendsto_compLpL {X : Type*} {l : Filter X} (T : ℝ) (x₀ : X) {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (N : A →L[ℝ] B) (a : X → timeL2 A T) (b : X → timeL2 B T)
    (hab : ∀ x, N.compLpL 2 (timeMeasure T) (a x) = b x)
    (ha : Tendsto a l (𝓝 (a x₀))) : Tendsto b l (𝓝 (b x₀)) := by
  have h := ((N.compLpL 2 (timeMeasure T)).continuous.tendsto (a x₀)).comp ha
  change Tendsto (fun x => N.compLpL 2 (timeMeasure T) (a x)) l
    (𝓝 (N.compLpL 2 (timeMeasure T) (a x₀))) at h
  simpa only [hab] using h

private theorem coefficientFamily_compLpL_leftInverse (T : ℝ) {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : A →L[ℝ] B) (R : B →L[ℝ] A) (h : ∀ v, R (L v) = v)
    (u : timeL2 A T) :
    R.compLpL 2 (timeMeasure T) (L.compLpL 2 (timeMeasure T) u) = u := by
  apply Lp.ext
  filter_upwards [R.coeFn_compLpL (L.compLpL 2 (timeMeasure T) u),
    L.coeFn_compLpL u] with t hr hl
  exact hr.trans ((congrArg R hl).trans (h _))

private theorem reference_timeFirstJet_projection_ae
    {n : ℕ}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ)
    (fHigh : CircleHsPi g₀ (Fin n) (((k + 1 + 2 : ℕ) : ℝ) + 1))
    (f : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    (V : timeL2 (CircleHsPi g₀ (Fin n) (((k + 1 + 2 : ℕ) : ℝ) + 1)) T)
    (w : ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1)) :
    let R := circleHsPiInclusion g₀ (Fin n)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        ((1 : ℕ) : ℝ) + 2 ≤ ((k + 1 + 2 : ℕ) : ℝ) + 1)
    let KHigh := ContinuousLinearMap.piLpMap 2 (fun _ : Fin n =>
      tensorHsInclusion (g := g₀) (r := 0) (s := 0)
        (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
          ((1 : ℕ) : ℝ) + 1 ≤ ((k + 1 + 2 : ℕ) : ℝ) + 1))
    let J₀ := circleFirstJet (ι := Fin n) g₀
    let K₀ := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : (1 : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let P := J₀.comp K₀
    let C := circleHsPiCongr g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 = (1 : ℝ) + 1)
    let J := J₀.comp C.toLinearIsometry.toContinuousLinearMap
    let PH := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) =>
      tensorHsInclusion (g := g₀) (r := 0) (s := 0)
        (by push_cast; rfl :
          ((k + 1 : ℕ) : ℝ) + 2 ≤ ((k + 1 + 2 : ℕ) : ℝ)))
    let Hjet := PH.comp (AddCircle.scalarHsTimeFirstJet (ι := Fin n) g₀ (k + 1 + 2))
    let AH := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 2)
    let QH := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) => AH)
    R fHigh = f →
    w =ᵐ[timeMeasure T] (fun t => KHigh (V t)) →
    (fun t => QH (Hjet (t, fHigh + V t))) =ᵐ[timeMeasure T]
      (fun t => scalarH1TimeCoordinate g₀ (t, P f + J (w t))) := by
  intro R KHigh J₀ K₀ P C J PH Hjet AH QH hf hw
  have hraw := AddCircle.scalarHsTimeCoordinate_firstJetHs_ae_eq
    (ι := Fin n) g₀ (show 1 ≤ k + 1 + 2 by omega) T fHigh V w hw
  have hcongr {a b : ℝ} (h : a = b) (v : TensorHs g₀ 0 0 a) :
      (tensorHsCongrL g₀ 0 0 h v).coeff = v.coeff := by
    cases h
    rfl
  have hbase : C (KHigh fHigh) = K₀ f := by
    rw [← hf]
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rw [circleHsPiCongr_apply, hcongr]
    rfl
  filter_upwards [hraw] with t ht
  have hnormalize : QH (Hjet (t, fHigh + V t)) =
      ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) =>
        tensorHsInclusion (g := g₀) (r := 0) (s := 0)
          (by exact_mod_cast (show 1 ≤ k + 1 + 2 by omega) :
            (1 : ℝ) ≤ ((k + 1 + 2 : ℕ) : ℝ)))
        (AddCircle.scalarHsTimeCoordinate g₀ ((k + 1 + 2 : ℕ) : ℝ)
          (t, AddCircle.firstJetHs g₀ (k + 1 + 2) (fHigh + V t))) := by
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  rw [hnormalize, ht]
  have hnormalized := circle_firstJetHs_normalized g₀ (KHigh fHigh + w t)
  rw [← hnormalized]
  change scalarH1TimeCoordinate g₀ (t, J₀ (C (KHigh fHigh + w t))) = _
  rw [map_add, hbase, map_add]
  rfl

private theorem reference_high_coefficients_eval_ae
    {n : ℕ}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ)
    (f₀ : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    (S : Set (Option (Fin n ⊕ Fin n) → ℝ))
    {δ ρ : ℝ} (f : Metric.closedBall f₀ δ)
    (alpha : Metric.closedBall f₀ δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g₀ 0 0 1)
    (reaction : Metric.closedBall f₀ δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g₀ (Fin n) 1)
    (fHigh : CircleHsPi g₀ (Fin n) (((k + 1 + 2 : ℕ) : ℝ) + 1))
    (V : timeL2 (CircleHsPi g₀ (Fin n) (((k + 1 + 2 : ℕ) : ℝ) + 1)) T)
    (w : ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1))
    (a : timeL2 (TensorHs g₀ 0 0 (((k + 1 : ℕ) : ℝ) + 2)) T)
    (b : timeL2 (CircleHsPi g₀ (Fin n) (((k + 1 : ℕ) : ℝ) + 2)) T) :
    let R := circleHsPiInclusion g₀ (Fin n)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        ((1 : ℕ) : ℝ) + 2 ≤ ((k + 1 + 2 : ℕ) : ℝ) + 1)
    let KHigh := ContinuousLinearMap.piLpMap 2 (fun _ : Fin n =>
      tensorHsInclusion (g := g₀) (r := 0) (s := 0)
        (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
          ((1 : ℕ) : ℝ) + 1 ≤ ((k + 1 + 2 : ℕ) : ℝ) + 1))
    let J₀ := circleFirstJet (ι := Fin n) g₀
    let K₀ := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : (1 : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let P := J₀.comp K₀
    let J := J₀.comp (circleHsPiCongr g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 = (1 : ℝ) + 1)).toLinearIsometry.toContinuousLinearMap
    let PH := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) =>
      tensorHsInclusion (g := g₀) (r := 0) (s := 0)
        (by push_cast; rfl :
          ((k + 1 : ℕ) : ℝ) + 2 ≤ ((k + 1 + 2 : ℕ) : ℝ)))
    let Hjet := PH.comp (AddCircle.scalarHsTimeFirstJet (ι := Fin n) g₀ (k + 1 + 2))
    let AH := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 2)
    let QH := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) => AH)
    referenceCircleCoefficientFacts g₀ f₀ P J F G S δ ρ alpha reaction →
    R fHigh = f.val →
    w =ᵐ[timeMeasure T] (fun t => KHigh (V t)) →
    (∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 ρ ∧ ‖w t‖ ≤ ρ) →
    (fun t => AH (a t)) =ᵐ[timeMeasure T] (fun t => alpha f t (w t)) →
    (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => AH) (b t))
      =ᵐ[timeMeasure T] (fun t => reaction f t (w t)) →
    (∀ᵐ t ∂timeMeasure T, ∀ z,
      scalarH1ToContinuous g₀ (AH (a t)) z =
        F (scalarH1PiToContinuous g₀ (QH (Hjet (t, fHigh + V t))) z)) ∧
    (∀ᵐ t ∂timeMeasure T, ∀ z j,
      scalarH1ToContinuous g₀ (AH (b t j)) z =
        G (scalarH1PiToContinuous g₀ (QH (Hjet (t, fHigh + V t))) z) j) := by
  intro R KHigh J₀ K₀ P J PH Hjet AH QH hcoeff hf hw hbound ha hb
  have hjet := reference_timeFirstJet_projection_ae g₀ k T fHigh f.val V w hf hw
  have hcoord (t : ℝ) (z : AddCircle (1 : ℝ)) :
      scalarH1PiToContinuous g₀ (scalarH1TimeCoordinate g₀ (t, P f.val + J (w t))) z =
        (fun i => match i with
          | none => t
          | some i => scalarH1ToContinuous g₀ ((P f.val) i + (J (w t)) i) z) := by
    funext i
    cases i with
    | none => exact scalarH1TimeCoordinate_eval_none g₀ _ _
    | some i => exact scalarH1TimeCoordinate_eval_some g₀ _ _ i
  constructor
  · filter_upwards [ha, hjet, hbound] with t hat hjt hbt
    intro z
    rw [hat, hjt, hcoord]
    exact hcoeff.2.1 f t hbt.1 (w t) hbt.2 z
  · filter_upwards [hb, hjet, hbound] with t hbt hjt hboundt
    intro z j
    have hbj := congrArg (fun v => v j) hbt
    change AH (b t j) = reaction f t (w t) j at hbj
    rw [hbj, hjt, hcoord]
    exact hcoeff.2.2 f t hboundt.1 (w t) hboundt.2 z j

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TimeSobolev QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem reference_timeFirstJet_exists_compact_range
    {X : Type*} {n : ℕ} {l : Filter X}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ)
    (fcenter : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    {S : Set (Option (Fin n ⊕ Fin n) → ℝ)} (hS : IsOpen S)
    {δ ρ : ℝ} (hTρ : T ≤ ρ)
    (alpha : Metric.closedBall fcenter δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g₀ 0 0 1)
    (reaction : Metric.closedBall fcenter δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g₀ (Fin n) 1)
    (f : X → Metric.closedBall fcenter δ) (f₀ : Metric.closedBall fcenter δ)
    (fHigh : X → CircleHsPi g₀ (Fin n) (((k + 1 + 2 : ℕ) : ℝ) + 1))
    (fHigh₀ : CircleHsPi g₀ (Fin n) (((k + 1 + 2 : ℕ) : ℝ) + 1))
    (V : X → timeL2 (CircleHsPi g₀ (Fin n) (((k + 1 + 2 : ℕ) : ℝ) + 1)) T)
    (V₀ : timeL2 (CircleHsPi g₀ (Fin n) (((k + 1 + 2 : ℕ) : ℝ) + 1)) T)
    (w : X → ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1))
    (w₀ : ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1))
    (hf : Tendsto (fun x => (f x).val) l (𝓝 f₀.val))
    (hw₀ : ContinuousOn w₀ (Icc 0 T))
    (hw : TendstoUniformlyOn w w₀ l (Icc 0 T)) :
    let R := circleHsPiInclusion g₀ (Fin n)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        ((1 : ℕ) : ℝ) + 2 ≤ ((k + 1 + 2 : ℕ) : ℝ) + 1)
    let KHigh := ContinuousLinearMap.piLpMap 2 (fun _ : Fin n =>
      tensorHsInclusion (g := g₀) (r := 0) (s := 0)
        (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
          ((1 : ℕ) : ℝ) + 1 ≤ ((k + 1 + 2 : ℕ) : ℝ) + 1))
    let J₀ := circleFirstJet (ι := Fin n) g₀
    let K₀ := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : (1 : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let P := J₀.comp K₀
    let J := J₀.comp (circleHsPiCongr g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 = (1 : ℝ) + 1)).toLinearIsometry.toContinuousLinearMap
    let PH := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) =>
      tensorHsInclusion (g := g₀) (r := 0) (s := 0)
        (by push_cast; rfl :
          ((k + 1 : ℕ) : ℝ) + 2 ≤ ((k + 1 + 2 : ℕ) : ℝ)))
    let Hjet := PH.comp (AddCircle.scalarHsTimeFirstJet (ι := Fin n) g₀ (k + 1 + 2))
    let AH := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 2)
    let QH := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) => AH)
    referenceCircleCoefficientFacts g₀ fcenter P J F G S δ ρ alpha reaction →
    (∀ x, R (fHigh x) = (f x).val) →
    R fHigh₀ = f₀.val →
    (∀ x, w x =ᵐ[timeMeasure T] fun t => KHigh (V x t)) →
    w₀ =ᵐ[timeMeasure T] (fun t => KHigh (V₀ t)) →
    (∀ t ∈ Icc 0 T, ‖w₀ t‖ ≤ ρ) →
    ∃ K : Set (Option (Fin n ⊕ Fin n) → ℝ), IsCompact K ∧ K ⊆ S ∧
      (∀ᶠ x in l, ∀ᵐ t ∂timeMeasure T,
        range (scalarH1PiToContinuous g₀ (QH (Hjet (t, fHigh x + V x t)))) ⊆ K) ∧
      ∀ᵐ t ∂timeMeasure T,
        range (scalarH1PiToContinuous g₀ (QH (Hjet (t, fHigh₀ + V₀ t)))) ⊆ K := by
  intro R KHigh J₀ K₀ P J PH Hjet AH QH hcoeff hfHigh hfHigh₀ hwV hwV₀ hbound
  obtain ⟨K, hK, hKS, hlim, hevent⟩ :=
    reference_firstJet_exists_compact_range g₀ T fcenter P J F G hS hTρ
      alpha reaction hcoeff f f₀ w w₀ hf hw₀ hw hbound
  refine ⟨K, hK, hKS, ?_, ?_⟩
  · filter_upwards [hevent] with x hx
    have hjet := reference_timeFirstJet_projection_ae g₀ k T
      (fHigh x) (f x).val (V x) (w x) (hfHigh x) (hwV x)
    filter_upwards [hjet, ae_restrict_mem measurableSet_Icc] with t hjt htt
    rw [hjt]
    exact hx t htt
  · have hjet := reference_timeFirstJet_projection_ae g₀ k T
      fHigh₀ f₀.val V₀ w₀ hfHigh₀ hwV₀
    filter_upwards [hjet, ae_restrict_mem measurableSet_Icc] with t hjt htt
    rw [hjt]
    exact hlim t htt

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TimeSobolev QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem reference_translated_high_state
    {n : ℕ}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ)
    (fcenter f : CircleHsPi g₀ (Fin n) ((k : ℝ) + 4))
    (V : timeL2 (CircleHsPi g₀ (Fin n) ((k : ℝ) + 4)) T)
    (W : ℝ → CircleHsPi g₀ (Fin n) ((k : ℝ) + 3))
    (hW : ContinuousOn W (Icc 0 T)) :
    let B := circleHsPiInclusion g₀ (Fin n)
      (by linarith : (k : ℝ) + 3 ≤ (k : ℝ) + 4)
    let C : CircleHsPi g₀ (Fin n) ((k : ℝ) + 4) →L[ℝ]
        timeL2 (CircleHsPi g₀ (Fin n) ((k : ℝ) + 4)) T :=
      Lp.constL 2 (timeMeasure T) ℝ
    let Z := C (f - fcenter) + V
    let Y := fun t => B (f - fcenter) + W t
    W =ᵐ[timeMeasure T] (fun t => B (V t)) →
    ContinuousOn Y (Icc 0 T) ∧
      Y =ᵐ[timeMeasure T] (fun t => B (Z t)) ∧
      (∀ᵐ t ∂timeMeasure T, fcenter + Z t = f + V t) ∧
      ∀ t, B fcenter + Y t = B f + W t := by
  intro B C Z Y hWV
  have hconst : C (f - fcenter) =ᵐ[timeMeasure T] fun _ => f - fcenter :=
    Lp.coeFn_const _ _ _
  have hZ : Z =ᵐ[timeMeasure T] fun t => f - fcenter + V t := by
    filter_upwards [Lp.coeFn_add (C (f - fcenter)) V, hconst] with t ht hc
    change Z t = _ at ht
    simpa only [Pi.add_apply, hc] using ht
  refine ⟨continuousOn_const.add hW, ?_, ?_, ?_⟩
  · filter_upwards [hZ, hWV] with t hz hw
    change B (f - fcenter) + W t = B (Z t)
    rw [hz, map_add, hw]
  · filter_upwards [hZ] with t ht
    rw [ht]
    abel
  · intro t
    change B fcenter + (B (f - fcenter) + W t) = B f + W t
    rw [map_sub]
    abel

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem reference_successor_coefficient_projection_ae
    {n : ℕ}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ)
    (f₀ : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    (P : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2) →L[ℝ]
      CircleHsPi g₀ (Fin n ⊕ Fin n) 1)
    (J : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) →L[ℝ]
      CircleHsPi g₀ (Fin n ⊕ Fin n) 1)
    (K : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2) →L[ℝ]
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1))
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    (S : Set (Option (Fin n ⊕ Fin n) → ℝ))
    (u₀ : CircleHsPi g₀ (Fin n ⊕ Fin n) 1)
    (C : ScalarVectorTimeCoefficients g₀ F G S u₀)
    (hbase : u₀ = P f₀) (hJK : ∀ v, J (K v) = P v)
    {δ ρ : ℝ} (f : Metric.closedBall f₀ δ)
    (alpha : Metric.closedBall f₀ δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g₀ 0 0 1)
    (reaction : Metric.closedBall f₀ δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g₀ (Fin n) 1)
    (hcoeff : referenceCircleCoefficientFacts g₀ f₀ P J F G S δ ρ alpha reaction)
    (w : ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1))
    (a₂ : ℝ → TensorHs g₀ 0 0 2)
    (b₂ : ℝ → CircleHsPi g₀ (Fin n) 2)
    (aHigh : timeL2 (TensorHs g₀ 0 0 ((k : ℝ) + 3)) T)
    (bHigh : timeL2 (CircleHsPi g₀ (Fin n) ((k : ℝ) + 3)) T) :
    let Q := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by linarith : (k : ℝ) + 2 ≤ (k : ℝ) + 3)
    let P₂ := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (2 : ℝ) ≤ (k : ℝ) + 2)
    let A₂ := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ 2)
    let AH := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 3)
    (fun t => P₂ (Q (aHigh t))) =ᵐ[timeMeasure T] a₂ →
    (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => P₂)
      (ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => Q) (bHigh t)))
        =ᵐ[timeMeasure T] b₂ →
    (∀ t ∈ Icc 0 T, A₂ (a₂ t) =
      extendClosedBall (ScalarVectorTimeCoefficients.radius_pos C).le
        (ScalarVectorTimeCoefficients.diffusion C) t (J (K (f.val - f₀) + w t))) →
    (∀ t ∈ Icc 0 T, ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => A₂) (b₂ t) =
      extendClosedBall (ScalarVectorTimeCoefficients.radius_pos C).le
        (ScalarVectorTimeCoefficients.reaction C) t (J (K (f.val - f₀) + w t))) →
    T ≤ ρ → T ≤ ScalarVectorTimeCoefficients.radius C →
    (∀ t ∈ Icc 0 T, ‖w t‖ ≤ ρ) →
    (∀ t ∈ Icc 0 T,
      ‖J (K (f.val - f₀) + w t)‖ ≤ ScalarVectorTimeCoefficients.radius C) →
    (fun t => AH (aHigh t)) =ᵐ[timeMeasure T] (fun t => alpha f t (w t)) ∧
    (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => AH) (bHigh t))
      =ᵐ[timeMeasure T] (fun t => reaction f t (w t)) := by
  intro Q P₂ A₂ AH haHigh hbHigh ha₂ hb₂ hTρ hTC hw hJ
  have htime : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T :=
    ae_restrict_mem measurableSet_Icc
  have heq (t : ℝ) (htt : t ∈ Icc 0 T) :=
    reference_coefficients_eq_at_translated_state g₀ f₀ P J K F G S u₀ C hbase hJK
      alpha reaction hcoeff f (w t) t ⟨htt.1, htt.2.trans hTρ⟩
      ⟨htt.1, htt.2.trans hTC⟩ (hw t htt) (hJ t htt)
  constructor
  · filter_upwards [haHigh, htime] with t ht htt
    calc
      AH (aHigh t) = A₂ (P₂ (Q (aHigh t))) := by
        apply TensorHs.ext
        rfl
      _ = A₂ (a₂ t) := congrArg A₂ ht
      _ = _ := (ha₂ t htt).trans (heq t htt).1.symm
  · filter_upwards [hbHigh, htime] with t ht htt
    have hinclusion : ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => AH) (bHigh t) =
        ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => A₂)
          (ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => P₂)
            (ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => Q) (bHigh t))) := by
      apply PiLp.ext
      intro i
      apply TensorHs.ext
      rfl
    rw [hinclusion, ht]
    exact (hb₂ t htt).trans (heq t htt).2.symm

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion

end

noncomputable section

open Filter Set
open scoped Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion

open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

private theorem reference_firstJet_tendstoUniformlyOn_of_tendsto_immersion
    {X : Type*} {N : ℕ} {l : Filter X}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (T : ℝ)
    (P : CircleHsPi g₀ (Fin N) (((1 : ℕ) : ℝ) + 2) →L[ℝ]
      CircleHsPi g₀ (Fin N ⊕ Fin N) 1)
    (J : CircleHsPi g₀ (Fin N) (((1 : ℕ) : ℝ) + 1) →L[ℝ]
      CircleHsPi g₀ (Fin N ⊕ Fin N) 1)
    (d : X → SmoothImmersion (I := I) (M := M))
    (d₀ : SmoothImmersion (I := I) (M := M))
    (hd : Tendsto d l (@nhds _ (smoothImmersionTopology e) d₀))
    {σ : ℝ} (hσ : ((1 : ℕ) : ℝ) + 1 ≤ σ)
    (W : X → ℝ → CircleHsPi g₀ (Fin N) σ)
    (W₀ : ℝ → CircleHsPi g₀ (Fin N) σ)
    (hW₀ : ContinuousOn W₀ (Icc 0 T))
    (hW : TendstoUniformlyOn W W₀ l (Icc 0 T)) :
    let K := circleHsPiInclusion g₀ (Fin N) hσ
    let q := fun x t => scalarH1PiToContinuous g₀
      (scalarH1TimeCoordinate g₀
        (t, P (fixedAmbientSobolev e g₀ (d x)) + J (K (W x t))))
    let q₀ := fun t => scalarH1PiToContinuous g₀
      (scalarH1TimeCoordinate g₀
        (t, P (fixedAmbientSobolev e g₀ d₀) + J (K (W₀ t))))
    ContinuousOn q₀ (Icc 0 T) ∧ TendstoUniformlyOn q q₀ l (Icc 0 T) := by
  let := smoothImmersionTopology e
  intro K q q₀
  have hf : Tendsto (fun x => fixedAmbientSobolev e g₀ (d x)) l
      (𝓝 (fixedAmbientSobolev e g₀ d₀)) :=
    ((continuous_fixedAmbientSobolev e g₀).tendsto d₀).comp hd
  have hw₀ : ContinuousOn (fun t => K (W₀ t)) (Icc 0 T) :=
    K.continuous.comp_continuousOn hW₀
  have hw : TendstoUniformlyOn (fun x t => K (W x t))
      (fun t => K (W₀ t)) l (Icc 0 T) :=
    K.uniformContinuous.comp_tendstoUniformlyOn hW
  exact DifferentialGeometry.Analysis.Parabolic.reference_firstJet_tendstoUniformlyOn
    g₀ T P J (fun x => fixedAmbientSobolev e g₀ (d x))
    (fixedAmbientSobolev e g₀ d₀) (fun x t => K (W x t))
    (fun t => K (W₀ t)) hf hw₀ hw

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion

end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem coefficientFamily_successor_order
    {n : ℕ}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → (Fin n → ℝ))
    (S : Set (Option (Fin n ⊕ Fin n) → ℝ))
    (u₀ : PiLp 2 (fun _ : Fin n ⊕ Fin n => TensorHs g₀ 0 0 1))
    (C : ScalarVectorTimeCoefficients g₀ F G S u₀)
    (hF : ContDiffOn ℝ ∞ F S) (hG : ContDiffOn ℝ ∞ G S) (hS : IsOpen S)
    (k : ℕ)
    (f₀ : PiLp 2 (fun _ : Fin n => TensorHs g₀ 0 0 (((k + 1 + 2 : ℕ) : ℝ) + 1))) :
    let K := ContinuousLinearMap.piLpMap 2 (fun _ : Fin n =>
      tensorHsInclusion (g := g₀) (r := 0) (s := 0)
        (by linarith : (k : ℝ) + 3 ≤ (k : ℝ) + 4))
    let E := ContinuousLinearMap.piLpMap 2 (fun _ : Fin n =>
      tensorHsInclusion (g := g₀) (r := 0) (s := 0)
        (by push_cast; linarith : ((k + 2 : ℕ) : ℝ) + 1 ≤ (k : ℝ) + 3))
    let L := ContinuousLinearMap.piLpMap 2 (fun _ : Fin n ⊕ Fin n =>
      tensorHsInclusion (g := g₀) (r := 0) (s := 0)
        (by push_cast; have := Nat.cast_nonneg (α := ℝ) k; linarith :
          (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ)))
    let J := L.comp ((AddCircle.firstJetHs g₀ (k + 2)).comp E)
    let P := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k
          linarith : (2 : ℝ) ≤ (k : ℝ) + 2)
    let Q := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by linarith : (k : ℝ) + 2 ≤ (k : ℝ) + 3)
    let Kraw := ContinuousLinearMap.piLpMap 2 (fun _ : Fin n =>
      tensorHsInclusion (g := g₀) (r := 0) (s := 0)
        (by push_cast; linarith :
          ((k + 1 + 1 : ℕ) : ℝ) + 1 ≤ ((k + 1 + 2 : ℕ) : ℝ) + 1))
    u₀ = L (AddCircle.firstJetHs g₀ (k + 2) (Kraw f₀)) →
    ∀ T : ℝ, T ≤ (ScalarVectorTimeCoefficients.radius C) →
      ∀ Z : timeL2
        (PiLp 2 (fun _ : Fin n => TensorHs g₀ 0 0 ((k : ℝ) + 4))) T,
      ∀ W : ℝ → PiLp 2 (fun _ : Fin n => TensorHs g₀ 0 0 ((k : ℝ) + 3)),
      ContinuousOn W (Icc 0 T) →
      W =ᵐ[timeMeasure T] (fun t => K (Z t)) →
      (∀ t ∈ Icc 0 T, ‖J (W t)‖ ≤ (ScalarVectorTimeCoefficients.radius C)) →
      ∀ (a₂ : ℝ → TensorHs g₀ 0 0 2)
        (b₂ : ℝ → PiLp 2 (fun _ : Fin n => TensorHs g₀ 0 0 2)),
      (∀ t ∈ Icc 0 T, tensorHsInclusion (by norm_num : (1 : ℝ) ≤ 2) (a₂ t) =
        extendClosedBall (ScalarVectorTimeCoefficients.radius_pos C).le
          (ScalarVectorTimeCoefficients.diffusion C) t (J (W t))) →
      (∀ t ∈ Icc 0 T, ContinuousLinearMap.piLpMap 2 (fun _ : Fin n =>
        tensorHsInclusion (g := g₀) (r := 0) (s := 0)
          (by norm_num : (1 : ℝ) ≤ 2)) (b₂ t) =
        extendClosedBall (ScalarVectorTimeCoefficients.radius_pos C).le
          (ScalarVectorTimeCoefficients.reaction C) t (J (W t))) →
      ∃ (aHigh : timeL2 (TensorHs g₀ 0 0 ((k : ℝ) + 3)) T)
        (bHigh : timeL2 (PiLp 2 (fun _ : Fin n => TensorHs g₀ 0 0 ((k : ℝ) + 3))) T),
        (fun t => P (Q (aHigh t))) =ᵐ[timeMeasure T] a₂ ∧
        (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => P)
          (ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => Q) (bHigh t)))
            =ᵐ[timeMeasure T] b₂ := by
  intro K E L J P Q Kraw hu₀ T hT Z W hW hWZ hbound a₂ b₂ ha₂ hb₂
  refine exists_four_elim
    (scalarVectorTimeCoefficients_successor_order (n := n) g₀ F G S u₀ C hF hG hS k f₀
      hu₀ T hT Z W hW hWZ hbound a₂ b₂ ha₂ hb₂) ?_
  intro a b aHigh bHigh hresult
  exact ⟨aHigh, bHigh, hresult.2.2.2.2.2.2.2.2.1, hresult.2.2.2.2.2.2.2.2.2⟩

private theorem reference_exists_successor_coefficients_of_normalized_jet
    {n : ℕ}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ)
    (f₀ : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    (fcenter fHigh : CircleHsPi g₀ (Fin n) ((k : ℝ) + 4))
    (V : timeL2 (CircleHsPi g₀ (Fin n) ((k : ℝ) + 4)) T)
    (W : ℝ → CircleHsPi g₀ (Fin n) ((k : ℝ) + 3))
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    (S : Set (Option (Fin n ⊕ Fin n) → ℝ))
    (hF : ContDiffOn ℝ ∞ F S) (hG : ContDiffOn ℝ ∞ G S) (hS : IsOpen S)
    (u₀ : CircleHsPi g₀ (Fin n ⊕ Fin n) 1)
    (C : ScalarVectorTimeCoefficients g₀ F G S u₀)
    {δ ρ : ℝ} (f : Metric.closedBall f₀ δ)
    (alpha : Metric.closedBall f₀ δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g₀ 0 0 1)
    (reaction : Metric.closedBall f₀ δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g₀ (Fin n) 1)
    (a₂ : ℝ → TensorHs g₀ 0 0 2)
    (b₂ : ℝ → CircleHsPi g₀ (Fin n) 2) :
    let R₄ := circleHsPiInclusion g₀ (Fin n)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        ((1 : ℕ) : ℝ) + 2 ≤ (k : ℝ) + 4)
    let R₃ := circleHsPiInclusion g₀ (Fin n)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        ((1 : ℕ) : ℝ) + 2 ≤ (k : ℝ) + 3)
    let B := circleHsPiInclusion g₀ (Fin n)
      (by linarith : (k : ℝ) + 3 ≤ (k : ℝ) + 4)
    let K₀ := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : (1 : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let P := (circleFirstJet (ι := Fin n) g₀).comp K₀
    let K := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let J := (circleFirstJet (ι := Fin n) g₀).comp (circleHsPiCongr g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 = (1 : ℝ) + 1)).toLinearIsometry.toContinuousLinearMap
    let w := fun t => K (R₃ (W t))
    let A₂ := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ 2)
    let AH := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 3)
    let Q := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by linarith : (k : ℝ) + 2 ≤ (k : ℝ) + 3)
    let P₂ := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (2 : ℝ) ≤ (k : ℝ) + 2)
    let E := circleHsPiInclusion g₀ (Fin n)
      (by push_cast; linarith only : ((k + 2 : ℕ) : ℝ) + 1 ≤ (k : ℝ) + 3)
    let L := circleHsPiInclusion g₀ (Fin n ⊕ Fin n)
      (by have hk := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith only [hk] : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ))
    let JHigh := L.comp ((AddCircle.firstJetHs g₀ (k + 2)).comp E)
    let E₄ := circleHsPiInclusion g₀ (Fin n)
      (by push_cast; linarith only : ((k + 1 + 2 : ℕ) : ℝ) + 1 ≤ (k : ℝ) + 4)
    let fcRaw := E₄ fcenter
    let Kraw := circleHsPiInclusion g₀ (Fin n)
      (by push_cast; linarith only : ((k + 1 + 1 : ℕ) : ℝ) + 1 ≤ ((k + 1 + 2 : ℕ) : ℝ) + 1)
    u₀ = P f₀ → R₄ fcenter = f₀ → R₄ fHigh = f.val →
    referenceCircleCoefficientFacts g₀ f₀ P J F G S δ ρ alpha reaction →
    ContinuousOn W (Icc 0 T) → W =ᵐ[timeMeasure T] (fun t => B (V t)) →
    T ≤ ρ → T ≤ ScalarVectorTimeCoefficients.radius C →
    (∀ t ∈ Icc 0 T, ‖w t‖ ≤ ρ) →
    (∀ t ∈ Icc 0 T,
      ‖J (K (f.val - f₀) + w t)‖ ≤ ScalarVectorTimeCoefficients.radius C) →
    (∀ t ∈ Icc 0 T, A₂ (a₂ t) = alpha f t (w t)) →
    (∀ t ∈ Icc 0 T,
      ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => A₂) (b₂ t) = reaction f t (w t)) →
    (∀ v, J (K v) = P v) →
    (∀ t, JHigh (B (fHigh - fcenter) + W t) = J (K (f.val - f₀) + w t)) →
    u₀ = L (AddCircle.firstJetHs g₀ (k + 2) (Kraw fcRaw)) →
    ∃ (aHigh : timeL2 (TensorHs g₀ 0 0 ((k : ℝ) + 3)) T)
      (bHigh : timeL2 (CircleHsPi g₀ (Fin n) ((k : ℝ) + 3)) T),
      (fun t => P₂ (Q (aHigh t))) =ᵐ[timeMeasure T] a₂ ∧
      (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => P₂)
        (ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => Q) (bHigh t)))
          =ᵐ[timeMeasure T] b₂ ∧
      (fun t => AH (aHigh t)) =ᵐ[timeMeasure T] (fun t => alpha f t (w t)) ∧
      (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => AH) (bHigh t))
        =ᵐ[timeMeasure T] (fun t => reaction f t (w t)) := by
  intro R₄ R₃ B K₀ P K J w A₂ AH Q P₂ E L JHigh E₄ fcRaw Kraw
    hbase _hcenter _hf hcoeff hW hWV hTρ hTC hw hJ ha₂ hb₂ hJK hjet hcenterRaw
  let Cconst : CircleHsPi g₀ (Fin n) ((k : ℝ) + 4) →L[ℝ]
      timeL2 (CircleHsPi g₀ (Fin n) ((k : ℝ) + 4)) T := Lp.constL 2 (timeMeasure T) ℝ
  let Z := Cconst (fHigh - fcenter) + V
  let Y := fun t => B (fHigh - fcenter) + W t
  have hY : ContinuousOn Y (Icc 0 T) := continuousOn_const.add hW
  have hYZ : Y =ᵐ[timeMeasure T] fun t => B (Z t) :=
    coefficientFamily_shifted_state_ae T B (fHigh - fcenter) V W hWV
  have heq (t : ℝ) (htt : t ∈ Icc 0 T) :=
    reference_coefficients_eq_at_translated_state g₀ f₀ P J K F G S u₀ C hbase hJK
      alpha reaction hcoeff f (w t) t ⟨htt.1, htt.2.trans hTρ⟩
      ⟨htt.1, htt.2.trans hTC⟩ (hw t htt) (hJ t htt)
  have haC (t : ℝ) (htt : t ∈ Icc 0 T) : A₂ (a₂ t) =
      extendClosedBall (ScalarVectorTimeCoefficients.radius_pos C).le
        (ScalarVectorTimeCoefficients.diffusion C) t (J (K (f.val - f₀) + w t)) :=
    (ha₂ t htt).trans (heq t htt).1
  have hbC (t : ℝ) (htt : t ∈ Icc 0 T) :
      ContinuousLinearMap.piLpMap (𝕜 := ℝ) 2 (fun _ : Fin n => A₂) (b₂ t) =
        extendClosedBall (ScalarVectorTimeCoefficients.radius_pos C).le
          (ScalarVectorTimeCoefficients.reaction C) t (J (K (f.val - f₀) + w t)) :=
    (hb₂ t htt).trans (heq t htt).2
  obtain ⟨aHigh, bHigh, haHigh, hbHigh⟩ :=
    coefficientFamily_successor_order g₀ F G S u₀ C hF hG hS k fcRaw
      hcenterRaw T hTC Z Y hY hYZ
      (fun t htt => (congrArg norm (hjet t)).le.trans (hJ t htt)) a₂ b₂
      (fun t htt => (haC t htt).trans
        (congrArg (extendClosedBall (ScalarVectorTimeCoefficients.radius_pos C).le
          (ScalarVectorTimeCoefficients.diffusion C) t) (hjet t)).symm)
      (fun t htt => (hbC t htt).trans
        (congrArg (extendClosedBall (ScalarVectorTimeCoefficients.radius_pos C).le
          (ScalarVectorTimeCoefficients.reaction C) t) (hjet t)).symm)
  refine ⟨aHigh, bHigh, haHigh, hbHigh, ?_⟩
  exact reference_successor_coefficient_projection_ae (n := n)
    g₀ k T f₀ P J K F G S u₀ C hbase hJK f alpha reaction hcoeff w a₂ b₂
      aHigh bHigh haHigh hbHigh haC hbC hTρ hTC hw hJ

private theorem reference_exists_successor_coefficients
    {n : ℕ}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ)
    (f₀ : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    (fcenter fHigh : CircleHsPi g₀ (Fin n) ((k : ℝ) + 4))
    (V : timeL2 (CircleHsPi g₀ (Fin n) ((k : ℝ) + 4)) T)
    (W : ℝ → CircleHsPi g₀ (Fin n) ((k : ℝ) + 3))
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    (S : Set (Option (Fin n ⊕ Fin n) → ℝ))
    (hF : ContDiffOn ℝ ∞ F S) (hG : ContDiffOn ℝ ∞ G S) (hS : IsOpen S)
    (u₀ : CircleHsPi g₀ (Fin n ⊕ Fin n) 1)
    (C : ScalarVectorTimeCoefficients g₀ F G S u₀)
    {δ ρ : ℝ} (f : Metric.closedBall f₀ δ)
    (alpha : Metric.closedBall f₀ δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g₀ 0 0 1)
    (reaction : Metric.closedBall f₀ δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g₀ (Fin n) 1)
    (a₂ : ℝ → TensorHs g₀ 0 0 2)
    (b₂ : ℝ → CircleHsPi g₀ (Fin n) 2) :
    let R₄ := circleHsPiInclusion g₀ (Fin n)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        ((1 : ℕ) : ℝ) + 2 ≤ (k : ℝ) + 4)
    let R₃ := circleHsPiInclusion g₀ (Fin n)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        ((1 : ℕ) : ℝ) + 2 ≤ (k : ℝ) + 3)
    let B := circleHsPiInclusion g₀ (Fin n)
      (by linarith : (k : ℝ) + 3 ≤ (k : ℝ) + 4)
    let K₀ := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : (1 : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let P := (circleFirstJet (ι := Fin n) g₀).comp K₀
    let K := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let J := (circleFirstJet (ι := Fin n) g₀).comp (circleHsPiCongr g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 = (1 : ℝ) + 1)).toLinearIsometry.toContinuousLinearMap
    let w := fun t => K (R₃ (W t))
    let A₂ := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ 2)
    let AH := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 3)
    let Q := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by linarith : (k : ℝ) + 2 ≤ (k : ℝ) + 3)
    let P₂ := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (2 : ℝ) ≤ (k : ℝ) + 2)
    u₀ = P f₀ → R₄ fcenter = f₀ → R₄ fHigh = f.val →
    referenceCircleCoefficientFacts g₀ f₀ P J F G S δ ρ alpha reaction →
    ContinuousOn W (Icc 0 T) → W =ᵐ[timeMeasure T] (fun t => B (V t)) →
    T ≤ ρ → T ≤ ScalarVectorTimeCoefficients.radius C →
    (∀ t ∈ Icc 0 T, ‖w t‖ ≤ ρ) →
    (∀ t ∈ Icc 0 T,
      ‖J (K (f.val - f₀) + w t)‖ ≤ ScalarVectorTimeCoefficients.radius C) →
    (∀ t ∈ Icc 0 T, A₂ (a₂ t) = alpha f t (w t)) →
    (∀ t ∈ Icc 0 T,
      ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => A₂) (b₂ t) = reaction f t (w t)) →
    ∃ (aHigh : timeL2 (TensorHs g₀ 0 0 ((k : ℝ) + 3)) T)
      (bHigh : timeL2 (CircleHsPi g₀ (Fin n) ((k : ℝ) + 3)) T),
      (fun t => P₂ (Q (aHigh t))) =ᵐ[timeMeasure T] a₂ ∧
      (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => P₂)
        (ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => Q) (bHigh t)))
          =ᵐ[timeMeasure T] b₂ ∧
      (fun t => AH (aHigh t)) =ᵐ[timeMeasure T] (fun t => alpha f t (w t)) ∧
      (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => AH) (bHigh t))
        =ᵐ[timeMeasure T] (fun t => reaction f t (w t)) := by
  intro R₄ R₃ B K₀ P K J w A₂ AH Q P₂ hbase hcenter hf hcoeff hW hWV
    hTρ hTC hw hJ ha₂ hb₂
  let Y := fun t => B (fHigh - fcenter) + W t
  let E := circleHsPiInclusion g₀ (Fin n)
    (by push_cast; linarith only : ((k + 2 : ℕ) : ℝ) + 1 ≤ (k : ℝ) + 3)
  let L := circleHsPiInclusion g₀ (Fin n ⊕ Fin n)
    (by have hk := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith only [hk] : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ))
  let JHigh := L.comp ((AddCircle.firstJetHs g₀ (k + 2)).comp E)
  have hRB (v : CircleHsPi g₀ (Fin n) ((k : ℝ) + 4)) : R₃ (B v) = R₄ v := by
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  have hJK (v : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2)) : J (K v) = P v := by
    have h := reference_jet_add_correction_eq (ι := Fin n) g₀ 0 v
    change P 0 + J (K v) = P (0 + v) at h
    simpa only [map_zero, zero_add] using h
  have hJHigh (v : CircleHsPi g₀ (Fin n) ((k : ℝ) + 3)) : JHigh v = P (R₃ v) := by
    let Rnat := circleHsPiInclusion g₀ (Fin n)
      (by have hk := Nat.cast_nonneg (α := ℝ) k; linarith only [hk] : (3 : ℝ) ≤ (k : ℝ) + 3)
    have hnat := circle_firstJetHs_eq_of_projection (ι := Fin n) g₀ k v (Rnat v) rfl
    change JHigh v = circleFirstJet g₀
      (circleHsPiInclusion g₀ (Fin n) (by norm_num : (1 : ℝ) + 1 ≤ 3) (Rnat v)) at hnat
    refine hnat.trans ?_
    change circleFirstJet g₀
      (circleHsPiInclusion g₀ (Fin n) (by norm_num : (1 : ℝ) + 1 ≤ 3) (Rnat v)) =
        circleFirstJet g₀ (K₀ (R₃ v))
    apply congrArg (circleFirstJet (ι := Fin n) g₀)
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  have hjet (t : ℝ) : JHigh (Y t) = J (K (f.val - f₀) + w t) := by
    have hstate : R₃ (B (fHigh - fcenter)) = f.val - f₀ :=
      (hRB _).trans ((map_sub R₄ _ _).trans (congrArg₂ (· - ·) hf hcenter))
    calc
      JHigh (Y t) = P (R₃ (Y t)) := hJHigh _
      _ = P (R₃ (B (fHigh - fcenter)) + R₃ (W t)) :=
        congrArg P (map_add R₃ _ _)
      _ = P (f.val - f₀ + R₃ (W t)) :=
        congrArg (fun v => P (v + R₃ (W t))) hstate
      _ = P (f.val - f₀) + P (R₃ (W t)) := map_add P _ _
      _ = J (K (f.val - f₀)) + J (w t) :=
        congrArg₂ (· + ·) (hJK _).symm (hJK _).symm
      _ = J (K (f.val - f₀) + w t) := (map_add J _ _).symm
  let E₄ := circleHsPiInclusion g₀ (Fin n)
    (by push_cast; linarith only : ((k + 1 + 2 : ℕ) : ℝ) + 1 ≤ (k : ℝ) + 4)
  let fcRaw := E₄ fcenter
  let Kraw := circleHsPiInclusion g₀ (Fin n)
    (by push_cast; linarith only : ((k + 1 + 1 : ℕ) : ℝ) + 1 ≤ ((k + 1 + 2 : ℕ) : ℝ) + 1)
  have hKraw : Kraw fcRaw = E (B fcenter) := by
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  have hcenterRaw : u₀ = L (AddCircle.firstJetHs g₀ (k + 2) (Kraw fcRaw)) := by
    rw [hKraw]
    change u₀ = JHigh (B fcenter)
    rw [hJHigh, hRB, hcenter]
    exact hbase
  exact reference_exists_successor_coefficients_of_normalized_jet
    (n := n) g₀ k T f₀ fcenter fHigh V W F G S hF hG hS u₀ C f alpha reaction a₂ b₂
    hbase hcenter hf hcoeff hW hWV hTρ hTC hw hJ ha₂ hb₂ hJK hjet hcenterRaw

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion

end

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section

open MeasureTheory Set
open scoped Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion
  (referenceCircleSymmetricCoefficientFacts)

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TimeSobolev QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff _root_.Topology BigOperators

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TimeSobolev QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff _root_.Topology BigOperators

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion
  (referenceCircleSymmetricCoefficientFacts)

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TimeSobolev QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff _root_.Topology BigOperators

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion
  (referenceCircleSymmetricCoefficientFacts)

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TimeSobolev QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff _root_.Topology BigOperators

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TimeSobolev QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff _root_.Topology BigOperators

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion
  (referenceCircleSymmetricCoefficientFacts)

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TimeSobolev QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff _root_.Topology BigOperators

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion
  (referenceCircleSymmetricCoefficientFacts)

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TimeSobolev QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Parabolic

open TensorHeatEquation TimeSobolev QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff _root_.Topology BigOperators

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion
  (referenceCircleSymmetricCoefficientFacts)

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TimeSobolev QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem reference_exists_high_coefficients_timeShift
    {n : ℕ}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T σ : ℝ)
    (fref : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    {δ ρ : ℝ} (f : Metric.closedBall fref δ)
    (fHigh : CircleHsPi g₀ (Fin n) (((k + 1 + 2 : ℕ) : ℝ) + 1))
    (V : timeL2 (CircleHsPi g₀ (Fin n) (((k + 1 + 2 : ℕ) : ℝ) + 1)) T)
    (W : ℝ → CircleHsPi g₀ (Fin n) (((k + 1 + 1 : ℕ) : ℝ) + 1))
    (hW : ContinuousOn W (Icc 0 T))
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    {S : Set (Option (Fin n ⊕ Fin n) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F S) (hG : ContDiffOn ℝ ∞ G S) (hS : IsOpen S)
    (alpha : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g₀ 0 0 1)
    (reaction : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g₀ (Fin n) 1) :
    let R := circleHsPiInclusion g₀ (Fin n)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        ((1 : ℕ) : ℝ) + 2 ≤ ((k + 1 + 2 : ℕ) : ℝ) + 1)
    let L := circleHsPiInclusion g₀ (Fin n)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        ((1 : ℕ) : ℝ) + 1 ≤ ((k + 1 + 1 : ℕ) : ℝ) + 1)
    let B := circleHsPiInclusion g₀ (Fin n)
      (by push_cast; linarith :
        ((k + 1 + 1 : ℕ) : ℝ) + 1 ≤ ((k + 1 + 2 : ℕ) : ℝ) + 1)
    let K₀ := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : (1 : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let P := (circleFirstJet (ι := Fin n) g₀).comp K₀
    let J := (circleFirstJet (ι := Fin n) g₀).comp (circleHsPiCongr g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 = (1 : ℝ) + 1)).toLinearIsometry.toContinuousLinearMap
    let AH := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 2)
    referenceCircleSymmetricCoefficientFacts g₀ fref P J F G S δ ρ alpha reaction →
    R fHigh = f.val → W =ᵐ[timeMeasure T] (fun t => B (V t)) →
    -ρ ≤ σ → σ + T ≤ ρ → (∀ t ∈ Icc 0 T, ‖L (W t)‖ ≤ ρ) →
    ∃ (aHigh : timeL2 (TensorHs g₀ 0 0 (((k + 1 : ℕ) : ℝ) + 2)) T)
      (bHigh : timeL2 (CircleHsPi g₀ (Fin n) (((k + 1 : ℕ) : ℝ) + 2)) T),
      (fun t => AH (aHigh t)) =ᵐ[timeMeasure T]
        (fun t => alpha f (σ + t) (L (W t))) ∧
      (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => AH) (bHigh t))
        =ᵐ[timeMeasure T] (fun t => reaction f (σ + t) (L (W t))) := by
  intro R L B K₀ P J AH hcoeff hf hWV hσlo hσhi hbound
  let V₃ := R.compLpL 2 (timeMeasure T) V
  let w := fun t => L (W t)
  obtain ⟨hw, hVw, _⟩ :=
    reference_seed_state_projection g₀ k T fHigh f.val V W hW hf hWV
  obtain ⟨a₂, b₂, ha₂, hb₂⟩ := reference_exists_h2_coefficients_timeShift
    g₀ T σ fref f V₃ w hw F G hF hG hS alpha reaction
    hcoeff hVw hσlo hσhi hbound
  obtain ⟨aHigh, bHigh, _, _, haHigh, hbHigh⟩ :=
    reference_exists_successor_coefficients_timeShift g₀ k T σ fref f fHigh V W hW
      F G hF hG hS alpha reaction a₂ b₂ (Lp.memLp a₂).aestronglyMeasurable (Lp.memLp b₂).aestronglyMeasurable
      hcoeff hf hWV hσlo hσhi hbound ha₂ hb₂
  exact ⟨aHigh, bHigh, haHigh, hbHigh⟩

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TimeSobolev QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion
  (referenceCircleSymmetricCoefficientFacts)

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TimeSobolev QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion
  (referenceCircleSymmetricCoefficientFacts)

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TimeSobolev QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion
  (referenceCircleSymmetricCoefficientFacts)

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TimeSobolev QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem reference_shifted_principalCoefficient_tendstoUniformlyOn
    {X : Type*} {n : ℕ} {l : Filter X}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (T : ℝ)
    (P : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2) →L[ℝ]
      CircleHsPi g₀ (Fin n ⊕ Fin n) 1)
    (J : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) →L[ℝ]
      CircleHsPi g₀ (Fin n ⊕ Fin n) 1)
    (σ : X → ℝ) (σ₀ : ℝ) (hσ : Tendsto σ l (𝓝 σ₀))
    (fref : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    {δ ρ : ℝ} (f : X → Metric.closedBall fref δ) (f₀ : Metric.closedBall fref δ)
    (w : X → ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1))
    (w₀ : ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1))
    (hf : Tendsto (fun x => (f x).val) l (𝓝 f₀.val))
    (hw₀ : ContinuousOn w₀ (Icc 0 T))
    (hw : TendstoUniformlyOn w w₀ l (Icc 0 T))
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    {S : Set (Option (Fin n ⊕ Fin n) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F S) (hS : IsOpen S)
    (alpha : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g₀ 0 0 1)
    (reaction : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g₀ (Fin n) 1)
    (hcoeff : referenceCircleSymmetricCoefficientFacts g₀ fref P J F G S δ ρ alpha reaction)
    (hgood : ∀ᶠ x in l, -ρ ≤ σ x ∧ σ x + T ≤ ρ ∧
      ∀ t ∈ Icc 0 T, ‖w x t‖ ≤ ρ)
    (hσlo : -ρ ≤ σ₀) (hσhi : σ₀ + T ≤ ρ)
    (hbound₀ : ∀ t ∈ Icc 0 T, ‖w₀ t‖ ≤ ρ) :
    TendstoUniformlyOn (fun x t => alpha (f x) (σ x + t) (w x t))
      (fun t => alpha f₀ (σ₀ + t) (w₀ t)) l (Icc 0 T) := by
  exact DifferentialGeometry.Analysis.Parabolic.tendstoUniformlyOn_principalCoefficient
    g₀ T P J σ σ₀ hσ fref f f₀ w w₀ hf hw₀ hw F G hF hS alpha reaction
    ⟨hcoeff.1, hcoeff.2.1, hcoeff.2.2⟩ hgood hσlo hσhi hbound₀

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff _root_.Topology ENNReal

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion
  (referenceCircleSymmetricCoefficientFacts)

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TimeSobolev QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem reference_shifted_principalCoefficient_tendsto_top
    {X : Type*} {n : ℕ} {l : Filter X}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (T : ℝ)
    (P : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2) →L[ℝ]
      CircleHsPi g₀ (Fin n ⊕ Fin n) 1)
    (J : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) →L[ℝ]
      CircleHsPi g₀ (Fin n ⊕ Fin n) 1)
    (σ : X → ℝ) (σ₀ : ℝ) (hσ : Tendsto σ l (𝓝 σ₀))
    (fref : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    {δ ρ : ℝ} (f : X → Metric.closedBall fref δ) (f₀ : Metric.closedBall fref δ)
    (w : X → ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1))
    (w₀ : ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1))
    (hf : Tendsto (fun x => (f x).val) l (𝓝 f₀.val))
    (hw₀ : ContinuousOn w₀ (Icc 0 T))
    (hw : TendstoUniformlyOn w w₀ l (Icc 0 T))
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    {S : Set (Option (Fin n ⊕ Fin n) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F S) (hS : IsOpen S)
    (alpha : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g₀ 0 0 1)
    (reaction : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g₀ (Fin n) 1)
    (hcoeff : referenceCircleSymmetricCoefficientFacts g₀ fref P J F G S δ ρ alpha reaction)
    (hgood : ∀ᶠ x in l, -ρ ≤ σ x ∧ σ x + T ≤ ρ ∧
      ∀ t ∈ Icc 0 T, ‖w x t‖ ≤ ρ)
    (hσlo : -ρ ≤ σ₀) (hσhi : σ₀ + T ≤ ρ)
    (hbound₀ : ∀ t ∈ Icc 0 T, ‖w₀ t‖ ≤ ρ)
    (aTop : X → Lp (TensorHs g₀ 0 0 1) ∞ (timeMeasure T))
    (aTop₀ : Lp (TensorHs g₀ 0 0 1) ∞ (timeMeasure T))
    (haTop : ∀ x, aTop x =ᵐ[timeMeasure T]
      (fun t => alpha (f x) (σ x + t) (w x t)))
    (haTop₀ : aTop₀ =ᵐ[timeMeasure T] (fun t => alpha f₀ (σ₀ + t) (w₀ t))) :
    Tendsto aTop l (𝓝 aTop₀) := by
  exact DifferentialGeometry.Analysis.Parabolic.tendsto_top_principalCoefficient
    g₀ T P J σ σ₀ hσ fref f f₀ w w₀ hf hw₀ hw F G hF hS alpha reaction
    ⟨hcoeff.1, hcoeff.2.1, hcoeff.2.2⟩ hgood hσlo hσhi hbound₀ aTop aTop₀ haTop haTop₀

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion
  (referenceCircleSymmetricCoefficientFacts)

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TimeSobolev QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem reference_selected_driftCoefficient_tendsto_timeShift
    {X : Type*} {n : ℕ} {l : Filter X}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ)
    (σ : X → ℝ) (σ₀ : ℝ) (hσ : Tendsto σ l (𝓝 σ₀))
    (fcenter : CircleHsPi g₀ (Fin n) (((k + 1 + 2 : ℕ) : ℝ) + 1))
    (Δ : X → CircleHsPi g₀ (Fin n) (((k + 1 + 2 : ℕ) : ℝ) + 1))
    (Δ₀ : CircleHsPi g₀ (Fin n) (((k + 1 + 2 : ℕ) : ℝ) + 1))
    (hΔ : Tendsto Δ l (𝓝 Δ₀))
    (fref : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    {δ ρ : ℝ}
    (f : X → Metric.closedBall fref δ) (f₀ : Metric.closedBall fref δ)
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    {S : Set (Option (Fin n ⊕ Fin n) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F S) (hG : ContDiffOn ℝ ∞ G S) (hS : IsOpen S)
    (alpha : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g₀ 0 0 1)
    (reaction : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g₀ (Fin n) 1)
    (V : X → timeL2
      (CircleHsPi g₀ (Fin n) (((k + 1 + 2 : ℕ) : ℝ) + 1)) T)
    (V₀ : timeL2 (CircleHsPi g₀ (Fin n) (((k + 1 + 2 : ℕ) : ℝ) + 1)) T)
    (W : X → ℝ → CircleHsPi g₀ (Fin n) (((k + 1 + 1 : ℕ) : ℝ) + 1))
    (W₀ : ℝ → CircleHsPi g₀ (Fin n) (((k + 1 + 1 : ℕ) : ℝ) + 1))
    (a : X → timeL2 (TensorHs g₀ 0 0 (((k + 1 : ℕ) : ℝ) + 2)) T)
    (a₀ : timeL2 (TensorHs g₀ 0 0 (((k + 1 : ℕ) : ℝ) + 2)) T)
    (b : X → timeL2 (CircleHsPi g₀ (Fin n) (((k + 1 : ℕ) : ℝ) + 2)) T)
    (b₀ : timeL2 (CircleHsPi g₀ (Fin n) (((k + 1 : ℕ) : ℝ) + 2)) T)
    (hV : Tendsto V l (𝓝 V₀))
    (hW₀ : ContinuousOn W₀ (Icc 0 T))
    (hW : TendstoUniformlyOn W W₀ l (Icc 0 T)) :
    let R := circleHsPiInclusion g₀ (Fin n)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        ((1 : ℕ) : ℝ) + 2 ≤ ((k + 1 + 2 : ℕ) : ℝ) + 1)
    let L := circleHsPiInclusion g₀ (Fin n)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        ((1 : ℕ) : ℝ) + 1 ≤ ((k + 1 + 1 : ℕ) : ℝ) + 1)
    let B := circleHsPiInclusion g₀ (Fin n)
      (by push_cast; linarith :
        ((k + 1 + 1 : ℕ) : ℝ) + 1 ≤ ((k + 1 + 2 : ℕ) : ℝ) + 1)
    let K₀ := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : (1 : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let P := (circleFirstJet (ι := Fin n) g₀).comp K₀
    let J := (circleFirstJet (ι := Fin n) g₀).comp (circleHsPiCongr g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 = (1 : ℝ) + 1)).toLinearIsometry.toContinuousLinearMap
    let AH := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 2)
    referenceCircleSymmetricCoefficientFacts g₀ fref P J F G S δ ρ alpha reaction →
    (∀ x, R (fcenter + Δ x) = (f x).val) → R (fcenter + Δ₀) = f₀.val →
    (∀ x, W x =ᵐ[timeMeasure T] fun t => B (V x t)) →
    W₀ =ᵐ[timeMeasure T] (fun t => B (V₀ t)) →
    (∀ᶠ x in l, -ρ ≤ σ x ∧ σ x + T ≤ ρ ∧
      ∀ t ∈ Icc 0 T, ‖L (W x t)‖ ≤ ρ) →
    -ρ ≤ σ₀ → σ₀ + T ≤ ρ → (∀ t ∈ Icc 0 T, ‖L (W₀ t)‖ ≤ ρ) →
    (∀ᶠ x in l, (fun t => AH (a x t)) =ᵐ[timeMeasure T]
      (fun t => alpha (f x) (σ x + t) (L (W x t)))) →
    (fun t => AH (a₀ t)) =ᵐ[timeMeasure T]
      (fun t => alpha f₀ (σ₀ + t) (L (W₀ t))) →
    (∀ᶠ x in l, (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => AH) (b x t))
      =ᵐ[timeMeasure T] (fun t => reaction (f x) (σ x + t) (L (W x t)))) →
    (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => AH) (b₀ t))
      =ᵐ[timeMeasure T] (fun t => reaction f₀ (σ₀ + t) (L (W₀ t))) →
    let N := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        ((1 : ℕ) : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) + 2)
    let D := (((k + 2 : ℕ) : ℝ) • N).compLpL 2 (timeMeasure T)
    Tendsto (fun x => D (a x)) l (𝓝 (D a₀)) ∧
      (∀ x, D (a x) =ᵐ[timeMeasure T]
        (fun t => ((k + 2 : ℕ) : ℝ) • N (a x t))) ∧
      D a₀ =ᵐ[timeMeasure T] (fun t => ((k + 2 : ℕ) : ℝ) • N (a₀ t)) := by
  intro R L B K₀ P J AH hcoeff hf hf₀ hWV hWV₀ hgood hσlo hσhi hbound₀ ha ha₀ hb hb₀ N D
  have hPair := reference_selected_coefficients_tendsto_timeShift
    g₀ k T σ σ₀ hσ fcenter Δ Δ₀ hΔ fref f f₀ F G hF hG hS alpha reaction
    V V₀ W W₀ a a₀ b b₀ hV hW₀ hW
    hcoeff hf hf₀ hWV hWV₀ hgood hσlo hσhi hbound₀ ha ha₀ hb hb₀
  have haT : Tendsto a l (𝓝 a₀) :=
    (continuous_fst.tendsto (a₀, b₀)).comp hPair
  refine ⟨(D.continuous.tendsto a₀).comp haT, ?_, ?_⟩
  · intro x
    exact (((k + 2 : ℕ) : ℝ) • N).coeFn_compLpL
      (p := 2) (μ := timeMeasure T) (a x)
  · exact (((k + 2 : ℕ) : ℝ) • N).coeFn_compLpL
      (p := 2) (μ := timeMeasure T) a₀

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section

open Filter MeasureTheory Set
open scoped Manifold ContDiff _root_.Topology ENNReal NNReal

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion
  (referenceCircleSymmetricCoefficientFacts)

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TensorSpectral TimeSobolev MaximalRegularity QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩
attribute [local instance] DifferentialGeometry.Analysis.Parabolic.ReferenceSolutions.vectorTensorHsNormedSpace

private theorem reference_selected_initial_coefficients_tendsto_timeShift_of_physical
    {X : Type*} {n : ℕ} {l : Filter X}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (T : ℝ) (x₀ : X)
    (σ : X → ℝ) (hσ : Tendsto σ l (𝓝 (σ x₀)))
    (fref : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    {δ ρ : ℝ} (f : X → Metric.closedBall fref δ)
    (hf : Tendsto (fun x => (f x).val) l (𝓝 (f x₀).val))
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    {S : Set (Option (Fin n ⊕ Fin n) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F S) (hG : ContDiffOn ℝ ∞ G S) (hS : IsOpen S)
    (alpha : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g₀ 0 0 1)
    (reaction : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g₀ (Fin n) 1)
    (V : X → timeL2 (CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2)) T)
    (hV : Tendsto V l (𝓝 (V x₀)))
    (W : X → ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1))
    (hW₀ : ContinuousOn (W x₀) (Icc 0 T))
    (hW : TendstoUniformlyOn W (W x₀) l (Icc 0 T))
    (a₂ : X → timeL2 (TensorHs g₀ 0 0 (((1 : ℕ) : ℝ) + 1)) T)
    (b₂ : X → timeL2 (CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1)) T) :
    let K := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let K₀ := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : (1 : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let P := (circleFirstJet (ι := Fin n) g₀).comp K₀
    let J := (circleFirstJet (ι := Fin n) g₀).comp (circleHsPiCongr g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 = (1 : ℝ) + 1)).toLinearIsometry.toContinuousLinearMap
    let A1 := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)
    referenceCircleSymmetricCoefficientFacts g₀ fref P J F G S δ ρ alpha reaction →
    (∀ x, W x =ᵐ[timeMeasure T] fun t => K (V x t)) →
    (∀ᶠ x in l, -ρ ≤ σ x ∧ σ x + T ≤ ρ ∧ ∀ t ∈ Icc 0 T, ‖W x t‖ ≤ ρ) →
    -ρ ≤ σ x₀ → σ x₀ + T ≤ ρ → (∀ t ∈ Icc 0 T, ‖W x₀ t‖ ≤ ρ) →
    (∀ x, (fun t => A1 (a₂ x t)) =ᵐ[timeMeasure T]
      (fun t => alpha (f x) (σ x + t) (W x t))) →
    (∀ x, (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => A1) (b₂ x t))
      =ᵐ[timeMeasure T] (fun t => reaction (f x) (σ x + t) (W x t))) →
    Tendsto (fun x => (a₂ x, b₂ x)) l (𝓝 (a₂ x₀, b₂ x₀)) := by
  intro K K₀ P J A1 hcoeff hWV hgood hσlo hσhi hbound₀ ha₂real hb₂real
  let R := circleHsPiInclusion g₀ (Fin n)
    (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((0 + 2 : ℕ) : ℝ) + 1)
  let L := circleHsPiInclusion g₀ (Fin n)
    (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((0 + 1 : ℕ) : ℝ) + 1)
  let N₃ := circleHsPiInclusion g₀ (Fin n)
    (by norm_num : ((0 + 2 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
  let B₃ := circleHsPiInclusion g₀ (Fin n)
    (by norm_num : ((0 + 1 : ℕ) : ℝ) + 1 ≤ ((0 + 2 : ℕ) : ℝ) + 1)
  let N₂ := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
    (by norm_num : ((0 : ℕ) : ℝ) + 2 ≤ ((1 : ℕ) : ℝ) + 1)
  let NP₂ := circleHsPiInclusion g₀ (Fin n)
    (by norm_num : ((0 : ℕ) : ℝ) + 2 ≤ ((1 : ℕ) : ℝ) + 1)
  let A₀ := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
    (by norm_num : (1 : ℝ) ≤ ((0 : ℕ) : ℝ) + 2)
  let AP₀ := circleHsPiInclusion g₀ (Fin n)
    (by norm_num : (1 : ℝ) ≤ ((0 : ℕ) : ℝ) + 2)
  let AP₁ := circleHsPiInclusion g₀ (Fin n)
    (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)
  let VN := fun x => N₃.compLpL 2 (timeMeasure T) (V x)
  let aN := fun x => N₂.compLpL 2 (timeMeasure T) (a₂ x)
  let bN := fun x => NP₂.compLpL 2 (timeMeasure T) (b₂ x)
  have hRN (v : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2)) :
      R (N₃ v) = v := by
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  have hL (v : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1)) : L v = v := by
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  have hA₀N (v : TensorHs g₀ 0 0 (((1 : ℕ) : ℝ) + 1)) :
      A₀ (N₂ v) = A1 v := by
    apply TensorHs.ext
    rfl
  have hAP₀N (v : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1)) :
      AP₀ (NP₂ v) = AP₁ v := by
    apply PiLp.ext
    intro i
    exact hA₀N (v i)
  have hfN : Tendsto (fun x => N₃ (f x).val) l (𝓝 (N₃ (f x₀).val)) :=
    (N₃.continuous.tendsto (f x₀).val).comp hf
  have hVN : Tendsto VN l (𝓝 (VN x₀)) :=
    ((N₃.compLpL 2 (timeMeasure T)).continuous.tendsto (V x₀)).comp hV
  have hBN (v : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2)) :
      B₃ (N₃ v) = K v := by
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  have hWN (x : X) : W x =ᵐ[timeMeasure T] fun t => B₃ (VN x t) :=
    (coefficientFamily_compLpL_projection_ae T N₃ B₃ K hBN (V x) (W x) (hWV x).symm).symm
  have haN (x : X) : (fun t => A₀ (aN x t)) =ᵐ[timeMeasure T]
      fun t => alpha (f x) (σ x + t) (L (W x t)) := by
    simpa only [hL] using
      coefficientFamily_compLpL_projection_ae T N₂ A₀ A1 hA₀N (a₂ x)
        (fun t => alpha (f x) (σ x + t) (W x t)) (ha₂real x)
  have hbN (x : X) : (fun t => AP₀ (bN x t)) =ᵐ[timeMeasure T]
      fun t => reaction (f x) (σ x + t) (L (W x t)) := by
    simpa only [hL] using
      coefficientFamily_compLpL_projection_ae T NP₂ AP₀ AP₁ hAP₀N (b₂ x)
        (fun t => reaction (f x) (σ x + t) (W x t)) (hb₂real x)
  have hpairN := reference_selected_h2_coefficients_tendsto_timeShift
    g₀ T σ (σ x₀) hσ 0 (fun x => N₃ (f x).val) (N₃ (f x₀).val) hfN fref f (f x₀)
    F G hF hG hS alpha reaction VN (VN x₀) W (W x₀)
    aN (aN x₀) bN (bN x₀) hVN hW₀ hW hcoeff
    (by intro x; simpa only [zero_add] using hRN (f x).val)
    (by simpa only [zero_add] using hRN (f x₀).val) hWN (hWN x₀)
    (by
      change ∀ᶠ x in l, -ρ ≤ σ x ∧ σ x + T ≤ ρ ∧ ∀ t ∈ Icc 0 T, ‖L (W x t)‖ ≤ ρ
      simpa only [hL] using hgood)
    hσlo hσhi (by
      change ∀ t ∈ Icc 0 T, ‖L (W x₀ t)‖ ≤ ρ
      simpa only [hL] using hbound₀)
    (Eventually.of_forall haN) (haN x₀) (Eventually.of_forall hbN) (hbN x₀)
  have haNlim : Tendsto aN l (𝓝 (aN x₀)) := (continuous_fst.tendsto _).comp hpairN
  have hbNlim : Tendsto bN l (𝓝 (bN x₀)) := (continuous_snd.tendsto _).comp hpairN
  let Q₂ := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((0 : ℕ) : ℝ) + 2)
  let QP₂ := circleHsPiInclusion g₀ (Fin n)
    (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((0 : ℕ) : ℝ) + 2)
  have haReturn (x : X) : Q₂.compLpL 2 (timeMeasure T) (aN x) = a₂ x :=
    coefficientFamily_compLpL_leftInverse T N₂ Q₂ (fun v => by apply TensorHs.ext; rfl) (a₂ x)
  have ha₂lim : Tendsto a₂ l (𝓝 (a₂ x₀)) := coefficientFamily_tendsto_compLpL T x₀ Q₂ aN a₂ haReturn haNlim
  have hbReturn (x : X) : QP₂.compLpL 2 (timeMeasure T) (bN x) = b₂ x :=
    coefficientFamily_compLpL_leftInverse T NP₂ QP₂ (fun v => by
      apply PiLp.ext
      intro i
      apply TensorHs.ext
      rfl) (b₂ x)
  have hb₂lim : Tendsto b₂ l (𝓝 (b₂ x₀)) := coefficientFamily_tendsto_compLpL T x₀ QP₂ bN b₂ hbReturn hbNlim
  exact ha₂lim.prodMk_nhds hb₂lim


private theorem reference_selected_initial_coefficients_tendsto_timeShift
    {X : Type*} {n : ℕ} {l : Filter X}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (T : ℝ) (x₀ : X)
    (σ : X → ℝ) (hσ : Tendsto σ l (𝓝 (σ x₀)))
    (fref : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    {δ ρ : ℝ} (f : X → Metric.closedBall fref δ)
    (hf : Tendsto (fun x => (f x).val) l (𝓝 (f x₀).val))
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    {S : Set (Option (Fin n ⊕ Fin n) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F S) (hG : ContDiffOn ℝ ∞ G S) (hS : IsOpen S)
    (alpha : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g₀ 0 0 1)
    (reaction : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g₀ (Fin n) 1)
    (V : X → timeL2 (CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2)) T)
    (hV : Tendsto V l (𝓝 (V x₀)))
    (W : X → ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1))
    (hW₀ : ContinuousOn (W x₀) (Icc 0 T))
    (hW : TendstoUniformlyOn W (W x₀) l (Icc 0 T))
    (a₂ : X → timeL2 (TensorHs g₀ 0 0 (((1 : ℕ) : ℝ) + 1)) T)
    (b₂ : X → timeL2 (CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1)) T) :
    let K := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let K₀ := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : (1 : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let P := (circleFirstJet (ι := Fin n) g₀).comp K₀
    let J := (circleFirstJet (ι := Fin n) g₀).comp (circleHsPiCongr g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 = (1 : ℝ) + 1)).toLinearIsometry.toContinuousLinearMap
    let AH := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)
    let C := tensorHsCongrL g₀ 0 0 (Nat.cast_one.symm : (1 : ℝ) = ((1 : ℕ) : ℝ))
    let Cpi := circleHsPiCongr g₀ (Fin n) (Nat.cast_one.symm : (1 : ℝ) = ((1 : ℕ) : ℝ))
    referenceCircleSymmetricCoefficientFacts g₀ fref P J F G S δ ρ alpha reaction →
    (∀ x, W x =ᵐ[timeMeasure T] fun t => K (V x t)) →
    (∀ᶠ x in l, -ρ ≤ σ x ∧ σ x + T ≤ ρ ∧ ∀ t ∈ Icc 0 T, ‖W x t‖ ≤ ρ) →
    -ρ ≤ σ x₀ → σ x₀ + T ≤ ρ → (∀ t ∈ Icc 0 T, ‖W x₀ t‖ ≤ ρ) →
    (∀ x, (fun t => AH (a₂ x t)) =ᵐ[timeMeasure T]
      (fun t => C (alpha (f x) (σ x + t) (W x t)))) →
    (∀ x, (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => AH) (b₂ x t))
      =ᵐ[timeMeasure T] (fun t => Cpi (reaction (f x) (σ x + t) (W x t)))) →
    Tendsto (fun x => (a₂ x, b₂ x)) l (𝓝 (a₂ x₀, b₂ x₀)) := by
  intro K K₀ P J AH C Cpi hcoeff hWV hgood hσlo hσhi hbound₀ ha₂ hb₂
  let A1 := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
    (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)
  have hCA (v : TensorHs g₀ 0 0 (((1 : ℕ) : ℝ) + 1)) : C (A1 v) = AH v := by
    have hcongr {a b : ℝ} (h : a = b) (u : TensorHs g₀ 0 0 a) :
        (tensorHsCongrL g₀ 0 0 h u).coeff = u.coeff := by
      cases h
      rfl
    apply TensorHs.ext
    exact hcongr _ _
  have hCpiA (v : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1)) :
      Cpi (ContinuousLinearMap.piLpMap (𝕜 := ℝ) 2 (fun _ : Fin n => A1) v) =
        ContinuousLinearMap.piLpMap (𝕜 := ℝ) 2 (fun _ : Fin n => AH) v := by
    apply PiLp.ext
    intro i
    change C (A1 (v i)) = AH (v i)
    exact hCA (v i)
  have ha₂real (x : X) : (fun t => A1 (a₂ x t)) =ᵐ[timeMeasure T]
      (fun t => alpha (f x) (σ x + t) (W x t)) := by
    filter_upwards [ha₂ x] with t ht
    apply (tensorHsCongr g₀ 0 0
      (Nat.cast_one.symm : (1 : ℝ) = ((1 : ℕ) : ℝ))).injective
    change C (A1 (a₂ x t)) = C (alpha (f x) (σ x + t) (W x t))
    rw [hCA]
    exact ht
  have hb₂real (x : X) :
      (fun t => ContinuousLinearMap.piLpMap (𝕜 := ℝ) 2 (fun _ : Fin n => A1) (b₂ x t))
        =ᵐ[timeMeasure T] (fun t => reaction (f x) (σ x + t) (W x t)) := by
    filter_upwards [hb₂ x] with t ht
    apply Cpi.injective
    rw [hCpiA]
    exact ht
  exact reference_selected_initial_coefficients_tendsto_timeShift_of_physical
    (X := X) (n := n) (l := l) g₀ T x₀ σ hσ fref f hf F G hF hG hS
    alpha reaction V hV W hW₀ hW a₂ b₂
    hcoeff hWV hgood hσlo hσhi hbound₀ ha₂real hb₂real

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff _root_.Topology ENNReal
namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion
  (referenceCircleSymmetricCoefficientFacts)
open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TimeSobolev QuasiLinear
private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem reference_high_principal_continuous_representative
    {n : ℕ}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T σ : ℝ)
    (fref : CircleHsPi g (Fin n) (((1 : ℕ) : ℝ) + 2))
    {δ ρ : ℝ} (f : Metric.closedBall fref δ)
    (fHigh : CircleHsPi g (Fin n) (((k + 1 + 1 : ℕ) : ℝ) + 1))
    (W : ℝ → CircleHsPi g (Fin n) (((k + 1 + 1 : ℕ) : ℝ) + 1))
    (hW : ContinuousOn W (Icc 0 T))
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    {S : Set (Option (Fin n ⊕ Fin n) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F S) (hS : IsOpen S)
    (alpha : Metric.closedBall fref δ → ℝ →
      CircleHsPi g (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g 0 0 1)
    (reaction : Metric.closedBall fref δ → ℝ →
      CircleHsPi g (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g (Fin n) 1) :
    let R := circleHsPiInclusion g (Fin n)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        ((1 : ℕ) : ℝ) + 2 ≤ ((k + 1 + 1 : ℕ) : ℝ) + 1)
    let L := circleHsPiInclusion g (Fin n)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        ((1 : ℕ) : ℝ) + 1 ≤ ((k + 1 + 1 : ℕ) : ℝ) + 1)
    let K₀ := circleHsPiInclusion g (Fin n)
      (by norm_num : (1 : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let P := (circleFirstJet (ι := Fin n) g).comp K₀
    let J := (circleFirstJet (ι := Fin n) g).comp (circleHsPiCongr g (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 = (1 : ℝ) + 1)).toLinearIsometry.toContinuousLinearMap
    let E := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; rfl : ((k + 1 : ℕ) : ℝ) + 1 ≤ ((k + 1 + 1 : ℕ) : ℝ)))
    let q := fun t => E (AddCircle.scalarHsTimeFirstJet g (k + 1 + 1)
      (σ + t, fHigh + W t))
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1)
    let Q := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) => A)
    referenceCircleSymmetricCoefficientFacts g fref P J F G S δ ρ alpha reaction →
    R fHigh = f.val → -ρ ≤ σ → σ + T ≤ ρ →
    (∀ t ∈ Icc 0 T, ‖L (W t)‖ ≤ ρ) →
    ContinuousOn q (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, range (scalarH1PiToContinuous g (Q (q t))) ⊆ S) ∧
      ∃ a : ℝ → TensorHs g 0 0 (((k + 1 : ℕ) : ℝ) + 1),
        ContinuousOn a (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, A (a t) = alpha f (σ + t) (L (W t))) ∧
        ∀ t ∈ Icc 0 T, ∀ z, scalarH1ToContinuous g (A (a t)) z =
          F (scalarH1PiToContinuous g (Q (q t)) z) := by
  intro R L K₀ P J E q A Q hcoeff hf hσlo hσhi hbound
  have hq : ContinuousOn q (Icc 0 T) :=
    E.continuous.comp_continuousOn
      ((AddCircle.scalarHsTimeFirstJet g (k + 1 + 1)).continuous.comp_continuousOn
        ((continuousOn_const.add continuousOn_id).prodMk (continuousOn_const.add hW)))
  have hproject (t : ℝ) : Q (q t) =
      scalarH1TimeCoordinate g (σ + t, P f.val + J (L (W t))) := by
    have h := reference_scalarHsTimeFirstJet_projection g (k + 1 + 1) (by omega)
      (σ + t) fHigh (W t) f.val (L (W t)) hf rfl
    refine Eq.trans ?_ h
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  have htime (t : ℝ) (ht : t ∈ Icc 0 T) : σ + t ∈ Icc (-ρ) ρ := by
    constructor <;> linarith [ht.1, ht.2]
  have hRange : ∀ t ∈ Icc 0 T, range (scalarH1PiToContinuous g (Q (q t))) ⊆ S := by
    intro t ht
    rw [hproject]
    exact hcoeff.1 f (σ + t) (htime t ht) (L (W t)) (hbound t ht)
  obtain ⟨ac, hac, heval⟩ := AddCircle.exists_continuousOn_scalarHs_composition
    g (k + 1) F hF hS q hq hRange
  refine ⟨hq, hRange, ac, hac, ?_, heval⟩
  intro t ht
  apply scalarH1ToContinuous_injective g
  apply ContinuousMap.ext
  intro z
  rw [heval t ht z, hproject]
  have hcoords : scalarH1PiToContinuous g
      (scalarH1TimeCoordinate g (σ + t, P f.val + J (L (W t)))) z =
      (fun i => match i with
        | none => σ + t
        | some i => scalarH1ToContinuous g ((P f.val) i + (J (L (W t))) i) z) := by
    funext i
    cases i with
    | none => exact scalarH1TimeCoordinate_eval_none g _ _
    | some i => rfl
  rw [hcoords]
  exact (hcoeff.2.1 f (σ + t) (htime t ht) (L (W t)) (hbound t ht) z).symm

end DifferentialGeometry.Analysis.Parabolic
end

noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff _root_.Topology ENNReal
namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion
  (referenceCircleSymmetricCoefficientFacts)
open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TimeSobolev QuasiLinear
private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem reference_shifted_high_principal_exists_tendsto_top
    {X : Type*} {n : ℕ} {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ) (x₀ : X)
    (σ : X → ℝ) (hσ : Tendsto σ l (𝓝 (σ x₀)))
    (fref : CircleHsPi g (Fin n) (((1 : ℕ) : ℝ) + 2))
    {δ ρ : ℝ} (f : X → Metric.closedBall fref δ)
    (fHigh : X → CircleHsPi g (Fin n) (((k + 1 + 1 : ℕ) : ℝ) + 1))
    (W : X → ℝ → CircleHsPi g (Fin n) (((k + 1 + 1 : ℕ) : ℝ) + 1))
    (hW : ∀ x, ContinuousOn (W x) (Icc 0 T))
    (hfHigh : Tendsto fHigh l (𝓝 (fHigh x₀)))
    (hWlim : TendstoUniformlyOn W (W x₀) l (Icc 0 T))
    {sA : ℝ} (hA : ((k + 1 : ℕ) : ℝ) + 1 ≤ sA)
    (aHigh : X → timeL2 (TensorHs g 0 0 sA) T)
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    {S : Set (Option (Fin n ⊕ Fin n) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F S) (hS : IsOpen S)
    (alpha : Metric.closedBall fref δ → ℝ →
      CircleHsPi g (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g 0 0 1)
    (reaction : Metric.closedBall fref δ → ℝ →
      CircleHsPi g (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g (Fin n) 1) :
    let R := circleHsPiInclusion g (Fin n)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        ((1 : ℕ) : ℝ) + 2 ≤ ((k + 1 + 1 : ℕ) : ℝ) + 1)
    let L := circleHsPiInclusion g (Fin n)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        ((1 : ℕ) : ℝ) + 1 ≤ ((k + 1 + 1 : ℕ) : ℝ) + 1)
    let K₀ := circleHsPiInclusion g (Fin n)
      (by norm_num : (1 : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let P := (circleFirstJet (ι := Fin n) g).comp K₀
    let J := (circleFirstJet (ι := Fin n) g).comp (circleHsPiCongr g (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 = (1 : ℝ) + 1)).toLinearIsometry.toContinuousLinearMap
    let AH := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) (k + 1); linarith : (1 : ℝ) ≤ sA)
    let C := tensorHsInclusion (g := g) (r := 0) (s := 0)
      hA
    referenceCircleSymmetricCoefficientFacts g fref P J F G S δ ρ alpha reaction →
    (∀ x, R (fHigh x) = (f x).val) →
    (∀ x, -ρ ≤ σ x ∧ σ x + T ≤ ρ ∧ ∀ t ∈ Icc 0 T, ‖L (W x t)‖ ≤ ρ) →
    (∀ x, (fun t => AH (aHigh x t)) =ᵐ[timeMeasure T]
      (fun t => alpha (f x) (σ x + t) (L (W x t)))) →
    ∃ aTop : X → Lp (TensorHs g 0 0 (((k + 1 : ℕ) : ℝ) + 1)) ∞ (timeMeasure T),
      (∀ x, aTop x =ᵐ[timeMeasure T] fun t => C (aHigh x t)) ∧
      Tendsto aTop l (𝓝 (aTop x₀)) := by
  classical
  intro R L K₀ P J AH C hcoeff hf hgood haHigh
  let E := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; rfl : ((k + 1 : ℕ) : ℝ) + 1 ≤ ((k + 1 + 1 : ℕ) : ℝ)))
  let q := fun x t => E (AddCircle.scalarHsTimeFirstJet g (k + 1 + 1)
    (σ x + t, fHigh x + W x t))
  let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
      (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1)
  let Q := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) => A)
  have hrep (x : X) := reference_high_principal_continuous_representative
    g k T (σ x) fref (f x) (fHigh x) (W x) (hW x) F G hF hS
    alpha reaction hcoeff (hf x) (hgood x).1 (hgood x).2.1 (hgood x).2.2
  have hq (x : X) : ContinuousOn (q x) (Icc 0 T) := (hrep x).1
  have hRange (x : X) : ∀ t ∈ Icc 0 T,
      range (scalarH1PiToContinuous g (Q (q x t))) ⊆ S := (hrep x).2.1
  choose ac hac hactual heval using fun x => (hrep x).2.2
  let Hjet := E.comp (AddCircle.scalarHsTimeFirstJet (ι := Fin n) g (k + 1 + 1))
  let Atime := Hjet.comp (ContinuousLinearMap.inl ℝ ℝ _)
  let Astate := Hjet.comp (ContinuousLinearMap.inr ℝ ℝ _)
  have hstate : TendstoUniformlyOn (fun x t => fHigh x + W x t)
      (fun t => fHigh x₀ + W x₀ t) l (Icc 0 T) :=
    (hfHigh.tendstoUniformlyOn_const (Icc 0 T)).add hWlim
  have hshift := ((Atime.continuous.tendsto (σ x₀)).comp hσ).tendstoUniformlyOn_const (Icc 0 T)
  have htime : TendstoUniformlyOn (fun (_ : X) t => Atime t)
      (fun t => Atime t) l (Icc 0 T) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε
  have heq (s t : ℝ)
      (v : CircleHsPi g (Fin n) (((k + 1 + 1 : ℕ) : ℝ) + 1)) :
      Atime s + Atime t + Astate v = Hjet (s + t, v) := by
    change Hjet (s, 0) + Hjet (t, 0) + Hjet (0, v) = Hjet (s + t, v)
    rw [← map_add, ← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  have hqlim : TendstoUniformlyOn q (q x₀) l (Icc 0 T) := by
    have h := (hshift.add htime).add (Astate.uniformContinuous.comp_tendstoUniformlyOn hstate)
    change TendstoUniformlyOn
      (fun x t => Atime (σ x) + Atime t + Astate (fHigh x + W x t))
      (fun t => Atime (σ x₀) + Atime t + Astate (fHigh x₀ + W x₀ t)) l (Icc 0 T) at h
    simpa only [heq, Hjet, ContinuousLinearMap.comp_apply, q] using h
  have haclim : TendstoUniformlyOn ac (ac x₀) l (Icc 0 T) :=
    AddCircle.tendstoUniformlyOn_scalarHs_composition_of_isCompact_image
      g (k + 1) F hF hS q (q x₀) ac (ac x₀)
      (isCompact_Icc.image_of_continuousOn (hq x₀)) hqlim (hRange x₀)
      (Eventually.of_forall heval) (heval x₀)
  have hmem (x : X) : MemLp (ac x) ∞ (timeMeasure T) :=
    (hac x).memLp_top_of_isCompact isCompact_Icc measurableSet_Icc
  let aTop := fun x => (hmem x).toLp (ac x)
  have htop (x : X) : aTop x =ᵐ[timeMeasure T] ac x := (hmem x).coeFn_toLp
  refine ⟨aTop, ?_, ?_⟩
  · intro x
    filter_upwards [htop x, haHigh x, ae_restrict_mem measurableSet_Icc] with t hat ht htt
    rw [hat]
    apply tensorHsInclusion_injective (g := g) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1)
    change A (ac x t) = A (C (aHigh x t))
    rw [hactual x t htt, ← ht]
    apply TensorHs.ext
    rfl
  · exact Lp.tendsto_top_of_tendstoUniformlyOn (ae_restrict_mem measurableSet_Icc)
      aTop (aTop x₀) ac (ac x₀) htop (htop x₀) haclim

end DifferentialGeometry.Analysis.Parabolic
end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff _root_.Topology ENNReal

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion
  (referenceCircleSymmetricCoefficientFacts)

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TimeSobolev QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem reference_successor_principal_exists_tendsto_top
    {X : Type*} {n : ℕ} {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ) (x₀ : X)
    (σ : X → ℝ) (hσ : Tendsto σ l (𝓝 (σ x₀)))
    (fref : CircleHsPi g (Fin n) (((1 : ℕ) : ℝ) + 2))
    {δ ρ : ℝ} (f : X → Metric.closedBall fref δ)
    (fHigh : X → CircleHsPi g (Fin n) (((k + 3 : ℕ) : ℝ) + 2))
    (W : X → ℝ → CircleHsPi g (Fin n) (((k + 2 : ℕ) : ℝ) + 2))
    (hW : ∀ x, ContinuousOn (W x) (Icc 0 T))
    (hfHigh : Tendsto fHigh l (𝓝 (fHigh x₀)))
    (hWlim : TendstoUniformlyOn W (W x₀) l (Icc 0 T))
    (aHigh : X → timeL2 (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) T)
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    {S : Set (Option (Fin n ⊕ Fin n) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F S) (hS : IsOpen S)
    (alpha : Metric.closedBall fref δ → ℝ →
      CircleHsPi g (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g 0 0 1)
    (reaction : Metric.closedBall fref δ → ℝ →
      CircleHsPi g (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g (Fin n) 1) :
    let R := circleHsPiInclusion g (Fin n)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        ((1 : ℕ) : ℝ) + 2 ≤ ((k + 3 : ℕ) : ℝ) + 2)
    let L := circleHsPiInclusion g (Fin n)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        ((1 : ℕ) : ℝ) + 1 ≤ ((k + 2 : ℕ) : ℝ) + 2)
    let K₀ := circleHsPiInclusion g (Fin n)
      (by norm_num : (1 : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let P := (circleFirstJet (ι := Fin n) g).comp K₀
    let J := (circleFirstJet (ι := Fin n) g).comp (circleHsPiCongr g (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 = (1 : ℝ) + 1)).toLinearIsometry.toContinuousLinearMap
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        (1 : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    referenceCircleSymmetricCoefficientFacts g fref P J F G S δ ρ alpha reaction →
    (∀ x, R (fHigh x) = (f x).val) →
    (∀ x, -ρ ≤ σ x ∧ σ x + T ≤ ρ ∧ ∀ t ∈ Icc 0 T, ‖L (W x t)‖ ≤ ρ) →
    (∀ x, (fun t => A (aHigh x t)) =ᵐ[timeMeasure T]
      (fun t => alpha (f x) (σ x + t) (L (W x t)))) →
    ∃ aTop : X → Lp (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) ∞ (timeMeasure T),
      (∀ x, aTop x =ᵐ[timeMeasure T] aHigh x) ∧
      Tendsto aTop l (𝓝 (aTop x₀)) := by
  intro R L K₀ P J A hcoeff hf hgood haHigh
  let E := circleHsPiInclusion g (Fin n)
    (by push_cast; linarith :
      ((k + 1 + 1 + 1 : ℕ) : ℝ) + 1 ≤ ((k + 2 : ℕ) : ℝ) + 2)
  let B := circleHsPiInclusion g (Fin n)
    (by push_cast; linarith :
      ((k + 1 + 1 + 1 : ℕ) : ℝ) + 1 ≤ ((k + 3 : ℕ) : ℝ) + 2)
  let Rg := circleHsPiInclusion g (Fin n)
    (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
      ((1 : ℕ) : ℝ) + 2 ≤ ((k + 1 + 1 + 1 : ℕ) : ℝ) + 1)
  let Lg := circleHsPiInclusion g (Fin n)
    (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
      ((1 : ℕ) : ℝ) + 1 ≤ ((k + 1 + 1 + 1 : ℕ) : ℝ) + 1)
  have hRB (v : CircleHsPi g (Fin n) (((k + 3 : ℕ) : ℝ) + 2)) :
      Rg (B v) = R v := by
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  have hLE (v : CircleHsPi g (Fin n) (((k + 2 : ℕ) : ℝ) + 2)) :
      Lg (E v) = L v := by
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  have hfg : Tendsto (fun x => B (fHigh x)) l (𝓝 (B (fHigh x₀))) :=
    (B.continuous.tendsto (fHigh x₀)).comp hfHigh
  have hWg : TendstoUniformlyOn (fun x t => E (W x t))
      (fun t => E (W x₀ t)) l (Icc 0 T) :=
    E.uniformContinuous.comp_tendstoUniformlyOn hWlim
  obtain ⟨aRaw, haRaw, hRawlim⟩ :=
    reference_shifted_high_principal_exists_tendsto_top
      g (k + 1) T x₀ σ hσ fref f (fun x => B (fHigh x)) (fun x t => E (W x t))
      (fun x => E.continuous.comp_continuousOn (hW x)) hfg hWg
      (by push_cast; linarith : ((k + 1 + 1 : ℕ) : ℝ) + 1 ≤ ((k + 3 : ℕ) : ℝ))
      aHigh F G hF hS alpha reaction hcoeff
      (fun x => (hRB (fHigh x)).trans (hf x))
      (fun x => ⟨(hgood x).1, (hgood x).2.1, fun t ht => by
        change ‖Lg (E (W x t))‖ ≤ ρ
        rw [hLE]
        exact (hgood x).2.2 t ht⟩)
      (fun x => by
        filter_upwards [haHigh x] with t ht
        change A (aHigh x t) = alpha (f x) (σ x + t) (Lg (E (W x t)))
        rw [hLE]
        exact ht)
  let C := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by push_cast; linarith : ((k + 3 : ℕ) : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) + 1)
  let aTop := fun x => C.compLpL ∞ (timeMeasure T) (aRaw x)
  refine ⟨aTop, ?_, ?_⟩
  · intro x
    filter_upwards [C.coeFn_compLpL (aRaw x), haRaw x] with t hct hat
    change C.compLpL ∞ (timeMeasure T) (aRaw x) t = aHigh x t
    rw [hct, hat]
    apply TensorHs.ext
    rfl
  · exact ((C.compLpL ∞ (timeMeasure T)).continuous.tendsto (aRaw x₀)).comp hRawlim

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff _root_.Topology ENNReal

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion
  (referenceCircleSymmetricCoefficientFacts)

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TimeSobolev QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem reference_successor_principal_from_projection
    {X : Type*} {n : ℕ} {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ) (x₀ : X)
    (σ : X → ℝ) (hσ : Tendsto σ l (𝓝 (σ x₀)))
    (fref : CircleHsPi g (Fin n) (((1 : ℕ) : ℝ) + 2))
    {δ ρ : ℝ} (f : X → Metric.closedBall fref δ)
    (fHigh : X → CircleHsPi g (Fin n) (((k + 3 : ℕ) : ℝ) + 2))
    (W : X → ℝ → CircleHsPi g (Fin n) ((k + 3 : ℕ) : ℝ))
    (Wnext : X → ℝ → CircleHsPi g (Fin n) (((k + 2 : ℕ) : ℝ) + 2))
    (hWnext : ∀ x, ContinuousOn (Wnext x) (Icc 0 T))
    (hfHigh : Tendsto fHigh l (𝓝 (fHigh x₀)))
    (hWnextlim : TendstoUniformlyOn Wnext (Wnext x₀) l (Icc 0 T))
    (aHigh : X → timeL2 (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) T)
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    {S : Set (Option (Fin n ⊕ Fin n) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F S) (hS : IsOpen S)
    (alpha : Metric.closedBall fref δ → ℝ →
      CircleHsPi g (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g 0 0 1)
    (reaction : Metric.closedBall fref δ → ℝ →
      CircleHsPi g (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g (Fin n) 1) :
    let K := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : ((k + 3 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) + 2)
    let R := circleHsPiInclusion g (Fin n)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        ((1 : ℕ) : ℝ) + 2 ≤ ((k + 3 : ℕ) : ℝ) + 2)
    let L := circleHsPiInclusion g (Fin n)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        ((1 : ℕ) : ℝ) + 1 ≤ ((k + 3 : ℕ) : ℝ))
    let K₀ := circleHsPiInclusion g (Fin n)
      (by norm_num : (1 : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let P₀ := (circleFirstJet (ι := Fin n) g).comp K₀
    let J₀ := (circleFirstJet (ι := Fin n) g).comp (circleHsPiCongr g (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 = (1 : ℝ) + 1)).toLinearIsometry.toContinuousLinearMap
    let Aphys := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have hk := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith [hk] :
        (1 : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    referenceCircleSymmetricCoefficientFacts g fref P₀ J₀ F G S δ ρ alpha reaction →
    (∀ x, R (fHigh x) = (f x).val) →
    (∀ x, -ρ ≤ σ x ∧ σ x + T ≤ ρ ∧ ∀ t ∈ Icc 0 T, ‖L (W x t)‖ ≤ ρ) →
    (∀ x, (fun t => Aphys (aHigh x t)) =ᵐ[timeMeasure T]
      (fun t => alpha (f x) (σ x + t) (L (W x t)))) →
    (∀ x t, t ∈ Icc 0 T →
      ContinuousLinearMap.piLpMap (𝕜 := ℝ)
        (E := fun _ : Fin n => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 2))
        (F := fun _ : Fin n => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))
        2 (fun _ : Fin n => K) (Wnext x t) = W x t) →
    ∃ aTop : X → Lp (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) ∞ (timeMeasure T),
      (∀ x, aTop x =ᵐ[timeMeasure T] aHigh x) ∧
      Tendsto aTop l (𝓝 (aTop x₀)) := by
  intro K R L K₀ P₀ J₀ Aphys hcoeff hf hgood haPhysical hWproject
  let Ln := circleHsPiInclusion g (Fin n)
    (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
      ((1 : ℕ) : ℝ) + 1 ≤ ((k + 2 : ℕ) : ℝ) + 2)
  have hLn (x : X) (t : ℝ) (ht : t ∈ Icc 0 T) : Ln (Wnext x t) = L (W x t) := by
    rw [← hWproject x t ht]
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  exact reference_successor_principal_exists_tendsto_top
    g k T x₀ σ hσ fref f fHigh Wnext hWnext hfHigh hWnextlim aHigh
    F G hF hS alpha reaction hcoeff hf
    (fun x => ⟨(hgood x).1, (hgood x).2.1, fun t ht => by
      change ‖Ln (Wnext x t)‖ ≤ ρ
      rw [hLn x t ht]
      exact (hgood x).2.2 t ht⟩)
    (fun x => by
      filter_upwards [haPhysical x, ae_restrict_mem measurableSet_Icc] with t ht htt
      change Aphys (aHigh x t) = alpha (f x) (σ x + t) (Ln (Wnext x t))
      rw [hLn x t htt]
      exact ht)

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion
  (referenceCircleSymmetricCoefficientFacts)

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TimeSobolev QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem reference_exists_coefficient_representatives_timeShift
    {n : ℕ}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T) (σ : ℝ)
    (fref : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    {δ ρ : ℝ} (f : Metric.closedBall fref δ)
    (gforce : timeL2 (CircleHsPi g₀ (Fin n) ((1 : ℕ) : ℝ)) T)
    (W : ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1))
    (hW : ContinuousOn W (Icc 0 T))
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    {S : Set (Option (Fin n ⊕ Fin n) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F S) (hG : ContDiffOn ℝ ∞ G S) (hS : IsOpen S)
    (alpha : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g₀ 0 0 1)
    (reaction : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g₀ (Fin n) 1) :
    let B := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let K₀ := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : (1 : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let P := (circleFirstJet (ι := Fin n) g₀).comp K₀
    let J := (circleFirstJet (ι := Fin n) g₀).comp (circleHsPiCongr g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 = (1 : ℝ) + 1)).toLinearIsometry.toContinuousLinearMap
    let A₂ := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)
    let field := maximalRegularityDuhamelVectorField
      (g := g₀) (r := 0) (s := 0) (a := ((1 : ℕ) : ℝ)) hT 0 gforce
    referenceCircleSymmetricCoefficientFacts g₀ fref P J F G S δ ρ alpha reaction →
    W =ᵐ[timeMeasure T] (fun t => B (field t)) →
    -ρ ≤ σ → σ + T ≤ ρ → (∀ t ∈ Icc 0 T, ‖W t‖ ≤ ρ) →
    ∃ (a₂ : timeL2 (TensorHs g₀ 0 0 (((1 : ℕ) : ℝ) + 1)) T)
      (b₂ : timeL2 (CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1)) T)
      (aTop₁ : Lp (TensorHs g₀ 0 0 1) ∞ (timeMeasure T)),
      (fun t => A₂ (a₂ t)) =ᵐ[timeMeasure T] (fun t => alpha f (σ + t) (W t)) ∧
      (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => A₂) (b₂ t))
        =ᵐ[timeMeasure T] (fun t => reaction f (σ + t) (W t)) ∧
      aTop₁ =ᵐ[timeMeasure T] (fun t => alpha f (σ + t) (W t)) ∧
      (fun t => A₂ (a₂ t)) =ᵐ[timeMeasure T] aTop₁ := by
  intro B K₀ P J A₂ field hcoeff hWV hσlo hσhi hbound
  obtain ⟨aRaw, bRaw, haRaw, hbRaw⟩ := reference_exists_h2_coefficients_timeShift
    g₀ T σ fref f field W hW F G hF hG hS alpha reaction
    hcoeff hWV hσlo hσhi hbound
  let N := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ (2 : ℝ))
  let NP := ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => N)
  let a₂ := N.compLpL 2 (timeMeasure T) aRaw
  let b₂ := NP.compLpL 2 (timeMeasure T) bRaw
  have ha₂ : (fun t => A₂ (a₂ t)) =ᵐ[timeMeasure T]
      (fun t => alpha f (σ + t) (W t)) := by
    filter_upwards [N.coeFn_compLpL aRaw, haRaw] with t ht hraw
    change a₂ t = N (aRaw t) at ht
    rw [ht]
    refine Eq.trans ?_ hraw
    apply TensorHs.ext
    rfl
  have hb₂ : (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => A₂) (b₂ t))
      =ᵐ[timeMeasure T] (fun t => reaction f (σ + t) (W t)) := by
    filter_upwards [NP.coeFn_compLpL bRaw, hbRaw] with t ht hraw
    change b₂ t = NP (bRaw t) at ht
    rw [ht]
    refine Eq.trans ?_ hraw
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  have ha := (reference_shifted_coefficients_continuousOn
    g₀ T σ fref f P J W hW F G hF hG hS alpha reaction
    hcoeff hσlo hσhi hbound).1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  have hmem : MemLp (fun t => alpha f (σ + t) (W t)) ∞ (timeMeasure T) := by
    apply memLp_top_of_bound (memLp_of_continuousOn ha).aestronglyMeasurable C
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    exact hC t ht
  let aTop₁ := hmem.toLp (fun t => alpha f (σ + t) (W t))
  have haTop₁ : aTop₁ =ᵐ[timeMeasure T] (fun t => alpha f (σ + t) (W t)) :=
    hmem.coeFn_toLp
  exact ⟨a₂, b₂, aTop₁, ha₂, hb₂, haTop₁, ha₂.trans haTop₁.symm⟩

end DifferentialGeometry.Analysis.Parabolic

end

open DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion (referenceCirclePrincipalNormBounds)

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TensorSpectral TimeSobolev QuasiLinear MaximalRegularity

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem reference_exists_selected_coefficient_family
    {X : Type*} {n : ℕ}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    {T : ℝ} (hT : 0 < T) (σ : X → ℝ)
    (fref : CircleHsPi g (Fin n) (((1 : ℕ) : ℝ) + 2))
    {δ ρ : ℝ} (f : X → Metric.closedBall fref δ)
    (fHigh : X → CircleHsPi g (Fin n) (((k + 3 : ℕ) : ℝ) + 2))
    (force : X → timeL2 (CircleHsPi g (Fin n) ((k + 2 : ℕ) : ℝ)) T)
    (W : X → ℝ → CircleHsPi g (Fin n) ((k + 3 : ℕ) : ℝ))
    (hW : ∀ x, ContinuousOn (W x) (Icc 0 T))
    (diffusion : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (drift : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    {S : Set (Option (Fin n ⊕ Fin n) → ℝ)}
    (hdiffusion : ContDiffOn ℝ ∞ diffusion S)
    (hdrift : ContDiffOn ℝ ∞ drift S) (hS : IsOpen S)
    (alpha : Metric.closedBall fref δ → ℝ →
      CircleHsPi g (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g 0 0 1)
    (reaction : Metric.closedBall fref δ → ℝ →
      CircleHsPi g (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g (Fin n) 1)
    (a₂ : X → ℝ → TensorHs g 0 0 2)
    (b₂ : X → ℝ → CircleHsPi g (Fin n) 2)
    (ha₂ : ∀ x, AEStronglyMeasurable (a₂ x) (timeMeasure T))
    (hb₂ : ∀ x, AEStronglyMeasurable (b₂ x) (timeMeasure T)) :
    let R := circleHsPiInclusion g (Fin n)
      (by have hk := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith [hk] :
        ((1 : ℕ) : ℝ) + 2 ≤ ((k + 3 : ℕ) : ℝ) + 2)
    let L := circleHsPiInclusion g (Fin n)
      (by have hk := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith [hk] :
        ((1 : ℕ) : ℝ) + 1 ≤ ((k + 3 : ℕ) : ℝ))
    let K := circleHsPiInclusion g (Fin n)
      (by push_cast; linarith : ((k + 3 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) + 2)
    let K₀ := circleHsPiInclusion g (Fin n)
      (by norm_num : (1 : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let P₀ := (circleFirstJet (ι := Fin n) g).comp K₀
    let J₀ := (circleFirstJet (ι := Fin n) g).comp (circleHsPiCongr g (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 = (1 : ℝ) + 1)).toLinearIsometry.toContinuousLinearMap
    let A₂ := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ 2)
    let P₂ := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have hk := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith [hk] :
        (2 : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have hk := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith [hk] :
        (1 : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let U := fun x => maximalRegularityDuhamelVectorField hT 0 (force x)
    referenceCircleSymmetricCoefficientFacts g fref P₀ J₀ diffusion drift S δ ρ alpha reaction →
    (∀ x, R (fHigh x) = (f x).val) →
    (∀ x, W x =ᵐ[timeMeasure T] fun t => K (U x t)) →
    (∀ x, -ρ ≤ σ x ∧ σ x + T ≤ ρ ∧ ∀ t ∈ Icc 0 T, ‖L (W x t)‖ ≤ ρ) →
    (∀ x, (fun t => A₂ (a₂ x t)) =ᵐ[timeMeasure T]
      (fun t => alpha (f x) (σ x + t) (L (W x t)))) →
    (∀ x, (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => A₂) (b₂ x t))
      =ᵐ[timeMeasure T] (fun t => reaction (f x) (σ x + t) (L (W x t)))) →
    ∃ (a : X → timeL2 (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) T)
      (b : X → timeL2 (CircleHsPi g (Fin n) ((k + 3 : ℕ) : ℝ)) T),
      (∀ x, (fun t => P₂ (a x t)) =ᵐ[timeMeasure T] a₂ x) ∧
      (∀ x, (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => P₂) (b x t))
        =ᵐ[timeMeasure T] b₂ x) ∧
      (∀ x, (fun t => A (a x t)) =ᵐ[timeMeasure T]
        (fun t => alpha (f x) (σ x + t) (L (W x t)))) ∧
      (∀ x, (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => A) (b x t))
        =ᵐ[timeMeasure T] (fun t => reaction (f x) (σ x + t) (L (W x t)))) ∧
      ∀ (l : Filter X) (x₀ : X), Tendsto σ l (𝓝 (σ x₀)) →
        Tendsto fHigh l (𝓝 (fHigh x₀)) → Tendsto force l (𝓝 (force x₀)) →
        TendstoUniformlyOn W (W x₀) l (Icc 0 T) →
        Tendsto (fun x => (a x, b x)) l (𝓝 (a x₀, b x₀)) := by
  intro R L K K₀ P₀ J₀ A₂ P₂ A U hcoeff hf hWU hgood ha₂physical hb₂physical
  exact DifferentialGeometry.Analysis.Parabolic.exists_continuousOn_selected_coefficient_family
    (X := X) (n := n) g k hT σ fref f fHigh force W hW diffusion drift hdiffusion hdrift hS
    alpha reaction a₂ b₂ ha₂ hb₂ ⟨hcoeff.1, hcoeff.2.1, hcoeff.2.2⟩ hf hWU hgood
    ha₂physical hb₂physical

private theorem reference_exists_selected_coefficient_family_nat
    {X : Type*} {n : ℕ}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    {T : ℝ} (hT : 0 < T) (σ : X → ℝ)
    (fref : CircleHsPi g (Fin n) (((1 : ℕ) : ℝ) + 2))
    {δ ρ : ℝ} (f : X → Metric.closedBall fref δ)
    (fHigh : X → CircleHsPi g (Fin n) (((k + 3 : ℕ) : ℝ) + 2))
    (force : X → timeL2 (CircleHsPi g (Fin n) ((k + 2 : ℕ) : ℝ)) T)
    (W : X → ℝ → CircleHsPi g (Fin n) ((k + 3 : ℕ) : ℝ))
    (hW : ∀ x, ContinuousOn (W x) (Icc 0 T))
    (diffusion : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (drift : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    {S : Set (Option (Fin n ⊕ Fin n) → ℝ)}
    (hdiffusion : ContDiffOn ℝ ∞ diffusion S)
    (hdrift : ContDiffOn ℝ ∞ drift S) (hS : IsOpen S)
    (alpha : Metric.closedBall fref δ → ℝ →
      CircleHsPi g (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g 0 0 1)
    (reaction : Metric.closedBall fref δ → ℝ →
      CircleHsPi g (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g (Fin n) 1)
    (a₂ : X → ℝ → TensorHs g 0 0 ((2 : ℕ) : ℝ))
    (b₂ : X → ℝ → CircleHsPi g (Fin n) ((2 : ℕ) : ℝ))
    (ha₂ : ∀ x, AEStronglyMeasurable (a₂ x) (timeMeasure T))
    (hb₂ : ∀ x, AEStronglyMeasurable (b₂ x) (timeMeasure T)) :
    let R := circleHsPiInclusion g (Fin n)
      (by have hk := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith [hk] :
        ((1 : ℕ) : ℝ) + 2 ≤ ((k + 3 : ℕ) : ℝ) + 2)
    let L := circleHsPiInclusion g (Fin n)
      (by have hk := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith [hk] :
        ((1 : ℕ) : ℝ) + 1 ≤ ((k + 3 : ℕ) : ℝ))
    let K := circleHsPiInclusion g (Fin n)
      (by push_cast; linarith : ((k + 3 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) + 2)
    let K₀ := circleHsPiInclusion g (Fin n)
      (by norm_num : (1 : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let P₀ := (circleFirstJet (ι := Fin n) g).comp K₀
    let J₀ := (circleFirstJet (ι := Fin n) g).comp (circleHsPiCongr g (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 = (1 : ℝ) + 1)).toLinearIsometry.toContinuousLinearMap
    let A₂ := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ ((2 : ℕ) : ℝ))
    let P₂ := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have hk := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith [hk] :
        ((2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have hk := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith [hk] :
        (1 : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let U := fun x => maximalRegularityDuhamelVectorField hT 0 (force x)
    referenceCircleSymmetricCoefficientFacts g fref P₀ J₀ diffusion drift S δ ρ alpha reaction →
    (∀ x, R (fHigh x) = (f x).val) →
    (∀ x, W x =ᵐ[timeMeasure T] fun t => K (U x t)) →
    (∀ x, -ρ ≤ σ x ∧ σ x + T ≤ ρ ∧ ∀ t ∈ Icc 0 T, ‖L (W x t)‖ ≤ ρ) →
    (∀ x, (fun t => A₂ (a₂ x t)) =ᵐ[timeMeasure T]
      (fun t => alpha (f x) (σ x + t) (L (W x t)))) →
    (∀ x, (fun t => ContinuousLinearMap.piLpMap (𝕜 := ℝ)
        (E := fun _ : Fin n => TensorHs g 0 0 ((2 : ℕ) : ℝ))
        (F := fun _ : Fin n => TensorHs g 0 0 (1 : ℝ)) 2 (fun _ : Fin n => A₂) (b₂ x t))
      =ᵐ[timeMeasure T] (fun t => reaction (f x) (σ x + t) (L (W x t)))) →
    ∃ (a : X → timeL2 (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) T)
      (b : X → timeL2 (CircleHsPi g (Fin n) ((k + 3 : ℕ) : ℝ)) T),
      (∀ x, (fun t => P₂ (a x t)) =ᵐ[timeMeasure T] a₂ x) ∧
      (∀ x, (fun t => ContinuousLinearMap.piLpMap (𝕜 := ℝ)
        (E := fun _ : Fin n => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))
        (F := fun _ : Fin n => TensorHs g 0 0 ((2 : ℕ) : ℝ)) 2 (fun _ : Fin n => P₂) (b x t))
        =ᵐ[timeMeasure T] b₂ x) ∧
      (∀ x, (fun t => A (a x t)) =ᵐ[timeMeasure T]
        (fun t => alpha (f x) (σ x + t) (L (W x t)))) ∧
      (∀ x, (fun t => ContinuousLinearMap.piLpMap (𝕜 := ℝ)
        (E := fun _ : Fin n => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))
        (F := fun _ : Fin n => TensorHs g 0 0 (1 : ℝ)) 2 (fun _ : Fin n => A) (b x t))
        =ᵐ[timeMeasure T] (fun t => reaction (f x) (σ x + t) (L (W x t)))) ∧
      ∀ (l : Filter X) (x₀ : X), Tendsto σ l (𝓝 (σ x₀)) →
        Tendsto fHigh l (𝓝 (fHigh x₀)) → Tendsto force l (𝓝 (force x₀)) →
        TendstoUniformlyOn W (W x₀) l (Icc 0 T) →
        Tendsto (fun x => (a x, b x)) l (𝓝 (a x₀, b x₀)) := by
  intro R L K K₀ P₀ J₀ A₂ P₂ A U hcoeff hf hWU hgood ha₂physical hb₂physical
  let Q₂ := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : (2 : ℝ) ≤ ((2 : ℕ) : ℝ))
  let QP₂ := ContinuousLinearMap.piLpMap (𝕜 := ℝ)
    (E := fun _ : Fin n => TensorHs g 0 0 ((2 : ℕ) : ℝ))
    (F := fun _ : Fin n => TensorHs g 0 0 (2 : ℝ)) 2 (fun _ : Fin n => Q₂)
  let Q₂back := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((2 : ℕ) : ℝ) ≤ (2 : ℝ))
  let QP₂back := ContinuousLinearMap.piLpMap (𝕜 := ℝ)
    (E := fun _ : Fin n => TensorHs g 0 0 (2 : ℝ))
    (F := fun _ : Fin n => TensorHs g 0 0 ((2 : ℕ) : ℝ)) 2 (fun _ : Fin n => Q₂back)
  let A₂real := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : (1 : ℝ) ≤ (2 : ℝ))
  let P₂real := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
      (2 : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
  let P₂realPi := ContinuousLinearMap.piLpMap (𝕜 := ℝ)
    (E := fun _ : Fin n => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))
    (F := fun _ : Fin n => TensorHs g 0 0 (2 : ℝ)) 2 (fun _ : Fin n => P₂real)
  let P₂Pi := ContinuousLinearMap.piLpMap (𝕜 := ℝ)
    (E := fun _ : Fin n => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))
    (F := fun _ : Fin n => TensorHs g 0 0 ((2 : ℕ) : ℝ)) 2 (fun _ : Fin n => P₂)
  have hA₂Q (v : TensorHs g 0 0 ((2 : ℕ) : ℝ)) : A₂real (Q₂ v) = A₂ v := by
    apply TensorHs.ext
    rfl
  have hQ₂backQ (v : TensorHs g 0 0 ((2 : ℕ) : ℝ)) : Q₂back (Q₂ v) = v := by
    apply TensorHs.ext
    rfl
  have hQ₂backP (v : TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) :
      Q₂back (P₂real v) = P₂ v := by
    apply TensorHs.ext
    rfl
  have hQP₂backQ (v : CircleHsPi g (Fin n) ((2 : ℕ) : ℝ)) : QP₂back (QP₂ v) = v := by
    apply PiLp.ext
    intro i
    exact hQ₂backQ (v i)
  have hQP₂backP (v : CircleHsPi g (Fin n) ((k + 3 : ℕ) : ℝ)) :
      QP₂back (P₂realPi v) = P₂Pi v := by
    apply PiLp.ext
    intro i
    exact hQ₂backP (v i)
  have habaseReal (x : X) : (fun t => A₂real (Q₂ (a₂ x t))) =ᵐ[timeMeasure T]
      (fun t => alpha (f x) (σ x + t) (L (W x t))) := by
    filter_upwards [ha₂physical x] with t ht
    rw [hA₂Q]
    exact ht
  have hbbaseReal (x : X) :
      (fun t => ContinuousLinearMap.piLpMap (𝕜 := ℝ)
        (E := fun _ : Fin n => TensorHs g 0 0 (2 : ℝ))
        (F := fun _ : Fin n => TensorHs g 0 0 (1 : ℝ))
        2 (fun _ : Fin n => A₂real) (QP₂ (b₂ x t)))
        =ᵐ[timeMeasure T] (fun t => reaction (f x) (σ x + t) (L (W x t))) := by
    filter_upwards [hb₂physical x] with t ht
    refine Eq.trans ?_ ht
    apply PiLp.ext
    intro i
    change A₂real (Q₂ (b₂ x t i)) = A₂ (b₂ x t i)
    exact hA₂Q (b₂ x t i)
  obtain ⟨a, b, ha₂projReal, hb₂projReal, haPhysical, hbPhysical, hablim⟩ :=
    reference_exists_selected_coefficient_family
      (X := X) (n := n) (T := T) g k hT σ fref f fHigh force W hW
      diffusion drift hdiffusion hdrift hS alpha reaction
      (fun x t => Q₂ (a₂ x t)) (fun x t => QP₂ (b₂ x t))
      (fun x => Q₂.continuous.comp_aestronglyMeasurable (ha₂ x))
      (fun x => QP₂.continuous.comp_aestronglyMeasurable (hb₂ x))
      hcoeff hf hWU hgood habaseReal hbbaseReal
  refine ⟨a, b, ?_, ?_, haPhysical, hbPhysical, hablim⟩
  · intro x
    filter_upwards [ha₂projReal x] with t ht
    change P₂real (a x t) = Q₂ (a₂ x t) at ht
    have h := congrArg Q₂back ht
    simpa only [hQ₂backP, hQ₂backQ] using h
  · intro x
    filter_upwards [hb₂projReal x] with t ht
    change P₂realPi (b x t) = QP₂ (b₂ x t) at ht
    change P₂Pi (b x t) = b₂ x t
    have h := congrArg QP₂back ht
    simpa only [hQP₂backP, hQP₂backQ] using h

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section

open Filter MeasureTheory Set
open scoped Manifold ContDiff _root_.Topology ENNReal

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TensorSpectral TimeSobolev MaximalRegularity QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩
attribute [local instance] DifferentialGeometry.Analysis.Parabolic.ReferenceSolutions.vectorTensorHsNormedSpace

private theorem reference_exists_continuousOn_principalCoefficient_timeShift
    {X : Type*} [TopologicalSpace X] {n : ℕ}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T) {U : Set X}
    (P : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2) →L[ℝ]
      CircleHsPi g₀ (Fin n ⊕ Fin n) 1)
    (J : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) →L[ℝ]
      CircleHsPi g₀ (Fin n ⊕ Fin n) 1)
    (σ : X → ℝ) (hσ : ContinuousOn σ U)
    (fref : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    {δ ρ : ℝ} (f : X → Metric.closedBall fref δ)
    (hf : ContinuousOn (fun x => (f x).val) U)
    (gforce : X → timeL2 (CircleHsPi g₀ (Fin n) ((1 : ℕ) : ℝ)) T)
    (hforce : ContinuousOn gforce U)
    (W₂ : X → ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1))
    (hW₂ : ∀ x, ContinuousOn (W₂ x) (Icc 0 T))
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    {S : Set (Option (Fin n ⊕ Fin n) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F S) (hG : ContDiffOn ℝ ∞ G S) (hS : IsOpen S)
    (alpha : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g₀ 0 0 1)
    (reaction : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g₀ (Fin n) 1)
    (hcoeff : referenceCircleSymmetricCoefficientFacts g₀ fref P J F G S δ ρ alpha reaction)
    (hprincipal : referenceCirclePrincipalNormBounds (n := n) g₀ ρ alpha)
    (hgood : ∀ x, -ρ ≤ σ x ∧ σ x + T ≤ ρ ∧ ∀ t ∈ Icc 0 T, ‖W₂ x t‖ ≤ ρ) :
    let K := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let E₁ := tensorHsCongrL g₀ 0 0
      (Nat.cast_one.symm : (1 : ℝ) = ((1 : ℕ) : ℝ))
    (∀ x, W₂ x =ᵐ[timeMeasure T] fun t =>
      K (maximalRegularityDuhamelVectorField hT 0 (gforce x) t)) →
    ∃ aTop₁ : X → Lp (TensorHs g₀ 0 0 ((1 : ℕ) : ℝ)) ∞ (timeMeasure T),
      (∀ x, aTop₁ x =ᵐ[timeMeasure T] fun t => E₁ (alpha (f x) (σ x + t) (W₂ x t))) ∧
      ContinuousOn aTop₁ U ∧
      (∀ x, ∀ᵐ t ∂timeMeasure T,
        ‖AddCircle.parameterPrincipalOperatorHsPi (ι := Fin n) g₀ (aTop₁ x t)‖ ≤ (1 / 4 : ℝ)) ∧
      (∀ x, ∀ᵐ t ∂timeMeasure T,
        ‖AddCircle.parameterPrincipalOperatorH0Pi (ι := Fin n) g₀ (aTop₁ x t)‖ ≤ (1 / 4 : ℝ)) := by
  intro K E₁ hWpin
  exact DifferentialGeometry.Analysis.Parabolic.exists_continuousOn_principal_coefficient
    (X := X) (n := n) g₀ hT P J σ hσ fref f hf gforce hforce W₂ hW₂ F G hF hG hS
    alpha reaction ⟨hcoeff.1, hcoeff.2.1, hcoeff.2.2⟩ hprincipal hgood hWpin

end DifferentialGeometry.Analysis.Parabolic

end
