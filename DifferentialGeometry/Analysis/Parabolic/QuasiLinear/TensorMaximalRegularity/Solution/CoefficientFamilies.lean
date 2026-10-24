import Mathlib
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.AddCircleShiftedCoefficients
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.ShiftedCoefficients
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.RepresentativeDependence
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.AddCircleContinuousComposition
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.AddCircleTimeCompositionContinuity
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleFirstJet
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.AddCircleTimeComposition
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.AddCircleTimeTameComposition
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.AddCircleTameComposition
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.AddCircleLpCompositionContinuity
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.LpInclusion
import DifferentialGeometry.Analysis.Integration.Lp.BoundedConvergence
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.AddCircleLinearizedOperators
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.TimeComposition
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.ScalarContinuous

open private
  CircleHsPi
  circleHsPiInclusion
  DifferentialGeometry.Analysis.Parabolic.QuasiLinear.CircleHsPi
  DifferentialGeometry.Analysis.Parabolic.QuasiLinear.circleHsPiInclusion from
  DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.AddCircleShiftedCoefficients
open private
  circleHsPiCongr
  circleHsPiCongr_apply
  DifferentialGeometry.Analysis.Parabolic.circleHsPiCongr
  DifferentialGeometry.Analysis.Parabolic.circleHsPiCongr_apply from
  DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.AddCircleShiftedCoefficients
open private
  vectorTensorHsNormedSpace from
  DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.ShiftedCoefficients

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff _root_.Topology ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TensorSpectral TimeSobolev MaximalRegularity QuasiLinear

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩
attribute [local instance] vectorTensorHsNormedSpace

variable {n : ℕ}

variable {ι : Type*} [Fintype ι]


def circleSymmetricCoefficientFacts
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (f₀ : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    (P : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2) →L[ℝ] CircleHsPi g₀ (Fin n ⊕ Fin n) 1)
    (J : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) →L[ℝ] CircleHsPi g₀ (Fin n ⊕ Fin n) 1)
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    (S : Set (Option (Fin n ⊕ Fin n) → ℝ))
    (δ ρ : ℝ)
    (alpha : Metric.closedBall f₀ δ → ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g₀
      0 0 1)
    (reaction : Metric.closedBall f₀ δ → ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) →
      CircleHsPi g₀ (Fin n) 1) : Prop :=
  (∀ (f : Metric.closedBall f₀ δ) t, t ∈ Set.Icc (-ρ) ρ → ∀ z, ‖z‖ ≤ ρ →
    Set.range (scalarH1PiToContinuous g₀
      (scalarH1TimeCoordinate g₀ (t, P f.val + J z))) ⊆ S) ∧
  (∀ f t, t ∈ Set.Icc (-ρ) ρ → ∀ z, ‖z‖ ≤ ρ → ∀ x,
    scalarH1ToContinuous g₀ (alpha f t z) x =
      F (fun i => match i with
        | none => t
        | some i => scalarH1ToContinuous g₀ ((P f) i + (J z) i) x)) ∧
  (∀ f t, t ∈ Set.Icc (-ρ) ρ → ∀ z, ‖z‖ ≤ ρ → ∀ x j,
    scalarH1ToContinuous g₀ (reaction f t z j) x =
      G (fun i => match i with
        | none => t
        | some i => scalarH1ToContinuous g₀ ((P f) i + (J z) i) x) j)

def circlePrincipalNormBounds
    {n : ℕ} {P X : Type*} [NormedAddCommGroup X]
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (ρ : ℝ)
    (alpha : P → ℝ → X → TensorHs g₀ 0 0 1) : Prop :=
  ∀ f t, t ∈ Set.Icc (-ρ) ρ → ∀ z, ‖z‖ ≤ ρ →
    let E₁ := tensorHsCongrL g₀ 0 0
      (Nat.cast_one.symm : (1 : ℝ) = ((1 : ℕ) : ℝ))
    ‖AddCircle.parameterPrincipalOperatorHsPi (ι := Fin n) g₀ (E₁ (alpha f t z))‖ ≤ (1 / 4 : ℝ) ∧
    ‖AddCircle.parameterPrincipalOperatorH0Pi (ι := Fin n) g₀ (E₁ (alpha f t z))‖ ≤ (1 / 4 : ℝ)


private theorem reference_shifted_coefficients_continuousOn
    {n : ℕ}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (T σ : ℝ)
    (fref : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    {δ ρ : ℝ} (f : Metric.closedBall fref δ)
    (P : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2) →L[ℝ]
      CircleHsPi g₀ (Fin n ⊕ Fin n) 1)
    (J : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) →L[ℝ]
      CircleHsPi g₀ (Fin n ⊕ Fin n) 1)
    (W : ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1))
    (hW : ContinuousOn W (Icc 0 T))
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    {S : Set (Option (Fin n ⊕ Fin n) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F S) (hG : ContDiffOn ℝ ∞ G S) (hS : IsOpen S)
    (alpha : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g₀ 0 0 1)
    (reaction : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g₀ (Fin n) 1)
    (hcoeff : circleSymmetricCoefficientFacts g₀ fref P J F G S δ ρ alpha reaction)
    (hσlo : -ρ ≤ σ) (hσhi : σ + T ≤ ρ) (hbound : ∀ t ∈ Icc 0 T, ‖W t‖ ≤ ρ) :
    ContinuousOn (fun t => alpha f (σ + t) (W t)) (Icc 0 T) ∧
      ContinuousOn (fun t => reaction f (σ + t) (W t)) (Icc 0 T) := by
  classical
  let A := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
    (by norm_num : (1 : ℝ) ≤ ((0 : ℕ) : ℝ) + 1)
  let U := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
    (by norm_num : ((0 : ℕ) : ℝ) + 1 ≤ (1 : ℝ))
  let Q := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) => A)
  let E := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) => U)
  let q := fun t => scalarH1TimeCoordinate g₀ (σ + t, P f.val + J (W t))
  let qraw := fun t => E (q t)
  have hq : ContinuousOn q (Icc 0 T) :=
    (scalarH1TimeCoordinate g₀).continuous.comp_continuousOn
      ((continuousOn_const.add continuousOn_id).prodMk
        (continuousOn_const.add (J.continuous.comp_continuousOn hW)))
  have hqraw : ContinuousOn qraw (Icc 0 T) := E.continuous.comp_continuousOn hq
  have hproject (t : ℝ) : Q (qraw t) = q t := by
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  have htime (t : ℝ) (ht : t ∈ Icc 0 T) : σ + t ∈ Icc (-ρ) ρ :=
    by constructor <;> linarith [ht.1, ht.2]
  have hRange : ∀ t ∈ Icc 0 T,
      range (scalarH1PiToContinuous g₀ (Q (qraw t))) ⊆ S := by
    intro t ht
    rw [hproject]
    exact hcoeff.1 f (σ + t) (htime t ht) (W t) (hbound t ht)
  obtain ⟨araw, haraw, haeval⟩ := AddCircle.exists_continuousOn_scalarHs_composition
    g₀ 0 F hF hS qraw hqraw hRange
  choose braw hbraw hbeval using fun j : Fin n =>
    AddCircle.exists_continuousOn_scalarHs_composition
      g₀ 0 (fun z => G z j) (contDiffOn_pi.mp hG j) hS qraw hqraw hRange
  have hcoords (t : ℝ) (z : AddCircle (1 : ℝ)) :
      scalarH1PiToContinuous g₀ (q t) z =
        (fun i => match i with
          | none => σ + t
          | some i => scalarH1ToContinuous g₀ ((P f.val) i + (J (W t)) i) z) := by
    funext i
    cases i with
    | none => exact scalarH1TimeCoordinate_eval_none g₀ _ _
    | some i => rfl
  have hae (t : ℝ) (ht : t ∈ Icc 0 T) :
      alpha f (σ + t) (W t) = A (araw t) := by
    apply scalarH1ToContinuous_injective g₀
    apply ContinuousMap.ext
    intro z
    rw [haeval t ht z, hproject, hcoords]
    exact hcoeff.2.1 f (σ + t) (htime t ht) (W t) (hbound t ht) z
  have hbe (j : Fin n) (t : ℝ) (ht : t ∈ Icc 0 T) :
      reaction f (σ + t) (W t) j = A (braw j t) := by
    apply scalarH1ToContinuous_injective g₀
    apply ContinuousMap.ext
    intro z
    rw [hbeval j t ht z, hproject, hcoords]
    exact hcoeff.2.2 f (σ + t) (htime t ht) (W t) (hbound t ht) z j
  refine ⟨(A.continuous.comp_continuousOn haraw).congr hae, ?_⟩
  have hb : ContinuousOn (fun t => WithLp.toLp 2 (fun j => A (braw j t))) (Icc 0 T) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn
      (continuousOn_pi.mpr (fun j => A.continuous.comp_continuousOn (hbraw j)))
  apply hb.congr
  intro t ht
  exact PiLp.ext (fun j => hbe j t ht)

theorem tendstoUniformlyOn_principalCoefficient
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
    (hcoeff : circleSymmetricCoefficientFacts g₀ fref P J F G S δ ρ alpha reaction)
    (hgood : ∀ᶠ x in l, -ρ ≤ σ x ∧ σ x + T ≤ ρ ∧
      ∀ t ∈ Icc 0 T, ‖w x t‖ ≤ ρ)
    (hσlo : -ρ ≤ σ₀) (hσhi : σ₀ + T ≤ ρ)
    (hbound₀ : ∀ t ∈ Icc 0 T, ‖w₀ t‖ ≤ ρ) :
    TendstoUniformlyOn (fun x t => alpha (f x) (σ x + t) (w x t))
      (fun t => alpha f₀ (σ₀ + t) (w₀ t)) l (Icc 0 T) := by
  let A := scalarH1TimeCoordinate (ι := Fin n ⊕ Fin n) g₀
  let Atime := A.comp (ContinuousLinearMap.inl ℝ ℝ _)
  let Astate := A.comp (ContinuousLinearMap.inr ℝ ℝ _)
  let q := fun x t => A (σ x + t, P (f x).val + J (w x t))
  let q₀ := fun t => A (σ₀ + t, P f₀.val + J (w₀ t))
  have hstate : TendstoUniformlyOn
      (fun x t => P (f x).val + J (w x t))
      (fun t => P f₀.val + J (w₀ t)) l (Icc 0 T) :=
    (((P.continuous.tendsto f₀.val).comp hf).tendstoUniformlyOn_const (Icc 0 T)).add
      (J.uniformContinuous.comp_tendstoUniformlyOn hw)
  have hshift := ((Atime.continuous.tendsto σ₀).comp hσ).tendstoUniformlyOn_const (Icc 0 T)
  have htime : TendstoUniformlyOn (fun (_ : X) t => Atime t)
      (fun t => Atime t) l (Icc 0 T) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε
  have heq (s t : ℝ) (v : CircleHsPi g₀ (Fin n ⊕ Fin n) 1) :
      Atime s + Atime t + Astate v = A (s + t, v) := by
    change A (s, 0) + A (t, 0) + A (0, v) = A (s + t, v)
    rw [← map_add, ← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  have hq : TendstoUniformlyOn q q₀ l (Icc 0 T) := by
    have h := (hshift.add htime).add (Astate.uniformContinuous.comp_tendstoUniformlyOn hstate)
    change TendstoUniformlyOn
      (fun x t => Atime (σ x) + Atime t + Astate (P (f x).val + J (w x t)))
      (fun t => Atime σ₀ + Atime t + Astate (P f₀.val + J (w₀ t))) l (Icc 0 T) at h
    simpa only [heq] using h
  have hq₀ : ContinuousOn q₀ (Icc 0 T) :=
    A.continuous.comp_continuousOn
      ((continuousOn_const.add continuousOn_id).prodMk
        (continuousOn_const.add (J.continuous.comp_continuousOn hw₀)))
  have hcoords (s : ℝ) (v : CircleHsPi g₀ (Fin n ⊕ Fin n) 1) (z : AddCircle (1 : ℝ)) :
      scalarH1PiToContinuous g₀ (A (s, v)) z =
        (fun i => match i with | none => s | some i => scalarH1ToContinuous g₀ (v i) z) := by
    funext i
    cases i with
    | none => exact scalarH1TimeCoordinate_eval_none g₀ _ _
    | some i => rfl
  let E := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
    (by norm_num : ((0 : ℕ) : ℝ) + 1 ≤ (1 : ℝ))
  let R := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
    (by norm_num : (1 : ℝ) ≤ ((0 : ℕ) : ℝ) + 1)
  let EP := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) => E)
  let RP := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) => R)
  have hRE (y : TensorHs g₀ 0 0 1) : R (E y) = y := by
    apply TensorHs.ext
    rfl
  have hREP (y : PiLp 2 (fun _ : Option (Fin n ⊕ Fin n) => TensorHs g₀ 0 0 1)) :
      RP (EP y) = y := by
    apply PiLp.ext
    intro i
    exact hRE (y i)
  have hRaw : TendstoUniformlyOn (fun x t => E (alpha (f x) (σ x + t) (w x t)))
      (fun t => E (alpha f₀ (σ₀ + t) (w₀ t))) l (Icc 0 T) := by
    apply AddCircle.tendstoUniformlyOn_scalarHs_composition_of_isCompact_image
      g₀ 0 F hF hS (fun x t => EP (q x t)) (fun t => EP (q₀ t))
      (fun x t => E (alpha (f x) (σ x + t) (w x t)))
      (fun t => E (alpha f₀ (σ₀ + t) (w₀ t)))
      (isCompact_Icc.image_of_continuousOn (EP.continuous.comp_continuousOn hq₀))
      (EP.uniformContinuous.comp_tendstoUniformlyOn hq)
    · intro t ht
      change range (scalarH1PiToContinuous g₀ (RP (EP (q₀ t)))) ⊆ S
      rw [hREP]
      have htime₀ : σ₀ + t ∈ Icc (-ρ) ρ := by
        constructor <;> linarith [ht.1, ht.2]
      exact hcoeff.1 f₀ (σ₀ + t) htime₀ (w₀ t) (hbound₀ t ht)
    · filter_upwards [hgood] with x hx t ht z
      change scalarH1ToContinuous g₀ (R (E (alpha (f x) (σ x + t) (w x t)))) z =
        F (scalarH1PiToContinuous g₀ (RP (EP (q x t))) z)
      rw [hRE, hREP]
      have htimeₓ : σ x + t ∈ Icc (-ρ) ρ := by
        constructor <;> linarith [ht.1, ht.2, hx.1, hx.2.1]
      change scalarH1ToContinuous g₀ (alpha (f x) (σ x + t) (w x t)) z =
        F (scalarH1PiToContinuous g₀ (A (σ x + t, P (f x).val + J (w x t))) z)
      rw [hcoords]
      exact hcoeff.2.1 (f x) (σ x + t) htimeₓ (w x t) (hx.2.2 t ht) z
    · intro t ht z
      change scalarH1ToContinuous g₀ (R (E (alpha f₀ (σ₀ + t) (w₀ t)))) z =
        F (scalarH1PiToContinuous g₀ (RP (EP (q₀ t))) z)
      rw [hRE, hREP]
      have htime₀ : σ₀ + t ∈ Icc (-ρ) ρ := by
        constructor <;> linarith [ht.1, ht.2]
      change scalarH1ToContinuous g₀ (alpha f₀ (σ₀ + t) (w₀ t)) z =
        F (scalarH1PiToContinuous g₀ (A (σ₀ + t, P f₀.val + J (w₀ t))) z)
      rw [hcoords]
      exact hcoeff.2.1 f₀ (σ₀ + t) htime₀ (w₀ t) (hbound₀ t ht) z
  have h := R.uniformContinuous.comp_tendstoUniformlyOn hRaw
  change TendstoUniformlyOn (fun x t => R (E (alpha (f x) (σ x + t) (w x t))))
    (fun t => R (E (alpha f₀ (σ₀ + t) (w₀ t)))) l (Icc 0 T) at h
  simpa only [hRE] using h

theorem tendsto_top_principalCoefficient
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
    (hcoeff : circleSymmetricCoefficientFacts g₀ fref P J F G S δ ρ alpha reaction)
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
  exact Lp.tendsto_top_of_tendstoUniformlyOn (ae_restrict_mem measurableSet_Icc)
    aTop aTop₀ (fun x t => alpha (f x) (σ x + t) (w x t))
    (fun t => alpha f₀ (σ₀ + t) (w₀ t)) haTop haTop₀
    (tendstoUniformlyOn_principalCoefficient g₀ T P J σ σ₀ hσ
      fref f f₀ w w₀ hf hw₀ hw F G hF hS alpha reaction hcoeff hgood hσlo hσhi hbound₀)

theorem exists_continuousOn_principal_coefficient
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
    (hcoeff : circleSymmetricCoefficientFacts g₀ fref P J F G S δ ρ alpha reaction)
    (hprincipal : circlePrincipalNormBounds (n := n) g₀ ρ alpha)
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
  classical
  intro K E₁ hWpin
  have hmem (x : X) :
      MemLp (fun t => alpha (f x) (σ x + t) (W₂ x t)) ∞ (timeMeasure T) := by
    have ha := (reference_shifted_coefficients_continuousOn
      g₀ T (σ x) fref (f x) P J (W₂ x) (hW₂ x) F G hF hG hS alpha reaction
      hcoeff (hgood x).1 (hgood x).2.1 (hgood x).2.2).1
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
    apply memLp_top_of_bound (memLp_of_continuousOn ha).aestronglyMeasurable C
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    exact hC t ht
  let aRaw := fun x => (hmem x).toLp (fun t => alpha (f x) (σ x + t) (W₂ x t))
  have hRaw (x : X) :
      aRaw x =ᵐ[timeMeasure T] fun t => alpha (f x) (σ x + t) (W₂ x t) :=
    (hmem x).coeFn_toLp
  have hRawCont : ContinuousOn aRaw U := by
    intro x₀ hx₀
    have hWlim := tendstoUniformlyOn_continuousOn_duhamel_representatives hT
      (gforce x₀) gforce (W₂ x₀) W₂ (hW₂ x₀) hW₂ (hWpin x₀) hWpin
      (hforce x₀ hx₀)
    exact tendsto_top_principalCoefficient
      g₀ T P J σ (σ x₀) (hσ x₀ hx₀) fref f (f x₀) W₂ (W₂ x₀)
      (hf x₀ hx₀) (hW₂ x₀) hWlim F G hF hS alpha reaction hcoeff
      (Eventually.of_forall hgood) (hgood x₀).1 (hgood x₀).2.1 (hgood x₀).2.2
      aRaw (aRaw x₀) hRaw (hRaw x₀)
  let N := E₁.compLpL ∞ (timeMeasure T)
  let aTop₁ := fun x => N (aRaw x)
  have haTop₁ (x : X) :
      aTop₁ x =ᵐ[timeMeasure T] fun t => E₁ (alpha (f x) (σ x + t) (W₂ x t)) := by
    filter_upwards [E₁.coeFn_compLpL (p := ∞) (μ := timeMeasure T) (aRaw x), hRaw x]
      with t hN hR
    exact hN.trans (congrArg E₁ hR)
  have hbound (x : X) : ∀ᵐ t ∂timeMeasure T,
      ‖AddCircle.parameterPrincipalOperatorHsPi (ι := Fin n) g₀ (aTop₁ x t)‖ ≤ (1 / 4 : ℝ) ∧
      ‖AddCircle.parameterPrincipalOperatorH0Pi (ι := Fin n) g₀ (aTop₁ x t)‖ ≤ (1 / 4 : ℝ) := by
    filter_upwards [haTop₁ x, ae_restrict_mem (μ := volume) measurableSet_Icc] with t hat ht
    have htime : σ x + t ∈ Icc (-ρ) ρ := by
      constructor <;> linarith [ht.1, ht.2, (hgood x).1, (hgood x).2.1]
    rw [hat]
    exact hprincipal (f x) (σ x + t) htime (W₂ x t) ((hgood x).2.2 t ht)
  exact ⟨aTop₁, haTop₁, N.continuous.comp_continuousOn hRawCont,
    fun x => (hbound x).mono fun _ h => h.1,
    fun x => (hbound x).mono fun _ h => h.2⟩


private def circleDerivativeH1
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    TensorHs g 0 0 (1 + 1) →L[ℝ] TensorHs g 0 0 1 :=
  (tensorHsCongrL g 0 0 (by norm_num : ((1 : ℕ) : ℝ) = 1)).comp
    ((AddCircle.parameterDerivativeHs g 1).comp
      (tensorHsCongrL g 0 0 (by norm_num : (1 : ℝ) + 1 = ((1 : ℕ) : ℝ) + 1)))

private def circleFirstJet
    {ι : Type*}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    PiLp 2 (fun _ : ι => TensorHs g 0 0 (1 + 1)) →L[ℝ]
      PiLp 2 (fun _ : ι ⊕ ι => TensorHs g 0 0 1) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ⊕ ι => TensorHs g 0 0 1)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => match j with
      | .inl i =>
          (tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by norm_num : (1 : ℝ) ≤ 1 + 1)).comp
              (PiLp.proj 2 (fun _ : ι => TensorHs g 0 0 (1 + 1)) i)
      | .inr i =>
          (circleDerivativeH1 g).comp
            (PiLp.proj 2 (fun _ : ι => TensorHs g 0 0 (1 + 1)) i))

private theorem circleFirstJet_eq_normalized_firstJetHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (u : CircleHsPi g ι (1 + 1)) :
    circleFirstJet g u =
      ContinuousLinearMap.piLpMap 2 (fun _ : ι ⊕ ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
        (AddCircle.firstJetHs g 1
          (circleHsPiCongr g ι (by norm_num : (1 : ℝ) + 1 = ((1 : ℕ) : ℝ) + 1) u)) := by
  have hcongr {a b : ℝ} (h : a = b) (v : TensorHs g 0 0 a) :
      (tensorHsCongrL g 0 0 h v).coeff = v.coeff := by
    cases h
    rfl
  apply PiLp.ext
  intro j
  cases j with
  | inl i =>
    apply TensorHs.ext
    change (u i).coeff =
      (tensorHsCongrL g 0 0 (by norm_num : (1 : ℝ) + 1 = ((1 : ℕ) : ℝ) + 1)
        (u i)).coeff
    rw [hcongr]
  | inr i =>
    apply TensorHs.ext
    change (tensorHsCongrL g 0 0 (by norm_num : ((1 : ℕ) : ℝ) = 1)
      ((AddCircle.parameterDerivativeHs g 1)
        (tensorHsCongrL g 0 0
          (by norm_num : (1 : ℝ) + 1 = ((1 : ℕ) : ℝ) + 1) (u i)))).coeff = _
    rw [hcongr]
    rfl

private theorem circle_firstJetHs_normalized
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (u : CircleHsPi g ι (((1 : ℕ) : ℝ) + 1)) :
    circleFirstJet g
      (circleHsPiCongr g ι (by norm_num : ((1 : ℕ) : ℝ) + 1 = (1 : ℝ) + 1) u) =
      ContinuousLinearMap.piLpMap 2 (fun _ : ι ⊕ ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ))) (AddCircle.firstJetHs g 1 u) := by
  have hc {a b : ℝ} (h : a = b) (v : CircleHsPi g ι a) :
      circleHsPiCongr g ι h.symm (circleHsPiCongr g ι h v) = v := by
    cases h
    rfl
  rw [circleFirstJet_eq_normalized_firstJetHs, hc]

private theorem reference_firstJet_tendstoUniformlyOn
    {X : Type*} {n : ℕ} {l : Filter X}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (T : ℝ)
    (P : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2) →L[ℝ]
      CircleHsPi g₀ (Fin n ⊕ Fin n) 1)
    (J : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) →L[ℝ]
      CircleHsPi g₀ (Fin n ⊕ Fin n) 1)
    (f : X → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    (f₀ : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    (w : X → ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1))
    (w₀ : ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1))
    (hf : Tendsto f l (𝓝 f₀))
    (hw₀ : ContinuousOn w₀ (Icc 0 T))
    (hw : TendstoUniformlyOn w w₀ l (Icc 0 T)) :
    let q := fun x t => scalarH1PiToContinuous g₀
      (scalarH1TimeCoordinate g₀ (t, P (f x) + J (w x t)))
    let q₀ := fun t => scalarH1PiToContinuous g₀
      (scalarH1TimeCoordinate g₀ (t, P f₀ + J (w₀ t)))
    ContinuousOn q₀ (Icc 0 T) ∧ TendstoUniformlyOn q q₀ l (Icc 0 T) := by
  intro q q₀
  let A := (scalarH1PiToContinuous (ι := Option (Fin n ⊕ Fin n)) g₀).comp
    (scalarH1TimeCoordinate (ι := Fin n ⊕ Fin n) g₀)
  let B := A.comp (ContinuousLinearMap.inr ℝ ℝ _)
  have hstate : TendstoUniformlyOn
      (fun x t => P (f x) + J (w x t))
      (fun t => P f₀ + J (w₀ t)) l (Icc 0 T) :=
    (((P.continuous.tendsto f₀).comp hf).tendstoUniformlyOn_const (Icc 0 T)).add
      (J.uniformContinuous.comp_tendstoUniformlyOn hw)
  have htime : TendstoUniformlyOn (fun (_ : X) t => A (t, 0))
      (fun t => A (t, 0)) l (Icc 0 T) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε
  have heq (t : ℝ) (v : CircleHsPi g₀ (Fin n ⊕ Fin n) 1) :
      A (t, 0) + B v = A (t, v) := by
    change A (t, 0) + A (0, v) = A (t, v)
    rw [← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  refine ⟨?_, ?_⟩
  · exact A.continuous.comp_continuousOn
      (continuousOn_id.prodMk
        (continuousOn_const.add (J.continuous.comp_continuousOn hw₀)))
  · have h := htime.add (B.uniformContinuous.comp_tendstoUniformlyOn hstate)
    change TendstoUniformlyOn
      (fun x t => A (t, 0) + B (P (f x) + J (w x t)))
      (fun t => A (t, 0) + B (P f₀ + J (w₀ t))) l (Icc 0 T) at h
    simp only [heq] at h
    change TendstoUniformlyOn (fun x t => A (t, P (f x) + J (w x t)))
      (fun t => A (t, P f₀ + J (w₀ t))) l (Icc 0 T)
    exact h


private theorem reference_scalarHsTimeFirstJet_projection
    {n : ℕ}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (fHigh v : CircleHsPi g₀ (Fin n) ((m : ℝ) + 1))
    (f : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    (w : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1)) :
    let R := circleHsPiInclusion g₀ (Fin n)
      (by have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
          norm_num; linarith : ((1 : ℕ) : ℝ) + 2 ≤ (m : ℝ) + 1)
    let K := circleHsPiInclusion g₀ (Fin n)
      (by have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
          norm_num; linarith : ((1 : ℕ) : ℝ) + 1 ≤ (m : ℝ) + 1)
    let Q := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) =>
      tensorHsInclusion (g := g₀) (r := 0) (s := 0)
        (by have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
            linarith : (1 : ℝ) ≤ (m : ℝ)))
    let K₀ := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : (1 : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let P := (circleFirstJet (ι := Fin n) g₀).comp K₀
    let C := circleHsPiCongr g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 = (1 : ℝ) + 1)
    let J := (circleFirstJet (ι := Fin n) g₀).comp C.toLinearIsometry.toContinuousLinearMap
    R fHigh = f → K v = w →
    Q (AddCircle.scalarHsTimeFirstJet g₀ m (t, fHigh + v)) =
      scalarH1TimeCoordinate g₀ (t, P f + J w) := by
  intro R K Q K₀ P C J hf hv
  have hcongr {a b : ℝ} (h : a = b) (u : TensorHs g₀ 0 0 a) :
      (tensorHsCongrL g₀ 0 0 h u).coeff = u.coeff := by
    cases h
    rfl
  have hbase : C (K fHigh) = K₀ f := by
    rw [← hf]
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rw [circleHsPiCongr_apply, hcongr]
    rfl
  let Qjet := ContinuousLinearMap.piLpMap 2 (fun _ : Fin n ⊕ Fin n =>
    tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
          linarith : (1 : ℝ) ≤ (m : ℝ)))
  have hj : Qjet (AddCircle.firstJetHs g₀ m (fHigh + v)) = P f + J w := by
    let Qone := ContinuousLinearMap.piLpMap 2 (fun _ : Fin n ⊕ Fin n =>
      tensorHsInclusion (g := g₀) (r := 0) (s := 0)
        (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
    have hjet := congrArg (fun A => A (fHigh + v))
      (AddCircle.firstJetHs_comp_tensorHsInclusion (ι := Fin n) g₀
        (show 1 ≤ m by omega))
    change AddCircle.firstJetHs g₀ 1 (K (fHigh + v)) = _ at hjet
    have hnormalized := circle_firstJetHs_normalized g₀ (K (fHigh + v))
    have hraw : Qjet (AddCircle.firstJetHs g₀ m (fHigh + v)) =
        Qone (AddCircle.firstJetHs g₀ 1 (K (fHigh + v))) := by
      rw [hjet]
      apply PiLp.ext
      intro i
      apply TensorHs.ext
      rfl
    rw [hraw, ← hnormalized, map_add, hv, map_add, hbase, map_add]
    rfl
  change Q (AddCircle.scalarHsTimeCoordinate g₀ (m : ℝ)
    (t, AddCircle.firstJetHs g₀ m (fHigh + v))) = _
  rw [AddCircle.tensorHsInclusion_scalarHsTimeCoordinate]
  exact congrArg (fun u => scalarH1TimeCoordinate g₀ (t, u)) hj








private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩


private theorem reference_shifted_timeFirstJet_h2
    {n : ℕ}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (T σ : ℝ)
    (f : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    (V : timeL2 (CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2)) T)
    (W : ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1)) :
    let B := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let K₀ := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : (1 : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let P := (circleFirstJet (ι := Fin n) g₀).comp K₀
    let J := (circleFirstJet (ι := Fin n) g₀).comp (circleHsPiCongr g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 = (1 : ℝ) + 1)).toLinearIsometry.toContinuousLinearMap
    let A₂ := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ 2)
    let E := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : ((2 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let PH := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) =>
      tensorHsInclusion (g := g₀) (r := 0) (s := 0)
        (by norm_num : (2 : ℝ) ≤ ((2 : ℕ) : ℝ)))
    let Hjet := PH.comp ((AddCircle.scalarHsTimeFirstJet g₀ 2).comp
      ((ContinuousLinearMap.fst ℝ ℝ _).prod
        (E.comp (ContinuousLinearMap.snd ℝ ℝ _))))
    let qHigh := fun t => Hjet (σ + t, f + V t)
    let QH := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) => A₂)
    let q := fun t => scalarH1TimeCoordinate g₀ (σ + t, P f + J (W t))
    W =ᵐ[timeMeasure T] (fun t => B (V t)) →
    MemLp qHigh 2 (timeMeasure T) ∧ (fun t => QH (qHigh t)) =ᵐ[timeMeasure T] q := by
  intro B K₀ P J A₂ E PH Hjet qHigh QH q hWV
  have hmemHigh : MemLp qHigh 2 (timeMeasure T) := by
    have htime : MemLp (fun t : ℝ => (σ + t, (0 : CircleHsPi g₀ (Fin n)
        (((1 : ℕ) : ℝ) + 2)))) 2 (timeMeasure T) :=
      memLp_of_continuousOn ((continuousOn_const.add continuousOn_id).prodMk continuousOn_const)
    have hstate : MemLp (fun t => f + V t) 2 (timeMeasure T) :=
      (memLp_const f).add (Lp.memLp V)
    have hpair := htime.add ((ContinuousLinearMap.inr ℝ ℝ _).comp_memLp' hstate)
    have hp : MemLp (fun t => (σ + t, f + V t)) 2 (timeMeasure T) := by
      apply hpair.ae_eq
      filter_upwards [] with t
      simp only [Function.comp_apply, Pi.add_apply, ContinuousLinearMap.inr_apply,
        Prod.mk_add_mk, add_zero, zero_add]
    exact Hjet.comp_memLp' hp
  have hproject : (fun t => QH (qHigh t)) =ᵐ[timeMeasure T] q := by
    filter_upwards [hWV] with t hwt
    have hf : circleHsPiInclusion g₀ (Fin n)
        (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 1) (E f) = f := by
      apply PiLp.ext
      intro i
      apply TensorHs.ext
      rfl
    have hw : circleHsPiInclusion g₀ (Fin n)
        (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((2 : ℕ) : ℝ) + 1) (E (V t)) = W t := by
      rw [hwt]
      apply PiLp.ext
      intro i
      apply TensorHs.ext
      rfl
    have hj := reference_scalarHsTimeFirstJet_projection g₀ 2 (by omega) (σ + t)
      (E f) (E (V t)) f (W t) hf hw
    refine Eq.trans ?_ hj
    change QH (PH (AddCircle.scalarHsTimeFirstJet g₀ 2 (σ + t, E (f + V t)))) = _
    rw [map_add]
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  exact ⟨hmemHigh, hproject⟩








private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem reference_exists_h2_coefficients_of_timeFirstJet
    {n : ℕ}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (T σ : ℝ)
    (fref : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    {δ ρ : ℝ} (f : Metric.closedBall fref δ)
    (W : ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1))
    (hW : ContinuousOn W (Icc 0 T))
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    {S : Set (Option (Fin n ⊕ Fin n) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F S) (hG : ContDiffOn ℝ ∞ G S) (hS : IsOpen S)
    (alpha : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g₀ 0 0 1)
    (reaction : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g₀ (Fin n) 1)
    (qHigh : ℝ → PiLp 2 (fun _ : Option (Fin n ⊕ Fin n) => TensorHs g₀ 0 0 2))
    (hmemHigh : MemLp qHigh 2 (timeMeasure T)) :
    let K₀ := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : (1 : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let P := (circleFirstJet (ι := Fin n) g₀).comp K₀
    let J := (circleFirstJet (ι := Fin n) g₀).comp (circleHsPiCongr g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 = (1 : ℝ) + 1)).toLinearIsometry.toContinuousLinearMap
    let A₂ := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ 2)
    let QH := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) => A₂)
    circleSymmetricCoefficientFacts g₀ fref P J F G S δ ρ alpha reaction →
    (fun t => QH (qHigh t)) =ᵐ[timeMeasure T]
      (fun t => scalarH1TimeCoordinate g₀ (σ + t, P f.val + J (W t))) →
    -ρ ≤ σ → σ + T ≤ ρ → (∀ t ∈ Icc 0 T, ‖W t‖ ≤ ρ) →
    ∃ (a₂ : timeL2 (TensorHs g₀ 0 0 2) T)
      (b₂ : timeL2 (CircleHsPi g₀ (Fin n) 2) T),
      (fun t => A₂ (a₂ t)) =ᵐ[timeMeasure T] (fun t => alpha f (σ + t) (W t)) ∧
      (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => A₂) (b₂ t))
        =ᵐ[timeMeasure T] (fun t => reaction f (σ + t) (W t)) := by
  classical
  intro K₀ P J A₂ QH hcoeff hproject hσlo hσhi hbound
  obtain ⟨hac, hbc⟩ := reference_shifted_coefficients_continuousOn
    g₀ T σ fref f P J W hW F G hF hG hS alpha reaction hcoeff hσlo hσhi hbound
  have ha := (memLp_of_continuousOn hac).aestronglyMeasurable
  have hb := (memLp_of_continuousOn hbc).aestronglyMeasurable
  let q := fun t => scalarH1TimeCoordinate g₀ (σ + t, P f.val + J (W t))
  change (fun t => QH (qHigh t)) =ᵐ[timeMeasure T] q at hproject
  have hq : ContinuousOn q (Icc 0 T) :=
    (scalarH1TimeCoordinate g₀).continuous.comp_continuousOn
      ((continuousOn_const.add continuousOn_id).prodMk
        (continuousOn_const.add (J.continuous.comp_continuousOn hW)))
  let e : Icc (0 : ℝ) T × AddCircle (1 : ℝ) → (Option (Fin n ⊕ Fin n) → ℝ) :=
    fun p => scalarH1PiToContinuous g₀ (q p.1) p.2
  have he : Continuous e := by
    have hqr : Continuous (fun t : Icc (0 : ℝ) T => q t) :=
      continuousOn_iff_continuous_domRestrict.mp hq
    exact continuous_eval.comp
      (((scalarH1PiToContinuous g₀).continuous.comp (hqr.comp continuous_fst)).prodMk
        continuous_snd)
  have hK : IsCompact (range e) := isCompact_range he
  have htime (t : ℝ) (ht : t ∈ Icc 0 T) : σ + t ∈ Icc (-ρ) ρ :=
    by constructor <;> linarith [ht.1, ht.2]
  have hKS : range e ⊆ S := by
    rintro z ⟨⟨t, x⟩, rfl⟩
    exact hcoeff.1 f (σ + t) (htime t t.2) (W t) (hbound t t.2) (mem_range_self x)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  let Rbound := (Fintype.card (Option (Fin n ⊕ Fin n)) : ℝ) * D
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
  have hRange : ∀ᵐ t ∂timeMeasure T,
      range (scalarH1PiToContinuous g₀ (QH (qHigh t))) ⊆ range e := by
    filter_upwards [hproject, hmem] with t ht htt
    rw [ht]
    rintro z ⟨x, rfl⟩
    exact ⟨(⟨t, htt⟩, x), rfl⟩
  have hBound : ∀ᵐ t ∂timeMeasure T, (∑ i, ‖A₂ (qHigh t i)‖) ≤ Rbound := by
    filter_upwards [hproject, hmem] with t ht htt
    change (∑ i, ‖QH (qHigh t) i‖) ≤ _
    rw [ht]
    calc
      _ ≤ ∑ _i : Option (Fin n ⊕ Fin n), ‖q t‖ :=
        Finset.sum_le_sum (fun i _ => PiLp.norm_apply_le _ i)
      _ = (Fintype.card (Option (Fin n ⊕ Fin n)) : ℝ) * ‖q t‖ := by simp
      _ ≤ Rbound := mul_le_mul_of_nonneg_left (hD t htt) (by positivity)
  have hcoords (t : ℝ) (z : AddCircle (1 : ℝ)) :
      scalarH1PiToContinuous g₀ (q t) z =
        (fun i => match i with
          | none => σ + t
          | some i => scalarH1ToContinuous g₀ ((P f.val) i + (J (W t)) i) z) := by
    funext i
    cases i with
    | none => exact scalarH1TimeCoordinate_eval_none g₀ _ _
    | some i => rfl
  have hEval : ∀ᵐ t ∂timeMeasure T,
      (∀ z, scalarH1ToContinuous g₀ (alpha f (σ + t) (W t)) z =
        F (scalarH1PiToContinuous g₀ (QH (qHigh t)) z)) ∧
      (∀ z j, scalarH1ToContinuous g₀ (reaction f (σ + t) (W t) j) z =
        G (scalarH1PiToContinuous g₀ (QH (qHigh t)) z) j) := by
    filter_upwards [hproject, hmem] with t ht htt
    constructor
    · intro z
      rw [ht, hcoords]
      exact hcoeff.2.1 f (σ + t) (htime t htt) (W t) (hbound t htt) z
    · intro z j
      rw [ht, hcoords]
      exact hcoeff.2.2 f (σ + t) (htime t htt) (W t) (hbound t htt) z j
  obtain ⟨a₂, ha₂⟩ := AddCircle.exists_lp_scalarH2_composition_of_h1_bound
    (timeMeasure T) g₀ F hF hS hK hKS hmemHigh ha hRange hBound
      (hEval.mono fun _ ht => ht.1)
  have hbcoord (j : Fin n) := AddCircle.exists_lp_scalarH2_composition_of_h1_bound
    (timeMeasure T) g₀ (fun z => G z j) (contDiffOn_pi.mp hG j) hS hK hKS hmemHigh
      ((PiLp.continuous_apply 2 (fun _ : Fin n => TensorHs g₀ 0 0 1) j).comp_aestronglyMeasurable
        hb)
      hRange hBound (hEval.mono fun _ ht => fun z => ht.2 z j)
  choose bcoord hbcoord using hbcoord
  let E₂ := Lp.piLpEquiv (𝕜 := ℝ) (X := fun _ : Fin n => TensorHs g₀ 0 0 2) (timeMeasure T)
  let bpi : PiLp 2 (fun _ : Fin n => timeL2 (TensorHs g₀ 0 0 2) T) := WithLp.toLp 2 bcoord
  let b₂ := E₂.symm bpi
  refine ⟨a₂, b₂, ha₂, ?_⟩
  filter_upwards [Lp.piLpEquiv_symm_apply (𝕜 := ℝ) (timeMeasure T) bpi,
    Filter.eventually_all.mpr hbcoord] with t ht hc
  apply PiLp.ext
  intro j
  have hj := congrArg (fun v => v j) ht
  change b₂ t j = bcoord j t at hj
  change A₂ (b₂ t j) = reaction f (σ + t) (W t) j
  rw [hj]
  exact hc j








private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem reference_exists_h2_coefficients_timeShift
    {n : ℕ}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (T σ : ℝ)
    (fref : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    {δ ρ : ℝ} (f : Metric.closedBall fref δ)
    (V : timeL2 (CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2)) T)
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
      (by norm_num : (1 : ℝ) ≤ 2)
    circleSymmetricCoefficientFacts g₀ fref P J F G S δ ρ alpha reaction →
    W =ᵐ[timeMeasure T] (fun t => B (V t)) →
    -ρ ≤ σ → σ + T ≤ ρ → (∀ t ∈ Icc 0 T, ‖W t‖ ≤ ρ) →
    ∃ (a₂ : timeL2 (TensorHs g₀ 0 0 2) T)
      (b₂ : timeL2 (CircleHsPi g₀ (Fin n) 2) T),
      (fun t => A₂ (a₂ t)) =ᵐ[timeMeasure T] (fun t => alpha f (σ + t) (W t)) ∧
      (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => A₂) (b₂ t))
        =ᵐ[timeMeasure T] (fun t => reaction f (σ + t) (W t)) := by
  intro B K₀ P J A₂ hcoeff hWV hσlo hσhi hbound
  let E := circleHsPiInclusion g₀ (Fin n)
    (by norm_num : ((2 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
  let PH := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) =>
    tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by norm_num : (2 : ℝ) ≤ ((2 : ℕ) : ℝ)))
  let Hjet := PH.comp ((AddCircle.scalarHsTimeFirstJet g₀ 2).comp
    ((ContinuousLinearMap.fst ℝ ℝ _).prod
      (E.comp (ContinuousLinearMap.snd ℝ ℝ _))))
  let qHigh := fun t => Hjet (σ + t, f.val + V t)
  obtain ⟨hmemHigh, hproject⟩ := reference_shifted_timeFirstJet_h2 g₀ T σ f.val V W hWV
  exact reference_exists_h2_coefficients_of_timeFirstJet g₀ T σ fref f W hW
    F G hF hG hS alpha reaction qHigh hmemHigh hcoeff hproject hσlo hσhi hbound







private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem reference_shifted_successor_timeFirstJet
    {n : ℕ}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T σ : ℝ)
    (f : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    (fHigh : CircleHsPi g₀ (Fin n) (((k + 1 + 2 : ℕ) : ℝ) + 1))
    (V : timeL2 (CircleHsPi g₀ (Fin n) (((k + 1 + 2 : ℕ) : ℝ) + 1)) T)
    (W : ℝ → CircleHsPi g₀ (Fin n) (((k + 1 + 1 : ℕ) : ℝ) + 1))
    (hW : ContinuousOn W (Icc 0 T)) :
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
    let PH := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) =>
      tensorHsInclusion (g := g₀) (r := 0) (s := 0)
        (by push_cast; rfl :
          ((k + 1 : ℕ) : ℝ) + 2 ≤ ((k + 1 + 2 : ℕ) : ℝ)))
    let Hjet := PH.comp (AddCircle.scalarHsTimeFirstJet (ι := Fin n) g₀ (k + 1 + 2))
    let qHigh := fun t => Hjet (σ + t, fHigh + V t)
    let AL := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by linarith : ((k + 1 : ℕ) : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) + 2)
    let PL := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) =>
      tensorHsInclusion (g := g₀) (r := 0) (s := 0)
        (by push_cast; rfl :
          ((k + 1 : ℕ) : ℝ) + 1 ≤ ((k + 1 + 1 : ℕ) : ℝ)))
    let qLow := fun t => PL (AddCircle.scalarHsTimeFirstJet g₀ (k + 1 + 1)
      (σ + t, B fHigh + W t))
    let QH := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) => AH)
    let Aone := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1)
    let QL := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) => Aone)
    let qPhys := fun t => scalarH1TimeCoordinate g₀
      (σ + t, P f + J (L (W t)))
    R fHigh = f → W =ᵐ[timeMeasure T] (fun t => B (V t)) →
    MemLp qHigh 2 (timeMeasure T) ∧
      (fun t => ContinuousLinearMap.piLpMap 2
        (fun _ : Option (Fin n ⊕ Fin n) => AL) (qHigh t)) =ᵐ[timeMeasure T] qLow ∧
      ContinuousOn qLow (Icc 0 T) ∧
      (∀ t, QL (qLow t) = qPhys t) ∧
      (fun t => QH (qHigh t)) =ᵐ[timeMeasure T] qPhys := by
  intro R L B K₀ P J AH PH Hjet qHigh AL PL qLow QH Aone QL qPhys hf hWV
  have hqHigh : MemLp qHigh 2 (timeMeasure T) := by
    have hbase := PH.comp_memLp'
      (AddCircle.memLp_scalarHsTimeCoordinate_firstJetHs g₀ (k + 1 + 2) T fHigh V)
    have hh := (memLp_const (Hjet (σ, 0))).add hbase
    apply hh.ae_eq
    filter_upwards [] with t
    change Hjet (σ, 0) + Hjet (t, fHigh + V t) = Hjet (σ + t, fHigh + V t)
    rw [← map_add]
    simp only [Prod.mk_add_mk, zero_add]
  have hHighLow : (fun t => ContinuousLinearMap.piLpMap 2
      (fun _ : Option (Fin n ⊕ Fin n) => AL) (qHigh t)) =ᵐ[timeMeasure T] qLow := by
    filter_upwards [hWV] with t hwt
    let Jraw := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by push_cast; linarith : ((k + 1 + 1 : ℕ) : ℝ) ≤ ((k + 1 + 2 : ℕ) : ℝ))
    have hraw := congrArg (fun A => A (fHigh + V t))
      (AddCircle.firstJetHs_comp_tensorHsInclusion (ι := Fin n) g₀
        (show k + 1 + 1 ≤ k + 1 + 2 by omega))
    change AddCircle.firstJetHs g₀ (k + 1 + 1) (B (fHigh + V t)) =
      ContinuousLinearMap.piLpMap 2 (fun _ : Fin n ⊕ Fin n => Jraw)
        (AddCircle.firstJetHs g₀ (k + 1 + 2) (fHigh + V t)) at hraw
    rw [map_add, ← hwt] at hraw
    have htime := AddCircle.tensorHsInclusion_scalarHsTimeCoordinate_eq g₀
      (by push_cast; linarith : ((k + 1 + 1 : ℕ) : ℝ) ≤ ((k + 1 + 2 : ℕ) : ℝ))
      (σ + t, AddCircle.firstJetHs g₀ (k + 1 + 2) (fHigh + V t))
    rw [← hraw] at htime
    refine Eq.trans ?_ (congrArg PL htime)
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  have hqLow : ContinuousOn qLow (Icc 0 T) :=
    PL.continuous.comp_continuousOn
      ((AddCircle.scalarHsTimeFirstJet g₀ (k + 1 + 1)).continuous.comp_continuousOn
        ((continuousOn_const.add continuousOn_id).prodMk (continuousOn_const.add hW)))
  have hLowPhys (t : ℝ) : QL (qLow t) = qPhys t := by
    let Rlow := circleHsPiInclusion g₀ (Fin n)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        ((1 : ℕ) : ℝ) + 2 ≤ ((k + 1 + 1 : ℕ) : ℝ) + 1)
    have hbase : Rlow (B fHigh) = f := by
      refine Eq.trans ?_ hf
      apply PiLp.ext
      intro i
      apply TensorHs.ext
      rfl
    have h := reference_scalarHsTimeFirstJet_projection g₀ (k + 1 + 1)
      (by omega) (σ + t) (B fHigh) (W t) f (L (W t)) hbase rfl
    refine Eq.trans ?_ h
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  have hHighPhys : (fun t => QH (qHigh t)) =ᵐ[timeMeasure T] qPhys := by
    filter_upwards [hHighLow] with t ht
    rw [← hLowPhys, ← ht]
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  exact ⟨hqHigh, hHighLow, hqLow, hLowPhys, hHighPhys⟩








private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem reference_exists_successor_coefficients_of_timeFirstJet
    {n : ℕ}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T σ : ℝ)
    (fref : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    {δ ρ : ℝ} (f : Metric.closedBall fref δ)
    (w : ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1))
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    {S : Set (Option (Fin n ⊕ Fin n) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F S) (hG : ContDiffOn ℝ ∞ G S) (hS : IsOpen S)
    (alpha : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g₀ 0 0 1)
    (reaction : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g₀ (Fin n) 1)
    (a₂ : ℝ → TensorHs g₀ 0 0 2) (b₂ : ℝ → CircleHsPi g₀ (Fin n) 2)
    (ha₂ : AEStronglyMeasurable a₂ (timeMeasure T))
    (hb₂ : AEStronglyMeasurable b₂ (timeMeasure T))
    (qHigh : ℝ → PiLp 2 (fun _ : Option (Fin n ⊕ Fin n) =>
      TensorHs g₀ 0 0 (((k + 1 : ℕ) : ℝ) + 2)))
    (qLow : ℝ → PiLp 2 (fun _ : Option (Fin n ⊕ Fin n) =>
      TensorHs g₀ 0 0 (((k + 1 : ℕ) : ℝ) + 1)))
    (hqHigh : MemLp qHigh 2 (timeMeasure T))
    (hqLow : ContinuousOn qLow (Icc 0 T)) :
    let K₀ := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : (1 : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let P := (circleFirstJet (ι := Fin n) g₀).comp K₀
    let J := (circleFirstJet (ι := Fin n) g₀).comp (circleHsPiCongr g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 = (1 : ℝ) + 1)).toLinearIsometry.toContinuousLinearMap
    let A₂ := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ 2)
    let P₂ := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 2)
    let AH := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 2)
    let AL := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by linarith : ((k + 1 : ℕ) : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) + 2)
    let Aone := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1)
    let QL := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) => Aone)
    circleSymmetricCoefficientFacts g₀ fref P J F G S δ ρ alpha reaction →
    (fun t => ContinuousLinearMap.piLpMap 2
      (fun _ : Option (Fin n ⊕ Fin n) => AL) (qHigh t)) =ᵐ[timeMeasure T] qLow →
    (∀ t, QL (qLow t) = scalarH1TimeCoordinate g₀ (σ + t, P f.val + J (w t))) →
    -ρ ≤ σ → σ + T ≤ ρ → (∀ t ∈ Icc 0 T, ‖w t‖ ≤ ρ) →
    (fun t => A₂ (a₂ t)) =ᵐ[timeMeasure T]
      (fun t => alpha f (σ + t) (w t)) →
    (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => A₂) (b₂ t)) =ᵐ[timeMeasure T]
      (fun t => reaction f (σ + t) (w t)) →
    ∃ (aHigh : timeL2 (TensorHs g₀ 0 0 (((k + 1 : ℕ) : ℝ) + 2)) T)
      (bHigh : timeL2 (CircleHsPi g₀ (Fin n) (((k + 1 : ℕ) : ℝ) + 2)) T),
      (fun t => P₂ (aHigh t)) =ᵐ[timeMeasure T] a₂ ∧
      (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => P₂) (bHigh t))
        =ᵐ[timeMeasure T] b₂ ∧
      (fun t => AH (aHigh t)) =ᵐ[timeMeasure T]
        (fun t => alpha f (σ + t) (w t)) ∧
      (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => AH) (bHigh t))
        =ᵐ[timeMeasure T] (fun t => reaction f (σ + t) (w t)) := by
  classical
  intro K₀ P J A₂ P₂ AH AL Aone QL hcoeff hHighLow hLowPhys hσlo hσhi hbound hae hbe
  let QH := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) => AH)
  let qPhys := fun t => scalarH1TimeCoordinate g₀ (σ + t, P f.val + J (w t))
  change ∀ t, QL (qLow t) = qPhys t at hLowPhys
  have hHighPhys : (fun t => QH (qHigh t)) =ᵐ[timeMeasure T] qPhys := by
    filter_upwards [hHighLow] with t ht
    rw [← hLowPhys, ← ht]
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  have hqPhys : ContinuousOn qPhys (Icc 0 T) := by
    exact (QL.continuous.comp_continuousOn hqLow).congr (fun t _ => (hLowPhys t).symm)
  let e : Icc (0 : ℝ) T × AddCircle (1 : ℝ) → (Option (Fin n ⊕ Fin n) → ℝ) :=
    fun p => scalarH1PiToContinuous g₀ (qPhys p.1) p.2
  have he : Continuous e := by
    have hqr : Continuous (fun t : Icc (0 : ℝ) T => qPhys t) :=
      continuousOn_iff_continuous_domRestrict.mp hqPhys
    exact continuous_eval.comp
      (((scalarH1PiToContinuous g₀).continuous.comp (hqr.comp continuous_fst)).prodMk
        continuous_snd)
  have htime (t : ℝ) (ht : t ∈ Icc 0 T) : σ + t ∈ Icc (-ρ) ρ :=
    ⟨hσlo.trans (le_add_of_nonneg_right ht.1),
      (show σ + t ≤ σ + T from add_le_add (le_refl σ) ht.2).trans hσhi⟩
  have hK : IsCompact (range e) := isCompact_range he
  have hKS : range e ⊆ S := by
    rintro z ⟨⟨t, x⟩, rfl⟩
    exact hcoeff.1 f (σ + t) (htime t t.2) (w t) (hbound t t.2) (mem_range_self x)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hqLow
  let Rbound := (Fintype.card (Option (Fin n ⊕ Fin n)) : ℝ) * D
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
  have hRange : ∀ᵐ t ∂timeMeasure T,
      range (scalarH1PiToContinuous g₀ (QH (qHigh t))) ⊆ range e := by
    filter_upwards [hHighPhys, hmem] with t ht htt
    rw [ht]
    rintro z ⟨x, rfl⟩
    exact ⟨(⟨t, htt⟩, x), rfl⟩
  have hBound : ∀ᵐ t ∂timeMeasure T, (∑ i, ‖AL (qHigh t i)‖) ≤ Rbound := by
    filter_upwards [hHighLow, hmem] with t ht htt
    change (∑ i, ‖ContinuousLinearMap.piLpMap 2
      (fun _ : Option (Fin n ⊕ Fin n) => AL) (qHigh t) i‖) ≤ _
    rw [ht]
    calc
      _ ≤ ∑ _i : Option (Fin n ⊕ Fin n), ‖qLow t‖ :=
        Finset.sum_le_sum (fun i _ => PiLp.norm_apply_le _ i)
      _ = (Fintype.card (Option (Fin n ⊕ Fin n)) : ℝ) * ‖qLow t‖ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Rbound := mul_le_mul_of_nonneg_left (hD t htt) (Nat.cast_nonneg _)
  have hcoords (t : ℝ) (z : AddCircle (1 : ℝ)) :
      scalarH1PiToContinuous g₀ (qPhys t) z =
        (fun i => match i with
          | none => σ + t
          | some i => scalarH1ToContinuous g₀ ((P f.val) i + (J (w t)) i) z) := by
    funext i
    cases i with
    | none => exact scalarH1TimeCoordinate_eval_none g₀ _ _
    | some i => rfl
  have hEval : ∀ᵐ t ∂timeMeasure T,
      (∀ z, scalarH1ToContinuous g₀ (A₂ (a₂ t)) z =
        F (scalarH1PiToContinuous g₀ (QH (qHigh t)) z)) ∧
      (∀ z j, scalarH1ToContinuous g₀ (A₂ (b₂ t j)) z =
        G (scalarH1PiToContinuous g₀ (QH (qHigh t)) z) j) := by
    filter_upwards [hHighPhys, hmem, hae, hbe] with t ht htt hat hbt
    constructor
    · intro z
      rw [hat, ht, hcoords]
      exact hcoeff.2.1 f (σ + t) (htime t htt) (w t) (hbound t htt) z
    · intro z j
      have hh := congrArg (fun v => v j) hbt
      change A₂ (b₂ t j) = reaction f (σ + t) (w t) j at hh
      rw [hh, ht, hcoords]
      exact hcoeff.2.2 f (σ + t) (htime t htt) (w t) (hbound t htt) z j
  have liftScalar (H : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
      (hH : ContDiffOn ℝ ∞ H S) (c₂ : ℝ → TensorHs g₀ 0 0 2)
      (hc₂ : AEStronglyMeasurable c₂ (timeMeasure T))
      (hEval₂ : ∀ᵐ t ∂timeMeasure T, ∀ z, scalarH1ToContinuous g₀ (A₂ (c₂ t)) z =
        H (scalarH1PiToContinuous g₀ (QH (qHigh t)) z)) :
      ∃ cHigh : timeL2 (TensorHs g₀ 0 0 (((k + 1 : ℕ) : ℝ) + 2)) T,
        (fun t => P₂ (cHigh t)) =ᵐ[timeMeasure T] c₂ := by
    obtain ⟨C, hC, hc⟩ := AddCircle.exists_scalarHs_composition_bound_of_lower_order_bound
      g₀ (k + 1) H hH hS hK hKS Rbound
    let bnorm := fun t => C * (1 + (Fintype.card (Option (Fin n ⊕ Fin n)) : ℝ) * ‖qHigh t‖)
    have hbnorm : MemLp bnorm 2 (timeMeasure T) :=
      ((memLp_const (1 : ℝ)).add
        (hqHigh.norm.const_mul (Fintype.card (Option (Fin n ⊕ Fin n)) : ℝ))).const_mul C
    have hlift : ∀ᵐ t ∂timeMeasure T,
        ∃ v : TensorHs g₀ 0 0 (((k + 1 : ℕ) : ℝ) + 2), P₂ v = c₂ t ∧ ‖v‖ ≤ bnorm t := by
      filter_upwards [hRange, hBound, hEval₂] with t hrt hbt het
      obtain ⟨v, hv, hve⟩ := hc (qHigh t) hrt hbt
      refine ⟨v, ?_, ?_⟩
      · apply tensorHsInclusion_injective (by norm_num : (1 : ℝ) ≤ 2)
        apply scalarH1ToContinuous_injective g₀
        apply ContinuousMap.ext
        intro z
        have hinc : A₂ (P₂ v) = AH v := by
          apply TensorHs.ext
          rfl
        rw [hinc]
        exact (hve z).trans (het z).symm
      · have hsum : (∑ i, ‖qHigh t i‖) ≤
            (Fintype.card (Option (Fin n ⊕ Fin n)) : ℝ) * ‖qHigh t‖ := by
          calc
            _ ≤ ∑ _i : Option (Fin n ⊕ Fin n), ‖qHigh t‖ :=
              Finset.sum_le_sum (fun i _ => PiLp.norm_apply_le _ i)
            _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact hv.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum) hC)
    obtain ⟨cHigh, hcHigh, _⟩ := exists_lp_lift_of_ae_exists_norm_le P₂.continuous
      (tensorHsInclusion_injective
        (show (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 2 from
          le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) (k + 1)))) hc₂ hbnorm hlift
    exact ⟨cHigh, hcHigh⟩
  obtain ⟨aHigh, haHigh⟩ := liftScalar F hF a₂ ha₂ (hEval.mono fun _ ht => ht.1)
  have hbcoord (j : Fin n) := liftScalar (fun z => G z j) (contDiffOn_pi.mp hG j)
    (fun t => b₂ t j)
    ((PiLp.continuous_apply 2 (fun _ : Fin n => TensorHs g₀ 0 0 2) j).comp_aestronglyMeasurable
      hb₂)
    (hEval.mono fun _ ht => fun z => ht.2 z j)
  choose bcoord hbcoord using hbcoord
  let E := Lp.piLpEquiv (𝕜 := ℝ)
    (X := fun _ : Fin n => TensorHs g₀ 0 0 (((k + 1 : ℕ) : ℝ) + 2)) (timeMeasure T)
  let bpi : PiLp 2 (fun _ : Fin n => timeL2
      (TensorHs g₀ 0 0 (((k + 1 : ℕ) : ℝ) + 2)) T) := WithLp.toLp 2 bcoord
  let bHigh := E.symm bpi
  have hbHigh : (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => P₂) (bHigh t))
      =ᵐ[timeMeasure T] b₂ := by
    filter_upwards [Lp.piLpEquiv_symm_apply (𝕜 := ℝ) (timeMeasure T) bpi,
      Filter.eventually_all.mpr hbcoord] with t ht hc
    apply PiLp.ext
    intro j
    have hj := congrArg (fun v => v j) ht
    change bHigh t j = bcoord j t at hj
    change P₂ (bHigh t j) = b₂ t j
    rw [hj]
    exact hc j
  refine ⟨aHigh, bHigh, haHigh, hbHigh, ?_, ?_⟩
  · filter_upwards [haHigh, hae] with t ht hat
    calc
      AH (aHigh t) = A₂ (P₂ (aHigh t)) := by apply TensorHs.ext; rfl
      _ = A₂ (a₂ t) := congrArg A₂ ht
      _ = _ := hat
  · filter_upwards [hbHigh, hbe] with t ht hbt
    have hinc : ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => AH) (bHigh t) =
        ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => A₂)
          (ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => P₂) (bHigh t)) := by
      apply PiLp.ext
      intro j
      apply TensorHs.ext
      rfl
    rw [hinc, ht]
    exact hbt








private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem reference_exists_successor_coefficients_timeShift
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
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g₀ (Fin n) 1)
    (a₂ : ℝ → TensorHs g₀ 0 0 2) (b₂ : ℝ → CircleHsPi g₀ (Fin n) 2)
    (ha₂ : AEStronglyMeasurable a₂ (timeMeasure T))
    (hb₂ : AEStronglyMeasurable b₂ (timeMeasure T)) :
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
    let A₂ := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ 2)
    let P₂ := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 2)
    let AH := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 2)
    circleSymmetricCoefficientFacts g₀ fref P J F G S δ ρ alpha reaction →
    R fHigh = f.val → W =ᵐ[timeMeasure T] (fun t => B (V t)) →
    -ρ ≤ σ → σ + T ≤ ρ → (∀ t ∈ Icc 0 T, ‖L (W t)‖ ≤ ρ) →
    (fun t => A₂ (a₂ t)) =ᵐ[timeMeasure T]
      (fun t => alpha f (σ + t) (L (W t))) →
    (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => A₂) (b₂ t)) =ᵐ[timeMeasure T]
      (fun t => reaction f (σ + t) (L (W t))) →
    ∃ (aHigh : timeL2 (TensorHs g₀ 0 0 (((k + 1 : ℕ) : ℝ) + 2)) T)
      (bHigh : timeL2 (CircleHsPi g₀ (Fin n) (((k + 1 : ℕ) : ℝ) + 2)) T),
      (fun t => P₂ (aHigh t)) =ᵐ[timeMeasure T] a₂ ∧
      (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => P₂) (bHigh t))
        =ᵐ[timeMeasure T] b₂ ∧
      (fun t => AH (aHigh t)) =ᵐ[timeMeasure T]
        (fun t => alpha f (σ + t) (L (W t))) ∧
      (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => AH) (bHigh t))
        =ᵐ[timeMeasure T] (fun t => reaction f (σ + t) (L (W t))) := by
  intro R L B K₀ P J A₂ P₂ AH hcoeff hf hWV hσlo hσhi hbound hae hbe
  let PH := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) =>
    tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by push_cast; rfl :
        ((k + 1 : ℕ) : ℝ) + 2 ≤ ((k + 1 + 2 : ℕ) : ℝ)))
  let Hjet := PH.comp (AddCircle.scalarHsTimeFirstJet (ι := Fin n) g₀ (k + 1 + 2))
  let qHigh := fun t => Hjet (σ + t, fHigh + V t)
  let PL := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) =>
    tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by push_cast; rfl :
        ((k + 1 : ℕ) : ℝ) + 1 ≤ ((k + 1 + 1 : ℕ) : ℝ)))
  let qLow := fun t => PL (AddCircle.scalarHsTimeFirstJet g₀ (k + 1 + 1)
    (σ + t, B fHigh + W t))
  obtain ⟨hqHigh, hHighLow, hqLow, hLowPhys, _⟩ :=
    reference_shifted_successor_timeFirstJet g₀ k T σ f.val fHigh V W hW hf hWV
  exact reference_exists_successor_coefficients_of_timeFirstJet g₀ k T σ fref f
    (fun t => L (W t)) F G hF hG hS alpha reaction a₂ b₂ ha₂ hb₂
    qHigh qLow hqHigh hqLow hcoeff hHighLow hLowPhys hσlo hσhi hbound hae hbe





private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem reference_seed_state_projection
    {n : ℕ}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ)
    (fHigh : CircleHsPi g₀ (Fin n) (((k + 1 + 2 : ℕ) : ℝ) + 1))
    (f : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    (V : timeL2 (CircleHsPi g₀ (Fin n) (((k + 1 + 2 : ℕ) : ℝ) + 1)) T)
    (W : ℝ → CircleHsPi g₀ (Fin n) (((k + 1 + 1 : ℕ) : ℝ) + 1))
    (hW : ContinuousOn W (Icc 0 T)) :
    let R := circleHsPiInclusion g₀ (Fin n)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        ((1 : ℕ) : ℝ) + 2 ≤ ((k + 1 + 2 : ℕ) : ℝ) + 1)
    let L := circleHsPiInclusion g₀ (Fin n)
      (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
        ((1 : ℕ) : ℝ) + 1 ≤ ((k + 1 + 1 : ℕ) : ℝ) + 1)
    let B := circleHsPiInclusion g₀ (Fin n)
      (by push_cast; linarith :
        ((k + 1 + 1 : ℕ) : ℝ) + 1 ≤ ((k + 1 + 2 : ℕ) : ℝ) + 1)
    let Bseed := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let V₃ := R.compLpL 2 (timeMeasure T) V
    let W₂ := fun t => L (W t)
    R fHigh = f →
    W =ᵐ[timeMeasure T] (fun t => B (V t)) →
    ContinuousOn W₂ (Icc 0 T) ∧
      W₂ =ᵐ[timeMeasure T] (fun t => Bseed (V₃ t)) ∧
      (fun t => R (fHigh + V t)) =ᵐ[timeMeasure T] (fun t => f + V₃ t) := by
  intro R L B Bseed V₃ W₂ hf hWV
  have hlow := tensorHsPi_ae_eq_of_inclusion g₀ 0 0
    (by push_cast; linarith :
      ((k + 1 + 1 : ℕ) : ℝ) + 1 ≤ ((k + 1 + 2 : ℕ) : ℝ) + 1)
    (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
      ((1 : ℕ) : ℝ) + 1 ≤ ((k + 1 + 1 : ℕ) : ℝ) + 1)
    (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
      ((1 : ℕ) : ℝ) + 2 ≤ ((k + 1 + 2 : ℕ) : ℝ) + 1)
    V W hWV.symm
  refine ⟨L.continuous.comp_continuousOn hW, hlow.symm, ?_⟩
  filter_upwards [R.coeFn_compLpL V] with t ht
  change V₃ t = R (V t) at ht
  rw [map_add, hf, ht]








private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩


private theorem reference_shifted_firstJet_exists_compact_range
    {X : Type*} {n : ℕ} {l : Filter X}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (T : ℝ)
    (P : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2) →L[ℝ]
      CircleHsPi g₀ (Fin n ⊕ Fin n) 1)
    (J : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) →L[ℝ]
      CircleHsPi g₀ (Fin n ⊕ Fin n) 1)
    (σ : X → ℝ) (σ₀ : ℝ) (hσ : Tendsto σ l (𝓝 σ₀))
    (f : X → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    (f₀ : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    (w : X → ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1))
    (w₀ : ℝ → CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1))
    (hf : Tendsto f l (𝓝 f₀))
    (hw₀ : ContinuousOn w₀ (Icc 0 T))
    (hw : TendstoUniformlyOn w w₀ l (Icc 0 T))
    (S : Set (Option (Fin n ⊕ Fin n) → ℝ)) (hS : IsOpen S) :
    let q := fun x t => scalarH1PiToContinuous g₀
      (scalarH1TimeCoordinate g₀ (σ x + t, P (f x) + J (w x t)))
    let q₀ := fun t => scalarH1PiToContinuous g₀
      (scalarH1TimeCoordinate g₀ (σ₀ + t, P f₀ + J (w₀ t)))
    (∀ t ∈ Icc 0 T, ∀ z, q₀ t z ∈ S) →
    ∃ K : Set (Option (Fin n ⊕ Fin n) → ℝ),
      IsCompact K ∧ K ⊆ S ∧
      (∀ t ∈ Icc 0 T, ∀ z, q₀ t z ∈ interior K) ∧
      ∀ᶠ x in l, ∀ t ∈ Icc 0 T, ∀ z, q x t z ∈ K := by
  intro q q₀ hmap₀
  let A := (scalarH1PiToContinuous (ι := Option (Fin n ⊕ Fin n)) g₀).comp
    (scalarH1TimeCoordinate (ι := Fin n ⊕ Fin n) g₀)
  let Atime := A.comp (ContinuousLinearMap.inl ℝ ℝ _)
  have htime (s t : ℝ) (v : CircleHsPi g₀ (Fin n ⊕ Fin n) 1) :
      Atime s + A (t, v) = A (s + t, v) := by
    change A (s, 0) + A (t, v) = A (s + t, v)
    rw [← map_add]
    simp only [Prod.mk_add_mk, zero_add]
  obtain ⟨hqbase₀, hqbase⟩ := reference_firstJet_tendstoUniformlyOn
    g₀ T P J f f₀ w w₀ hf hw₀ hw
  have hq : TendstoUniformlyOn q q₀ l (Icc 0 T) := by
    have h := (((Atime.continuous.tendsto σ₀).comp hσ).tendstoUniformlyOn_const
      (Icc 0 T)).add hqbase
    change TendstoUniformlyOn
      (fun x t => Atime (σ x) + A (t, P (f x) + J (w x t)))
      (fun t => Atime σ₀ + A (t, P f₀ + J (w₀ t))) l (Icc 0 T) at h
    simp only [htime] at h
    change TendstoUniformlyOn
      (fun x t => A (σ x + t, P (f x) + J (w x t)))
      (fun t => A (σ₀ + t, P f₀ + J (w₀ t))) l (Icc 0 T)
    exact h
  have hq₀ : ContinuousOn q₀ (Icc 0 T) := by
    have h : ContinuousOn (fun t => Atime σ₀ + A (t, P f₀ + J (w₀ t))) (Icc 0 T) :=
      continuousOn_const.add hqbase₀
    simp only [htime] at h
    change ContinuousOn (fun t => A (σ₀ + t, P f₀ + J (w₀ t))) (Icc 0 T)
    exact h
  exact hq.exists_isCompact_eventually_forall_eval_mem isCompact_Icc hq₀ hS hmap₀








private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem reference_h2_time_first_jet_ae
    {n : ℕ}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (T σ : ℝ)
    (fLow : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    (fHigh : CircleHsPi g₀ (Fin n) (((0 + 2 : ℕ) : ℝ) + 1))
    (V : timeL2 (CircleHsPi g₀ (Fin n) (((0 + 2 : ℕ) : ℝ) + 1)) T)
    (W : ℝ → CircleHsPi g₀ (Fin n) (((0 + 1 : ℕ) : ℝ) + 1)) :
    let R := circleHsPiInclusion g₀ (Fin n)
      (by norm_num :
        ((1 : ℕ) : ℝ) + 2 ≤ ((0 + 2 : ℕ) : ℝ) + 1)
    let L := circleHsPiInclusion g₀ (Fin n)
      (by norm_num :
        ((1 : ℕ) : ℝ) + 1 ≤ ((0 + 1 : ℕ) : ℝ) + 1)
    let B := circleHsPiInclusion g₀ (Fin n)
      (by push_cast; linarith :
        ((0 + 1 : ℕ) : ℝ) + 1 ≤ ((0 + 2 : ℕ) : ℝ) + 1)
    let K₀ := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : (1 : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let P := (circleFirstJet (ι := Fin n) g₀).comp K₀
    let J := (circleFirstJet (ι := Fin n) g₀).comp (circleHsPiCongr g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 = (1 : ℝ) + 1)).toLinearIsometry.toContinuousLinearMap
    let AH := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by norm_num :
        (1 : ℝ) ≤ ((0 : ℕ) : ℝ) + 2)
    let PH := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) =>
      tensorHsInclusion (g := g₀) (r := 0) (s := 0)
        (by norm_num :
          ((0 : ℕ) : ℝ) + 2 ≤ ((0 + 2 : ℕ) : ℝ)))
    let Hjet := PH.comp (AddCircle.scalarHsTimeFirstJet (ι := Fin n) g₀ (0 + 2))
    let QH := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) => AH)
    R fHigh = fLow → W =ᵐ[timeMeasure T] (fun t => B (V t)) →
    (fun t => QH (Hjet (σ + t, fHigh + V t))) =ᵐ[timeMeasure T]
      (fun t => scalarH1TimeCoordinate g₀ (σ + t, P fLow + J (L (W t)))) := by
  intro R L B K₀ P J AH PH Hjet QH hf hWV
  let Vlow := R.compLpL 2 (timeMeasure T) V
  let Blow := circleHsPiInclusion g₀ (Fin n)
    (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
  have hWVlow : (fun t => L (W t)) =ᵐ[timeMeasure T] fun t => Blow (Vlow t) := by
    filter_upwards [hWV, R.coeFn_compLpL V] with t hwt hRt
    change Vlow t = R (V t) at hRt
    rw [hwt, hRt]
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  have hseed := (reference_shifted_timeFirstJet_h2 g₀ T σ fLow Vlow
    (fun t => L (W t)) hWVlow).2
  let E := circleHsPiInclusion g₀ (Fin n)
    (by norm_num : ((2 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
  have hjet : (fun t => QH (Hjet (σ + t, fHigh + V t))) =ᵐ[timeMeasure T]
      fun t => scalarH1TimeCoordinate g₀ (σ + t, P fLow + J (L (W t))) := by
    filter_upwards [hseed, R.coeFn_compLpL V] with t ht hRt
    change Vlow t = R (V t) at hRt
    have hstate : E (fLow + Vlow t) = fHigh + V t := by
      rw [← hf, hRt]
      apply PiLp.ext
      intro i
      apply TensorHs.ext
      rfl
    refine Eq.trans ?_ ht
    change QH (Hjet (σ + t, fHigh + V t)) =
      ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) =>
        tensorHsInclusion (g := g₀) (r := 0) (s := 0)
          (by norm_num : (1 : ℝ) ≤ 2))
        (ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) =>
          tensorHsInclusion (g := g₀) (r := 0) (s := 0)
            (by norm_num : (2 : ℝ) ≤ ((2 : ℕ) : ℝ)))
          (AddCircle.scalarHsTimeFirstJet g₀ 2 (σ + t, E (fLow + Vlow t))))
    rw [hstate]
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  exact hjet

private theorem reference_h2_coefficients_eval_timeShift_ae
    {n : ℕ}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (T σ : ℝ)
    (fref : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    {δ ρ : ℝ} (f : Metric.closedBall fref δ)
    (fHigh : CircleHsPi g₀ (Fin n) (((0 + 2 : ℕ) : ℝ) + 1))
    (V : timeL2 (CircleHsPi g₀ (Fin n) (((0 + 2 : ℕ) : ℝ) + 1)) T)
    (W : ℝ → CircleHsPi g₀ (Fin n) (((0 + 1 : ℕ) : ℝ) + 1))
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    {S : Set (Option (Fin n ⊕ Fin n) → ℝ)}
    (alpha : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g₀ 0 0 1)
    (reaction : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g₀ (Fin n) 1)
    (a : timeL2 (TensorHs g₀ 0 0 (((0 : ℕ) : ℝ) + 2)) T)
    (b : timeL2 (CircleHsPi g₀ (Fin n) (((0 : ℕ) : ℝ) + 2)) T) :
    let R := circleHsPiInclusion g₀ (Fin n)
      (by norm_num :
        ((1 : ℕ) : ℝ) + 2 ≤ ((0 + 2 : ℕ) : ℝ) + 1)
    let L := circleHsPiInclusion g₀ (Fin n)
      (by norm_num :
        ((1 : ℕ) : ℝ) + 1 ≤ ((0 + 1 : ℕ) : ℝ) + 1)
    let B := circleHsPiInclusion g₀ (Fin n)
      (by push_cast; linarith :
        ((0 + 1 : ℕ) : ℝ) + 1 ≤ ((0 + 2 : ℕ) : ℝ) + 1)
    let K₀ := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : (1 : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let P := (circleFirstJet (ι := Fin n) g₀).comp K₀
    let J := (circleFirstJet (ι := Fin n) g₀).comp (circleHsPiCongr g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 = (1 : ℝ) + 1)).toLinearIsometry.toContinuousLinearMap
    let AH := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by norm_num :
        (1 : ℝ) ≤ ((0 : ℕ) : ℝ) + 2)
    let PH := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) =>
      tensorHsInclusion (g := g₀) (r := 0) (s := 0)
        (by norm_num :
          ((0 : ℕ) : ℝ) + 2 ≤ ((0 + 2 : ℕ) : ℝ)))
    let Hjet := PH.comp (AddCircle.scalarHsTimeFirstJet (ι := Fin n) g₀ (0 + 2))
    let QH := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) => AH)
    circleSymmetricCoefficientFacts g₀ fref P J F G S δ ρ alpha reaction →
    R fHigh = f.val → W =ᵐ[timeMeasure T] (fun t => B (V t)) →
    -ρ ≤ σ → σ + T ≤ ρ → (∀ t ∈ Icc 0 T, ‖L (W t)‖ ≤ ρ) →
    (fun t => AH (a t)) =ᵐ[timeMeasure T]
      (fun t => alpha f (σ + t) (L (W t))) →
    (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => AH) (b t))
      =ᵐ[timeMeasure T] (fun t => reaction f (σ + t) (L (W t))) →
    ((fun t => QH (Hjet (σ + t, fHigh + V t))) =ᵐ[timeMeasure T]
      (fun t => scalarH1TimeCoordinate g₀ (σ + t, P f.val + J (L (W t))))) ∧
    (∀ᵐ t ∂timeMeasure T,
      (∀ z, scalarH1ToContinuous g₀ (AH (a t)) z =
        F (scalarH1PiToContinuous g₀ (QH (Hjet (σ + t, fHigh + V t))) z)) ∧
      (∀ z j, scalarH1ToContinuous g₀ (AH (b t j)) z =
        G (scalarH1PiToContinuous g₀ (QH (Hjet (σ + t, fHigh + V t))) z) j)) := by
  intro R L B K₀ P J AH PH Hjet QH hcoeff hf hWV hσlo hσhi hbound ha hb
  have hjet := reference_h2_time_first_jet_ae g₀ T σ f.val fHigh V W hf hWV
  have hcoords (s : ℝ) (v : CircleHsPi g₀ (Fin n ⊕ Fin n) 1) (z : AddCircle (1 : ℝ)) :
      scalarH1PiToContinuous g₀ (scalarH1TimeCoordinate g₀ (s, v)) z =
        (fun i => match i with | none => s | some i => scalarH1ToContinuous g₀ (v i) z) := by
    funext i
    cases i with
    | none => exact scalarH1TimeCoordinate_eval_none g₀ _ _
    | some i => rfl
  refine ⟨hjet, ?_⟩
  filter_upwards [ha, hb, hjet, ae_restrict_mem measurableSet_Icc] with t hat hbt hjt htt
  have htime : σ + t ∈ Icc (-ρ) ρ := by
    constructor <;> linarith [htt.1, htt.2]
  have hjval (z : AddCircle (1 : ℝ)) :=
    (congrArg (fun v : CircleHsPi g₀ (Option (Fin n ⊕ Fin n)) 1 =>
      scalarH1PiToContinuous g₀ v z) hjt).trans
        (hcoords (σ + t) (P f.val + J (L (W t))) z)
  constructor
  · intro z
    exact (congrArg (fun v => scalarH1ToContinuous g₀ v z) hat).trans
      ((hcoeff.2.1 f (σ + t) htime (L (W t)) (hbound t htt) z).trans
        (congrArg F (hjval z).symm))
  · intro z j
    have hbj := congrArg (fun v => v j) hbt
    change AH (b t j) = reaction f (σ + t) (L (W t)) j at hbj
    exact (congrArg (fun v => scalarH1ToContinuous g₀ v z) hbj).trans
      ((hcoeff.2.2 f (σ + t) htime (L (W t)) (hbound t htt) z j).trans
        (congrArg (fun v => G v j) (hjval z).symm))

private theorem reference_selected_h2_coefficients_tendsto_timeShift
    {X : Type*} {n : ℕ} {l : Filter X}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (T : ℝ)
    (σ : X → ℝ) (σ₀ : ℝ) (hσ : Tendsto σ l (𝓝 σ₀))
    (fcenter : CircleHsPi g₀ (Fin n) (((0 + 2 : ℕ) : ℝ) + 1))
    (Δ : X → CircleHsPi g₀ (Fin n) (((0 + 2 : ℕ) : ℝ) + 1))
    (Δ₀ : CircleHsPi g₀ (Fin n) (((0 + 2 : ℕ) : ℝ) + 1))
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
      (CircleHsPi g₀ (Fin n) (((0 + 2 : ℕ) : ℝ) + 1)) T)
    (V₀ : timeL2 (CircleHsPi g₀ (Fin n) (((0 + 2 : ℕ) : ℝ) + 1)) T)
    (W : X → ℝ → CircleHsPi g₀ (Fin n) (((0 + 1 : ℕ) : ℝ) + 1))
    (W₀ : ℝ → CircleHsPi g₀ (Fin n) (((0 + 1 : ℕ) : ℝ) + 1))
    (a : X → timeL2 (TensorHs g₀ 0 0 (((0 : ℕ) : ℝ) + 2)) T)
    (a₀ : timeL2 (TensorHs g₀ 0 0 (((0 : ℕ) : ℝ) + 2)) T)
    (b : X → timeL2 (CircleHsPi g₀ (Fin n) (((0 : ℕ) : ℝ) + 2)) T)
    (b₀ : timeL2 (CircleHsPi g₀ (Fin n) (((0 : ℕ) : ℝ) + 2)) T)
    (hV : Tendsto V l (𝓝 V₀))
    (hW₀ : ContinuousOn W₀ (Icc 0 T))
    (hW : TendstoUniformlyOn W W₀ l (Icc 0 T)) :
    let R := circleHsPiInclusion g₀ (Fin n)
      (by norm_num :
        ((1 : ℕ) : ℝ) + 2 ≤ ((0 + 2 : ℕ) : ℝ) + 1)
    let L := circleHsPiInclusion g₀ (Fin n)
      (by norm_num :
        ((1 : ℕ) : ℝ) + 1 ≤ ((0 + 1 : ℕ) : ℝ) + 1)
    let B := circleHsPiInclusion g₀ (Fin n)
      (by push_cast; linarith :
        ((0 + 1 : ℕ) : ℝ) + 1 ≤ ((0 + 2 : ℕ) : ℝ) + 1)
    let K₀ := circleHsPiInclusion g₀ (Fin n)
      (by norm_num : (1 : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)
    let P := (circleFirstJet (ι := Fin n) g₀).comp K₀
    let J := (circleFirstJet (ι := Fin n) g₀).comp (circleHsPiCongr g₀ (Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 = (1 : ℝ) + 1)).toLinearIsometry.toContinuousLinearMap
    let AH := tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by norm_num :
        (1 : ℝ) ≤ ((0 : ℕ) : ℝ) + 2)
    circleSymmetricCoefficientFacts g₀ fref P J F G S δ ρ alpha reaction →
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
    Tendsto (fun x => (a x, b x)) l (𝓝 (a₀, b₀)) := by
  intro R L B K₀ P J AH hcoeff hf hf₀ hWV hWV₀ hgood hσlo hσhi hbound₀ ha ha₀ hb hb₀
  let fHigh := fun x => fcenter + Δ x
  let fHigh₀ := fcenter + Δ₀
  let w := fun x t => L (W x t)
  let w₀ := fun t => L (W₀ t)
  have hfHigh : Tendsto fHigh l (𝓝 fHigh₀) := tendsto_const_nhds.add hΔ
  have hfLow : Tendsto (fun x => (f x).val) l (𝓝 f₀.val) := by
    have h := (R.continuous.tendsto fHigh₀).comp hfHigh
    change Tendsto (fun x => R (fcenter + Δ x)) l (𝓝 (R (fcenter + Δ₀))) at h
    simpa only [hf, hf₀] using h
  have hw₀ : ContinuousOn w₀ (Icc 0 T) := L.continuous.comp_continuousOn hW₀
  have hw : TendstoUniformlyOn w w₀ l (Icc 0 T) :=
    L.uniformContinuous.comp_tendstoUniformlyOn hW
  let q₀ := fun t => scalarH1PiToContinuous g₀
    (scalarH1TimeCoordinate g₀ (σ₀ + t, P f₀.val + J (w₀ t)))
  have hmap₀ : ∀ t ∈ Icc 0 T, ∀ z, q₀ t z ∈ S := by
    intro t ht z
    have htt : σ₀ + t ∈ Icc (-ρ) ρ := by
      constructor <;> linarith [ht.1, ht.2]
    exact hcoeff.1 f₀ (σ₀ + t) htt (w₀ t) (hbound₀ t ht) (mem_range_self z)
  obtain ⟨K, hK, hKS, hlim, hfamily⟩ :=
    reference_shifted_firstJet_exists_compact_range g₀ T P J σ σ₀ hσ
      (fun x => (f x).val) f₀.val w w₀ hfLow hw₀ hw S hS hmap₀
  let PH := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) =>
    tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by norm_num :
        ((0 : ℕ) : ℝ) + 2 ≤ ((0 + 2 : ℕ) : ℝ)))
  let Hjet := PH.comp (AddCircle.scalarHsTimeFirstJet (ι := Fin n) g₀ (0 + 2))
  let QH := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) => AH)
  have hData := (hgood.and (ha.and hb)).mono fun x hx =>
    reference_h2_coefficients_eval_timeShift_ae g₀ T (σ x) fref (f x)
      (fHigh x) (V x) (W x) F G alpha reaction (a x) (b x)
      hcoeff (hf x) (hWV x) hx.1.1 hx.1.2.1 hx.1.2.2 hx.2.1 hx.2.2
  have hData₀ := reference_h2_coefficients_eval_timeShift_ae g₀ T σ₀ fref f₀
    fHigh₀ V₀ W₀ F G alpha reaction a₀ b₀ hcoeff hf₀ hWV₀ hσlo hσhi hbound₀ ha₀ hb₀
  have hrange : ∀ᶠ x in l, ∀ᵐ t ∂timeMeasure T,
      range (scalarH1PiToContinuous g₀ (QH (Hjet (σ x + t, fHigh x + V x t)))) ⊆ K := by
    filter_upwards [hfamily, hData] with x hx hdx
    filter_upwards [hdx.1, ae_restrict_mem measurableSet_Icc] with t ht htt
    rw [ht]
    rintro z ⟨y, rfl⟩
    exact hx t htt y
  have hrange₀ : ∀ᵐ t ∂timeMeasure T,
      range (scalarH1PiToContinuous g₀ (QH (Hjet (σ₀ + t, fHigh₀ + V₀ t)))) ⊆ K := by
    filter_upwards [hData₀.1, ae_restrict_mem measurableSet_Icc] with t ht htt
    rw [ht]
    rintro z ⟨y, rfl⟩
    exact interior_subset (hlim t htt y)
  have haT := AddCircle.tendsto_timeL2_scalarHs_composition_firstJet_timeShift_of_tendstoUniformlyOn
    g₀ 0 T σ σ₀ hσ F hF hS hK hKS fHigh fHigh₀ V V₀ a a₀ W W₀
    hfHigh hV hW₀ hW hWV hWV₀ hrange hrange₀
    (hData.mono fun _ hx => hx.2.mono fun _ ht => ht.1) (hData₀.2.mono fun _ ht => ht.1)
  have hbT := AddCircle.tendsto_timeL2_vectorHs_composition_firstJet_timeShift_of_tendstoUniformlyOn
    g₀ 0 T σ σ₀ hσ G hG hS hK hKS fHigh fHigh₀ V V₀ b b₀ W W₀
    hfHigh hV hW₀ hW hWV hWV₀ hrange hrange₀
    (hData.mono fun _ hx => hx.2.mono fun _ ht => ht.2) (hData₀.2.mono fun _ ht => ht.2)
  exact haT.prodMk_nhds hbT

private theorem reference_high_coefficients_eval_timeShift_ae
    {n : ℕ}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T σ : ℝ)
    (fref : CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 2))
    {δ ρ : ℝ} (f : Metric.closedBall fref δ)
    (fHigh : CircleHsPi g₀ (Fin n) (((k + 1 + 2 : ℕ) : ℝ) + 1))
    (V : timeL2 (CircleHsPi g₀ (Fin n) (((k + 1 + 2 : ℕ) : ℝ) + 1)) T)
    (W : ℝ → CircleHsPi g₀ (Fin n) (((k + 1 + 1 : ℕ) : ℝ) + 1))
    (F : (Option (Fin n ⊕ Fin n) → ℝ) → ℝ)
    (G : (Option (Fin n ⊕ Fin n) → ℝ) → Fin n → ℝ)
    {S : Set (Option (Fin n ⊕ Fin n) → ℝ)}
    (alpha : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → TensorHs g₀ 0 0 1)
    (reaction : Metric.closedBall fref δ → ℝ →
      CircleHsPi g₀ (Fin n) (((1 : ℕ) : ℝ) + 1) → CircleHsPi g₀ (Fin n) 1)
    (a : timeL2 (TensorHs g₀ 0 0 (((k + 1 : ℕ) : ℝ) + 2)) T)
    (b : timeL2 (CircleHsPi g₀ (Fin n) (((k + 1 : ℕ) : ℝ) + 2)) T) :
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
    let PH := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) =>
      tensorHsInclusion (g := g₀) (r := 0) (s := 0)
        (by push_cast; rfl :
          ((k + 1 : ℕ) : ℝ) + 2 ≤ ((k + 1 + 2 : ℕ) : ℝ)))
    let Hjet := PH.comp (AddCircle.scalarHsTimeFirstJet (ι := Fin n) g₀ (k + 1 + 2))
    let QH := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) => AH)
    circleSymmetricCoefficientFacts g₀ fref P J F G S δ ρ alpha reaction →
    R fHigh = f.val → W =ᵐ[timeMeasure T] (fun t => B (V t)) →
    -ρ ≤ σ → σ + T ≤ ρ → (∀ t ∈ Icc 0 T, ‖L (W t)‖ ≤ ρ) →
    (fun t => AH (a t)) =ᵐ[timeMeasure T]
      (fun t => alpha f (σ + t) (L (W t))) →
    (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => AH) (b t))
      =ᵐ[timeMeasure T] (fun t => reaction f (σ + t) (L (W t))) →
    ((fun t => QH (Hjet (σ + t, fHigh + V t))) =ᵐ[timeMeasure T]
      (fun t => scalarH1TimeCoordinate g₀ (σ + t, P f.val + J (L (W t))))) ∧
    (∀ᵐ t ∂timeMeasure T,
      (∀ z, scalarH1ToContinuous g₀ (AH (a t)) z =
        F (scalarH1PiToContinuous g₀ (QH (Hjet (σ + t, fHigh + V t))) z)) ∧
      (∀ z j, scalarH1ToContinuous g₀ (AH (b t j)) z =
        G (scalarH1PiToContinuous g₀ (QH (Hjet (σ + t, fHigh + V t))) z) j)) := by
  intro R L B K₀ P J AH PH Hjet QH hcoeff hf hWV hσlo hσhi hbound ha hb
  let KHigh := circleHsPiInclusion g₀ (Fin n)
    (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith :
      ((1 : ℕ) : ℝ) + 1 ≤ ((k + 1 + 2 : ℕ) : ℝ) + 1)
  have hwV : (fun t => L (W t)) =ᵐ[timeMeasure T] fun t => KHigh (V t) := by
    filter_upwards [hWV] with t ht
    rw [ht]
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  have hjet : (fun t => QH (Hjet (σ + t, fHigh + V t))) =ᵐ[timeMeasure T]
      fun t => scalarH1TimeCoordinate g₀ (σ + t, P f.val + J (L (W t))) := by
    filter_upwards [hwV] with t ht
    have h := reference_scalarHsTimeFirstJet_projection g₀ (k + 1 + 2)
      (by omega) (σ + t) fHigh (V t) f.val (L (W t)) hf ht.symm
    refine Eq.trans ?_ h
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  have hcoords (s : ℝ) (v : CircleHsPi g₀ (Fin n ⊕ Fin n) 1) (z : AddCircle (1 : ℝ)) :
      scalarH1PiToContinuous g₀ (scalarH1TimeCoordinate g₀ (s, v)) z =
        (fun i => match i with | none => s | some i => scalarH1ToContinuous g₀ (v i) z) := by
    funext i
    cases i with
    | none => exact scalarH1TimeCoordinate_eval_none g₀ _ _
    | some i => rfl
  refine ⟨hjet, ?_⟩
  filter_upwards [ha, hb, hjet, ae_restrict_mem measurableSet_Icc] with t hat hbt hjt htt
  have htime : σ + t ∈ Icc (-ρ) ρ := by
    constructor <;> linarith [htt.1, htt.2]
  constructor
  · intro z
    rw [hat, hjt, hcoords]
    exact hcoeff.2.1 f (σ + t) htime (L (W t)) (hbound t htt) z
  · intro z j
    have hbj := congrArg (fun v => v j) hbt
    change AH (b t j) = reaction f (σ + t) (L (W t)) j at hbj
    rw [hbj, hjt, hcoords]
    exact hcoeff.2.2 f (σ + t) htime (L (W t)) (hbound t htt) z j








private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem reference_selected_coefficients_tendsto_timeShift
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
    circleSymmetricCoefficientFacts g₀ fref P J F G S δ ρ alpha reaction →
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
    Tendsto (fun x => (a x, b x)) l (𝓝 (a₀, b₀)) := by
  intro R L B K₀ P J AH hcoeff hf hf₀ hWV hWV₀ hgood hσlo hσhi hbound₀ ha ha₀ hb hb₀
  let fHigh := fun x => fcenter + Δ x
  let fHigh₀ := fcenter + Δ₀
  let w := fun x t => L (W x t)
  let w₀ := fun t => L (W₀ t)
  have hfHigh : Tendsto fHigh l (𝓝 fHigh₀) := tendsto_const_nhds.add hΔ
  have hfLow : Tendsto (fun x => (f x).val) l (𝓝 f₀.val) := by
    have h := (R.continuous.tendsto fHigh₀).comp hfHigh
    change Tendsto (fun x => R (fcenter + Δ x)) l (𝓝 (R (fcenter + Δ₀))) at h
    simpa only [hf, hf₀] using h
  have hw₀ : ContinuousOn w₀ (Icc 0 T) := L.continuous.comp_continuousOn hW₀
  have hw : TendstoUniformlyOn w w₀ l (Icc 0 T) :=
    L.uniformContinuous.comp_tendstoUniformlyOn hW
  let q₀ := fun t => scalarH1PiToContinuous g₀
    (scalarH1TimeCoordinate g₀ (σ₀ + t, P f₀.val + J (w₀ t)))
  have hmap₀ : ∀ t ∈ Icc 0 T, ∀ z, q₀ t z ∈ S := by
    intro t ht z
    have htt : σ₀ + t ∈ Icc (-ρ) ρ := by
      constructor <;> linarith [ht.1, ht.2]
    exact hcoeff.1 f₀ (σ₀ + t) htt (w₀ t) (hbound₀ t ht) (mem_range_self z)
  obtain ⟨K, hK, hKS, hlim, hfamily⟩ :=
    reference_shifted_firstJet_exists_compact_range g₀ T P J σ σ₀ hσ
      (fun x => (f x).val) f₀.val w w₀ hfLow hw₀ hw S hS hmap₀
  let PH := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) =>
    tensorHsInclusion (g := g₀) (r := 0) (s := 0)
      (by push_cast; rfl :
        ((k + 1 : ℕ) : ℝ) + 2 ≤ ((k + 1 + 2 : ℕ) : ℝ)))
  let Hjet := PH.comp (AddCircle.scalarHsTimeFirstJet (ι := Fin n) g₀ (k + 1 + 2))
  let QH := ContinuousLinearMap.piLpMap 2 (fun _ : Option (Fin n ⊕ Fin n) => AH)
  have hData := (hgood.and (ha.and hb)).mono fun x hx =>
    reference_high_coefficients_eval_timeShift_ae g₀ k T (σ x) fref (f x)
      (fHigh x) (V x) (W x) F G alpha reaction (a x) (b x)
      hcoeff (hf x) (hWV x) hx.1.1 hx.1.2.1 hx.1.2.2 hx.2.1 hx.2.2
  have hData₀ := reference_high_coefficients_eval_timeShift_ae g₀ k T σ₀ fref f₀
    fHigh₀ V₀ W₀ F G alpha reaction a₀ b₀ hcoeff hf₀ hWV₀ hσlo hσhi hbound₀ ha₀ hb₀
  have hrange : ∀ᶠ x in l, ∀ᵐ t ∂timeMeasure T,
      range (scalarH1PiToContinuous g₀ (QH (Hjet (σ x + t, fHigh x + V x t)))) ⊆ K := by
    filter_upwards [hfamily, hData] with x hx hdx
    filter_upwards [hdx.1, ae_restrict_mem measurableSet_Icc] with t ht htt
    rw [ht]
    rintro z ⟨y, rfl⟩
    exact hx t htt y
  have hrange₀ : ∀ᵐ t ∂timeMeasure T,
      range (scalarH1PiToContinuous g₀ (QH (Hjet (σ₀ + t, fHigh₀ + V₀ t)))) ⊆ K := by
    filter_upwards [hData₀.1, ae_restrict_mem measurableSet_Icc] with t ht htt
    rw [ht]
    rintro z ⟨y, rfl⟩
    exact interior_subset (hlim t htt y)
  have haT := AddCircle.tendsto_timeL2_scalarHs_composition_firstJet_timeShift_of_tendstoUniformlyOn
    g₀ (k + 1) T σ σ₀ hσ F hF hS hK hKS fHigh fHigh₀ V V₀ a a₀ W W₀
    hfHigh hV hW₀ hW hWV hWV₀ hrange hrange₀
    (hData.mono fun _ hx => hx.2.mono fun _ ht => ht.1) (hData₀.2.mono fun _ ht => ht.1)
  have hbT := AddCircle.tendsto_timeL2_vectorHs_composition_firstJet_timeShift_of_tendstoUniformlyOn
    g₀ (k + 1) T σ σ₀ hσ G hG hS hK hKS fHigh fHigh₀ V V₀ b b₀ W W₀
    hfHigh hV hW₀ hW hWV hWV₀ hrange hrange₀
    (hData.mono fun _ hx => hx.2.mono fun _ ht => ht.2) (hData₀.2.mono fun _ ht => ht.2)
  exact haT.prodMk_nhds hbT

theorem exists_continuousOn_selected_coefficient_family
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
    circleSymmetricCoefficientFacts g fref P₀ J₀ diffusion drift S δ ρ alpha reaction →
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
  classical
  let BF := circleHsPiInclusion g (Fin n)
    (by push_cast; linarith :
      ((k + 1 + 2 : ℕ) : ℝ) + 1 ≤ ((k + 3 : ℕ) : ℝ) + 2)
  let BV := circleHsPiInclusion g (Fin n)
    (by push_cast; linarith :
      ((k + 1 + 2 : ℕ) : ℝ) + 1 ≤ ((k + 2 : ℕ) : ℝ) + 2)
  let BW := circleHsPiInclusion g (Fin n)
    (by push_cast; linarith :
      ((k + 1 + 1 : ℕ) : ℝ) + 1 ≤ ((k + 3 : ℕ) : ℝ))
  let Rr := circleHsPiInclusion g (Fin n)
    (by have hk := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith [hk] :
      ((1 : ℕ) : ℝ) + 2 ≤ ((k + 1 + 2 : ℕ) : ℝ) + 1)
  let Lr := circleHsPiInclusion g (Fin n)
    (by have hk := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith [hk] :
      ((1 : ℕ) : ℝ) + 1 ≤ ((k + 1 + 1 : ℕ) : ℝ) + 1)
  let Br := circleHsPiInclusion g (Fin n)
    (by push_cast; linarith :
      ((k + 1 + 1 : ℕ) : ℝ) + 1 ≤ ((k + 1 + 2 : ℕ) : ℝ) + 1)
  let Ur := fun x => BV.compLpL 2 (timeMeasure T) (U x)
  let Wr := fun x t => BW (W x t)
  have hRF (v : CircleHsPi g (Fin n) (((k + 3 : ℕ) : ℝ) + 2)) : Rr (BF v) = R v := by
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  have hLW (v : CircleHsPi g (Fin n) ((k + 3 : ℕ) : ℝ)) : Lr (BW v) = L v := by
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  have hWraw (x : X) : ContinuousOn (Wr x) (Icc 0 T) :=
    BW.continuous.comp_continuousOn (hW x)
  have hfraw (x : X) : Rr (BF (fHigh x)) = (f x).val := (hRF _).trans (hf x)
  have hWVraw (x : X) : Wr x =ᵐ[timeMeasure T] fun t => Br (Ur x t) := by
    filter_upwards [hWU x, BV.coeFn_compLpL (p := 2) (μ := timeMeasure T) (U x)]
      with t hwt hvt
    change BW (W x t) = Br (BV.compLpL 2 (timeMeasure T) (U x) t)
    rw [hwt, hvt]
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  have hgoodraw (x : X) :
      -ρ ≤ σ x ∧ σ x + T ≤ ρ ∧ ∀ t ∈ Icc 0 T, ‖Lr (Wr x t)‖ ≤ ρ := by
    refine ⟨(hgood x).1, (hgood x).2.1, ?_⟩
    intro t ht
    change ‖Lr (BW (W x t))‖ ≤ ρ
    rw [hLW]
    exact (hgood x).2.2 t ht
  have hex (x : X) := reference_exists_successor_coefficients_timeShift
    g k T (σ x) fref (f x) (BF (fHigh x)) (Ur x) (Wr x) (hWraw x)
    diffusion drift hdiffusion hdrift hS alpha reaction (a₂ x) (b₂ x) (ha₂ x) (hb₂ x)
    hcoeff (hfraw x) (hWVraw x) (hgoodraw x).1 (hgoodraw x).2.1 (hgoodraw x).2.2
    (by
      change (fun t => A₂ (a₂ x t)) =ᵐ[timeMeasure T]
        (fun t => alpha (f x) (σ x + t) (Lr (Wr x t)))
      simpa only [Wr, hLW] using ha₂physical x)
    (by
      change (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => A₂) (b₂ x t))
        =ᵐ[timeMeasure T] (fun t => reaction (f x) (σ x + t) (Lr (Wr x t)))
      simpa only [Wr, hLW] using hb₂physical x)
  choose ar br har₂ hbr₂ har hbr using hex
  let C := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by push_cast; linarith : ((k + 3 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 2)
  let CP := ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => C)
  let a := fun x => C.compLpL 2 (timeMeasure T) (ar x)
  let b := fun x => CP.compLpL 2 (timeMeasure T) (br x)
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    filter_upwards [C.coeFn_compLpL (p := 2) (μ := timeMeasure T) (ar x), har₂ x]
      with t hct ht
    change P₂ (C.compLpL 2 (timeMeasure T) (ar x) t) = a₂ x t
    rw [hct]
    convert ht using 1
    apply TensorHs.ext
    rfl
  · intro x
    filter_upwards [CP.coeFn_compLpL (p := 2) (μ := timeMeasure T) (br x), hbr₂ x]
      with t hct ht
    change (ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => P₂))
      (CP.compLpL 2 (timeMeasure T) (br x) t) = b₂ x t
    rw [hct]
    convert ht using 1
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  · intro x
    filter_upwards [C.coeFn_compLpL (p := 2) (μ := timeMeasure T) (ar x), har x]
      with t hct ht
    change A (C.compLpL 2 (timeMeasure T) (ar x) t) = _
    rw [hct]
    change _ = alpha (f x) (σ x + t) (Lr (Wr x t)) at ht
    simp only [Wr, hLW] at ht
    convert ht using 1
    apply TensorHs.ext
    rfl
  · intro x
    filter_upwards [CP.coeFn_compLpL (p := 2) (μ := timeMeasure T) (br x), hbr x]
      with t hct ht
    change (ContinuousLinearMap.piLpMap 2 (fun _ : Fin n => A))
      (CP.compLpL 2 (timeMeasure T) (br x) t) = _
    rw [hct]
    change _ = reaction (f x) (σ x + t) (Lr (Wr x t)) at ht
    simp only [Wr, hLW] at ht
    convert ht using 1
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  · intro l x₀ hσ hfHigh hforce hWlim
    let D := maximalRegularityVectorFieldL
      (ι := Fin n) (g := g) (r := 0) (s := 0) ((k + 2 : ℕ) : ℝ) hT.le
    have hUlim : Tendsto U l (𝓝 (U x₀)) := by
      have hD := (D.continuous.tendsto (force x₀)).comp hforce
      have heq (v : timeL2 (CircleHsPi g (Fin n) ((k + 2 : ℕ) : ℝ)) T) :
          D v = maximalRegularityDuhamelVectorField hT 0 v :=
        maximalRegularityVectorFieldL_eq_duhamel hT v
      simpa only [U, Function.comp_def, heq] using hD
    have hUr : Tendsto Ur l (𝓝 (Ur x₀)) :=
      ((BV.compLpL 2 (timeMeasure T)).continuous.tendsto (U x₀)).comp hUlim
    have hfr : Tendsto (fun x => BF (fHigh x)) l (𝓝 (BF (fHigh x₀))) :=
      (BF.continuous.tendsto (fHigh x₀)).comp hfHigh
    have hWr : TendstoUniformlyOn Wr (Wr x₀) l (Icc 0 T) :=
      BW.uniformContinuous.comp_tendstoUniformlyOn hWlim
    have hraw := reference_selected_coefficients_tendsto_timeShift
      g k T σ (σ x₀) hσ 0 (fun x => BF (fHigh x)) (BF (fHigh x₀)) hfr
      fref f (f x₀) diffusion drift hdiffusion hdrift hS alpha reaction
      Ur (Ur x₀) Wr (Wr x₀) ar (ar x₀) br (br x₀) hUr (hWraw x₀) hWr
      hcoeff (by simpa only [zero_add] using hfraw)
      (by simpa only [zero_add] using hfraw x₀) hWVraw (hWVraw x₀)
      (Eventually.of_forall hgoodraw) (hgoodraw x₀).1 (hgoodraw x₀).2.1
      (hgoodraw x₀).2.2 (Eventually.of_forall har) (har x₀)
      (Eventually.of_forall hbr) (hbr x₀)
    have harlim : Tendsto ar l (𝓝 (ar x₀)) :=
      (continuous_fst.tendsto (ar x₀, br x₀)).comp hraw
    have hbrlim : Tendsto br l (𝓝 (br x₀)) :=
      (continuous_snd.tendsto (ar x₀, br x₀)).comp hraw
    exact (((C.compLpL 2 (timeMeasure T)).continuous.tendsto (ar x₀)).comp harlim).prodMk_nhds
      (((CP.compLpL 2 (timeMeasure T)).continuous.tendsto (br x₀)).comp hbrlim)

end DifferentialGeometry.Analysis.Parabolic

end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TensorSpectral TimeSobolev QuasiLinear MaximalRegularity

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩



end DifferentialGeometry.Analysis.Parabolic
