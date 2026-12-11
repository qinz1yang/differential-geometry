module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import DifferentialGeometry.Topology.Morse.RegularLevel.FieldBand
public import DifferentialGeometry.Geometry.Metric.Comparison.RadialProperSublevel
public import DifferentialGeometry.Geometry.Metric.CurveSpeed
public import DifferentialGeometry.Geometry.Metric.Distance.LipschitzLevel
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.CoreIsotopyGeometry
public import DifferentialGeometry.Topology.Morse.RegularLevel.VerticalBand

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function Bundle
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric.Comparison

open DifferentialGeometry.Topology.Morse

section Riemannian

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem radialBand_gradient_diffeomorph {m : ℕ} (hdim : Module.finrank ℝ E = m + 1)
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g) {p : M}
    {η : M → ℝ} {ε : ℝ≥0} {e : ℝ} (hε1 : (ε : ℝ) < 1) (he : e < 1 / 40)
    (hclose : ∀ x, |η x - dist p x| < e) (hlip : LipschitzWith ε (fun x => η x - dist p x))
    {W : Set M} (hW : IsOpen W) (hCW : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 → x ∈ W)
    (hηW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W)
    (hgrad : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 →
      (1 - (ε : ℝ)) ^ 2 ≤
        g.inner x (gradientFun (I := I) g η x) (gradientFun (I := I) g η x)) :
    haveI : Fact ((1 / 8 : ℝ) < 3) := ⟨by norm_num⟩
    ∃ Φ : ℝ → Diffeomorph I I M M ∞,
      Φ 0 = Diffeomorph.refl I M ∞ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => (Φ q.1).symm q.2) ∧
      (∀ s t x, Φ (s + t) x = Φ t (Φ s x)) ∧
      (∀ x, η x ∈ Icc (1 / 8 : ℝ) 3 → ∀ s ∈ Icc (1 / 8 : ℝ) 3, η (Φ (s - η x) x) = s) ∧
      (∃ S : Set M, IsCompact S ∧ S ⊆ W ∧ ∀ t x, x ∉ S → Φ t x = x ∧ (Φ t).symm x = x) ∧
      (∀ x t, η (Φ t x) ∈ Icc (1 / 8 : ℝ) 3 →
        HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) t ((1 : ℝ →L[ℝ] ℝ).smulRight
          ((g.inner (Φ t x) (gradientFun (I := I) g η (Φ t x))
            (gradientFun (I := I) g η (Φ t x)))⁻¹ • gradientFun (I := I) g η (Φ t x)))) ∧
      (∀ y, η y ∈ Icc (1 / 8 : ℝ) 3 →
        √(g.inner y ((g.inner y (gradientFun (I := I) g η y) (gradientFun (I := I) g η y))⁻¹ •
            gradientFun (I := I) g η y)
          ((g.inner y (gradientFun (I := I) g η y) (gradientFun (I := I) g η y))⁻¹ •
            gradientFun (I := I) g η y)) ≤ (1 - (ε : ℝ))⁻¹) ∧
      (∀ x, η x = 1 → ∀ s t, 1 / 8 ≤ s → s ≤ t → t ≤ 3 →
        (1 - 2 * (ε : ℝ)) / (1 - ε) * (t - s) ≤
          dist p (Φ (t - 1) x) - dist p (Φ (s - 1) x)) ∧
      ∃ (cs₁ : ChartedSpace (MorseModel m) ↥({x | η x = 1} : Set M))
        (cs₂ : ChartedSpace (MorseHalfSpace m) ↥(η ⁻¹' Icc (1 / 8 : ℝ) 3)),
        letI := cs₁
        letI := cs₂
        IsManifold 𝓘(ℝ, MorseModel m) ∞ ↥({x | η x = 1} : Set M) ∧
        IsManifold (morseModelWithCornersHalfSpace m) ∞ ↥(η ⁻¹' Icc (1 / 8 : ℝ) 3) ∧
        ContMDiff 𝓘(ℝ, MorseModel m) I ∞ (fun x : ↥({x | η x = 1} : Set M) => (x : M)) ∧
        ContMDiff (morseModelWithCornersHalfSpace m) I ∞
          (fun y : ↥(η ⁻¹' Icc (1 / 8 : ℝ) 3) => (y : M)) ∧
        (∀ y : ↥(η ⁻¹' Icc (1 / 8 : ℝ) 3), (morseModelWithCornersHalfSpace m).IsBoundaryPoint y ↔
          η (y : M) = 1 / 8 ∨ η (y : M) = 3) ∧
        ∃ d : Diffeomorph ((𝓘(ℝ, MorseModel m)).prod (𝓡∂ 1)) (morseModelWithCornersHalfSpace m)
            (↥({x | η x = 1} : Set M) × Icc (1 / 8 : ℝ) 3) ↥(η ⁻¹' Icc (1 / 8 : ℝ) 3) ∞,
          (∀ q, (d q : M) = Φ ((q.2 : ℝ) - 1) q.1) ∧
          (∀ y, ((d.symm y).1 : M) = Φ (1 - η y) y) ∧
          (∀ y, ((d.symm y).2 : ℝ) = η y) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨Φ, hΦ0, hΦc, hΦs, hΦadd, hval, hsupp, hvel, hspeed, htrack, -⟩ :=
    radialBand_gradient_product g hEnorm hε1 he hclose hlip hW hCW hηW hgrad
  have hη : Continuous η :=
    (hlip.continuous.add (continuous_const.dist continuous_id)).congr
      (fun x => sub_add_cancel (η x) (dist p x))
  have : ProperSpace M :=
    ⟨fun x r => DifferentialGeometry.Geometry.Exponential.soul_isCompact_closedBall
      (I := I) g hEnorm x r⟩
  have hK : IsCompact (η ⁻¹' Icc (1 / 8 : ℝ) 3) :=
    isCompact_preimage_of_abs_sub_dist_lt hη hclose isCompact_Icc
  have hKann := radialBand_subset_annulus hclose he
  have hKW : η ⁻¹' Icc (1 / 8 : ℝ) 3 ⊆ W := fun x hx =>
    hCW x (hKann hx).1.le (hKann hx).2.le
  have hregη : ∀ x ∈ η ⁻¹' Icc (1 / 8 : ℝ) 3, mfderiv I 𝓘(ℝ, ℝ) η x ≠ 0 := by
    intro x hx
    apply DifferentialGeometry.Analysis.mfderiv_ne_zero_of_mvfderiv_pos
      (v := gradientFun (I := I) g η x)
    rw [← inner_gradientFun (I := I) g η x]
    have hm : 0 < 1 - (ε : ℝ) := by linarith
    exact lt_of_lt_of_le (by positivity) (hgrad x (hKann hx).1.le (hKann hx).2.le)
  have hΦ0' : ∀ x, Φ 0 x = x := fun x => by rw [hΦ0]; rfl
  exact ⟨Φ, hΦ0, hΦc, hΦs, hΦadd, hval, hsupp, hvel, hspeed, htrack,
    exists_flowBand_diffeomorph_of_contMDiffOn (Φ := fun t x => Φ t x) hdim hη hW hηW
      (by norm_num) ⟨by norm_num, by norm_num⟩ hK hKW hregη hΦc hΦadd hΦ0' hval⟩


theorem radialBand_gradient_diffeomorph_height {m : ℕ} (hdim : Module.finrank ℝ E = m + 1)
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g) {p : M}
    {η : M → ℝ} {ε : ℝ≥0} {e : ℝ} (hε1 : (ε : ℝ) < 1) (he : e < 1 / 40)
    (hclose : ∀ x, |η x - dist p x| < e) (hlip : LipschitzWith ε (fun x => η x - dist p x))
    {W : Set M} (hW : IsOpen W) (hCW : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 → x ∈ W)
    (hηW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W)
    (hgrad : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 →
      (1 - (ε : ℝ)) ^ 2 ≤
        g.inner x (gradientFun (I := I) g η x) (gradientFun (I := I) g η x)) :
    haveI : Fact ((1 / 8 : ℝ) < 3) := ⟨by norm_num⟩
    ∃ (cs₁ : ChartedSpace (MorseModel m) ↥({x | η x = 1} : Set M))
      (cs₂ : ChartedSpace (MorseHalfSpace m) ↥(η ⁻¹' Icc (1 / 8 : ℝ) 3)),
      letI := cs₁
      letI := cs₂
      ∃ d : Diffeomorph ((𝓘(ℝ, MorseModel m)).prod (𝓡∂ 1)) (morseModelWithCornersHalfSpace m)
          (↥({x | η x = 1} : Set M) × Icc (1 / 8 : ℝ) 3) ↥(η ⁻¹' Icc (1 / 8 : ℝ) 3) ∞,
        (∀ q, η (d q : M) = q.2) ∧
        ∀ x : ↥({x | η x = 1} : Set M), (d (x, ⟨1, by norm_num, by norm_num⟩) : M) = x := by
  let H := radialBand_gradient_diffeomorph hdim g hEnorm hε1 he hclose hlip hW hCW hηW hgrad
  let bandTail := H.choose_spec.2.2.2.2.2.2.2.2.2
  let bandBody := bandTail.choose_spec.choose_spec
  let dEx := bandBody.2.2.2.2.2
  let hval := H.choose_spec.2.2.2.2.1
  let hΦ0 := H.choose_spec.1
  let hd := dEx.choose_spec.1
  refine ⟨bandTail.choose, bandTail.choose_spec.choose, dEx.choose, fun q => ?_, fun x => ?_⟩
  · have hx : η (q.1 : M) = 1 := q.1.2
    have h := hval q.1 (by rw [hx]; norm_num) q.2 q.2.2
    rw [hx] at h
    rw [hd q]
    exact h
  · rw [hd, sub_self, hΦ0]
    rfl

end Riemannian

end DifferentialGeometry.Geometry.Collapse
