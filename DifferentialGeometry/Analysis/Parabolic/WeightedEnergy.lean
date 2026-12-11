module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.IntegrationByParts
public import DifferentialGeometry.Geometry.Operator.Laplacian.TensorInner
public import DifferentialGeometry.Geometry.TensorField.Smoothness

@[expose] public section
section

open DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS (tensorInnerPointwise_eq_inner0S)
open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise_smul_left tensorInnerPointwise_smul_right)

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic

open Bundle _root_.Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product
open scoped _root_.Manifold _root_.Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [SigmaCompactSpace M]

theorem integral_sq_weighted_roughLap0SField_le_of_hasCompactSupport
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport (χ : M → ℝ))
    (S : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) s)
    {η : ℝ} (hη : 0 < η) :
    let A := metricNabla0S (I := I) g S
    let B := fun x => (DifferentialGeometry.Geometry.TensorField.Reindexing.CovariantSlot.covGradBundleEquiv (I := I) (M := M) 0 s x
      ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
        (unitScalarRSLiftSection (I := I) (M := M) (fun y => S y) x)))
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    (∫ x, χ x ^ 2 * inner0S (I := I) g x s
      (roughLap0SField (I := I) g S x) (S x) ∂μ) ≤
      (η - 1) * (∫ x, χ x ^ 2 * normSq0S (I := I) g x (s + 1) (A x) ∂μ) +
      η⁻¹ * (∫ x, normSq0S (I := I) g x (s + 1) (B x) ∂μ) := by
  classical
  dsimp only
  let A := metricNabla0S (I := I) g S
  let B := fun x => (DifferentialGeometry.Geometry.TensorField.Reindexing.CovariantSlot.covGradBundleEquiv (I := I) (M := M) 0 s x
      ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
        (unitScalarRSLiftSection (I := I) (M := M) (fun y => S y) x)))
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  obtain ⟨Sc, hSc, hSeq⟩ := (unitScalarRSLiftCₛ (I := I) S).exists_compactly_supported_eq_nhdsSet hχ
  obtain ⟨Ac, hAc, hAeq⟩ := (unitScalarRSLiftCₛ (I := I) A).exists_compactly_supported_eq_nhdsSet hχ
  have hsupport {k : ℕ} (F : Cₛ^∞⟮I; DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 k ℝ E,
      fun x : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 k I x⟯)
      (hF : IsCompact (closure {x : M | F x ≠ 0})) :
      HasCompactSupport (fun x => DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (F x)) := by
    apply HasCompactSupport.of_support_subset_isCompact hF
    intro x hx
    apply subset_closure
    intro hzero
    exact hx (by simp [hzero, DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel_zero])
  let S₀ : SmoothCcTensor g 0 s := ⟨Sc, hsupport Sc hSc⟩
  let A₀ : SmoothCcTensor g 0 (s + 1) := ⟨Ac, hsupport Ac hAc⟩
  let B₀ := Spectral.Tensor.CovGrad.Bridge.prependCovGradSlot (I := I) g 0 s χ S₀
  have hB (x : M) : B₀.toSection x (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) x) = B x := by
    rw [show B₀ = Spectral.Tensor.CovGrad.Bridge.prependCovGradSlot (I := I) g 0 s χ S₀ from rfl,
      Spectral.Tensor.CovGrad.Bridge.prependCovGradSlot_toSection_apply]
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · have hS : ∀ᶠ y in 𝓝 x, Sc y = unitScalarRSLiftCₛ (I := I) S y :=
        (nhds_le_nhdsSet hx) hSeq
      rw [show S₀.toSection x = unitScalarRSLiftCₛ (I := I) S x from hS.self_of_nhds]
      rfl
    · have hzero : mvfderiv (I := I) (χ : M → ℝ) x = 0 := by
        have hev : (χ : M → ℝ) =ᶠ[𝓝 x] (fun _ => 0) :=
          notMem_tsupport_iff_eventuallyEq.mp hx
        have hmfd_zero : mfderiv I 𝓘(ℝ, ℝ) (χ : M → ℝ) x = 0 := by
          rw [hev.mfderiv_eq, mfderiv_const]
          rfl
        simp [mvfderiv, hmfd_zero]
      simp only [B, hzero, ContinuousLinearMap.zero_smulRight, map_zero]
  have hBB : Integrable (fun x => normSq0S (I := I) g x (s + 1) (B x)) μ := by
    refine (B₀.integrable_inner_cross B₀).congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [SmoothCcTensor.toFun_apply, tensorInnerPointwise_eq_inner0S, hB, normSq0S_eq_inner]
  have hBA : Integrable (fun x => χ x * inner0S (I := I) g x (s + 1) (B x) (A x)) μ := by
    have hp := (scalarSmul (I := I) g 0 (s + 1) χ B₀).integrable_inner_cross A₀
    refine hp.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [scalarSmul_toFun_apply, tensorInnerPointwise_smul_left]
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · have hA : ∀ᶠ y in 𝓝 x, Ac y = unitScalarRSLiftCₛ (I := I) A y :=
        (nhds_le_nhdsSet hx) hAeq
      rw [SmoothCcTensor.toFun_apply, SmoothCcTensor.toFun_apply, tensorInnerPointwise_eq_inner0S, hB,
        show A₀.toSection x = unitScalarRSLiftCₛ (I := I) A x from hA.self_of_nhds,
        unitScalarRSLiftCₛ_apply, unitScalarRSLiftSection_apply_unit]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hAA : Integrable (fun x => χ x ^ 2 * normSq0S (I := I) g x (s + 1) (A x)) μ := by
    let V := scalarSmul (I := I) g 0 (s + 1) χ A₀
    refine (V.integrable_inner_cross V).congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [V]
    rw [scalarSmul_toFun_apply, tensorInnerPointwise_smul_left,
      tensorInnerPointwise_smul_right]
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · have hA : ∀ᶠ y in 𝓝 x, Ac y = unitScalarRSLiftCₛ (I := I) A y :=
        (nhds_le_nhdsSet hx) hAeq
      rw [SmoothCcTensor.toFun_apply, tensorInnerPointwise_eq_inner0S,
        show A₀.toSection x = unitScalarRSLiftCₛ (I := I) A x from hA.self_of_nhds,
        unitScalarRSLiftCₛ_apply, unitScalarRSLiftSection_apply_unit, normSq0S_eq_inner]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hpoint (x : M) :
      -(2 * (χ x * inner0S (I := I) g x (s + 1) (B x) (A x))) ≤
        η * (χ x ^ 2 * normSq0S (I := I) g x (s + 1) (A x)) +
          η⁻¹ * normSq0S (I := I) g x (s + 1) (B x) := by
    have hp := normSq0S_nonneg (I := I) g x (s + 1) ((η * χ x) • A x + B x)
    rw [_root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_add,
      normSq0S_eq_inner,
      _root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_smul_left,
      _root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_smul_right,
      ← normSq0S_eq_inner,
      _root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_smul_left,
      _root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_comm g x (s + 1) (A x) (B x)] at hp
    have hdiv := div_nonneg hp hη.le
    have halgebra (a b c : ℝ) :
        ((η * χ x) * ((η * χ x) * a) + 2 * ((η * χ x) * b) + c) / η =
          η * (χ x ^ 2 * a) + η⁻¹ * c + 2 * (χ x * b) := by
      field_simp
      ring
    rw [halgebra] at hdiv
    linarith
  have hi := integral_mono ((hBA.const_mul 2).neg)
    ((hAA.const_mul η).add (hBB.const_mul η⁻¹)) hpoint
  simp only [Pi.neg_apply, Pi.add_apply] at hi
  rw [integral_neg, integral_const_mul,
    integral_add (hAA.const_mul η) (hBB.const_mul η⁻¹),
    integral_const_mul, integral_const_mul] at hi
  have hg := Elliptic.integral_sq_weighted_covDiv0SField_eq_neg_metricNabla0S_of_hasCompactSupport
    (I := I) g s χ hχ S A
  change (∫ x, χ x ^ 2 * inner0S (I := I) g x s
      (roughLap0SField (I := I) g S x) (S x) ∂μ) =
    -(∫ x, χ x ^ 2 * normSq0S (I := I) g x (s + 1) (A x) ∂μ) -
      2 * (∫ x, χ x * inner0S (I := I) g x (s + 1) (B x) (A x) ∂μ) at hg
  change (∫ x, χ x ^ 2 * inner0S (I := I) g x s
      (roughLap0SField (I := I) g S x) (S x) ∂μ) ≤
    (η - 1) * (∫ x, χ x ^ 2 * normSq0S (I := I) g x (s + 1) (A x) ∂μ) +
      η⁻¹ * (∫ x, normSq0S (I := I) g x (s + 1) (B x) ∂μ)
  linarith

end DifferentialGeometry.Analysis.Parabolic
end
end

noncomputable section

open Bundle _root_.Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product
open scoped _root_.Manifold Topology ContDiff

namespace DifferentialGeometry.Analysis.Parabolic


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [SigmaCompactSpace M]

noncomputable def cutoffGradientTerm
    (χ : C^∞⟮I, M; ℝ⟯)
    (S : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 4) (x : M) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 5 I x :=
  (DifferentialGeometry.Geometry.TensorField.Reindexing.CovariantSlot.covGradBundleEquiv (I := I) (M := M) 0 4 x
    ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
      (unitScalarRSLiftSection (I := I) (M := M) (fun y => S y) x)))
    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)

theorem cutoff_energy_deriv_le
    (g : SmoothRiemannianMetric I M)
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport (χ : M → ℝ))
    (S : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 4)
    (U : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 5)
    (F : (x : M) → DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x)
    (Sdot : ℝ → (x : M) → DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x)
    (energy : ℝ → ℝ) (ρ rateRest R : ℝ → M → ℝ)
    {t ε δ η C_A C_U C_rem C_rest : ℝ}
    (hε : 0 < ε) (hη : 0 < η)
    (hSdot : ∀ x : M,
      Sdot t x = roughLap0SField (I := I) g S x + covDiv0SField (I := I) g U x + F x)
    (hR : ∀ x : M,
      R t x = rateRest t x + 2 * inner0S (I := I) g x 4 (Sdot t x) (S x))
    (hRcont : Continuous (R t))
    (hρcont : Continuous (ρ t))
    (hRate : ∀ x ∈ tsupport (χ : M → ℝ),
      rateRest t x ≤ C_rest * ρ t x +
        δ * C_A * normSq0S (I := I) g x 5 (metricNabla0S (I := I) g S x))
    (hS : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) g x 4 (S x) ≤ ρ t x)
    (hU : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) g x 5 (U x) ≤ C_U * ρ t x)
    (hF : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) g x 4 (F x) ≤ C_rem * ρ t x)
    (hderiv : HasDerivAt energy
      (∫ x, χ x ^ 2 * R t x ∂riemannianVolumeMeasure (I := I) (M := M) g) t) :
    deriv energy t ≤
      (C_rest + C_rem + 1 + (ε⁻¹ + 2) * C_U) *
        (∫ x, χ x ^ 2 * ρ t x ∂riemannianVolumeMeasure (I := I) (M := M) g) +
      (δ * C_A + 2 * η + ε - 2) *
        (∫ x, χ x ^ 2 * normSq0S (I := I) g x 5
          (metricNabla0S (I := I) g S x) ∂riemannianVolumeMeasure (I := I) (M := M) g) +
      (2 * η⁻¹ + 2) *
        (∫ x, normSq0S (I := I) g x 5 (cutoffGradientTerm (I := I) (M := M) χ S x)
          ∂riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let A := metricNabla0S (I := I) g S
  let B := fun x => cutoffGradientTerm (I := I) (M := M) χ S x
  have hi {f : M → ℝ} (hf : Continuous f) : Integrable (fun x => χ x ^ 2 * f x) μ := by
    apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      ((χ.contMDiff.continuous.pow 2).mul hf)
    apply HasCompactSupport.mono hχ
    intro x hx hzero
    exact hx (by simp [hzero])
  have hiR := hi (hRcont)
  have hiE := hi (hρcont)
  have hiL := hi ((DifferentialGeometry.Geometry.TensorField.contMDiff_inner0S (I := I) (M := M) g
    (roughLap0SField (I := I) g S) S).continuous)
  have hiV := hi ((DifferentialGeometry.Geometry.TensorField.contMDiff_inner0S (I := I) (M := M) g
    (covDiv0SField (I := I) g U) S).continuous)
  have hiD := hi (normSq0S_cont (I := I) (M := M) g A)
  have hpoint (x : M) : χ x ^ 2 * R t x ≤
      2 * (χ x ^ 2 * inner0S (I := I) g x 4
        (roughLap0SField (I := I) g S x) (S x)) +
      2 * (χ x ^ 2 * inner0S (I := I) g x 4
        (covDiv0SField (I := I) g U x) (S x)) +
      (C_rest + C_rem + 1) * (χ x ^ 2 * ρ t x) +
      (δ * C_A) * (χ x ^ 2 * normSq0S (I := I) g x 5 (A x)) := by
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · have hr := hRate x hx
      have hm := hF x hx
      have hpair := _root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.two_inner0S_le
        (I := I) g x 4 (F x) (S x)
      have hs := hS x hx
      have heq : R t x = rateRest t x +
          2 * inner0S (I := I) g x 4 (roughLap0SField (I := I) g S x) (S x) +
          2 * inner0S (I := I) g x 4 (covDiv0SField (I := I) g U x) (S x) +
          2 * inner0S (I := I) g x 4 (F x) (S x) := by
        rw [hR x, hSdot x, inner0S_add_left, inner0S_add_left]
        ring
      have hloc : R t x ≤
          2 * inner0S (I := I) g x 4 (roughLap0SField (I := I) g S x) (S x) +
          2 * inner0S (I := I) g x 4 (covDiv0SField (I := I) g U x) (S x) +
          (C_rest + C_rem + 1) * ρ t x +
          δ * C_A * normSq0S (I := I) g x 5 (A x) := by
        rw [heq]
        linarith only [hr, hm, hpair, hs]
      have hmul := mul_le_mul_of_nonneg_left hloc (sq_nonneg (χ x))
      nlinarith only [hmul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have himono := integral_mono hiR
    ((((hiL.const_mul 2).add (hiV.const_mul 2)).add (hiE.const_mul (C_rest + C_rem + 1))).add
      (hiD.const_mul (δ * C_A))) hpoint
  have heq₃ := integral_add
    (((hiL.const_mul 2).add (hiV.const_mul 2)).add (hiE.const_mul (C_rest + C_rem + 1)))
    (hiD.const_mul (δ * C_A))
  have heq₂ := integral_add ((hiL.const_mul 2).add (hiV.const_mul 2))
    (hiE.const_mul (C_rest + C_rem + 1))
  have heq₁ := integral_add (hiL.const_mul 2) (hiV.const_mul 2)
  simp only [Pi.add_apply] at himono heq₃ heq₂ heq₁
  rw [heq₃, heq₂, heq₁, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul] at himono
  have hprin := integral_sq_weighted_roughLap0SField_le_of_hasCompactSupport
    (I := I) (M := M) g χ hχ S hη
  have hflux := integral_sq_weighted_covDiv0SField_le_of_hasCompactSupport (I := I) (M := M)
    g χ hχ S U hρcont hε (hU := hU)
  have hder := hderiv.deriv
  rw [hder]
  change (∫ x, χ x ^ 2 * R t x ∂μ) ≤ _
  change (∫ x, χ x ^ 2 * inner0S (I := I) g x 4
      (roughLap0SField (I := I) g S x) (S x) ∂μ) ≤
    (η - 1) * (∫ x, χ x ^ 2 * normSq0S (I := I) g x 5 (A x) ∂μ) +
    η⁻¹ * (∫ x, normSq0S (I := I) g x 5 (B x) ∂μ) at hprin
  change 2 * (∫ x, χ x ^ 2 * inner0S (I := I) g x 4
      (covDiv0SField (I := I) g U x) (S x) ∂μ) ≤
    ε * (∫ x, χ x ^ 2 * normSq0S (I := I) g x 5 (A x) ∂μ) +
    (ε⁻¹ + 2) * C_U * (∫ x, χ x ^ 2 * ρ t x ∂μ) +
    2 * (∫ x, normSq0S (I := I) g x 5 (B x) ∂μ) at hflux
  nlinarith only [himono, hprin, hflux]

end DifferentialGeometry.Analysis.Parabolic
