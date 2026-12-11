module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DifferentialGeometry.Geometry.Bundle.TotalSpaceOpenDisk
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalOpenDiskBundle
public import DifferentialGeometry.Geometry.Bundle.TotalSpaceSmul
public import DifferentialGeometry.Topology.Manifold.TransportedCarrier
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

section Euler

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ s, AddCommGroup (V s)]
  [∀ s, Module ℝ (V s)] [∀ s, TopologicalSpace (V s)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V IB]

variable (F V) in
def carrierFiberScale (p : ℝ × TotalSpace F V) : TotalSpace F V :=
  ⟨p.2.proj, p.1 • p.2.snd⟩

omit [IsManifold IB ∞ B] [ContMDiffVectorBundle ∞ F V IB] in
theorem contMDiff_carrierFiberScale :
    ContMDiff (𝓘(ℝ, ℝ).prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F)) ∞ (carrierFiberScale F V) :=
  DifferentialGeometry.Geometry.Bundle.VectorBundle.contMDiff_totalSpace_smul

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F V)] [∀ s, TopologicalSpace (V s)] [ChartedSpace HB B]
  [IsManifold IB ∞ B] [ContMDiffVectorBundle ∞ F V IB] [FiberBundle F V] [VectorBundle ℝ F V] in
theorem carrierFiberScale_one (z : TotalSpace F V) : carrierFiberScale F V (1, z) = z := by
  change (⟨z.proj, (1 : ℝ) • z.snd⟩ : TotalSpace F V) = z
  rw [one_smul]

variable (IB) in
def carrierEulerVector (z : TotalSpace F V) : TangentSpace (IB.prod 𝓘(ℝ, F)) z :=
  mfderiv (𝓘(ℝ, ℝ).prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F)) (carrierFiberScale F V) (1, z)
    ((1 : ℝ), (0 : EB × F))

theorem contMDiff_carrierEulerVector :
    ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)).tangent ∞
      (fun z => (⟨z, carrierEulerVector IB z⟩ : TangentBundle (IB.prod 𝓘(ℝ, F)) (TotalSpace F V))) := by
  have hσ : ContMDiff (IB.prod 𝓘(ℝ, F)) (𝓘(ℝ, ℝ).prod (IB.prod 𝓘(ℝ, F))).tangent ∞
      (fun z : TotalSpace F V =>
        (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ (IB.prod 𝓘(ℝ, F)) (TotalSpace F V)).symm
          ((⟨(1 : ℝ), (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ),
            (Bundle.zeroSection (EB × F) (TangentSpace (IB.prod 𝓘(ℝ, F)) :
              TotalSpace F V → Type _) z))) :=
    contMDiff_equivTangentBundleProd_symm.comp
      (contMDiff_const.prodMk
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace (IB.prod 𝓘(ℝ, F)) :
          TotalSpace F V → Type _)))
  have hT := (contMDiff_carrierFiberScale (IB := IB) (F := F) (V := V)).contMDiff_tangentMap
    (m := ∞) (by simp)
  refine (hT.comp hσ).congr ?_
  intro z
  change (⟨z, carrierEulerVector IB z⟩ : TangentBundle (IB.prod 𝓘(ℝ, F)) (TotalSpace F V)) =
    ⟨carrierFiberScale F V (1, z), carrierEulerVector IB z⟩
  exact congrArg (fun b => (⟨b, carrierEulerVector IB z⟩ :
    TangentBundle (IB.prod 𝓘(ℝ, F)) (TotalSpace F V))) (carrierFiberScale_one z).symm

omit [IsManifold IB ∞ B] [ContMDiffVectorBundle ∞ F V IB] in
theorem hasMFDerivAt_carrierScaleCurve (z : TotalSpace F V) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (IB.prod 𝓘(ℝ, F))
      (fun t : ℝ => (⟨z.proj, t • z.snd⟩ : TotalSpace F V)) 1
      ((1 : ℝ →L[ℝ] ℝ).smulRight (carrierEulerVector IB z)) := by
  have hc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (IB.prod 𝓘(ℝ, F))) (fun t : ℝ => (t, z)) 1
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
    (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (1 : ℝ)).prodMk (hasMFDerivAt_const z 1)
  have hμ : HasMFDerivAt (𝓘(ℝ, ℝ).prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F))
      (carrierFiberScale F V) (1, z)
      (mfderiv (𝓘(ℝ, ℝ).prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F)) (carrierFiberScale F V) (1, z)) :=
    (contMDiff_carrierFiberScale.mdifferentiable (by simp) (1, z)).hasMFDerivAt
  have h := hμ.comp 1 hc
  have hd : ((1 : ℝ →L[ℝ] ℝ).smulRight (carrierEulerVector IB z) : ℝ →L[ℝ] EB × F) =
      (mfderiv (𝓘(ℝ, ℝ).prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F)) (carrierFiberScale F V)
        (1, z)).comp ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] EB × F)) := by
    refine ContinuousLinearMap.ext_ring ?_
    change (1 : ℝ →L[ℝ] ℝ) 1 • carrierEulerVector IB z = carrierEulerVector IB z
    rw [one_apply_eq_self, one_smul]
  exact h.congr_mfderiv hd.symm

end Euler

section Coefficient

def carrierRadialCoeff (prof : ℝ → ℝ) (q : ℝ) : ℝ :=
  prof (Real.sqrt q) / Real.sqrt q

theorem contDiff_carrierRadialCoeff {δ : ℝ} (hδ : 0 < δ) {prof : ℝ → ℝ}
    (hprof : ContDiff ℝ ∞ prof) (hprof0 : ∀ τ ≤ δ, prof τ = 0) :
    ContDiff ℝ ∞ (carrierRadialCoeff prof) := by
  refine contDiff_iff_contDiffAt.mpr fun q => ?_
  rcases lt_or_ge q (δ ^ 2) with hq | hq
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hq] with q' hq'
    have hs : Real.sqrt q' < δ := (Real.sqrt_lt' hδ).mpr hq'
    simp [carrierRadialCoeff, hprof0 _ hs.le]
  · have hq0 : q ≠ 0 := (lt_of_lt_of_le (by positivity) hq).ne'
    have hsq : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hq)).ne'
    exact (hprof.contDiffAt.comp q (Real.contDiffAt_sqrt hq0)).div
      (Real.contDiffAt_sqrt hq0) hsq

theorem carrierRadialCoeff_mul_self {prof : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ) :
    carrierRadialCoeff prof (τ * τ) = prof τ / τ := by
  simp [carrierRadialCoeff, Real.sqrt_mul_self hτ.le]

theorem carrierRadialCoeff_zero (prof : ℝ → ℝ) : carrierRadialCoeff prof 0 = 0 := by
  simp [carrierRadialCoeff]

end Coefficient

section Radial

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ s, NormedAddCommGroup (V s)]
  [∀ s, InnerProductSpace ℝ (V s)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V IB]

variable (IB) in
def carrierRadialField (prof : ℝ → ℝ) (z : TotalSpace F V) : TangentSpace (IB.prod 𝓘(ℝ, F)) z :=
  carrierRadialCoeff prof (inner ℝ z.snd z.snd) • carrierEulerVector IB z

theorem contMDiff_carrierRadialField [IsContMDiffRiemannianBundle IB ∞ F V] {δ : ℝ} (hδ : 0 < δ)
    {prof : ℝ → ℝ} (hprof : ContDiff ℝ ∞ prof) (hprof0 : ∀ τ ≤ δ, prof τ = 0) :
    ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)).tangent ∞
      (fun z => (⟨z, carrierRadialField IB prof z⟩ :
        TangentBundle (IB.prod 𝓘(ℝ, F)) (TotalSpace F V))) := by
  have hq : ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
      (fun z : TotalSpace F V => inner ℝ z.snd z.snd) :=
    contMDiff_id.inner_bundle contMDiff_id
  have hc : ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
      (fun z : TotalSpace F V => carrierRadialCoeff prof (inner ℝ z.snd z.snd)) :=
    (contDiff_carrierRadialCoeff hδ hprof hprof0).comp_contMDiff hq
  exact hc.smul_section contMDiff_carrierEulerVector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

omit [IsManifold IB ∞ B] [ContMDiffVectorBundle ∞ F V IB] in
theorem mfderiv_carrierEulerVector_of_ray {e : TotalSpace F V → M} (s : B) (w : V s) (τ : ℝ)
    (he : MDifferentiableAt (IB.prod 𝓘(ℝ, F)) I e ⟨s, τ • w⟩)
    {Y : TangentSpace I (e ⟨s, τ • w⟩)}
    (hY : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t : ℝ => e ⟨s, t • w⟩) τ ((1 : ℝ →L[ℝ] ℝ).smulRight Y)) :
    mfderiv (IB.prod 𝓘(ℝ, F)) I e ⟨s, τ • w⟩ (carrierEulerVector IB ⟨s, τ • w⟩) = τ • Y := by
  have h1 : (⟨s, (1 : ℝ) • τ • w⟩ : TotalSpace F V) = ⟨s, τ • w⟩ :=
    carrierFiberScale_one (⟨s, τ • w⟩ : TotalSpace F V)
  have hez : HasMFDerivAt (IB.prod 𝓘(ℝ, F)) I e (⟨s, (1 : ℝ) • τ • w⟩ : TotalSpace F V)
      (mfderiv (IB.prod 𝓘(ℝ, F)) I e ⟨s, τ • w⟩) := by
    rw [h1]
    exact he.hasMFDerivAt
  have hA := hez.comp 1 (hasMFDerivAt_carrierScaleCurve (IB := IB) (⟨s, τ • w⟩ : TotalSpace F V))
  have hlin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => u * τ) 1
      ((1 : ℝ →L[ℝ] ℝ).smulRight τ) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr (hasDerivAt_mul_const τ).hasFDerivAt
  have hτ1 : (fun u : ℝ => u * τ) 1 = τ := one_mul τ
  have hY' : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t : ℝ => e ⟨s, t • w⟩) ((fun u : ℝ => u * τ) 1)
      ((1 : ℝ →L[ℝ] ℝ).smulRight Y) := by
    rw [hτ1]
    exact hY
  have hB := hY'.comp 1 hlin
  have hfun : (fun t : ℝ => e ⟨s, t • w⟩) ∘ (fun u : ℝ => u * τ) =
      e ∘ (fun t : ℝ => (⟨s, t • τ • w⟩ : TotalSpace F V)) := by
    funext u
    change e ⟨s, (u * τ) • w⟩ = e ⟨s, u • τ • w⟩
    rw [smul_smul]
  rw [hfun] at hB
  have hL := congrArg (fun L : ℝ →L[ℝ] E => L 1) (hA.mfderiv.symm.trans hB.mfderiv)
  change mfderiv (IB.prod 𝓘(ℝ, F)) I e ⟨s, τ • w⟩
      ((1 : ℝ →L[ℝ] ℝ) 1 • carrierEulerVector IB (⟨s, τ • w⟩ : TotalSpace F V)) =
    (1 : ℝ →L[ℝ] ℝ) ((1 : ℝ →L[ℝ] ℝ) 1 • τ) • Y at hL
  rwa [one_apply_eq_self, one_smul, one_apply_eq_self, smul_eq_mul, one_mul] at hL

omit [IsManifold IB ∞ B] [ContMDiffVectorBundle ∞ F V IB] in
theorem mfderiv_carrierRadialField {e : TotalSpace F V → M}
    (he : ∀ z, MDifferentiableAt (IB.prod 𝓘(ℝ, F)) I e z)
    (X : (x : M) → TangentSpace I x) (prof : ℝ → ℝ) (hXS : ∀ s : B, X (e ⟨s, 0⟩) = 0)
    (hXray : ∀ (s : B) (w : V s), ‖w‖ = 1 → ∀ τ : ℝ, 0 < τ → ∃ Y : TangentSpace I (e ⟨s, τ • w⟩),
      HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t : ℝ => e ⟨s, t • w⟩) τ ((1 : ℝ →L[ℝ] ℝ).smulRight Y) ∧
        X (e ⟨s, τ • w⟩) = prof τ • Y)
    (z : TotalSpace F V) :
    mfderiv (IB.prod 𝓘(ℝ, F)) I e z (carrierRadialField IB prof z) = X (e z) := by
  have key : ∀ (s : B) (w : V s), ‖w‖ = 1 → ∀ τ : ℝ, 0 < τ →
      mfderiv (IB.prod 𝓘(ℝ, F)) I e ⟨s, τ • w⟩ (carrierRadialField IB prof ⟨s, τ • w⟩) =
        X (e ⟨s, τ • w⟩) := by
    intro s w hw τ hτ
    obtain ⟨Y, hY, hXY⟩ := hXray s w hw τ hτ
    have hin : inner ℝ (τ • w) (τ • w) = τ * τ := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hw]
      ring
    have hcoef : carrierRadialField IB prof (⟨s, τ • w⟩ : TotalSpace F V) =
        (prof τ / τ) • carrierEulerVector IB (⟨s, τ • w⟩ : TotalSpace F V) := by
      change carrierRadialCoeff prof (inner ℝ (τ • w) (τ • w)) • _ = _
      rw [hin, carrierRadialCoeff_mul_self hτ]
    rw [hcoef, map_smul, mfderiv_carrierEulerVector_of_ray s w τ (he _) hY, smul_smul,
      div_mul_cancel₀ _ hτ.ne', hXY]
  obtain ⟨s, v⟩ := z
  by_cases hv : v = 0
  · subst hv
    have h0 : carrierRadialField IB prof (⟨s, 0⟩ : TotalSpace F V) = 0 := by
      change carrierRadialCoeff prof (inner ℝ (0 : V s) 0) • _ = _
      rw [inner_zero_left, carrierRadialCoeff_zero, zero_smul]
    rw [h0, map_zero, hXS]
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have h := key s (‖v‖⁻¹ • v) (norm_smul_inv_norm hv) ‖v‖ (norm_pos_iff.mpr hv)
    rwa [smul_inv_smul₀ hn] at h

theorem exists_smooth_carrierLift [IsContMDiffRiemannianBundle IB ∞ F V]
    {e : TotalSpace F V → M} (he : ∀ z, MDifferentiableAt (IB.prod 𝓘(ℝ, F)) I e z)
    (X : (x : M) → TangentSpace I x) {δ : ℝ} (hδ : 0 < δ) (prof : ℝ → ℝ)
    (hprof : ContDiff ℝ ∞ prof) (hprof0 : ∀ τ ≤ δ, prof τ = 0) (hXS : ∀ s : B, X (e ⟨s, 0⟩) = 0)
    (hXray : ∀ (s : B) (w : V s), ‖w‖ = 1 → ∀ τ : ℝ, 0 < τ → ∃ Y : TangentSpace I (e ⟨s, τ • w⟩),
      HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t : ℝ => e ⟨s, t • w⟩) τ ((1 : ℝ →L[ℝ] ℝ).smulRight Y) ∧
        X (e ⟨s, τ • w⟩) = prof τ • Y) :
    ∃ Xhat : (z : TotalSpace F V) → TangentSpace (IB.prod 𝓘(ℝ, F)) z,
      ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)).tangent ∞
        (fun z => (⟨z, Xhat z⟩ : TangentBundle (IB.prod 𝓘(ℝ, F)) (TotalSpace F V))) ∧
      ∀ z, mfderiv (IB.prod 𝓘(ℝ, F)) I e z (Xhat z) = X (e z) :=
  ⟨carrierRadialField IB prof, contMDiff_carrierRadialField hδ hprof hprof0,
    mfderiv_carrierRadialField he X prof hXS hXray⟩

end Radial

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

open DifferentialGeometry.Topology (TransportedCarrier)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem finiteSoul_transportedCarrier_lift_eq_zero_of_norm_le
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {B : Type*} [TopologicalSpace B] [ChartedSpace EB B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ s, NormedAddCommGroup (V s)]
    [∀ s, InnerProductSpace ℝ (V s)] [FiberBundle F V] {δ : ℝ} {prof : ℝ → ℝ} (hprof0 : ∀ τ ≤ δ, prof τ = 0)
    (z : TotalSpace F V) (hz : ‖z.snd‖ ≤ δ) :
    carrierRadialField 𝓘(ℝ, EB) prof z = 0 := by
  have hq : Real.sqrt (inner ℝ z.snd z.snd) = ‖z.snd‖ := by
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  change carrierRadialCoeff prof (inner ℝ z.snd z.snd) • _ = _
  rw [carrierRadialCoeff, hq, hprof0 _ hz, zero_div, zero_smul]

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
end
