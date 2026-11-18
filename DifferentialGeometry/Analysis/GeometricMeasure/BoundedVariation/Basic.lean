/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.Topology.Order.LiminfLimsup
public import DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.Basic

@[expose] public section

open Filter Function MeasureTheory Set
open scoped CompactlySupported ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def euclideanDivergence (g : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ g x).toLinearMap

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem euclideanDivergence_eq_sum_inner {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (g : E → E) (x : E) :
    euclideanDivergence g x = ∑ i, inner ℝ (b i) (fderiv ℝ g x (b i)) :=
  LinearMap.trace_eq_sum_inner _ b

theorem measurable_euclideanDivergence (g : E → E) :
    Measurable (euclideanDivergence g) := by
  simp only [funext (euclideanDivergence_eq_sum_inner (stdOrthonormalBasis ℝ E) g)]
  exact Finset.measurable_sum _ fun i _ ↦
    measurable_const.inner (measurable_fderiv_apply_const ℝ g _)

omit [MeasurableSpace E] [BorelSpace E] in
theorem norm_euclideanDivergence_le_of_lipschitz {g : E → E} {K : ℝ≥0}
    (hg : LipschitzWith K g) (x : E) :
    ‖euclideanDivergence g x‖ ≤ (Module.finrank ℝ E : ℝ) * K := by
  let b := stdOrthonormalBasis ℝ E
  rw [euclideanDivergence_eq_sum_inner b]
  calc
    ‖∑ i, inner ℝ (b i) (fderiv ℝ g x (b i))‖ ≤
        ∑ i, ‖inner ℝ (b i) (fderiv ℝ g x (b i))‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E), (K : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      calc
        ‖inner ℝ (b i) (fderiv ℝ g x (b i))‖ ≤
            ‖b i‖ * ‖fderiv ℝ g x (b i)‖ := norm_inner_le_norm _ _
        _ ≤ ‖b i‖ * (‖fderiv ℝ g x‖ * ‖b i‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ K := by
          simpa only [b.norm_eq_one, one_mul, mul_one] using
            norm_fderiv_le_of_lipschitz ℝ hg (x₀ := x)
    _ = (Module.finrank ℝ E : ℝ) * K := by simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem support_euclideanDivergence_subset (g : E → E) :
    support (euclideanDivergence g) ⊆ tsupport g := by
  intro x hx
  by_contra h
  exact hx (by simp [euclideanDivergence, fderiv_of_notMem_tsupport ℝ h])

noncomputable def compactlySupportedSupNorm (g : C_c(E, E)) : ℝ :=
  sSup (range fun x ↦ ‖g x‖)

def IsC1TestField (g : C_c(E, E)) : Prop :=
  ContDiff ℝ 1 (g : E → E)

def IsLipschitzTestField (g : C_c(E, E)) : Prop :=
  ∃ K : ℝ≥0, LipschitzWith K (g : E → E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem IsC1TestField.isLipschitzTestField {g : C_c(E, E)} (hg : IsC1TestField g) :
    IsLipschitzTestField g :=
  ContDiff.lipschitzWith_of_hasCompactSupport g.hasCompactSupport hg one_ne_zero

def IsRelativelyCompactIn (W U : Set E) : Prop :=
  IsCompact (closure W) ∧ closure W ⊆ U

def IsLocallyBV (U : Set E) (u : E → ℝ) : Prop :=
  IsOpen U ∧ LocallyIntegrableOn u U volume ∧
    ∀ W : Set E, IsOpen W → IsRelativelyCompactIn W U →
      ∃ c : ℝ, 0 ≤ c ∧
        ∀ g : C_c(E, E), IsC1TestField g → tsupport g ⊆ W →
          ∫ x in W, u x * euclideanDivergence (g : E → E) x ∂volume ≤
            c * compactlySupportedSupNorm g

theorem isLocallyBV_zero {U : Set E} (hU : IsOpen U) :
    IsLocallyBV U (fun _ ↦ 0) := by
  refine ⟨hU, locallyIntegrableOn_zero, fun W _ _ ↦ ⟨0, le_rfl, ?_⟩⟩
  intro g _ _
  simp

noncomputable def variationOn (u : E → ℝ) (W : Set E) : ℝ≥0∞ :=
  ⨆ (g : C_c(E, E)) (_ : IsLipschitzTestField g) (_ : tsupport g ⊆ W)
    (_ : compactlySupportedSupNorm g ≤ 1),
    ENNReal.ofReal (∫ x in W, u x * euclideanDivergence (g : E → E) x ∂volume)

theorem ofReal_integral_le_variationOn (u : E → ℝ) (W : Set E)
    (g : C_c(E, E)) (hg : IsLipschitzTestField g) (hs : tsupport g ⊆ W)
    (hn : compactlySupportedSupNorm g ≤ 1) :
    ENNReal.ofReal (∫ x in W, u x * euclideanDivergence (g : E → E) x ∂volume) ≤
      variationOn u W :=
  le_iSup_of_le g <| le_iSup_of_le hg <| le_iSup_of_le hs <| le_iSup_of_le hn le_rfl

@[simp] theorem variationOn_zero (W : Set E) :
    variationOn (fun _ : E ↦ 0) W = 0 := by
  simp [variationOn]

theorem tendsto_integral_mul_of_lintegral_sub {α ι : Type*}
    [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    {v : ι → α → ℝ} {u w : α → ℝ} {C : ℝ}
    (hu : AEStronglyMeasurable u μ)
    (hv : ∀ᶠ i in l, Integrable (v i) μ)
    (hw : AEStronglyMeasurable w μ) (hbound : ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    (hL1 : Tendsto (fun i ↦ ∫⁻ x, ‖v i x - u x‖ₑ ∂μ) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, v i x * w x ∂μ) l (𝓝 (∫ x, u x * w x ∂μ)) := by
  apply tendsto_integral_of_L1 _ (hu.mul hw)
    (hv.mono fun i hi ↦ hi.mul_bdd hw hbound)
  have hmajor : Tendsto
      (fun i ↦ (∫⁻ x, ‖v i x - u x‖ₑ ∂μ) * ENNReal.ofReal C) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hL1 (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor
    (fun _ ↦ zero_le)
  intro i
  calc
    (∫⁻ x, ‖v i x * w x - u x * w x‖ₑ ∂μ) ≤
        ∫⁻ x, ‖v i x - u x‖ₑ * ENNReal.ofReal C ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hbound] with x hx
      rw [← sub_mul, enorm_mul]
      apply mul_le_mul le_rfl _ zero_le zero_le
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hx
    _ = (∫⁻ x, ‖v i x - u x‖ₑ ∂μ) * ENNReal.ofReal C :=
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top

theorem variationOn_le_liminf_of_L1 {ι : Type*} {l : Filter ι} [NeBot l]
    {W : Set E} {v : ι → E → ℝ} {u : E → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict W))
    (hv : ∀ᶠ i in l, IntegrableOn (v i) W volume)
    (hL1 : Tendsto (fun i ↦ ∫⁻ x in W, ‖v i x - u x‖ₑ ∂volume) l (𝓝 0)) :
    variationOn u W ≤ liminf (fun i ↦ variationOn (v i) W) l := by
  refine iSup_le fun g ↦ iSup_le fun hg ↦ iSup_le fun hs ↦ iSup_le fun hn ↦ ?_
  obtain ⟨K, hK⟩ := hg
  have hpair := tendsto_integral_mul_of_lintegral_sub hu hv
    (measurable_euclideanDivergence (g : E → E)).aestronglyMeasurable
    (ae_of_all _ (norm_euclideanDivergence_le_of_lipschitz hK)) hL1
  have hpair' := ENNReal.continuous_ofReal.tendsto _ |>.comp hpair
  rw [← hpair'.liminf_eq]
  exact liminf_le_liminf <| Eventually.of_forall fun i ↦
    ofReal_integral_le_variationOn (v i) W g ⟨K, hK⟩ hs hn

def TendstoLocallyInL1 {ι : Type*} (v : ι → E → ℝ) (u : E → ℝ)
    (U : Set E) (l : Filter ι) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ U →
    Tendsto (fun i ↦ ∫⁻ x in K, ‖v i x - u x‖ₑ ∂volume) l (𝓝 0)

theorem TendstoLocallyInL1.on_relativelyCompact {ι : Type*} {l : Filter ι}
    {v : ι → E → ℝ} {u : E → ℝ} {U W : Set E}
    (h : TendstoLocallyInL1 v u U l) (hW : IsRelativelyCompactIn W U) :
    Tendsto (fun i ↦ ∫⁻ x in W, ‖v i x - u x‖ₑ ∂volume) l (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h (closure W) hW.1 hW.2) (fun _ ↦ zero_le)
    (fun _ ↦ lintegral_mono_set subset_closure)

theorem variationOn_le_liminf_of_locallyL1 {ι : Type*} {l : Filter ι} [NeBot l]
    {v : ι → E → ℝ} {u : E → ℝ} {U W : Set E}
    (hu : LocallyIntegrableOn u U volume)
    (hv : ∀ᶠ i in l, LocallyIntegrableOn (v i) U volume)
    (hL1 : TendstoLocallyInL1 v u U l) (hW : IsRelativelyCompactIn W U) :
    variationOn u W ≤ liminf (fun i ↦ variationOn (v i) W) l := by
  apply variationOn_le_liminf_of_L1
    ((hu.integrableOn_compact_subset hW.2 hW.1).mono_set subset_closure).1
    (hv.mono fun i hi ↦
      (hi.integrableOn_compact_subset hW.2 hW.1).mono_set subset_closure)
    (hL1.on_relativelyCompact hW)

theorem isLocallyBV_of_locallyL1_of_uniform_bound {ι : Type*} {l : Filter ι} [NeBot l]
    {v : ι → E → ℝ} {u : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hu : LocallyIntegrableOn u U volume)
    (hv : ∀ᶠ i in l, LocallyIntegrableOn (v i) U volume)
    (hL1 : TendstoLocallyInL1 v u U l)
    (hbound : ∀ W : Set E, IsOpen W → IsRelativelyCompactIn W U →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ i in l,
        ∀ g : C_c(E, E), IsC1TestField g → tsupport g ⊆ W →
          ∫ x in W, v i x * euclideanDivergence (g : E → E) x ∂volume ≤
            c * compactlySupportedSupNorm g) :
    IsLocallyBV U u := by
  refine ⟨hU, hu, fun W hWopen hW ↦ ?_⟩
  obtain ⟨c, hc, hcbound⟩ := hbound W hWopen hW
  refine ⟨c, hc, fun g hg hs ↦ ?_⟩
  obtain ⟨K, hK⟩ := hg.isLipschitzTestField
  have hpair := tendsto_integral_mul_of_lintegral_sub
    ((hu.integrableOn_compact_subset hW.2 hW.1).mono_set subset_closure).1
    (hv.mono fun i hi ↦
      (hi.integrableOn_compact_subset hW.2 hW.1).mono_set subset_closure)
    (measurable_euclideanDivergence (g : E → E)).aestronglyMeasurable
    (ae_of_all _ (norm_euclideanDivergence_le_of_lipschitz hK))
    (hL1.on_relativelyCompact hW)
  exact le_of_tendsto hpair (hcbound.mono fun i hi ↦ hi g hg hs)

end DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation
