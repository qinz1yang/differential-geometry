module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import DifferentialGeometry.Analysis.Calculus.Derivative.LocallyLipschitz
public import DifferentialGeometry.Analysis.Integration.Measure.ModelHaar

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ae_weak_log_joint_eq_slice
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω) {f ψ : (ℝ × E) → ℝ}
    (hf : LocallyLipschitzOn Ω f) (hψ : LocallyLipschitzOn Ω ψ)
    (hψs : tsupport ψ ⊆ Ω) (rho R q : (ℝ × E) → ℝ)
    (B : (ℝ × E) → (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ) :
    let dj := fun z => (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ ℝ E)
    let ds := fun z : ℝ × E => fderiv ℝ (fun y : E => f (z.1, y)) z.2
    (fun z => rho z *
      (((1 / 2 : ℝ) * B z (dj z) (dj z) - (1 / 2 : ℝ) * R z + q z) * ψ z +
        B z (dj z) ((fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ ℝ E))))
      =ᵐ[(volume : Measure ℝ).prod μ]
    (fun z => rho z *
      (((1 / 2 : ℝ) * B z (ds z) (ds z) - (1 / 2 : ℝ) * R z + q z) * ψ z +
        B z (ds z) (fderiv ℝ (fun y : E => ψ (z.1, y)) z.2))) := by
  have hspace {g : ℝ × E → ℝ} {z : ℝ × E} (hg : DifferentiableAt ℝ g z) :
      fderiv ℝ (fun y : E => g (z.1, y)) z.2 =
        (fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    (hg.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).fderiv
  filter_upwards [hf.ae_differentiableAt_of_isOpen
    (μ := (volume : Measure ℝ).prod μ) hΩ,
    hψ.ae_differentiableAt_of_isOpen (μ := (volume : Measure ℝ).prod μ) hΩ] with z hdf hdψ
  by_cases hz : z ∈ Ω
  · rw [hspace (hdf hz), hspace (hdψ hz)]
  · have hn : z ∉ tsupport ψ := fun h => hz (hψs h)
    have hnx : z.2 ∉ tsupport (fun y : E => ψ (z.1, y)) := by
      intro hy
      apply hn
      exact tsupport_comp_subset_preimage (f := fun y : E => (z.1, y)) ψ
        (continuous_const.prodMk continuous_id) hy
    simp only [image_eq_zero_of_notMem_tsupport hn, fderiv_of_notMem_tsupport ℝ hn,
      fderiv_of_notMem_tsupport ℝ hnx, ContinuousLinearMap.zero_comp, map_zero,
      mul_zero, add_zero]

end

theorem integral_weak_residual_eq_prod_restrict
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {a a' c' c : ℝ} {W : Set E} (hW : IsOpen W)
    (haa : a < a') (hcc : c' < c)
    {f ψ : ℝ × E → ℝ}
    (hf : LocallyLipschitzOn (Ioo a c ×ˢ W) f)
    (hψ : LocallyLipschitzOn (Ioo a c ×ˢ W) ψ)
    (hψsupp : tsupport ψ ⊆ Ioo a' c' ×ˢ W)
    (w q : ℝ × E → ℝ)
    (H : ℝ × E → (E →L[ℝ] ℝ) → ℝ)
    (B : ℝ × E → (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ) :
    let dj := fun z => (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ ℝ E)
    let ds := fun z : ℝ × E => fderiv ℝ (fun y : E => f (z.1, y)) z.2
    (∫ z, w z * (q z * fderiv ℝ ψ z (1, 0) + H z (dj z) * ψ z +
      B z (dj z) ((fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ ℝ E)))
      ∂(volume : Measure ℝ).prod μ) =
    ∫ z, w z * (q z * deriv (fun t : ℝ => ψ (t, z.2)) z.1 +
      H z (ds z) * ψ z + B z (ds z) (fderiv ℝ (fun y : E => ψ (z.1, y)) z.2))
      ∂(volume.restrict (Ioc a' c')).prod (μ.restrict W) := by
  let ν : Measure (ℝ × E) := (volume : Measure ℝ).prod μ
  let C : Set (ℝ × E) := Ioc a' c' ×ˢ W
  let dj := fun z => (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ ℝ E)
  let ds := fun z : ℝ × E => fderiv ℝ (fun y : E => f (z.1, y)) z.2
  let L := fun z => w z * (q z * fderiv ℝ ψ z (1, 0) + H z (dj z) * ψ z +
    B z (dj z) ((fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ ℝ E)))
  let R := fun z => w z * (q z * deriv (fun t : ℝ => ψ (t, z.2)) z.1 +
    H z (ds z) * ψ z + B z (ds z) (fderiv ℝ (fun y : E => ψ (z.1, y)) z.2))
  have hCΩ : C ⊆ Ioo a c ×ˢ W := fun z hz =>
    ⟨⟨haa.trans hz.1.1, hz.1.2.trans_lt hcc⟩, hz.2⟩
  have hψC : tsupport ψ ⊆ C := fun z hz =>
    ⟨⟨(hψsupp hz).1.1, (hψsupp hz).1.2.le⟩, (hψsupp hz).2⟩
  have hspace {g : ℝ × E → ℝ} {z : ℝ × E} (hg : DifferentiableAt ℝ g z) :
      fderiv ℝ (fun y : E => g (z.1, y)) z.2 =
        (fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    (hg.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).fderiv
  have htime {g : ℝ × E → ℝ} {z : ℝ × E} (hg : DifferentiableAt ℝ g z) :
      deriv (fun t : ℝ => g (t, z.2)) z.1 = fderiv ℝ g z (1, 0) :=
    (hg.hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv
  have hzero (z : ℝ × E) (hz : z ∉ C) : ψ z = 0 ∧ fderiv ℝ ψ z = 0 ∧
      deriv (fun t : ℝ => ψ (t, z.2)) z.1 = 0 ∧
      fderiv ℝ (fun y : E => ψ (z.1, y)) z.2 = 0 := by
    have hn : z ∉ tsupport ψ := fun h => hz (hψC h)
    have hnt : z.1 ∉ tsupport (fun t : ℝ => ψ (t, z.2)) := by
      intro ht
      apply hn
      exact tsupport_comp_subset_preimage (f := fun t : ℝ => (t, z.2)) ψ
        (continuous_id.prodMk continuous_const) ht
    have hnx : z.2 ∉ tsupport (fun y : E => ψ (z.1, y)) := by
      intro hy
      apply hn
      exact tsupport_comp_subset_preimage (f := fun y : E => (z.1, y)) ψ
        (continuous_const.prodMk continuous_id) hy
    exact ⟨image_eq_zero_of_notMem_tsupport hn, fderiv_of_notMem_tsupport ℝ hn,
      deriv_of_notMem_tsupport hnt, fderiv_of_notMem_tsupport ℝ hnx⟩
  have hLzero (z : ℝ × E) (hz : z ∉ C) : L z = 0 := by
    have hz0 := hzero z hz
    simp only [L, hz0.1, hz0.2.1, zero_apply, ContinuousLinearMap.zero_comp,
      map_zero, mul_zero, add_zero]
  have hRzero (z : ℝ × E) (hz : z ∉ C) : R z = 0 := by
    have hz0 := hzero z hz
    simp only [R, hz0.1, hz0.2.2.1, hz0.2.2.2, map_zero, mul_zero, add_zero]
  have heq : L =ᵐ[ν] R := by
    filter_upwards [hf.ae_differentiableAt_of_isOpen (μ := ν) (isOpen_Ioo.prod hW),
      hψ.ae_differentiableAt_of_isOpen (μ := ν) (isOpen_Ioo.prod hW)] with z hdf hdψ
    by_cases hz : z ∈ C
    · dsimp only [L, R, dj, ds]
      rw [htime (hdψ (hCΩ hz)), hspace (hdψ (hCΩ hz)), hspace (hdf (hCΩ hz))]
    · exact (hLzero z hz).trans (hRzero z hz).symm
  change (∫ z, L z ∂ν) = ∫ z, R z
    ∂(volume.restrict (Ioc a' c')).prod (μ.restrict W)
  calc
    (∫ z, L z ∂ν) = ∫ z, R z ∂ν := integral_congr_ae heq
    _ = ∫ z in C, R z ∂ν :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hRzero).symm
    _ = _ := by rw [Measure.prod_restrict]

theorem integrable_density_residual_prod_restrict
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {a a' c' c : ℝ} {W : Set E} (hW : IsOpen W)
    (haa : a < a') (hcc : c' < c)
    {f ψ : ℝ × E → ℝ}
    (hf : LocallyLipschitzOn (Ioo a c ×ˢ W) f)
    (hψ : LocallyLipschitzOn (Ioo a c ×ˢ W) ψ)
    (w : ℝ × E → ℝ)
    (B : ℝ × E → (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hInt : Integrable (fun z => w z * (fderiv ℝ ψ z (1, 0) +
      B z ((fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ ℝ E))
        ((fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ ℝ E))))
      ((volume : Measure ℝ).prod μ)) :
    Integrable (fun z => w z * (deriv (fun t : ℝ => ψ (t, z.2)) z.1 +
      B z (fderiv ℝ (fun y : E => f (z.1, y)) z.2)
        (fderiv ℝ (fun y : E => ψ (z.1, y)) z.2)))
      ((volume.restrict (Ioc a' c')).prod (μ.restrict W)) := by
  let ν : Measure (ℝ × E) := (volume : Measure ℝ).prod μ
  have hspace {g : ℝ × E → ℝ} {z : ℝ × E}
      (hg : DifferentiableAt ℝ g z) :
      fderiv ℝ (fun y : E => g (z.1, y)) z.2 =
        (fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    (hg.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).fderiv
  have htime {g : ℝ × E → ℝ} {z : ℝ × E}
      (hg : DifferentiableAt ℝ g z) :
      deriv (fun t : ℝ => g (t, z.2)) z.1 = fderiv ℝ g z (1, 0) :=
    (hg.hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv
  rw [Measure.prod_restrict]
  apply hInt.restrict.congr
  filter_upwards [ae_restrict_of_ae
    (hf.ae_differentiableAt_of_isOpen (μ := ν) (isOpen_Ioo.prod hW)),
    ae_restrict_of_ae
      (hψ.ae_differentiableAt_of_isOpen (μ := ν) (isOpen_Ioo.prod hW)),
    ae_restrict_mem (measurableSet_Ioc.prod hW.measurableSet)] with z hdf hdψ hz
  have hzΩ : z ∈ Ioo a c ×ˢ W :=
    ⟨⟨haa.trans hz.1.1, hz.1.2.trans_lt hcc⟩, hz.2⟩
  rw [htime (hdψ hzΩ), hspace (hdf hzΩ), hspace (hdψ hzΩ)]


namespace DifferentialGeometry.Analysis.Integration.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

local instance instMeasurableSpaceBorel : MeasurableSpace E := borel E
local instance instBorelSpaceBorel : BorelSpace E := ⟨rfl⟩

theorem exists_measurePreserving_prod_modelHaar_euclidean :
    ∃ d : ℕ, ∃ e : (ℝ × E) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
      MeasurePreserving e ((volume : Measure ℝ).prod (Chart.modelHaar (E := E))) volume := by
  let Y := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e₀ : (ℝ × E) ≃L[ℝ] (ℝ × Y) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (toEuclidean (E := E))
  have hspace : MeasurePreserving (toEuclidean (E := E)) (Chart.modelHaar (E := E)) volume :=
    ⟨(toEuclidean (E := E)).continuous.measurable, Chart.map_toEuclidean_modelHaar_eq_volume⟩
  have h₀ : MeasurePreserving e₀
      ((volume : Measure ℝ).prod (Chart.modelHaar (E := E))) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod hspace
  let e₁ : (ℝ × Y) ≃L[ℝ] WithLp 2 (ℝ × Y) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Y).symm
  let basis := stdOrthonormalBasis ℝ (WithLp 2 (ℝ × Y))
  refine ⟨Module.finrank ℝ (WithLp 2 (ℝ × Y)),
    e₀.trans (e₁.trans basis.repr.toContinuousLinearEquiv), ?_⟩
  exact basis.measurePreserving_repr.comp ((WithLp.volume_preserving_toLp ℝ Y).comp h₀)


end DifferentialGeometry.Analysis.Integration.Measure
