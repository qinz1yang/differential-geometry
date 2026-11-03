module

public import DifferentialGeometry.Analysis.Sobolev.Chart.ChartTransition.MeasurablePullback
public import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Components.Defs
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.Defs

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Tensor
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance Measurability.instMeasurableSpace_differentialGeometry_1 : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] in
lemma iteratedFDeriv_tensorChartComponentRaw_comp_symm_continuousOn
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T₀ : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (j : ℕ) :
    ContinuousOn
      (fun y : E =>
        iteratedFDeriv ℝ j
          (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx ∘
            (extChartAt I α).symm)
          y)
      ((extChartAt I α).target) := by
  classical
  have hraw_source : ContMDiffOn I 𝓘(ℝ) ∞
      (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)
      ((chartAt H α).source) :=
    tensorChartComponentRaw_contMDiffOn_chart_source (I := I) (M := M)
      g r s T₀ α Idx Jdx
  have hraw_extsrc : ContMDiffOn I 𝓘(ℝ) ∞
      (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)
      ((extChartAt I α).source) := by
    rw [extChartAt_source]; exact hraw_source
  have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I α).symm
      (extChartAt I α).target := contMDiffOn_extChartAt_symm (I := I) α
  have hmaps : Set.MapsTo (extChartAt I α).symm (extChartAt I α).target
      (extChartAt I α).source := fun y hy => (extChartAt I α).map_target hy
  have hcomp_E : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞
      ((tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx) ∘
        (extChartAt I α).symm)
      (extChartAt I α).target :=
    hraw_extsrc.comp hsymm hmaps
  have hcontDiff_E : ContDiffOn ℝ ∞
      ((tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx) ∘
        (extChartAt I α).symm)
      (extChartAt I α).target :=
    hcomp_E.contDiffOn
  have hopen : IsOpen ((extChartAt I α).target) :=
    isOpen_extChartAt_target (I := I) α
  have hcontWithin :
      ContinuousOn
        (iteratedFDerivWithin ℝ j
          ((tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx) ∘
            (extChartAt I α).symm)
          (extChartAt I α).target)
        ((extChartAt I α).target) :=
    hcontDiff_E.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
      hopen.uniqueDiffOn
  refine hcontWithin.congr (fun y hy => ?_)
  exact (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ)
    (f := (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx) ∘
      (extChartAt I α).symm) j hopen hy).symm

omit [NeZero (Module.finrank ℝ E)] in
private lemma comp_extChartAt_continuousOn_chart_source
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T₀ : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (j : ℕ) :
    ContinuousOn
      (fun b : M =>
        iteratedFDeriv ℝ j
          (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx ∘
            (extChartAt I α).symm)
          ((extChartAt I α) b))
      ((chartAt H α).source) := by
  classical
  have hcont_target :=
    iteratedFDeriv_tensorChartComponentRaw_comp_symm_continuousOn
      (I := I) (M := M) g r s T₀ α Idx Jdx j
  have hext_cont : ContinuousOn (fun b : M => (extChartAt I α) b)
      ((extChartAt I α).source) := continuousOn_extChartAt (I := I) α
  have hsrc_eq : (extChartAt I α).source = (chartAt H α).source :=
    extChartAt_source (I := I) α
  rw [hsrc_eq] at hext_cont
  have hmaps : Set.MapsTo (fun b : M => (extChartAt I α) b)
      ((chartAt H α).source) ((extChartAt I α).target) := by
    intro b hb
    have hb' : b ∈ (extChartAt I α).source := by
      rw [extChartAt_source (I := I)]; exact hb
    exact (extChartAt I α).map_source hb'
  exact hcont_target.comp hext_cont hmaps

omit [NeZero (Module.finrank ℝ E)] in
private lemma comp_extChartAtExt_continuousOn_chart_source
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T₀ : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (j : ℕ) :
    ContinuousOn
      (fun b : M =>
        iteratedFDeriv ℝ j
          (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx ∘
            (extChartAt I α).symm)
          (extChartAtExt (I := I) α b))
      ((chartAt H α).source) := by
  classical
  have hcont :=
    comp_extChartAt_continuousOn_chart_source
      (I := I) (M := M) g r s T₀ α Idx Jdx j
  refine hcont.congr (fun b hb => ?_)
  have h_eq : extChartAtExt (I := I) α b = (extChartAt I α) b :=
    extChartAtExt_apply_of_mem (I := I) (α := α) hb
  rw [h_eq]

omit [NeZero (Module.finrank ℝ E)] in
theorem measurable_tensorChartComponentRaw_iteratedFDeriv_normSq
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T₀ : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (j : ℕ) :
    Measurable (fun b : M =>
      ‖iteratedFDeriv ℝ j
          (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx ∘
            (extChartAt I α).symm)
          (extChartAtExt (I := I) α b)‖ ^ 2) := by
  classical
  let F : E → (E [×j]→L[ℝ] ℝ) := fun y =>
    iteratedFDeriv ℝ j
      (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx ∘
        (extChartAt I α).symm) y
  let EuclN := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let t : Set EuclN := (toEuclidean (E := E)) '' (extChartAt I α).target
  let v : EuclN → ℝ := t.piecewise
    (fun y => ‖F ((toEuclidean (E := E)).symm y)‖ ^ 2) (fun _ => 0)
  have ht_open : IsOpen t :=
    (toEuclidean (E := E)).toHomeomorph.isOpenMap _ (isOpen_extChartAt_target (I := I) α)
  have ht : MeasurableSet t := ht_open.measurableSet
  have hF : ContinuousOn F ((extChartAt I α).target) := by
    dsimp only [F]
    exact iteratedFDeriv_tensorChartComponentRaw_comp_symm_continuousOn
      (I := I) (M := M) g r s T₀ α Idx Jdx j
  have hsymm : ContinuousOn (fun y : EuclN => (toEuclidean (E := E)).symm y) t :=
    (toEuclidean (E := E)).symm.continuous.continuousOn
  have hmaps : Set.MapsTo (fun y : EuclN => (toEuclidean (E := E)).symm y) t
      ((extChartAt I α).target) := by
    rintro y ⟨z, hz, rfl⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
  have hv_cont : ContinuousOn (fun y : EuclN => ‖F ((toEuclidean (E := E)).symm y)‖ ^ 2) t :=
    (hF.comp hsymm hmaps).norm.pow 2
  have hv : Measurable v :=
    ContinuousOn.measurable_piecewise hv_cont continuous_const.continuousOn ht
  have hsource (b : M) (hb : b ∈ (chartAt H α).source) :
      pullbackToManifold (I := I) α v b = ‖F ((extChartAt I α) b)‖ ^ 2 := by
    rw [pullbackToManifold_apply_of_mem (I := I) (α := α) v hb]
    dsimp only [v]
    have hb' : b ∈ (extChartAt I α).source := by
      rwa [extChartAt_source (I := I)]
    have hbt : (toEuclidean (E := E)) ((extChartAt I α) b) ∈ t :=
      ⟨(extChartAt I α) b, (extChartAt I α).map_source hb', rfl⟩
    rw [Set.piecewise_eq_of_mem _ _ _ hbt]
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hoff (b : M) (hb : b ∉ (chartAt H α).source) :
      pullbackToManifold (I := I) α v b = 0 := by
    rw [pullbackToManifold_apply_of_notMem (I := I) (α := α) _ hb]
  have hg_eq : (fun b : M =>
      ‖iteratedFDeriv ℝ j
          (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx ∘
            (extChartAt I α).symm)
          (extChartAtExt (I := I) α b)‖ ^ 2) =
      fun b : M => pullbackToManifold (I := I) α v b +
        ((chartAt H α).sourceᶜ.indicator (fun _ : M => ‖F 0‖ ^ 2) b) := by
    funext b
    by_cases hb : b ∈ (chartAt H α).source
    · rw [hsource b hb, show (chartAt H α).sourceᶜ.indicator
          (fun _ : M => ‖F 0‖ ^ 2) b = 0 by simp [hb], add_zero,
        extChartAtExt_apply_of_mem (I := I) (α := α) hb]
    · rw [hoff b hb, show (chartAt H α).sourceᶜ.indicator
          (fun _ : M => ‖F 0‖ ^ 2) b = ‖F 0‖ ^ 2 by simp [hb],
        extChartAtExt_apply_of_notMem (I := I) (α := α) hb]
      simp only [F, zero_add]
  rw [hg_eq]
  exact (pullbackToManifold_measurable (I := I) α hv).add
    (measurable_const.indicator ((chartAt H α).open_source).measurableSet.compl)

end Elliptic
end Analysis
end DifferentialGeometry
