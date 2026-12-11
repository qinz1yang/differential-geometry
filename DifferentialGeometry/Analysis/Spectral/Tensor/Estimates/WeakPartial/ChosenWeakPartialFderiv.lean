module

public import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Equivalence.IntrinsicToChart.WeakDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentSobolevBound

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.WeakPartial




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

abbrev ChosenWeakPartialFderiv.EuclN (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] in
theorem chosenWeakPartialOrZero_chartPushed_ae_eq_fderiv_chartSmoothExt
    (α : M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (k : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 k
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α u)
        (chartTargetEuclid (I := I) (M := M) α)
      =ᵐ[(volume : Measure (ChosenWeakPartialFderiv.EuclN E)).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      (fun y : ChosenWeakPartialFderiv.EuclN E => fderiv ℝ
        (Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α
          (fun z : M => ((chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) z * u z)) y
          (EuclideanSpace.single k (1 : ℝ))) := by
  have hp_one : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) := by norm_num
  exact
    Sobolev.Intrinsic.Equivalence.IntrinsicToChart.chosenWeakPartial_chartPushed_ae_eq_fderiv
    (I := I) (M := M) α hp_one hu k

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem chartPushed_eq_chartSmoothExt_on_target
    (α : M) (u : M → ℝ) {y : ChosenWeakPartialFderiv.EuclN E}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    chartPushed (I := I) (M := M) (chartAtlasPOU I M) α u y =
      Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α
        (fun z : M => ((chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) : M → ℝ) z * u z) y :=
  (Sobolev.Intrinsic.Equivalence.IntrinsicToChart.chartSmoothExt_eq_chartPushed_pou_on_target
    (I := I) (M := M) α u hy).symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem fderiv_chartPushed_eq_fderiv_chartSmoothExt_on_target
    (α : M) (u : M → ℝ) {y : ChosenWeakPartialFderiv.EuclN E}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    fderiv ℝ (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α u) y =
      fderiv ℝ (Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α
        (fun z : M => ((chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) : M → ℝ) z * u z)) y := by
  have h_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_nhds : chartTargetEuclid (I := I) (M := M) α ∈ nhds y :=
    h_open.mem_nhds hy
  have h_eventually :
      chartPushed (I := I) (M := M) (chartAtlasPOU I M) α u =ᶠ[nhds y]
        Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α
          (fun z : M => ((chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) z * u z) := by
    refine Filter.eventually_of_mem h_nhds ?_
    intro z hz
    exact chartPushed_eq_chartSmoothExt_on_target (I := I) (M := M) α u hz
  exact Filter.EventuallyEq.fderiv_eq h_eventually

omit [NeZero (Module.finrank ℝ E)] in
theorem chosenWeakPartialOrZero_chartPushed_ae_eq_fderiv_chartPushed
    (α : M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (k : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 k
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α u)
        (chartTargetEuclid (I := I) (M := M) α)
      =ᵐ[(volume : Measure (ChosenWeakPartialFderiv.EuclN E)).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      (fun y : ChosenWeakPartialFderiv.EuclN E => fderiv ℝ
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α u) y
          (EuclideanSpace.single k (1 : ℝ))) := by
  classical
  have h_smooth_form :=
    chosenWeakPartialOrZero_chartPushed_ae_eq_fderiv_chartSmoothExt
      (I := I) (M := M) (α := α) (u := u) hu k
  have h_fderiv_eq_ae :
      (fun y : ChosenWeakPartialFderiv.EuclN E => fderiv ℝ
        (Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α
          (fun z : M => ((chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) z * u z)) y
          (EuclideanSpace.single k (1 : ℝ)))
        =ᵐ[(volume : Measure (ChosenWeakPartialFderiv.EuclN E)).restrict
            (chartTargetEuclid (I := I) (M := M) α)]
      (fun y : ChosenWeakPartialFderiv.EuclN E => fderiv ℝ
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α u) y
          (EuclideanSpace.single k (1 : ℝ))) := by
    have h_meas : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
      (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
    refine Filter.eventually_of_mem (self_mem_ae_restrict h_meas) ?_
    intro y hy
    simp only
    rw [fderiv_chartPushed_eq_fderiv_chartSmoothExt_on_target
      (I := I) (M := M) α u hy]
  exact h_smooth_form.trans h_fderiv_eq_ae

omit [NeZero (Module.finrank ℝ E)] in
theorem chosenWeakPartialOrZero_chartPushed_tensorChartComponentScalar_ae_eq_fderiv_chartSmoothExt
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α β : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (k : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 k
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) β
          (ChartComponent.tensorChartComponentScalar (I := I) (M := M)
            g r s S α Idx Jdx))
        (chartTargetEuclid (I := I) (M := M) β)
      =ᵐ[(volume : Measure (ChosenWeakPartialFderiv.EuclN E)).restrict
          (chartTargetEuclid (I := I) (M := M) β)]
      (fun y : ChosenWeakPartialFderiv.EuclN E => fderiv ℝ
        (Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) β
          (fun z : M => ((chartAtlasPOU I M β
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) z *
            ChartComponent.tensorChartComponentScalar (I := I) (M := M)
              g r s S α Idx Jdx z)) y
          (EuclideanSpace.single k (1 : ℝ))) :=
  chosenWeakPartialOrZero_chartPushed_ae_eq_fderiv_chartSmoothExt
    (I := I) (M := M) (α := β)
    (u := ChartComponent.tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx)
    (ChartComponent.tensorChartComponentScalar_contMDiff
      (I := I) (M := M) g r s S α Idx Jdx) k

omit [NeZero (Module.finrank ℝ E)] in
theorem chosenWeakPartialOrZero_chartPushed_tensorChartComponentScalar_ae_eq_fderiv_chartPushed
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α β : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (k : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 k
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) β
          (ChartComponent.tensorChartComponentScalar (I := I) (M := M)
            g r s S α Idx Jdx))
        (chartTargetEuclid (I := I) (M := M) β)
      =ᵐ[(volume : Measure (ChosenWeakPartialFderiv.EuclN E)).restrict
          (chartTargetEuclid (I := I) (M := M) β)]
      (fun y : ChosenWeakPartialFderiv.EuclN E => fderiv ℝ
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) β
          (ChartComponent.tensorChartComponentScalar (I := I) (M := M)
            g r s S α Idx Jdx)) y
          (EuclideanSpace.single k (1 : ℝ))) :=
  chosenWeakPartialOrZero_chartPushed_ae_eq_fderiv_chartPushed
    (I := I) (M := M) (α := β)
    (u := ChartComponent.tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx)
    (ChartComponent.tensorChartComponentScalar_contMDiff
      (I := I) (M := M) g r s S α Idx Jdx) k

omit [NeZero (Module.finrank ℝ E)] in
theorem eLpNorm_chosenWeakPartialOrZero_chartPushed_eq_eLpNorm_fderiv_chartSmoothExt
    (α : M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (k : Fin (Module.finrank ℝ E)) :
    eLpNorm
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 k
          (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α u)
          (chartTargetEuclid (I := I) (M := M) α)) 2
        (volume.restrict (chartTargetEuclid (I := I) (M := M) α)) =
      eLpNorm
        (fun y : ChosenWeakPartialFderiv.EuclN E => fderiv ℝ
          (Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α
            (fun z : M => ((chartAtlasPOU I M α
              : C^∞⟮I, M; ℝ⟯) : M → ℝ) z * u z)) y
            (EuclideanSpace.single k (1 : ℝ))) 2
        (volume.restrict (chartTargetEuclid (I := I) (M := M) α)) :=
  eLpNorm_congr_ae
    (chosenWeakPartialOrZero_chartPushed_ae_eq_fderiv_chartSmoothExt
      (I := I) (M := M) (α := α) (u := u) hu k)

omit [NeZero (Module.finrank ℝ E)] in
theorem eLpNorm_chosenWeakPartialOrZero_chartPushed_eq_eLpNorm_fderiv_chartPushed
    (α : M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (k : Fin (Module.finrank ℝ E)) :
    eLpNorm
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 k
          (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α u)
          (chartTargetEuclid (I := I) (M := M) α)) 2
        (volume.restrict (chartTargetEuclid (I := I) (M := M) α)) =
      eLpNorm
        (fun y : ChosenWeakPartialFderiv.EuclN E => fderiv ℝ
          (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α u) y
            (EuclideanSpace.single k (1 : ℝ))) 2
        (volume.restrict (chartTargetEuclid (I := I) (M := M) α)) :=
  eLpNorm_congr_ae
    (chosenWeakPartialOrZero_chartPushed_ae_eq_fderiv_chartPushed
      (I := I) (M := M) (α := α) (u := u) hu k)

omit [NeZero (Module.finrank ℝ E)] in
theorem
    eLpNorm_chosenWeakPartialOrZero_chartPushed_tensorComponentScalar_eq_eLpNorm_fderiv_chartSmoothExt
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α β : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (k : Fin (Module.finrank ℝ E)) :
    eLpNorm
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 k
          (chartPushed (I := I) (M := M) (chartAtlasPOU I M) β
            (ChartComponent.tensorChartComponentScalar (I := I) (M := M)
              g r s S α Idx Jdx))
          (chartTargetEuclid (I := I) (M := M) β)) 2
        (volume.restrict (chartTargetEuclid (I := I) (M := M) β)) =
      eLpNorm
        (fun y : ChosenWeakPartialFderiv.EuclN E => fderiv ℝ
          (Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) β
            (fun z : M => ((chartAtlasPOU I M β
              : C^∞⟮I, M; ℝ⟯) : M → ℝ) z *
              ChartComponent.tensorChartComponentScalar (I := I) (M := M)
                g r s S α Idx Jdx z)) y
            (EuclideanSpace.single k (1 : ℝ))) 2
        (volume.restrict (chartTargetEuclid (I := I) (M := M) β)) :=
  eLpNorm_chosenWeakPartialOrZero_chartPushed_eq_eLpNorm_fderiv_chartSmoothExt
    (I := I) (M := M) (α := β)
    (u := ChartComponent.tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx)
    (ChartComponent.tensorChartComponentScalar_contMDiff
      (I := I) (M := M) g r s S α Idx Jdx) k

omit [NeZero (Module.finrank ℝ E)] in
theorem
    eLpNorm_chosenWeakPartialOrZero_chartPushed_tensorChartComponentScalar_eq_eLpNorm_fderiv_chartPushed
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α β : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (k : Fin (Module.finrank ℝ E)) :
    eLpNorm
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 k
          (chartPushed (I := I) (M := M) (chartAtlasPOU I M) β
            (ChartComponent.tensorChartComponentScalar (I := I) (M := M)
              g r s S α Idx Jdx))
          (chartTargetEuclid (I := I) (M := M) β)) 2
        (volume.restrict (chartTargetEuclid (I := I) (M := M) β)) =
      eLpNorm
        (fun y : ChosenWeakPartialFderiv.EuclN E => fderiv ℝ
          (chartPushed (I := I) (M := M) (chartAtlasPOU I M) β
            (ChartComponent.tensorChartComponentScalar (I := I) (M := M)
              g r s S α Idx Jdx)) y
            (EuclideanSpace.single k (1 : ℝ))) 2
        (volume.restrict (chartTargetEuclid (I := I) (M := M) β)) :=
  eLpNorm_chosenWeakPartialOrZero_chartPushed_eq_eLpNorm_fderiv_chartPushed
    (I := I) (M := M) (α := β)
    (u := ChartComponent.tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx)
    (ChartComponent.tensorChartComponentScalar_contMDiff
      (I := I) (M := M) g r s S α Idx Jdx) k




end DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.WeakPartial

end
