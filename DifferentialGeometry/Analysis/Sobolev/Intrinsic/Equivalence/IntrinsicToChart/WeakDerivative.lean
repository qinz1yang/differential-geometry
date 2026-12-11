module

public import DifferentialGeometry.Analysis.Sobolev.Manifold.Morrey.Basic

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.Intrinsic.Equivalence.IntrinsicToChart




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


local notation "EuclN_E" =>
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

lemma chartSmoothExt_eq_chartPushed_pou_on_target
    [T2Space M] [SigmaCompactSpace M] (α : M) (u : M → ℝ)
    {y : EuclN_E}
    (hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α) :
    Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension
        (I := I) (M := M) α
        (fun x : M => ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * u x) y =
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u y := by
  classical
  have hsymm_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
    rw [DifferentialGeometry.Analysis.Integration.Measure.Chart.chartTargetEuclid_eq_preimage_symm
      (I := I) (M := M)] at hy
    exact hy
  unfold DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
  change (if (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target then
        ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) : M → ℝ)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          u ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
      else (0 : ℝ)) =
    ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
      : C^∞⟮I, M; ℝ⟯) : M → ℝ)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
      u ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
  rw [ite_eq_left hsymm_target]

lemma contDiff_chartSmoothExt_pou_mul_local_reverse
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (α : M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) :
    ContDiff ℝ ∞
      (Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension
        (I := I) (M := M) α
        (fun y : M => ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) : M → ℝ) y * u y)) :=
  DifferentialGeometry.Analysis.Sobolev.Manifold.Morrey.contDiff_chartSmoothExt_pou_mul
    (I := I) (M := M) α (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M)
    (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I M) hu

lemma chosenWeakPartial_chartPushed_ae_eq_fderiv
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (α : M) {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (i : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) p i
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
      =ᵐ[(volume : Measure EuclN_E).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)]
      (fun y : EuclN_E => fderiv ℝ
        (Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension
          (I := I) (M := M) α
          (fun z : M => ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) z * u z)) y
          (EuclideanSpace.single i (1 : ℝ))) := by
  classical
  set ρ : C^∞⟮I, M; ℝ⟯ :=
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
  set f : M → ℝ := fun z : M => ((ρ : C^∞⟮I, M; ℝ⟯) : M → ℝ) z * u z
  set ψ : EuclN_E → ℝ := Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension
    (I := I) (M := M) α f
  have hψ_smooth : ContDiff ℝ ∞ ψ := by
    simpa only [ψ, f, ρ] using
      DifferentialGeometry.Analysis.Sobolev.Manifold.Morrey.contDiff_chartSmoothExt_pou_mul
        (I := I) (M := M) α (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I M) hu
  have hψ_compact : HasCompactSupport ψ := by
    simpa only [ψ, f, ρ] using
      DifferentialGeometry.Analysis.Sobolev.Manifold.Morrey.hasCompactSupport_chartSmoothExt_pou_mul
        (I := I) (M := M) α (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I M) u
  have hψ_support : tsupport ψ ⊆
      DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α := by
    refine (DifferentialGeometry.Analysis.Sobolev.Manifold.Morrey.tsupport_chartSmoothExt_pou_mul_subset_chartCarrier
      (I := I) (M := M) α u).trans ?_
    exact DifferentialGeometry.Analysis.Sobolev.Manifold.Morrey.chartCarrier_subset_chartTargetEuclid
      (I := I) (M := M) α
  have hmem_p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) p ψ
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) := by
    have h := DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
      (d := Module.finrank ℝ E)
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
        (I := I) (M := M) α)
      (hψ_smooth.of_le (by norm_cast)) hψ_compact hψ_support hp_one 1
    exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p).mp h
  have hψ_weak :
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) p i ψ
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)) ψ
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_isWeakPartial_of_mem
      hmem_p i
  have hclassical_weak :
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
        (fun y : EuclN_E => fderiv ℝ ψ y (EuclideanSpace.single i (1 : ℝ))) ψ
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α) :=
    DeGiorgi.HasWeakPartialDeriv.of_contDiff
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
        (I := I) (M := M) α)
      (hψ_smooth.of_le (by norm_cast))
  have hψ_local :
      LocallyIntegrable
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) p i ψ
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α))
        ((volume : Measure EuclN_E).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)) :=
    (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_memLp_of_mem
      hmem_p i).locallyIntegrable hp_one
  have hclassical_local :
      LocallyIntegrable
        (fun y : EuclN_E => fderiv ℝ ψ y (EuclideanSpace.single i (1 : ℝ)))
        ((volume : Measure EuclN_E).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)) := by
    have hcont : Continuous
        (fun y : EuclN_E => fderiv ℝ ψ y (EuclideanSpace.single i (1 : ℝ))) :=
      (hψ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
    exact hcont.locallyIntegrable.mono_measure Measure.restrict_le_self
  have hψ_p :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) p i ψ
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α)
        =ᵐ[(volume : Measure EuclN_E).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
              (I := I) (M := M) α)]
        (fun y : EuclN_E => fderiv ℝ ψ y (EuclideanSpace.single i (1 : ℝ))) :=
    DeGiorgi.HasWeakPartialDeriv.ae_eq
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
        (I := I) (M := M) α)
      hψ_weak hclassical_weak hψ_local hclassical_local
  have hae :
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u =ᵐ[
        (volume : Measure EuclN_E).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)]
      Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension
        (I := I) (M := M) α
        (fun x : M => ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * u x) := by
    filter_upwards [self_mem_ae_restrict
      (DifferentialGeometry.Analysis.Integration.Measure.Chart.chartTargetEuclid_measurableSet
        (I := I) (M := M) α)] with y hy
    exact (chartSmoothExt_eq_chartPushed_pou_on_target (I := I) (M := M) α u hy).symm
  have hcongr :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) p i
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α)
        =ᵐ[(volume : Measure EuclN_E).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
              (I := I) (M := M) α)]
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) p i ψ
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_ae_congr
      (d := Module.finrank ℝ E) hp_one
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
        (I := I) (M := M) α)
      hae i
  exact hcongr.trans hψ_p




end DifferentialGeometry.Analysis.Sobolev.Intrinsic.Equivalence.IntrinsicToChart
