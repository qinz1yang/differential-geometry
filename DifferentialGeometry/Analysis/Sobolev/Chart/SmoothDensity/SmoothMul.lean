module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import DifferentialGeometry.Analysis.Sobolev.Manifold.Algebra.SmoothExtension
public import DifferentialGeometry.Geometry.Coordinates.Chart.Extension
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

lemma chartPushed_mul_eq_smoothExtension_mul_chartPushed
    [T2Space M] [SigmaCompactSpace M]
    (α : M) {b φ u : M → ℝ}
    (hb_one : ∀ x ∈ tsupport ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
      I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ), b x = 1)
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α
        (fun x => φ x * u x) y =
      Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α (fun x => b x * φ x) y *
        chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u y := by
  classical
  set x : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hx_def
  have hLHS :
      chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α
        (fun x => φ x * u x) y =
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) x * (φ x * u x) := rfl
  have hRHS1 : Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α (fun x => b x * φ x) y =
      b x * φ x := by
    rw [Sobolev.Manifold.Algebra.smoothExtension_apply_of_mem_chartTargetEuclid (I := I) (M := M) α
      (fun x => b x * φ x) hy]
  have hRHS2 : chartPushed (I := I) (M := M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u y =
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) x * u x := rfl
  rw [hLHS, hRHS1, hRHS2]
  by_cases hρ : (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
    : C^∞⟮I, M; ℝ⟯) x = 0
  · rw [hρ]; ring
  · have hx_support : x ∈ tsupport ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
        I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
      subset_tsupport _ (Function.mem_support.mpr hρ)
    have hb_x : b x = 1 := hb_one x hx_support
    rw [hb_x]; ring

theorem MemWkpChart_smooth_mul
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (φ : C^∞⟮I, M; ℝ⟯) {u : M → ℝ}
    (hu : MemWkpChart (I := I) (M := M) k p u) :
    MemWkpChart (I := I) (M := M) k p (fun x => (φ : M → ℝ) x * u x) := by
  classical
  intro α
  obtain ⟨b, hb_smooth, _, hb_one_on_tsupp, hb_support⟩ :=
    Sobolev.Manifold.Algebra.exists_chart_cutoff (I := I) (M := M) α
  have hbφ_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => b x * (φ : M → ℝ) x) :=
    hb_smooth.mul φ.contMDiff
  have hbφ_support : tsupport (fun x : M => b x * (φ : M → ℝ) x) ⊆ (chartAt H α).source := by
    have h_eq : (fun x : M => b x * (φ : M → ℝ) x) = (fun x : M => b x • (φ : M → ℝ) x) := by
      funext x; rfl
    rw [h_eq]
    refine (tsupport_smul_subset_left (f := b) (g := (φ : M → ℝ))).trans hb_support
  obtain ⟨C, hC_nn, hC_bound⟩ :=
    Sobolev.Manifold.Algebra.smoothExtension_iteratedFDeriv_bound
      (I := I) (M := M) α hbφ_smooth hbφ_support k
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  set Λ : EuclN → ℝ := Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α
    (fun x : M => b x * (φ : M → ℝ) x) with hΛ_def
  have hΛ_smooth : ContDiff ℝ ∞ Λ := by
    rw [hΛ_def]
    exact Sobolev.Manifold.Algebra.contDiff_smoothExtension (I := I) (M := M) α hbφ_smooth hbφ_support
  have hΛ_smooth_top : ContDiff ℝ (⊤ : ℕ∞) Λ := hΛ_smooth
  have h_factorize :
      (fun y : EuclN => chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α
        (fun x => (φ : M → ℝ) x * u x) y)
        =ᵐ[volume.restrict Ω]
      (fun y : EuclN => Λ y *
        chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u y) := by
    refine (MeasureTheory.ae_restrict_iff' (Integration.Measure.Chart.chartTargetEuclid_measurableSet
      (I := I) (M := M) α)).mpr ?_
    refine Filter.Eventually.of_forall (fun y hy => ?_)
    rw [hΛ_def]
    exact chartPushed_mul_eq_smoothExtension_mul_chartPushed
      (I := I) (M := M) (α := α) (b := b) (φ := (φ : M → ℝ)) (u := u)
      hb_one_on_tsupp hy
  have hΛ_bound :
      ∀ j ≤ k, ∀ y ∈ Ω, ‖iteratedFDeriv ℝ j Λ y‖ ≤ C := fun j hj y _ =>
    hC_bound j hj y
  have hu_α : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) k p
      (chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u) Ω := hu α
  have h_mem :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) k p
        (fun y : EuclN => Λ y *
          chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u y) Ω :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.smul_smooth_bounded
      (d := Module.finrank ℝ E) k hp hΩ_open hΛ_smooth_top hΛ_bound hu_α
  exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_congr_ae
    (d := Module.finrank ℝ E) hp hΩ_open h_factorize.symm).mp h_mem

end Chart
end Sobolev
end Analysis
end DifferentialGeometry

end
