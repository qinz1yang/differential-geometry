module

public import DifferentialGeometry.Analysis.Sobolev.Chart.ChartTransition.ChartPullbackSmooth
public import DifferentialGeometry.Analysis.Calculus.DiffeomorphismExtension
public import DifferentialGeometry.Analysis.Sobolev.Tools.StrictStrongSupport

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function Metric
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Chart

variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem chartTransition_smoothDiffeoBoundedAtOrder
    [I.Boundaryless]
    (γ α : M)
    {K : Set M} (hK_compact : IsCompact K)
    (hK_γ : K ⊆ (chartAt H γ).source)
    (hK_α : K ⊆ (chartAt H α).source)
    (kmax : ℕ) :
    ∃ (Ω_γα Ω_αγ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      (_hΩ_γα : IsOpen Ω_γα) (_hΩ_αγ : IsOpen Ω_αγ),
      ((toEuclidean : E ≃L[ℝ] _) ∘ extChartAt I γ) '' K ⊆ Ω_γα ∧
      ∃ (Φ : DifferentialGeometry.Analysis.Sobolev.Euclidean.SmoothDiffeoBoundedAtOrder
          (Module.finrank ℝ E) Ω_γα Ω_αγ kmax),
        ∀ x ∈ K,
          Φ.toFun ((toEuclidean ∘ extChartAt I γ) x) =
            (toEuclidean ∘ extChartAt I α) x := by
  classical
  set K_E_γ : Set EuclN :=
    (fun x : M => (toEuclidean (E := E)) (extChartAt I γ x)) '' K with hKEγ_def
  have hKEγ_compact : IsCompact K_E_γ :=
    chartImage_isCompact_of_compact_in_source (I := I) (M := M) γ hK_compact hK_γ
  have hKEγ_subset_overlap_γα : K_E_γ ⊆ chartOverlapEuclid (I := I) (M := M) γ α :=
    kEuclid_subset_overlap (I := I) (M := M) γ α hK_γ hK_α
  obtain ⟨Ω_γα, Ω_αγ, hΩ_γα, hΩ_αγ, Φ, hK_sub, -, hEqOn⟩ :=
    DifferentialGeometry.Analysis.Calculus.exists_bounded_diffeomorph_eqOn_of_contDiffOn
      (d := Module.finrank ℝ E) (kmax := kmax)
      (chartOverlapEuclid_isOpen (I := I) (M := M) γ α)
      (chartOverlapEuclid_isOpen (I := I) (M := M) α γ)
      (chartTransitionEuclid_contDiffOn_overlap (I := I) (M := M) γ α)
      (chartTransitionEuclid_contDiffOn_overlap (I := I) (M := M) α γ)
      (fun y hy => chartTransitionEuclid_mapsTo_overlap (I := I) (M := M) γ α hy)
      (fun y hy => chartTransitionEuclid_left_inv (I := I) (M := M) γ α hy)
      (fun y hy => chartTransitionEuclid_left_inv (I := I) (M := M) α γ hy)
      hKEγ_compact hKEγ_subset_overlap_γα
  refine ⟨Ω_γα, Ω_αγ, hΩ_γα, hΩ_αγ, hK_sub, Φ, ?_⟩
  intro x hx
  have hxK : (toEuclidean (E := E)) (extChartAt I γ x) ∈ K_E_γ := ⟨x, hx, rfl⟩
  have hxΩ : (toEuclidean (E := E)) (extChartAt I γ x) ∈ Ω_γα := hK_sub hxK
  simp only [Function.comp_apply]
  rw [hEqOn hxΩ]
  exact chartTransitionEuclid_eq_chartα_image (I := I) (M := M) γ α (hK_γ hx)

end Chart
end Sobolev
end Analysis
end DifferentialGeometry
