import Mathlib.Geometry.Manifold.LocalDiffeomorph
import DifferentialGeometry.Topology.Manifold.CompactCoreEmbedding
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ManifoldDerivative
import DifferentialGeometry.Topology.Manifold.SmoothApproximation.ChartConvergence
import DifferentialGeometry.Topology.Manifold.SmoothApproximation.NoncompactSource
import DifferentialGeometry.Topology.Manifold.SmoothApproximation.PartialDiffeomorphApproximation

set_option autoImplicit false

noncomputable section

open Set Filter Function Metric
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Topology.Manifold.SmoothApproximation

open DifferentialGeometry.CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

section Local

variable {B : Type*} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]

end Local

variable {B : Type*} [MetricSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]

theorem exists_smooth_partialDiffeomorph_seq_near_isCompact [T2Space A] {k : ℕ} (hk : 1 ≤ k)
    (j : PartialDiffeomorph I J A B k) {C : Set A} (hC : IsCompact C) (hCj : C ⊆ j.source)
    {x₀ : A} (hx₀ : x₀ ∈ C) :
    ∃ O : Set A, IsOpen O ∧ C ⊆ O ∧ IsCompact (closure O) ∧ closure O ⊆ j.source ∧
      ∃ hs : ℕ → A → B, (∀ n, ContMDiffOn I J ∞ (hs n) O) ∧ (∀ n, hs n x₀ = j x₀) ∧
        TendstoUniformlyOn hs j atTop (closure O) ∧
        (∀ (p : A) (q : B) (K : Set E), IsCompact K →
          K ⊆ (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' closure O →
          MapsTo (fun y => j ((extChartAt I p).symm y)) K (extChartAt J q).source →
          (∀ᶠ n in atTop, MapsTo (fun y => hs n ((extChartAt I p).symm y)) K
              (extChartAt J q).source) ∧
            MapCPConvergenceOn K k (fun n y => extChartAt J q (hs n ((extChartAt I p).symm y)))
              (fun y => extChartAt J q (j ((extChartAt I p).symm y)))) ∧
        ∀ᶠ n in atTop, ∃ d : PartialDiffeomorph I J A B ∞,
          d.source = O ∧ d.target = hs n '' O ∧ (d : A → B) = hs n :=
  exists_smooth_partialDiffeomorph_seq_near_compact hk j hC hCj hx₀

end DifferentialGeometry.Topology.Manifold.SmoothApproximation
