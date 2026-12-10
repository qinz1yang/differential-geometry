module

public import DifferentialGeometry.Geometry.Curvature.Family.Regularity
public import DifferentialGeometry.Geometry.Metric.Family.ChartGramMetricFamilySmoothOn
public import DifferentialGeometry.Geometry.Metric.Family.Curvature

public section

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.Geometry.Metric.Family

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

theorem hasDerivWithinAt_metric_inner_right_of_chartGram_of_hasDerivAt_Ioo
    {a b : ℝ} (hab : a < b) (g : ℝ → SmoothRiemannianMetric I M)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
        (Icc a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hRF : ∀ t ∈ Ioo a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun s => (g s).inner x v w)
        (-2 * ricciTensor (g t) x v w) t)
    (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt (fun t => (g t).inner x v w)
      (-2 * ricciTensor (g a) x v w) (Ici a) a := by
  have hmetric := metricFamilySmoothOn_of_chartGram g hab
    (fun x₀ i j => (hgram x₀ i j).mono (Set.prod_mono_left Ioo_subset_Icc_self))
    (fun x₀ i j => ((hgram x₀ i j).mono
      (Set.prod_mono_left Ico_subset_Icc_self)).continuousOn)
  have hRicField :=
    (DifferentialGeometry.Geometry.Curvature.continuousOn_ricci_riemann_scalar_of_chartGram
      g (Icc a b) hgram).1
  apply hasDerivWithinAt_metric_inner_right_of_continuousOn_of_hasDerivAt_Ioo hab g hmetric.coeff_cont ?_ hRF x v w
  intro y u z
  have hRic : ContinuousOn (fun t => ricciTensor (g t) y u z) (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun t : Icc a b => ricciTensor (g t.val) y u z)
    have h := hRicField.eval_continuous
      (P := Icc a b) (τ := Subtype.val) (b := fun _ => y)
      continuous_subtype_val (fun t => t.property) continuous_const
      (v := fun i _ => vec2 u z i) (fun _ => continuous_const)
    simpa only [metricRicciAt_apply_eq_ricciTensor] using h
  exact hRic.mono Ico_subset_Icc_self

end DifferentialGeometry.Geometry.Metric.Family

end
