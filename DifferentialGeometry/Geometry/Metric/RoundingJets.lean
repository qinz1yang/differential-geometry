module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import DifferentialGeometry.Geometry.Metric.ConformalFactor
public import DifferentialGeometry.Geometry.Metric.Conformal.OfContDiff
public import DifferentialGeometry.Geometry.Metric.JoinJets

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.RicciFlow.StandardCap
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Neck.StandardCap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2 + 1)]
abbrev RoundingJets.CylinderModel := (𝓡 2).prod 𝓘(ℝ)
abbrev Cyl := Metric.sphere (0 : E) 1 × ℝ

omit [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2 + 1)] in
private theorem positive_height_closure (U : TopologicalSpace.Opens (Cyl (E := E)))
    (x : U) (hx : (x : Cyl (E := E)).2 = 0) :
    x ∈ closure {y : U | 0 < (y : Cyl (E := E)).2} := by
  have hopen : IsOpenMap (fun y : U => (y : Cyl (E := E)).2) :=
    isOpenMap_snd.comp U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap
  apply hopen.preimage_closure_subset_closure_preimage
  change (x : Cyl (E := E)).2 ∈ closure (Ioi (0 : ℝ))
  rw [closure_Ioi, hx]
  exact (show (0 : ℝ) ≤ 0 from le_rfl)

theorem metricCovDeriv_conformalFactor_eq_at_height_zero
    (U : TopologicalSpace.Opens (Cyl (E := E)))
    (h gRef : SmoothRiemannianMetric RoundingJets.CylinderModel U) (x : U)
    (hx : (x : Cyl (E := E)).2 = 0) (m : ℕ) :
    metricCovDeriv
        (conformalMetricOfContDiff h (fun y : U => conformalFactor (y : Cyl (E := E)).2)
          (contDiff_conformalFactor.contMDiff.comp
            (contMDiff_snd.comp (contMDiff_subtype_val (I := RoundingJets.CylinderModel) (U := U)))))
        gRef m x = metricCovDeriv h gRef m x := by
  classical
  let : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by
    rw [show Module.finrank ℝ E = 2 + 1 from Fact.out]
    norm_num)
  let V : TopologicalSpace.Opens U :=
    ⟨{y : U | 0 < (y : Cyl (E := E)).2},
      isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)⟩
  let h' := conformalMetricOfContDiff h (fun y : U => conformalFactor (y : Cyl (E := E)).2)
    (contDiff_conformalFactor.contMDiff.comp
      (contMDiff_snd.comp (contMDiff_subtype_val (I := RoundingJets.CylinderModel) (U := U))))
  change metricCovDeriv h' gRef m x = metricCovDeriv h gRef m x
  have hxV : x ∈ closure (V : Set U) := by
    change x ∈ closure {y : U | 0 < (y : Cyl (E := E)).2}
    exact positive_height_closure U x hx
  exact DifferentialGeometry.Geometry.Metric.metricCovDeriv_eq_of_eqOn_open_closure
    h' h gRef V (fun y hy v w => by
      rw [conformalMetricOfContDiff_inner, conformalFactor_eq_zero_of_nonneg (le_of_lt hy)]
      simp only [mul_zero, Real.exp_zero, one_mul]) x hxV m

end DifferentialGeometry.Geometry.Neck.StandardCap
