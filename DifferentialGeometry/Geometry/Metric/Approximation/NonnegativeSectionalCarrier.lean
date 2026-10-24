import DifferentialGeometry.Geometry.Metric.Approximation.NonnegativeSectional
import DifferentialGeometry.Geometry.Metric.Pullback.FiniteRegularityProof
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.MetricSmoothing

open DifferentialGeometry.Analysis (coefficientSectional coefficientRm04 coefficientGram
  jet2_congr_of_eventuallyEq)

section Germ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem coefficientSectional_congr_of_eventuallyEq {b c : E → E →L[ℝ] E →L[ℝ] ℝ} {y : E}
    (h : b =ᶠ[𝓝 y] c) (v w : E) :
    coefficientSectional b y v w = coefficientSectional c y v w := by
  have hG : coefficientGram b =ᶠ[𝓝 y] coefficientGram c :=
    h.mono fun z hz => by simp only [coefficientGram, hz]
  unfold coefficientSectional coefficientRm04
  rw [jet2_congr_of_eventuallyEq hG, h.eq_of_nhds]

end Germ

section Rechart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

theorem sectionalCurvature_finitePullback_interiorAtlas {n m : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) :
    letI := interiorChartedSpace I ∞ (M := M)
    letI := interiorIsManifold I ∞ (M := M)
    ∀ (g' : ContMDiffRiemannianMetric 𝓘(ℝ, E) m E (TangentSpace 𝓘(ℝ, E) : M → Type _)),
      (∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x), g'.inner x v w =
        g.inner ((interiorAtlasDiffeomorph I ∞).symm x)
          (mfderiv 𝓘(ℝ, E) I (interiorAtlasDiffeomorph I ∞).symm x v)
          (mfderiv 𝓘(ℝ, E) I (interiorAtlasDiffeomorph I ∞).symm x w)) →
      ∀ (p : M) (v w : TangentSpace 𝓘(ℝ, E) p), g'.sectionalCurvature p v w =
        g.sectionalCurvature p (mfderiv 𝓘(ℝ, E) I (interiorAtlasDiffeomorph I ∞).symm p v)
          (mfderiv 𝓘(ℝ, E) I (interiorAtlasDiffeomorph I ∞).symm p w) := by
  let := interiorChartedSpace I ∞ (M := M)
  let := interiorIsManifold I ∞ (M := M)
  intro g' hg' p v w
  let Ψ := (interiorAtlasDiffeomorph I ∞ (M := M)).symm
  have hΨ : ∀ x : M, MDifferentiableAt 𝓘(ℝ, E) I Ψ x := fun x =>
    (Ψ.contMDiff.mdifferentiable (by simp)) x
  have hO : (extChartAt 𝓘(ℝ, E) p).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E) p p) :=
    (isOpen_extChartAt_target p).mem_nhds ((extChartAt 𝓘(ℝ, E) p).map_source
      (mem_extChartAt_source p))
  have hpt : ∀ y ∈ (extChartAt 𝓘(ℝ, E) p).target, ∀ a : E,
      mfderiv 𝓘(ℝ, E) I Ψ ((extChartAt 𝓘(ℝ, E) p).symm y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm y a) =
      mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm y a := by
    intro y hy a
    have hs := mdifferentiableAt_extChartAt_symm_of_mem (I := 𝓘(ℝ, E)) p hy
    have hc := mfderiv_comp y (hΨ ((extChartAt 𝓘(ℝ, E) p).symm y)) hs
    exact (congrArg (fun L => L a) hc).symm
  have hvec : ∀ u : TangentSpace 𝓘(ℝ, E) p,
      mfderiv I 𝓘(ℝ, E) (extChartAt I p) p (mfderiv 𝓘(ℝ, E) I Ψ p u) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) p u := by
    intro u
    have he : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I p) (Ψ p) :=
      mdifferentiableAt_extChartAt (mem_chart_source H p)
    have hc := mfderiv_comp p he (hΨ p)
    exact (congrArg (fun L => L u) hc).symm
  change coefficientSectional _ (extChartAt 𝓘(ℝ, E) p p)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) p v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) p w) =
    coefficientSectional _ (extChartAt I p p)
      (mfderiv I 𝓘(ℝ, E) (extChartAt I p) p (mfderiv 𝓘(ℝ, E) I Ψ p v))
      (mfderiv I 𝓘(ℝ, E) (extChartAt I p) p (mfderiv 𝓘(ℝ, E) I Ψ p w))
  rw [hvec v, hvec w]
  apply coefficientSectional_congr_of_eventuallyEq
  filter_upwards [hO] with y hy
  ext a b
  change g'.inner ((extChartAt 𝓘(ℝ, E) p).symm y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm y a)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm y b) =
    g.inner ((extChartAt I p).symm y) (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm y a)
      (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm y b)
  rw [hg', hpt y hy a, hpt y hy b]
  rfl

end Rechart

section Main

universe u uE uH

end Main

end DifferentialGeometry.Geometry.MetricSmoothing

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Geometry.MetricSmoothing

universe v

end DifferentialGeometry.Topology.ThreeManifold
