import Mathlib.Analysis.InnerProductSpace.Dual
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Geometry.Metric.Product
import DifferentialGeometry.Geometry.Metric.Pullback.Immersion
import DifferentialGeometry.Geometry.Exponential.Retraction

noncomputable section

open scoped InnerProductSpace

namespace DifferentialGeometry.Geometry.Riemannian

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def retractionBilinearForm (G : E →L[ℝ] E →L[ℝ] ℝ)
    (R : F →L[ℝ] E) (J : E →L[ℝ] F) : F →L[ℝ] F →L[ℝ] ℝ :=
  G.bilinearComp R R + (show F →L[ℝ] F →L[ℝ] ℝ from innerSL ℝ).bilinearComp
    (ContinuousLinearMap.id ℝ F - J.comp R) (ContinuousLinearMap.id ℝ F - J.comp R)

theorem retractionBilinearForm_apply (G : E →L[ℝ] E →L[ℝ] ℝ)
    (R : F →L[ℝ] E) (J : E →L[ℝ] F) (v w : F) :
    retractionBilinearForm G R J v w = G (R v) (R w) + ⟪v - J (R v), w - J (R w)⟫_ℝ := rfl

theorem retractionBilinearForm_symm {G : E →L[ℝ] E →L[ℝ] ℝ}
    (hG : ∀ u v, G u v = G v u) (R : F →L[ℝ] E) (J : E →L[ℝ] F) (v w : F) :
    retractionBilinearForm G R J v w = retractionBilinearForm G R J w v := by
  rw [retractionBilinearForm_apply, retractionBilinearForm_apply, hG, real_inner_comm]

theorem retractionBilinearForm_pos {G : E →L[ℝ] E →L[ℝ] ℝ}
    (hG : ∀ u ≠ 0, 0 < G u u) (R : F →L[ℝ] E) (J : E →L[ℝ] F)
    {v : F} (hv : v ≠ 0) : 0 < retractionBilinearForm G R J v v := by
  rw [retractionBilinearForm_apply]
  by_cases hRv : R v = 0
  · simpa only [hRv, map_zero, sub_zero, zero_add] using real_inner_self_pos.mpr hv
  · exact add_pos_of_pos_of_nonneg (hG _ hRv) real_inner_self_nonneg

theorem retractionBilinearForm_map (G : E →L[ℝ] E →L[ℝ] ℝ)
    {R : F →L[ℝ] E} {J : E →L[ℝ] F} (hRJ : Function.LeftInverse R J) (u v : E) :
    retractionBilinearForm G R J (J u) (J v) = G u v := by
  simp only [retractionBilinearForm_apply, hRJ u, hRJ v, sub_self, inner_zero_left, add_zero]

theorem retractionBilinearForm_bilinearComp (G : E →L[ℝ] E →L[ℝ] ℝ)
    {R : F →L[ℝ] E} {J : E →L[ℝ] F} (hRJ : Function.LeftInverse R J) :
    (retractionBilinearForm G R J).bilinearComp J J = G := by
  ext u v
  exact retractionBilinearForm_map G hRJ u v

theorem retractionBilinearForm_eq_inner_of_mem_ker (G : E →L[ℝ] E →L[ℝ] ℝ)
    {R : F →L[ℝ] E} (J : E →L[ℝ] F) {v w : F} (hv : R v = 0) (hw : R w = 0) :
    retractionBilinearForm G R J v w = ⟪v, w⟫_ℝ := by
  simp only [retractionBilinearForm_apply, hv, hw, map_zero, sub_zero, zero_add]

theorem retractionBilinearForm_map_eq_zero_of_mem_ker
    (G : E →L[ℝ] E →L[ℝ] ℝ) {R : F →L[ℝ] E} {J : E →L[ℝ] F}
    (hRJ : Function.LeftInverse R J) (u : E) {w : F} (hw : R w = 0) :
    retractionBilinearForm G R J (J u) w = 0 := by
  simp only [retractionBilinearForm_apply, hRJ u, hw, map_zero, sub_self,
    inner_zero_left, add_zero]

end DifferentialGeometry.Geometry.Riemannian

noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

def retractionGraph (e : M → F) (r : F → M) (x : F) : M × F :=
  (r x, x - e (r x))

theorem contMDiff_retractionGraph
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U) :
    ContMDiff 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F)) ∞
      (fun x : U => retractionGraph e r x) := by
  have h := retractionGraphMap_contMDiff (I := I) he hr
  simpa only [retractionGraph, retractionGraphMap] using h

theorem injective_mfderiv_retractionGraph
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U) (x : U) :
    Function.Injective (mfderiv 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F))
      (fun x : U => retractionGraph e r x) x) := by
  have h := retractionGraphMap_injective_mfderiv (I := I) he hr x
  dsimp only [retractionGraph, retractionGraphMap] at h ⊢
  exact h

end DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Riemannian

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

def retractionMetric (g : SmoothRiemannianMetric I M)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U) : SmoothRiemannianMetric 𝓘(ℝ, F) U :=
  (g.prod (euclideanMetric (E := F))).pullback
    (fun x : U => retractionGraph e r x) (contMDiff_retractionGraph he hr)
    (injective_mfderiv_retractionGraph he hr)

end DifferentialGeometry.Geometry.Riemannian

noncomputable section
open Manifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem retractionMetric_eq_ofRetraction
    (g : SmoothRiemannianMetric I M)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U) :
    retractionMetric g he hr = retractionMetricOfRetraction g he hr := by
  rfl

theorem retractionMetric_inner_map
    (g : SmoothRiemannianMetric I M)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U)
    (hEU : range e ⊆ U) (hleft : ∀ p, r (e p) = p)
    (p : M) (v w : TangentSpace I p) :
    (retractionMetric g he hr).inner ⟨e p, hEU (mem_range_self p)⟩
      (mfderiv I 𝓘(ℝ, F) e p v) (mfderiv I 𝓘(ℝ, F) e p w) = g.inner p v w := by
  obtain ⟨gF, hgF, hmap⟩ :=
    (exists_isometric_immersion_of_retraction (I := I) he hr).2.2 g hEU hleft
  subst gF
  rw [retractionMetric_eq_ofRetraction]
  exact hmap p v w

theorem retractionMetric_inner_comp
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N]
    (g : SmoothRiemannianMetric I M)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U)
    (hEU : range e ⊆ U) (hleft : ∀ p, r (e p) = p)
    {c : N → M} (hc : ContMDiff J I ∞ c) (x : N) (v w : TangentSpace J x) :
    (retractionMetric g he hr).inner ⟨e (c x), hEU (mem_range_self (c x))⟩
      (mfderiv J 𝓘(ℝ, F) (e ∘ c) x v) (mfderiv J 𝓘(ℝ, F) (e ∘ c) x w) =
        g.inner (c x) (mfderiv J I c x v) (mfderiv J I c x w) := by
  rw [mfderiv_comp_apply x (he.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp)) v,
    mfderiv_comp_apply x (he.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp)) w]
  exact retractionMetric_inner_map g he hr hEU hleft (c x) _ _

end DifferentialGeometry.Geometry.Riemannian
