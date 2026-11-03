module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import DifferentialGeometry.Geometry.Metric.Euclidean
public import DifferentialGeometry.Geometry.Metric.Pullback.Immersion

@[expose] public section

noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

def retractionGraphMap (e : M → F) (r : F → M) (x : F) : M × F :=
  (r x, x - e (r x))

theorem retractionGraphMap_contMDiff
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U) :
    ContMDiff 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F)) ∞
      (fun x : U => retractionGraphMap e r x) := by
  have hR : ContMDiff 𝓘(ℝ, F) I ∞ (fun x : U => r x) :=
    hr.comp_contMDiff contMDiff_subtype_val (fun x => x.2)
  exact hR.prodMk (contMDiff_subtype_val.sub (he.comp hR))

theorem retractionGraphMap_injective_mfderiv
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U) (x : U) :
    Function.Injective (mfderiv 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F))
      (fun x : U => retractionGraphMap e r x) x) := by
  let p : M × F → F := fun y => e y.1 + y.2
  have hp : ContMDiff (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ p :=
    (he.comp contMDiff_fst).add contMDiff_snd
  have hG := retractionGraphMap_contMDiff he hr
  have hcomp : p ∘ (fun x : U => retractionGraphMap e r x) = Subtype.val := by
    funext x
    change e (r x) + ((x : F) - e (r x)) = x
    abel
  have hd := mfderiv_comp x (hp.mdifferentiable (by simp) _) (hG.mdifferentiable (by simp) x)
  rw [hcomp, mfderiv_subtype_val] at hd
  intro v w hvw
  have hv := DFunLike.congr_fun hd v
  have hw := DFunLike.congr_fun hd w
  exact hv.trans ((congrArg (mfderiv (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) p
    (retractionGraphMap e r x)) hvw).trans hw.symm)

end DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Riemannian

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

def retractionMetricOfRetraction (g : SmoothRiemannianMetric I M)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U) : SmoothRiemannianMetric 𝓘(ℝ, F) U :=
  (g.prod (euclideanMetric (E := F))).pullback
    (fun x : U => retractionGraphMap e r x) (retractionGraphMap_contMDiff he hr)
    (retractionGraphMap_injective_mfderiv he hr)

end DifferentialGeometry.Geometry.Riemannian

noncomputable section
open Manifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem retractionMetricOfRetraction_inner_map_aux
    (g : SmoothRiemannianMetric I M)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U)
    (hEU : range e ⊆ U) (hleft : ∀ p, r (e p) = p)
    (p : M) (v w : TangentSpace I p) :
    (retractionMetricOfRetraction g he hr).inner ⟨e p, hEU (mem_range_self p)⟩
      (mfderiv I 𝓘(ℝ, F) e p v) (mfderiv I 𝓘(ℝ, F) e p w) = g.inner p v w := by
  let j : M → U := fun q => ⟨e q, hEU (mem_range_self q)⟩
  let G : U → M × F := fun x => retractionGraphMap e r x
  have hG : ContMDiff 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F)) ∞ G :=
    retractionGraphMap_contMDiff he hr
  have hcomp : G ∘ j = (fun q : M => (q, (0 : F))) := by
    funext q
    apply Prod.ext
    · change r (e q) = q
      exact hleft q
    · change e q - e (r (e q)) = 0
      rw [hleft q]
      exact sub_self _
  have hder := mfderiv_comp p
      (hG.mdifferentiableAt (by simp))
      ((MDifferentiableAt.subtypeVal_comp_iff (I := I) (J := 𝓘(ℝ, F)) j p).mp
        (he.mdifferentiableAt (by simp)))
  have hder' : mfderiv I (I.prod 𝓘(ℝ, F)) (G ∘ j) p =
      (mfderiv 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F)) G (j p)).comp
        (mfderiv I 𝓘(ℝ, F) (fun q => e q) p) := by
    rw [← mfderiv_subtypeVal_comp j p] at hder
    exact hder
  have hpoint (z : TangentSpace I p) :
      mfderiv 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F)) G (j p)
        (mfderiv I 𝓘(ℝ, F) (fun q => e q) p z) = (z, 0) := by
    have hz := DFunLike.congr_fun hder' z
    rw [hcomp] at hz
    rw [mfderiv_prod_left] at hz
    exact hz.symm
  change (g.prod (euclideanMetric (E := F))).inner (G (j p))
    (mfderiv 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F)) G (j p)
      (mfderiv I 𝓘(ℝ, F) e p v))
    (mfderiv 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F)) G (j p)
      (mfderiv I 𝓘(ℝ, F) e p w)) = _
  rw [hpoint v, hpoint w]
  have hpG : G (j p) = (p, 0) := congrFun hcomp p
  change (g.prod (euclideanMetric (E := F))).inner (G (j p))
    (show E × F from (v, 0)) (show E × F from (w, 0)) = _
  rw [hpG]
  have hprod := SmoothRiemannianMetric.prod_inner g (euclideanMetric (E := F)) (p, 0)
    (show TangentSpace (I.prod 𝓘(ℝ, F)) (p, (0 : F)) from (v, 0))
    (show TangentSpace (I.prod 𝓘(ℝ, F)) (p, (0 : F)) from (w, 0))
  apply hprod.trans
  change g.inner p v w + (euclideanMetric (E := F)).inner 0 0 0 = g.inner p v w
  rw [map_zero, add_zero]

end DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Riemannian

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_isometric_immersion_of_retraction
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U) :
    ContMDiff 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F)) ∞
        (fun x : U => retractionGraphMap e r x) ∧
      (∀ x : U, Function.Injective
        (mfderiv 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F))
          (fun x : U => retractionGraphMap e r x) x)) ∧
      (∀ (g : SmoothRiemannianMetric I M) (hEU : range e ⊆ U)
        (_hleft : ∀ p, r (e p) = p),
        ∃ gF : SmoothRiemannianMetric 𝓘(ℝ, F) U,
          gF = retractionMetricOfRetraction g he hr ∧
          ∀ (p : M) (v w : TangentSpace I p),
            gF.inner ⟨e p, hEU (mem_range_self p)⟩
              (mfderiv I 𝓘(ℝ, F) e p v) (mfderiv I 𝓘(ℝ, F) e p w) =
                g.inner p v w) := by
  refine ⟨retractionGraphMap_contMDiff he hr,
    fun x => retractionGraphMap_injective_mfderiv he hr x, ?_⟩
  intro g hEU hleft
  exact ⟨retractionMetricOfRetraction g he hr, rfl,
    fun p v w => retractionMetricOfRetraction_inner_map_aux g he hr hEU hleft p v w⟩

end DifferentialGeometry.Geometry.Riemannian
