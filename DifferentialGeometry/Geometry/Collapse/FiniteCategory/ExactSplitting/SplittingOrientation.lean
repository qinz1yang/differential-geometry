module

public import DifferentialGeometry.Geometry.Metric.Splitting.ProductDistance
public import DifferentialGeometry.Geometry.Metric.Splitting.SplittingFactor
public import DifferentialGeometry.Geometry.Metric.Splitting.SplittingOrientation
public import DifferentialGeometry.Geometry.Curvature.SplittingFactorCurvature
public import DifferentialGeometry.Topology.Manifold.AmbientSplitOrientation
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import DifferentialGeometry.Topology.UniformSpace.Periodic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter WithLp Manifold Function Module
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.ExactSplitting

open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Manifold

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

universe u

variable {E H : Type*} {M : Type u} {F Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MetricSpace Y] [NeZero (Module.finrank ℝ E)] {r : ℕ∞}

local notation "P" => Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ
local notation "IZ" => 𝓘(ℝ, P)
local notation "IP" => ModelWithCorners.prod (𝓘(ℝ, F)) IZ

variable {V HS S : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace HS] {IS : ModelWithCorners ℝ V HS} [TopologicalSpace S] [ChartedSpace HS S]
  [IsManifold IS ∞ S] {ιF : Type*}

def splittingCarrierOrientation
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) (bF : Basis ιF ℝ F)
    (σ : ιF ⊕ Fin (finrank ℝ V) ≃ Fin (finrank ℝ E)) (φ : S → {x : M // (e x).fst = 0})
    (hφ : letI := splittingFactorChartedSpace g hr hnorm e; ContMDiff IS IZ 1 φ)
    (hinj : letI := splittingFactorChartedSpace g hr hnorm e;
      ∀ s, Injective (mfderiv IS IZ φ s))
    (oM : SmoothOrientation I M) : SmoothOrientation IS S :=
  ambientSplitSmoothOrientation I IS bF σ (Subtype.val ∘ φ)
    (contMDiff_val_comp_carrier g hr hnorm e φ hφ) (fun s => splittingFrame g e (φ s).val)
    (continuous_splittingFrame_carrier g hr hnorm e φ hφ)
    (bijective_splittingFrame_carrier g hr hnorm e bF σ φ hφ hinj) oM

theorem splittingCarrierOrientation_eq_iff
    {g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _)}
    {hr : 2 ≤ r}
    {hnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v))}
    {e : M ≃ᵢ WithLp 2 (F × Y)} {bF : Basis ιF ℝ F}
    {σ : ιF ⊕ Fin (finrank ℝ V) ≃ Fin (finrank ℝ E)} {φ : S → {x : M // (e x).fst = 0}}
    {hφ : letI := splittingFactorChartedSpace g hr hnorm e; ContMDiff IS IZ 1 φ}
    {hinj : letI := splittingFactorChartedSpace g hr hnorm e;
      ∀ s, Injective (mfderiv IS IZ φ s)}
    {oM : SmoothOrientation I M} {s : S} {b : Basis (Fin (finrank ℝ V)) ℝ V} :
    b.orientation = (splittingCarrierOrientation g hr hnorm e bF σ φ hφ hinj oM).val s ↔
      (splitFrameBasis bF b σ (ambientSplitFrameEquiv I IS (Subtype.val ∘ φ)
        (fun s => splittingFrame g e (φ s).val)
        (bijective_splittingFrame_carrier g hr hnorm e bF σ φ hφ hinj) s).toLinearEquiv).orientation =
        oM.val (φ s).val :=
  ambientSplitSmoothOrientation_eq_iff _ _

omit [IsManifold IS ∞ S] in
theorem splittingCarrierFrame_apply
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) (bF : Basis ιF ℝ F)
    (σ : ιF ⊕ Fin (finrank ℝ V) ≃ Fin (finrank ℝ E)) (φ : S → {x : M // (e x).fst = 0})
    (hφ : letI := splittingFactorChartedSpace g hr hnorm e; ContMDiff IS IZ 1 φ)
    (hinj : letI := splittingFactorChartedSpace g hr hnorm e;
      ∀ s, Injective (mfderiv IS IZ φ s))
    (s : S) (b : Basis (Fin (finrank ℝ V)) ℝ V) :
    letI := splittingFactorChartedSpace g hr hnorm e
    (∀ a, splitFrameBasis bF b σ (ambientSplitFrameEquiv I IS (Subtype.val ∘ φ)
        (fun s => splittingFrame g e (φ s).val)
        (bijective_splittingFrame_carrier g hr hnorm e bF σ φ hφ hinj) s).toLinearEquiv
          (σ (Sum.inl a)) = splittingFrame g e (φ s).val (bF a)) ∧
    (∀ i, splitFrameBasis bF b σ (ambientSplitFrameEquiv I IS (Subtype.val ∘ φ)
        (fun s => splittingFrame g e (φ s).val)
        (bijective_splittingFrame_carrier g hr hnorm e bF σ φ hφ hinj) s).toLinearEquiv
          (σ (Sum.inr i)) =
        mfderiv IZ I (Subtype.val : {x : M // (e x).fst = 0} → M) (φ s)
          (mfderiv IS IZ φ s (b i))) := by
  let _ := splittingFactorChartedSpace g hr hnorm e
  refine ⟨fun a => ?_, fun i => ?_⟩
  · rw [splitFrameBasis_apply_inl]
    exact ambientSplitFrame_inl I IS (Subtype.val ∘ φ) (fun s => splittingFrame g e (φ s).val) s
      (bF a)
  · rw [splitFrameBasis_apply_inr]
    exact (ambientSplitFrame_inr I IS (Subtype.val ∘ φ) (fun s => splittingFrame g e (φ s).val) s
      (b i)).trans (mfderiv_val_comp_carrier g hr hnorm e φ hφ s (b i))

omit [FiniteDimensional ℝ V] [IsManifold IS ∞ S] in
theorem splittingCarrierFrame_eq_mfderiv_product
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) (φ : S → {x : M // (e x).fst = 0})
    (hφ : letI := splittingFactorChartedSpace g hr hnorm e; ContMDiff IS IZ 1 φ) (s : S) :
    letI := splittingFactorChartedSpace g hr hnorm e
    letI := splittingFactor_isManifold_one g hr hnorm e
    ambientSplitFrame I IS (Subtype.val ∘ φ) (fun s => splittingFrame g e (φ s).val) s =
      (mfderiv IP I (splittingProductDiffeomorph g hr hnorm e) ((0 : F), φ s) :
        (F × P) →L[ℝ] E).comp
        ((ContinuousLinearMap.id ℝ F).prodMap (mfderiv IS IZ φ s : V →L[ℝ] P)) := by
  let _ := splittingFactorChartedSpace g hr hnorm e
  let _ := splittingFactor_isManifold_one g hr hnorm e
  refine ContinuousLinearMap.prod_ext_iff.mpr ⟨?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro u
    change ambientSplitFrame I IS (Subtype.val ∘ φ) (fun s => splittingFrame g e (φ s).val) s
        (u, 0) = mfderiv IP I (splittingProductDiffeomorph g hr hnorm e) ((0 : F), φ s)
          ((u, mfderiv IS IZ φ s 0) : F × P)
    have e2 : ((u, mfderiv IS IZ φ s 0) : F × P) = ((u, 0) : F × P) :=
      Prod.ext rfl (map_zero (mfderiv IS IZ φ s))
    rw [ambientSplitFrame_inl, e2, mfderiv_splittingProductDiffeomorph_fst g hr hnorm e]
    exact congrArg (fun x => (splittingFrame g e x u : E))
      (splittingProductDiffeomorph_zero g hr hnorm e (φ s)).symm
  · apply ContinuousLinearMap.ext
    intro v
    change ambientSplitFrame I IS (Subtype.val ∘ φ) (fun s => splittingFrame g e (φ s).val) s
        (0, v) = mfderiv IP I (splittingProductDiffeomorph g hr hnorm e) ((0 : F), φ s)
          (((0 : F), mfderiv IS IZ φ s v) : F × P)
    exact (ambientSplitFrame_inr I IS (Subtype.val ∘ φ) (fun s => splittingFrame g e (φ s).val) s
      v).trans ((mfderiv_val_comp_carrier g hr hnorm e φ hφ s v).trans
        (mfderiv_splittingProductDiffeomorph_zero g hr hnorm e (φ s)
          (mfderiv IS IZ φ s v)).symm)

end DifferentialGeometry.Geometry.ExactSplitting
