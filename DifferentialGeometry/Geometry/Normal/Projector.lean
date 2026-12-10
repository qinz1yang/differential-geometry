module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import DifferentialGeometry.Analysis.InnerProductSpace.NormalGramProjector
public import DifferentialGeometry.Geometry.Normal.NearestNormalProjector
public import DifferentialGeometry.Topology.Manifold.SmoothMapDifferentialCoordinates

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace DifferentialGeometry.Geometry.Normal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] {k : ℕ} {Z : Set H} [ChartedSpace (Fin k → ℝ) Z]
  [IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ Z]

omit [FiniteDimensional ℝ H] in
theorem actualEmbeddingTangentCoordinate_eq (p x : Z)
    (hx : x ∈ (chartAt (Fin k → ℝ) p).source) :
    inTangentCoordinates 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) id
      (Subtype.val : Z → H) (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) Subtype.val) p x =
      (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) (Subtype.val : Z → H) x).comp
        ((DifferentialGeometry.Topology.Manifold.preferredChartTangentEquiv
          𝓘(ℝ, Fin k → ℝ) p x hx).symm : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) := by
  have h := inTangentCoordinates_eq_mfderiv_comp (I := 𝓘(ℝ, Fin k → ℝ)) (I' := 𝓘(ℝ, H))
    (f := id) (g := (Subtype.val : Z → H))
    (ϕ := mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) (Subtype.val : Z → H)) hx (mem_univ _)
  have hc : (mfderiv 𝓘(ℝ, H) 𝓘(ℝ, H) (extChartAt 𝓘(ℝ, H) (p : H)) (x : H) :
      H →L[ℝ] H) = ContinuousLinearMap.id ℝ H := by
    rw [extChartAt_model_space_eq_id]
    change mfderiv 𝓘(ℝ, H) 𝓘(ℝ, H) (id : H → H) (x : H) = _
    rw [mfderiv_id]
    rfl
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun A : (Fin k → ℝ) →L[ℝ] H => A v) h
  change inTangentCoordinates 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) id
    (Subtype.val : Z → H) (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) Subtype.val) p x v =
    (mfderiv 𝓘(ℝ, H) 𝓘(ℝ, H) (extChartAt 𝓘(ℝ, H) (p : H)) (x : H))
      ((mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) (Subtype.val : Z → H) x)
        (mfderivWithin 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ)
          (extChartAt 𝓘(ℝ, Fin k → ℝ) p).symm (range 𝓘(ℝ, Fin k → ℝ))
          (extChartAt 𝓘(ℝ, Fin k → ℝ) p x) v)) at hv
  rw [hc] at hv
  exact hv.trans (congrArg (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) (Subtype.val : Z → H) x)
    (DifferentialGeometry.Topology.Manifold.preferredChartTangentEquiv_symm_apply
      𝓘(ℝ, Fin k → ℝ) p x hx v).symm)

end DifferentialGeometry.Geometry.Normal

namespace DifferentialGeometry.Geometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {k : ℕ} {Z : Set H} [ChartedSpace (Fin k → ℝ) Z]
  [IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ Z]

def embeddingTangentCoordinates (k : ℕ) (Z : Set H)
    [ChartedSpace (Fin k → ℝ) Z] [IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ Z]
    (p x : Z) : EuclideanSpace ℝ (Fin k) →L[ℝ] H :=
  (inTangentCoordinates 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) id (Subtype.val : Z → H)
    (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) Subtype.val) p x).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _i : Fin k => ℝ)).toContinuousLinearMap

theorem embeddingTangentCoordinates_range (p x : Z)
    (hx : x ∈ (chartAt (Fin k → ℝ) p).source) :
    LinearMap.range (embeddingTangentCoordinates k Z p x).toLinearMap =
      DifferentialGeometry.Geometry.Normal.actualZeroSetTangentSpace k Z x := by
  let D : (Fin k → ℝ) →L[ℝ] H :=
    mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) (Subtype.val : Z → H) x
  let e := DifferentialGeometry.Topology.Manifold.preferredChartTangentEquiv
    𝓘(ℝ, Fin k → ℝ) p x hx
  let l : EuclideanSpace ℝ (Fin k) ≃L[ℝ] (Fin k → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _i : Fin k => ℝ)
  have he : Function.Surjective
      ((e.symm : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).comp l.toContinuousLinearMap) := by
    change Function.Surjective (fun v => e.symm (l v))
    exact e.symm.surjective.comp l.surjective
  unfold embeddingTangentCoordinates
  rw [DifferentialGeometry.Geometry.Normal.actualEmbeddingTangentCoordinate_eq p x hx]
  change LinearMap.range (D.toLinearMap.comp (e.symm.toLinearMap.comp l.toLinearMap)) = _
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr he)

theorem embeddingTangentCoordinates_injective
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H))
    (p x : Z) (hx : x ∈ (chartAt (Fin k → ℝ) p).source) :
    Function.Injective (embeddingTangentCoordinates k Z p x) := by
  unfold embeddingTangentCoordinates
  rw [DifferentialGeometry.Geometry.Normal.actualEmbeddingTangentCoordinate_eq p x hx]
  exact ((hemb.isImmersion.mfderiv_injective (by simp) x).comp
    (DifferentialGeometry.Topology.Manifold.preferredChartTangentEquiv
      𝓘(ℝ, Fin k → ℝ) p x hx).symm.injective).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _i : Fin k => ℝ)).injective

variable [FiniteDimensional ℝ H]

def normalProjector (k : ℕ) (Z : Set H) [ChartedSpace (Fin k → ℝ) Z]
    (z : Z) : H →L[ℝ] H :=
  (DifferentialGeometry.Geometry.Normal.actualZeroSetTangentSpace k Z z)ᗮ.starProjection

theorem normalProjector_eq_normalGram
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H))
    (p x : Z) (hx : x ∈ (chartAt (Fin k → ℝ) p).source) :
    normalProjector k Z x =
      DifferentialGeometry.Analysis.InnerProductSpace.normalGramProjector
        (embeddingTangentCoordinates k Z p x) := by
  rw [DifferentialGeometry.Analysis.InnerProductSpace.normalGramProjector_eq_starProjection _
    (embeddingTangentCoordinates_injective hemb p x hx)]
  simp only [embeddingTangentCoordinates_range p x hx, normalProjector]

theorem contMDiff_normalProjector
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H)) :
    ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H →L[ℝ] H) ∞ (normalProjector k Z) ∧
      ∀ (p x : Z) (_hx : x ∈ (chartAt (Fin k → ℝ) p).source),
        normalProjector k Z x =
          DifferentialGeometry.Analysis.InnerProductSpace.normalGramProjector
            (embeddingTangentCoordinates k Z p x) := by
  constructor
  · intro p
    let l : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin k → ℝ) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _i : Fin k => ℝ)).toContinuousLinearMap
    have hc : ContMDiffAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, (Fin k → ℝ) →L[ℝ] H) ∞
        (inTangentCoordinates 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) id (Subtype.val : Z → H)
          (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) Subtype.val) p) p :=
      hemb.contMDiff.contMDiffAt.mfderiv_const (m := ∞) (by simp)
    have hl : ContMDiffAt 𝓘(ℝ, Fin k → ℝ)
        𝓘(ℝ, EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin k → ℝ)) ∞ (fun _x : Z => l) p :=
      contMDiffAt_const
    have ha : ContMDiffAt 𝓘(ℝ, Fin k → ℝ)
        𝓘(ℝ, EuclideanSpace ℝ (Fin k) →L[ℝ] H) ∞
        (embeddingTangentCoordinates k Z p) p :=
      hc.clm_comp hl
    have hi := embeddingTangentCoordinates_injective hemb p p
      (mem_chart_source (Fin k → ℝ) p)
    have hg : ContDiffAt ℝ ∞
        (DifferentialGeometry.Analysis.InnerProductSpace.normalGramProjector :
          (EuclideanSpace ℝ (Fin k) →L[ℝ] H) → H →L[ℝ] H)
        (embeddingTangentCoordinates k Z p p) :=
      DifferentialGeometry.Analysis.InnerProductSpace.contDiffAt_normalGramProjector
        contDiffAt_id hi
    apply (hg.contMDiffAt.comp p ha).congr_of_eventuallyEq
    filter_upwards [(chartAt (Fin k → ℝ) p).open_source.mem_nhds
      (mem_chart_source (Fin k → ℝ) p)] with x hx
    exact normalProjector_eq_normalGram hemb p x hx
  · exact normalProjector_eq_normalGram hemb

end DifferentialGeometry.Geometry
