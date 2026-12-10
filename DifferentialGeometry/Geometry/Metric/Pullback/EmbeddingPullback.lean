module

public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Geometry.Metric.Pullback.DerivativeNorm
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Topology.Embedding.Factor
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingFromOpen
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Geometry.Hyperbolic.CuspCurvatureFields
public import DifferentialGeometry.Geometry.Metric.Gluing

public section


set_option autoImplicit false

noncomputable section

open DifferentialGeometry
open TopologicalSpace Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.Pullback

universe u

theorem isSmoothEmbedding_restrict_open {M N : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (f : M → N) (U V : Opens M) (hVU : V ≤ U)
    (hf : IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x)) :
    IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : V => f x) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  let i : V → U := fun x => ⟨x, hVU x.2⟩
  have hi : ContMDiff (𝓡 3) (𝓡 3) ∞ i := by
    have : i = Set.inclusion hVU := rfl
    rw [this]
    exact contMDiff_inclusion hVU
  have hval : IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (Subtype.val ∘ (id : V → V)) :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_fromOpen (𝓡 3) (𝓡 3) V id
      IsSmoothEmbedding.id
  have hiemb : IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ i :=
    IsSmoothEmbedding.of_comp (g := (Subtype.val : U → M)) (f := i) hval hn hi
      contMDiff_subtype_val
  exact (IsSmoothEmbedding.comp (g := fun x : U => f x) (f := i) hf hiemb hn :)

theorem injective_mfderiv_of_isSmoothEmbedding {M N : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (f : M → N) (U : Opens M) (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U)
    (hemb : IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x)) :
    ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y) := by
  intro y hy v w hvw
  have h0 := hemb.isImmersion.mfderiv_injective (by simp) (⟨y, hy⟩ : U)
  apply h0
  exact (Geometry.Metric.Pullback.mfderiv_comp_val f U hF ⟨y, hy⟩ v).trans
    (hvw.trans (Geometry.Metric.Pullback.mfderiv_comp_val f U hF ⟨y, hy⟩ w).symm)

theorem restrictOpen_eq_pullback_val {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] (g : SmoothRiemannianMetric (𝓡 3) M) (W : Opens M) :
    g.restrictOpen W = g.pullbackOfImmersion (I := 𝓡 3) (Subtype.val : W → M)
      contMDiff_subtype_val
      (fun x v w hvw => by
        rwa [mfderiv_subtype_val_apply, mfderiv_subtype_val_apply] at hvw) := by
  ext y v w
  change g.inner (y : M) v w = localPullInner (I := 𝓡 3) (J := 𝓡 3) g (Subtype.val : W → M) y v w
  rw [localPullInner_apply, mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]

theorem pullbackOfImmersion_eq_cross {P Q N : Type u}
    [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
    [T2Space P]
    [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q] [IsManifold (𝓡 3) ∞ Q]
    [T2Space Q]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (gN : SmoothRiemannianMetric (𝓡 3) N) (e : Diffeomorph (𝓡 3) (𝓡 3) P Q ∞)
    (G : P → N) (F : Q → N) (hG : ContMDiff (𝓡 3) (𝓡 3) ∞ G)
    (hGinj : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) G x))
    (hF : ContMDiff (𝓡 3) (𝓡 3) ∞ F)
    (hFinj : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) F x))
    (hGF : ∀ x, F (e x) = G x) :
    gN.pullbackOfImmersion (I := 𝓡 3) G hG hGinj =
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := 𝓡 3) (J := 𝓡 3)
        (gN.pullbackOfImmersion (I := 𝓡 3) F hF hFinj) e := by
  have heinj : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (e : P → Q) x) := by
    intro x
    rw [← e.mfderivToContinuousLinearEquiv_coe (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)]
    exact (e.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x).injective
  have hcomp := SmoothRiemannianMetric.pullbackOfImmersion_comp
    (g := gN) (h := F) (f := (e : P → Q)) hF e.contMDiff hFinj heinj
  have hleft : gN.pullbackOfImmersion (I := 𝓡 3) G hG hGinj =
      gN.pullbackOfImmersion (I := 𝓡 3) (F ∘ (e : P → Q)) (hF.comp e.contMDiff)
        (fun x => by
          rw [mfderiv_comp x (hF.mdifferentiableAt (WithTop.coe_ne_zero.mpr ENat.top_ne_zero))
            (e.contMDiff.mdifferentiableAt (WithTop.coe_ne_zero.mpr ENat.top_ne_zero))]
          exact (hFinj ((e : P → Q) x)).comp (heinj x)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [SmoothRiemannianMetric.pullbackOfImmersion_inner,
      SmoothRiemannianMetric.pullbackOfImmersion_inner]
    rw [show G = F ∘ (e : P → Q) from funext fun x => (hGF x).symm]
  have hcross : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := 𝓡 3) (J := 𝓡 3)
        (gN.pullbackOfImmersion (I := 𝓡 3) F hF hFinj) e =
      (gN.pullbackOfImmersion (I := 𝓡 3) F hF hFinj).pullbackOfImmersion
        (I := 𝓡 3) (e : P → Q) e.contMDiff heinj := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner,
      SmoothRiemannianMetric.pullbackOfImmersion_inner]
    rfl
  rw [hleft, hcross]
  exact hcomp.symm

end DifferentialGeometry.Geometry.Metric.Pullback
