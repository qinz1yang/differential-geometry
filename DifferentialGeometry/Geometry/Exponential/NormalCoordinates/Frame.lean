module

public import Mathlib.Geometry.Manifold.Algebra.Structures
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
public import DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Exponential.NormalCoordinates




open Module DifferentialGeometry.Geometry.Metric.TensorInner.Fiber
open scoped Manifold ContDiff RealInnerProductSpace

section Normed

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

noncomputable def normalBasis (g : SmoothRiemannianMetric I M) (x : M) :
    Module.Basis (Fin (Module.finrank Real E)) Real (TangentSpace I x) := by
  let D := (tangentMetricData (I := I) g x).metric
  letI : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  letI : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ _ _ D.toCore
  letI : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  have hdim : Module.finrank Real (TangentSpace I x) = Module.finrank Real E := by
    change Module.finrank Real E = Module.finrank Real E
    rfl
  exact ((stdOrthonormalBasis Real (TangentSpace I x)).reindex (finCongr hdim)).toBasis

theorem normalBasis_inner (g : SmoothRiemannianMetric I M) (x : M)
    (i j : Fin (Module.finrank Real E)) :
    g.inner x (normalBasis (I := I) g x i) (normalBasis (I := I) g x j) =
      if i = j then (1 : Real) else 0 := by
  let D := (tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ _ _ D.toCore
  let : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  have hdim : Module.finrank Real (TangentSpace I x) = Module.finrank Real E := by
    change Module.finrank Real E = Module.finrank Real E
    rfl
  let ob := (stdOrthonormalBasis Real (TangentSpace I x)).reindex (finCongr hdim)
  have hinner : Inner.inner Real (ob i) (ob j) = D.inner (ob i) (ob j) :=
    DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D (ob i) (ob j)
  have hob := ob.inner_eq_ite i j
  change g.inner x (ob i) (ob j) = if i = j then (1 : Real) else 0
  rw [← MetricData.TangentMetricData.realizes_inner
    (tangentMetricData (I := I) g x) (ob i) (ob j)]
  change D.inner (ob i) (ob j) = if i = j then (1 : Real) else 0
  rw [← hinner]
  exact hob

noncomputable def euclideanNormalFrame (g : SmoothRiemannianMetric I M) (x : M) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] TangentSpace I x := by
  let _ : T2Space (TangentSpace I x) := by
    change T2Space E
    infer_instance
  exact ((EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis.equiv
    (normalBasis (I := I) g x) (Equiv.refl _)).toContinuousLinearEquiv

@[simp] theorem euclideanNormalFrame_single (g : SmoothRiemannianMetric I M) (x : M)
    (i : Fin (Module.finrank ℝ E)) :
    euclideanNormalFrame g x (EuclideanSpace.single i 1) =
      normalBasis g x i := by
  rw [← EuclideanSpace.basisFun_apply]
  simp only [euclideanNormalFrame, LinearEquiv.coe_toContinuousLinearEquiv']
  exact Module.Basis.equiv_apply _ _ _ _

theorem euclideanNormalFrame_inner (g : SmoothRiemannianMetric I M) (x : M)
    (v w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    g.inner x (euclideanNormalFrame g x v) (euclideanNormalFrame g x w) = inner ℝ v w := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let L := (euclideanNormalFrame (I := I) g x).toContinuousLinearMap
  let G : F →L[ℝ] F →L[ℝ] ℝ :=
    (ContinuousLinearMap.precomp ℝ L).comp ((g.inner x).comp L)
  have hG : G = (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ) := by
    let b := (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
    apply LinearMap.ofClass_injective
    apply b.ext
    intro i
    apply LinearMap.ofClass_injective
    apply b.ext
    intro j
    change g.inner x
      (euclideanNormalFrame g x (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i))
      (euclideanNormalFrame g x (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j)) =
      inner ℝ (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)
        (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j)
    have hb (k : Fin (Module.finrank ℝ E)) :
        euclideanNormalFrame g x
          (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k) = normalBasis g x k := by
      simpa only [EuclideanSpace.basisFun_apply] using euclideanNormalFrame_single g x k
    rw [hb i, hb j, normalBasis_inner]
    exact ((EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).inner_eq_ite i j).symm
  exact congrArg (fun B : F →L[ℝ] F →L[ℝ] ℝ => B v w) hG

theorem euclideanNormalFrame_sqrt (g : SmoothRiemannianMetric I M) (x : M)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    Real.sqrt (g.inner x (euclideanNormalFrame g x v) (euclideanNormalFrame g x v)) = ‖v‖ := by
  rw [euclideanNormalFrame_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]

end Normed

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

noncomputable def normalFrame (g : SmoothRiemannianMetric I M) (x : M) :
    E ≃L[Real] TangentSpace I x := by
  let _ : T2Space (TangentSpace I x) := by
    change T2Space E
    infer_instance
  exact
  ((stdOrthonormalBasis Real E).toBasis.equiv
    (normalBasis (I := I) g x)
    (Equiv.refl (Fin (Module.finrank Real E)))).toContinuousLinearEquiv

@[simp] theorem normalFrame_basis (g : SmoothRiemannianMetric I M) (x : M)
    (i : Fin (Module.finrank Real E)) :
    normalFrame (I := I) g x ((stdOrthonormalBasis Real E) i) =
      normalBasis (I := I) g x i := by
  simp only [normalFrame, LinearEquiv.coe_toContinuousLinearEquiv',     ]
  change ((stdOrthonormalBasis Real E).toBasis.equiv
      (normalBasis (I := I) g x) (Equiv.refl (Fin (Module.finrank Real E))))
        ((stdOrthonormalBasis Real E).toBasis i) = normalBasis (I := I) g x i
  exact Basis.equiv_apply _ _ _ _

noncomputable def frameMetric (g : SmoothRiemannianMetric I M) (x : M) :
    E →L[Real] E →L[Real] Real :=
  let L := (normalFrame (I := I) g x).toContinuousLinearMap
  (ContinuousLinearMap.precomp Real L).comp ((g.inner x).comp L)

theorem frameMetric_apply (g : SmoothRiemannianMetric I M) (x : M) (v w : E) :
    frameMetric (I := I) g x v w =
      g.inner x (normalFrame (I := I) g x v) (normalFrame (I := I) g x w) := by
  simp [frameMetric]

theorem frameMetric_eq (g : SmoothRiemannianMetric I M) (x : M) :
    frameMetric (I := I) g x = (innerSL Real : E →L[Real] E →L[Real] Real) := by
  classical
  let b := (stdOrthonormalBasis Real E).toBasis
  apply LinearMap.ofClass_injective
  apply b.ext
  intro i
  apply LinearMap.ofClass_injective
  apply b.ext
  intro j
  change frameMetric (I := I) g x (b i) (b j) =
    (innerSL Real : E →L[Real] E →L[Real] Real) (b i) (b j)
  dsimp only [b]
  change g.inner x
      (normalFrame (I := I) g x ((stdOrthonormalBasis Real E) i))
      (normalFrame (I := I) g x ((stdOrthonormalBasis Real E) j)) =
    Inner.inner Real ((stdOrthonormalBasis Real E) i)
      ((stdOrthonormalBasis Real E) j)
  rw [normalFrame_basis, normalFrame_basis, normalBasis_inner]
  exact ((stdOrthonormalBasis Real E).inner_eq_ite i j).symm

theorem normalFrame_inner (g : SmoothRiemannianMetric I M) (x : M) (v w : E) :
    g.inner x (normalFrame (I := I) g x v) (normalFrame (I := I) g x w) =
      Inner.inner Real v w := by
  rw [← frameMetric_apply (I := I) g x, frameMetric_eq (I := I) g x]
  rfl

theorem normalFrame_normSq (g : SmoothRiemannianMetric I M) (x : M) (v : E) :
    g.inner x (normalFrame (I := I) g x v) (normalFrame (I := I) g x v) =
      ‖v‖ ^ 2 := by
  rw [normalFrame_inner, real_inner_self_eq_norm_sq]

theorem normalFrame_sqrt (g : SmoothRiemannianMetric I M) (x : M) (v : E) :
    Real.sqrt
        (g.inner x (normalFrame (I := I) g x v)
          (normalFrame (I := I) g x v)) =
      ‖v‖ := by
  rw [normalFrame_normSq, Real.sqrt_sq (norm_nonneg v)]

theorem normalFrame_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) [T2Space U]
    (x : U) (v : E) :
    (normalFrame (g.restrictOpen U) x v : E) = (normalFrame g (x : M) v : E) := rfl




end DifferentialGeometry.Geometry.Exponential.NormalCoordinates
