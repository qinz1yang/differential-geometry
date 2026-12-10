module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Topology.Constructions.SumProd
public import DifferentialGeometry.Geometry.Flow.CurveShortening.CalculusGeometry
public import DifferentialGeometry.Geometry.Flow.CurveShortening.Connection
public import DifferentialGeometry.Geometry.Flow.CurveShortening.Evolution.Defs
public import DifferentialGeometry.Analysis.Calculus.SqrtBounds
public import DifferentialGeometry.Analysis.ODE.Gronwall.ClosedEdge
public import DifferentialGeometry.Geometry.Metric.CurveVariation.MovingCurve
public import Mathlib.Algebra.Ring.IsFormallyReal

open DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation

public section

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation
open DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated

namespace DifferentialGeometry.Geometry.Flow.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

namespace CurveMap

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem normSq_nonneg (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (V : c.Field (I := I)) (x t : ℝ) : 0 ≤ c.normSq g V x t := by
  rcases eq_or_ne (V x t) 0 with hv | hv
  · simp [normSq, hv]
  · exact ((g t).pos (c.lift x t) (V x t) hv).le

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem curvature_sq (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (x t : ℝ) : c.curvature g x t ^ 2 = c.curvatureSq g x t :=
  Real.sq_sqrt (c.normSq_nonneg g (c.curvatureVector g) x t)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem regularizedCurvature_error (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (ε : ℝ) (hε : 0 ≤ ε) (x t : ℝ) :
    0 ≤ c.regularizedCurvature g ε x t - c.curvature g x t ∧
      c.regularizedCurvature g ε x t - c.curvature g x t ≤ ε := by
  have h := DifferentialGeometry.Analysis.abs_sqrt_sq_add_sq_sub_self_le
    (x := c.curvature g x t) (eps := ε) (c.curvature_nonneg g x t) hε
  have h' : |c.regularizedCurvature g ε x t - c.curvature g x t| ≤ ε := by
    simpa only [CurveMap.regularizedCurvature, ← c.curvature_sq g x t] using h
  have hle := abs_le.mp h'
  have hdiff : 0 ≤ c.regularizedCurvature g ε x t - c.curvature g x t := by
    simp only [CurveMap.regularizedCurvature, CurveMap.curvature]
    exact sub_nonneg.mpr (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε)))
  exact ⟨hdiff, hle.2⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem unitTangent_eq_curve (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) (x t : ℝ) :
    c.unitTangent g x t =
      DifferentialGeometry.Geometry.Curve.unitTangent (g t) (fun y => c.lift y t) x := rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem curvatureVector_eq_curve (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) (x t : ℝ) :
    c.curvatureVector g x t =
      DifferentialGeometry.Geometry.Curve.curvatureVector (g t) (fun y => c.lift y t) x := rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem Ds_eq_curve (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) (V : c.Field (I := I)) (x t : ℝ) :
    c.Ds g V x t =
      DifferentialGeometry.Geometry.Curve.Ds (g t) (fun y => c.lift y t) (fun y => V y t) x := rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem curvatureSq_eq_curve (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) (x t : ℝ) :
    c.curvatureSq g x t =
      DifferentialGeometry.Geometry.Curve.curvatureSq (g t) (fun y => c.lift y t) x := rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem normalCurvatureDerivative_eq_curve (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) (x t : ℝ) :
    c.normalCurvatureDerivative g x t =
      DifferentialGeometry.Geometry.Curve.normalCurvatureDerivative (g t)
        (fun y => c.lift y t) x := rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem ds_eq_curve (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    c.ds g f x t =
      DifferentialGeometry.Geometry.Curve.ds (g t) (fun y => c.lift y t)
        (fun y => f y t) x := rfl

end CurveMap

variable [hBoundary : I.Boundaryless] {D : Analysis.TimeInterval.RealTimeInterval} {a b s u : ℝ}
include hBoundary

theorem tangent_curvature_geometry (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) (J : Set ℝ) (hc : c.SmoothOn (I := I) J)
    (hi : c.ImmersedOn (I := I) J) (x t : ℝ) (ht : t ∈ J) :
    (g t).inner (c.lift x t) (c.unitTangent g x t) (c.unitTangent g x t) = 1 ∧
    (g t).inner (c.lift x t) (c.curvatureVector g x t) (c.unitTangent g x t) = 0 ∧
    (g t).inner (c.lift x t) (c.Ds g (c.curvatureVector g) x t)
      (c.unitTangent g x t) = -c.curvatureSq g x t := by
  let _ := (inferInstance : CompleteSpace E)
  let _ := (inferInstance : SigmaCompactSpace M)
  let _ := (inferInstance : T2Space M)
  let γ : ℝ → M := fun y => c.lift y t
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    contMDiffOn_univ.mp (CurveMap.space_slice_contMDiffOn c J hc t ht)
  have hi' : ∀ y, mfderiv 𝓘(ℝ, ℝ) I γ y (1 : ℝ) ≠ 0 := by
    intro y
    simpa only [γ, CurveMap.X] using hi y t ht
  have h := DifferentialGeometry.Geometry.Curve.inner_curvatureVector_unitTangent
    (g := g t) (c := γ) hγ hi' x
  simpa only [γ, CurveMap.unitTangent_eq_curve, CurveMap.curvatureVector_eq_curve,
    CurveMap.Ds_eq_curve, CurveMap.curvatureSq_eq_curve] using h

omit [SigmaCompactSpace M] in
theorem riemannVector_eq_riemannOp (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : ℝ) (p : M) (A V W : TangentSpace I p) :
    riemannVector G t p A V W =
      riemannOp (leviCivitaConnection (G.metric t)) p A V W := by
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (leviCivitaConnection (G.metric t)) ∞ :=
    leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) (G.metric t)
  change connectionRiemannCurvatureField (G.connection t)
      (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) p ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt Real p A)) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) p ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt Real p V))
      (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) p ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt Real p W)) p = _
  exact connectionRiemannCurvatureField_tangentConst_eq_riemannOp (I := I)
    (cov := leviCivitaConnection (G.metric t)) hcov p A V W

omit [SigmaCompactSpace M] in
theorem riemann_pair_eq_rm04 (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : ℝ) (p : M) (A V : TangentSpace I p) :
    (G.metric t).inner p (riemannVector G t p A V V) A =
      (G.rm04At t p) (vec4 A V V A) := by
  have hrm : metricRm04StandardAt (I := I) (G.metric t) p A V V A =
      (G.rm04At t p) (vec4 A V V A) :=
    metricRm04StandardAt_apply (I := I) (G.metric t) p A V V A
  rw [riemannVector_eq_riemannOp G t p A V V, ← hrm,
    eq_inner (I := I) (G.metric t) p A V A]
  exact ((G.metric t).symm p A _).symm

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem CurveMap.ds_inner (g : ℝ → SmoothRiemannianMetric I M) (c : CurveMap M)
    (J : Set ℝ) (hc : c.SmoothOn (I := I) J)
    (V W : c.Field (I := I))
    (x t : ℝ) (ht : t ∈ J)
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y : ℝ =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (c.lift y t) (V y t) : TangentBundle I M)))
    (hW : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y : ℝ =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (c.lift y t) (W y t) : TangentBundle I M))) :
    c.ds g (fun y r => (g r).inner (c.lift y r) (V y r) (W y r)) x t =
      (g t).inner (c.lift x t) (c.Ds g V x t) (W x t) +
        (g t).inner (c.lift x t) (V x t) (c.Ds g W x t) := by
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun y : ℝ => c.lift y t) :=
    contMDiffOn_univ.mp (CurveMap.space_slice_contMDiffOn c J hc t ht)
  have hd := metric_compat_hasDerivAt_inner (by simp : (1 : WithTop ℕ∞) ≤ ∞) (g t)
    (fun y : ℝ => c.lift y t) (fun y => V y t) (fun y => W y t) x hγ
    (chartRep_diff (I := I) (fun y : ℝ => c.lift y t) (fun y => V y t) hV x)
    (chartRep_diff (I := I) (fun y : ℝ => c.lift y t) (fun y => W y t) hW x)
  rw [CurveMap.ds, hd.deriv]
  simp only [CurveMap.Ds, CurveMap.Dx, map_smul, smul_apply, smul_eq_mul]
  ring

theorem CurveMap.normSq_normalCurvatureDerivative (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) (J : Set ℝ) (hc : c.SmoothOn (I := I) J)
    (hi : c.ImmersedOn (I := I) J) (x t : ℝ) (ht : t ∈ J) :
    c.normSq g (c.normalCurvatureDerivative g) x t =
      c.normSq g (c.Ds g (c.curvatureVector g)) x t - c.curvatureSq g x t ^ 2 := by
  let _ := (inferInstance : CompleteSpace E)
  let _ := (inferInstance : SigmaCompactSpace M)
  let _ := (inferInstance : T2Space M)
  let γ : ℝ → M := fun y => c.lift y t
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    contMDiffOn_univ.mp (CurveMap.space_slice_contMDiffOn c J hc t ht)
  have hi' : ∀ y, mfderiv 𝓘(ℝ, ℝ) I γ y (1 : ℝ) ≠ 0 := by
    intro y
    simpa only [γ, CurveMap.X] using hi y t ht
  have h := (DifferentialGeometry.Geometry.Curve.normSq_normalCurvatureDerivative
    (g := g t) (c := γ) hγ hi' x).1
  have h' : c.normSq g (c.Ds g (c.curvatureVector g)) x t =
      c.normSq g (c.normalCurvatureDerivative g) x t + c.curvatureSq g x t ^ 2 := by
    simpa only [γ, CurveMap.normSq, CurveMap.Ds_eq_curve, CurveMap.curvatureVector_eq_curve,
      CurveMap.normalCurvatureDerivative_eq_curve, CurveMap.curvatureSq_eq_curve] using h
  linarith

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem CurveMap.Ds_curvatureVector_slice_contMDiff
    (g : ℝ → SmoothRiemannianMetric I M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g) {J : Set ℝ} (hJ : J ⊆ D.regular)
    (hJun : UniqueDiffOn ℝ J)
    (c : CurveMap M) (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y : ℝ => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (c.lift y t) (c.Ds g (c.curvatureVector g) y t) : TangentBundle I M)) := by
  have hDs := Field.smoothOn_Ds g hG hJ hJun c hc hi (c.curvatureVector g)
    (Field.smoothOn_curvatureVector g hG hJ hJun c hc hi)
  intro y
  exact contMDiffWithinAt_univ.mp
    (Field.space_slice_contMDiffWithinAt (I := I) c J _ hDs y t ht)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem CurveMap.differentiableAt_inner_slice (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) (J : Set ℝ) (hc : c.SmoothOn (I := I) J)
    (V W : c.Field (I := I)) (x t : ℝ) (ht : t ∈ J)
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y : ℝ => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (c.lift y t) (V y t) : TangentBundle I M)))
    (hW : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y : ℝ => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (c.lift y t) (W y t) : TangentBundle I M))) :
    DifferentiableAt ℝ (fun y : ℝ => (g t).inner (c.lift y t) (V y t) (W y t)) x := by
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun y : ℝ => c.lift y t) :=
    contMDiffOn_univ.mp (CurveMap.space_slice_contMDiffOn c J hc t ht)
  exact (metric_compat_hasDerivAt_inner (I := I) (n := ∞) (by simp) (g t)
    (fun y : ℝ => c.lift y t) (fun y => V y t) (fun y => W y t) x hγ
    (chartRep_diff _ _ hV x) (chartRep_diff _ _ hW x)).differentiableAt

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem CurveMap.ds_curvatureSq_eq (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) (J : Set ℝ) (hc : c.SmoothOn (I := I) J)
    (hi : c.ImmersedOn (I := I) J) (x t : ℝ) (ht : t ∈ J) :
    c.ds g (c.curvatureSq g) x t =
      2 * (g t).inner (c.lift x t)
        (c.Ds g (c.curvatureVector g) x t) (c.curvatureVector g x t) := by
  have hκ := CurveMap.curvatureVector_contMDiff g c J hc hi t ht
  have h := CurveMap.ds_inner g c J hc (c.curvatureVector g) (c.curvatureVector g) x t ht hκ hκ
  have hsymm := (g t).symm (c.lift x t) (c.Ds g (c.curvatureVector g) x t)
    (c.curvatureVector g x t)
  have hsq : c.curvatureSq g =
      (fun y r : ℝ => (g r).inner (c.lift y r) (c.curvatureVector g y r)
        (c.curvatureVector g y r)) := rfl
  rw [hsq, h, hsymm]
  ring

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem CurveMap.ds_ds_normSq (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) {J : Set ℝ} (hc : c.SmoothOn (I := I) J)
    (V : c.Field (I := I)) (x t : ℝ) (ht : t ∈ J)
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun y => (⟨c.lift y t, V y t⟩ : TangentBundle I M)))
    (hDV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y => (⟨c.lift y t, c.Ds g V y t⟩ : TangentBundle I M))) :
    c.ds g (c.ds g (c.normSq g V)) x t =
      2 * (g t).inner (c.lift x t) (c.Ds g (c.Ds g V) x t) (V x t) +
      2 * c.normSq g (c.Ds g V) x t := by
  have h1 (y : ℝ) : c.ds g (c.normSq g V) y t =
      2 * (g t).inner (c.lift y t) (c.Ds g V y t) (V y t) := by
    have hh := c.ds_inner g J hc V V y t ht hV hV
    change c.ds g (c.normSq g V) y t = _ at hh
    rw [(g t).symm (c.lift y t) (V y t) (c.Ds g V y t)] at hh
    linarith
  have h2 := c.ds_inner g J hc (c.Ds g V) V x t ht hDV hV
  have hdiff := c.differentiableAt_inner_slice g J hc (c.Ds g V) V x t ht hDV hV
  have heq : c.ds g (c.ds g (c.normSq g V)) x t =
      2 * c.ds g (fun y r => (g r).inner (c.lift y r) (c.Ds g V y r) (V y r)) x t := by
    change (c.speed g x t)⁻¹ * deriv (fun y => c.ds g (c.normSq g V) y t) x = _
    rw [funext h1, deriv_const_mul 2 hdiff]
    change (c.speed g x t)⁻¹ * (2 * _) = 2 * ((c.speed g x t)⁻¹ * _)
    ring
  rw [heq, h2]
  change 2 * (_ + c.normSq g (c.Ds g V) x t) = _
  ring

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem CurveMap.ds_ds_curvatureSq_eq (g : ℝ → SmoothRiemannianMetric I M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g) {J : Set ℝ} (hJ : J ⊆ D.regular)
    (hJun : UniqueDiffOn ℝ J)
    (c : CurveMap M) (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) :
    c.ds g (c.ds g (c.curvatureSq g)) x t =
      2 * (g t).inner (c.lift x t)
        (c.Ds g (c.Ds g (c.curvatureVector g)) x t) (c.curvatureVector g x t) +
      2 * (g t).inner (c.lift x t)
        (c.Ds g (c.curvatureVector g) x t) (c.Ds g (c.curvatureVector g) x t) :=
  c.ds_ds_normSq g hc (c.curvatureVector g) x t ht
    (CurveMap.curvatureVector_contMDiff g c J hc hi t ht)
    (CurveMap.Ds_curvatureVector_slice_contMDiff g hG hJ hJun c hc hi t ht)

omit [SigmaCompactSpace M] in
theorem CurveMap.contDiffWithinAt_ricciTensor_slice
    (g : SmoothRiemannianMetric I M) (c : CurveMap M) (J : Set ℝ)
    (hc : c.SmoothOn (I := I) J)
    (V W : c.Field (I := I)) (x t : ℝ) (ht : t ∈ J)
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y : ℝ => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (c.lift y t) (V y t) : TangentBundle I M)))
    (hW : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y : ℝ => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (c.lift y t) (W y t) : TangentBundle I M))) :
    ContDiffWithinAt ℝ ∞ (fun y : ℝ =>
      ricciTensor (I := I) g (c.lift y t) (V y t) (W y t)) univ x := by
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun y : ℝ => c.lift y t) :=
    contMDiffOn_univ.mp (CurveMap.space_slice_contMDiffOn c J hc t ht)
  have hsec : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y : ℝ => (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (c.lift y t) (ricciTensor (I := I) g (c.lift y t)))) :=
    (ricciTensor_contMDiff (I := I) g).comp hγ
  have happ := ContMDiffWithinAt.clm_bundle_apply₂ (𝕜 := ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I (M := M)) (E₂ := TangentSpace I (M := M))
    (E₃ := Bundle.Trivial M ℝ)
    (b := fun y : ℝ => c.lift y t) (s := (univ : Set ℝ)) (x := x)
    (ψ := fun y : ℝ => ricciTensor (I := I) g (c.lift y t))
    (v := fun y : ℝ => V y t) (w := fun y : ℝ => W y t)
    (hsec x).contMDiffWithinAt (hV x).contMDiffWithinAt (hW x).contMDiffWithinAt
  rw [Bundle.contMDiffWithinAt_totalSpace_iff] at happ
  rw [← contMDiffWithinAt_iff_contDiffWithinAt]
  exact happ.2

omit [SigmaCompactSpace M] in
theorem CurveMap.contDiffWithinAt_ricciTangent_slice
    (g : SmoothRiemannianMetric I M) (c : CurveMap M) (J : Set ℝ)
    (hc : c.SmoothOn (I := I) J)
    (V W : c.Field (I := I)) (x t : ℝ) (ht : t ∈ J)
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y : ℝ => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (c.lift y t) (V y t) : TangentBundle I M)))
    (hW : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y : ℝ => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (c.lift y t) (W y t) : TangentBundle I M))) :
    ContDiffWithinAt ℝ ∞ (fun y : ℝ =>
      metricRicciAt (I := I) g (c.lift y t) (vec2 (V y t) (W y t))) univ x := by
  have h := CurveMap.contDiffWithinAt_ricciTensor_slice (I := I) g c J hc V W x t ht hV hW
  have heq : (fun y : ℝ => ricciTensor (I := I) g (c.lift y t) (V y t) (W y t)) =
      (fun y : ℝ => metricRicciAt (I := I) g (c.lift y t) (vec2 (V y t) (W y t))) :=
    funext (fun y => (DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor (I := I) g
      (c.lift y t) (V y t) (W y t)).symm)
  rwa [heq] at h

omit [SigmaCompactSpace M] in
theorem CurveMap.inner_riemannVector_eq_rm04
    (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ) (p : M)
    (A B Z W : TangentSpace I p) :
    (G.metric t).inner p (riemannVector G t p A B Z) W =
      G.rm04At t p (vec4 A B Z W) := by
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (leviCivitaConnection (G.metric t)) ∞ :=
    leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) (G.metric t)
  have hrm : G.rm04At t p =
      DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I) (G.metric t) p := rfl
  rw [riemannVector_eq_riemannOp G t p A B Z, hrm,
    DifferentialGeometry.metricRm04At_eq_riemannCurvature04At]
  rw [DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At_apply_const
      (I := I) (G.metric t) (leviCivitaConnection (G.metric t)) hcov A B Z W]
  rw [← DifferentialGeometry.connectionRiemannCurvatureField_tangentConst_eq_riemannOp
    (I := I) (cov := leviCivitaConnection (G.metric t)) hcov p A B Z]
  exact (G.metric t).symm p _ W

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] hBoundary in
theorem CurveMap.Ds_add (g : ℝ → SmoothRiemannianMetric I M) (c : CurveMap M)
    (V W : c.Field (I := I)) (x t : ℝ)
    (hV : DifferentiableAt ℝ (CovariantDerivativeAlong.chartRepAt (I := I) (fun y : ℝ => c.lift y t)
      (fun y : ℝ => V y t) x) x)
    (hW : DifferentiableAt ℝ (CovariantDerivativeAlong.chartRepAt (I := I) (fun y : ℝ => c.lift y t)
      (fun y : ℝ => W y t) x) x) :
    c.Ds g (fun y r => V y r + W y r) x t = c.Ds g V x t + c.Ds g W x t := by
  have h := covDerivAlong_add (I := I) (g t) (fun y : ℝ => c.lift y t)
    (fun y => V y t) (fun y => W y t) x hV hW
  simp only [CurveMap.Ds, CurveMap.Dx]
  rw [h, smul_add]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] hBoundary in
theorem CurveMap.Ds_smulFun (g : ℝ → SmoothRiemannianMetric I M) (c : CurveMap M)
    (V : c.Field (I := I)) (a : ℝ → ℝ → ℝ) (x t : ℝ)
    (ha : DifferentiableAt ℝ (fun y : ℝ => a y t) x)
    (hV : DifferentiableAt ℝ (CovariantDerivativeAlong.chartRepAt (I := I) (fun y : ℝ => c.lift y t)
      (fun y : ℝ => V y t) x) x) :
    c.Ds g (fun y r => a y r • V y r) x t =
      (c.ds g a x t) • V x t + a x t • c.Ds g V x t := by
  have h := covDerivAlong_smulFun (I := I) (g t) (fun y : ℝ => c.lift y t)
    (fun y => a y t) (fun y => V y t) x ha hV
  simp only [CurveMap.Ds, CurveMap.Dx, CurveMap.ds]
  rw [h, smul_add, smul_smul, smul_smul]
  module

theorem CurveMap.ds_ds_curvatureSq_sub_normSq_normalCurvatureDerivative
    (g : ℝ → SmoothRiemannianMetric I M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g) {J : Set ℝ} (hJ : J ⊆ D.regular)
    (hJun : UniqueDiffOn ℝ J)
    (c : CurveMap M) (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) :
    c.ds g (c.ds g (c.curvatureSq g)) x t -
      2 * c.normSq g (c.normalCurvatureDerivative g) x t +
      2 * c.curvatureSq g x t ^ 2 =
    2 * (g t).inner (c.lift x t)
        (c.Ds g (c.Ds g (c.curvatureVector g)) x t) (c.curvatureVector g x t) +
      4 * c.curvatureSq g x t ^ 2 := by
  rw [CurveMap.ds_ds_curvatureSq_eq g hG hJ hJun c hc hi x t ht,
    CurveMap.normSq_normalCurvatureDerivative g c J hc hi x t ht]
  have hnn : c.normSq g (c.Ds g (c.curvatureVector g)) x t =
      (g t).inner (c.lift x t) (c.Ds g (c.curvatureVector g) x t)
        (c.Ds g (c.curvatureVector g) x t) := rfl
  rw [hnn]
  ring

omit [SigmaCompactSpace M] hBoundary in
theorem nablaRicci_vec3 (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : ℝ) (p : M) (A V Z : TangentSpace I p) :
    nablaRicci G t p A V Z =
      (totalNabla0SFun 2 (G.connection t) (G.ricci t) p) (vec3 A V Z) := by
  change (totalNabla0SFun 2 (G.connection t) (G.ricci t) p) (Fin.cons A (vec2 V Z)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

omit [CompleteSpace E] in
theorem CurveMap.inner_normalCurvatureDerivative_curvatureVector_sq
    (g : ℝ → SmoothRiemannianMetric I M) (c : CurveMap M)
    (J : Set ℝ) (hc : c.SmoothOn (I := I) J)
    (hi : c.ImmersedOn (I := I) J) (x t : ℝ) (ht : t ∈ J) :
    (g t).inner (c.lift x t) (c.normalCurvatureDerivative g x t) (c.curvatureVector g x t) =
      (1 / 2) * c.ds g (c.curvatureSq g) x t := by
  let _ := (inferInstance : SigmaCompactSpace M)
  let _ := (inferInstance : T2Space M)
  let γ : ℝ → M := fun y => c.lift y t
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    contMDiffOn_univ.mp (CurveMap.space_slice_contMDiffOn c J hc t ht)
  have hi' : ∀ y, mfderiv 𝓘(ℝ, ℝ) I γ y (1 : ℝ) ≠ 0 := by
    intro y
    simpa only [γ, CurveMap.X] using hi y t ht
  have h := (DifferentialGeometry.Geometry.Curve.normSq_normalCurvatureDerivative
    (g := g t) (c := γ) hγ hi' x).2.1
  simpa only [γ, CurveMap.normalCurvatureDerivative_eq_curve,
    CurveMap.curvatureVector_eq_curve, CurveMap.ds_eq_curve,
    CurveMap.curvatureSq_eq_curve, DifferentialGeometry.Geometry.Curve.curvatureSq] using h

omit [CompleteSpace E] in
theorem CurveMap.ds_curvatureSq_sq_le_mul_normSq_normalCurvatureDerivative
    (g : ℝ → SmoothRiemannianMetric I M) (c : CurveMap M)
    (J : Set ℝ) (hc : c.SmoothOn (I := I) J)
    (hi : c.ImmersedOn (I := I) J) (x t : ℝ) (ht : t ∈ J) :
    (c.ds g (c.curvatureSq g) x t) ^ 2 ≤
      4 * c.curvatureSq g x t * c.normSq g (c.normalCurvatureDerivative g) x t := by
  let _ := (inferInstance : SigmaCompactSpace M)
  let _ := (inferInstance : T2Space M)
  let γ : ℝ → M := fun y => c.lift y t
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    contMDiffOn_univ.mp (CurveMap.space_slice_contMDiffOn c J hc t ht)
  have hi' : ∀ y, mfderiv 𝓘(ℝ, ℝ) I γ y (1 : ℝ) ≠ 0 := by
    intro y
    simpa only [γ, CurveMap.X] using hi y t ht
  have h := (DifferentialGeometry.Geometry.Curve.normSq_normalCurvatureDerivative
    (g := g t) (c := γ) hγ hi' x).2.2
  simpa only [γ, CurveMap.ds_eq_curve, CurveMap.curvatureSq_eq_curve,
    CurveMap.normalCurvatureDerivative_eq_curve, CurveMap.normSq,
    DifferentialGeometry.Geometry.Curve.curvatureSq] using h

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem CurveMap.ds_regularizedCurvature (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) (J : Set ℝ) (hc : c.SmoothOn (I := I) J)
    (hi : c.ImmersedOn (I := I) J) (ε : ℝ) (hε : 0 < ε) (x t : ℝ) (ht : t ∈ J) :
    c.ds g (c.regularizedCurvature g ε) x t =
      (1 / (2 * c.regularizedCurvature g ε x t)) * c.ds g (c.curvatureSq g) x t := by
  have hu : ContDiff ℝ ∞ (fun y => c.curvatureSq g y t) :=
    c.curvatureSq_contDiff g J hc hi t ht
  have hd : DifferentiableAt ℝ (fun y => c.curvatureSq g y t) x :=
    hu.contDiffAt.differentiableAt (by norm_num)
  have hpos : c.curvatureSq g x t + ε ^ 2 ≠ 0 := by
    have h0 : 0 ≤ c.curvatureSq g x t := c.normSq_nonneg g (c.curvatureVector g) x t
    nlinarith [sq_nonneg ε]
  have hsqrt : HasDerivAt (fun y => Real.sqrt (c.curvatureSq g y t + ε ^ 2))
      (deriv (fun y => c.curvatureSq g y t) x /
        (2 * Real.sqrt (c.curvatureSq g x t + ε ^ 2))) x :=
    (hd.hasDerivAt.add_const (ε ^ 2)).sqrt hpos
  have hderiv : deriv (fun y => c.regularizedCurvature g ε y t) x =
      (1 / (2 * c.regularizedCurvature g ε x t)) *
        deriv (fun y => c.curvatureSq g y t) x := by
    have h1 : (fun y => c.regularizedCurvature g ε y t)
        = fun y => Real.sqrt (c.curvatureSq g y t + ε ^ 2) := rfl
    rw [h1, hsqrt.deriv]
    simp only [CurveMap.regularizedCurvature]
    ring
  simp only [CurveMap.ds]
  rw [hderiv]
  ring

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] hBoundary in
theorem CurveMap.derivWithin_regularizedCurvature (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) (J : Set ℝ) (ε : ℝ) (hε : 0 < ε) (x t : ℝ)
    (huniq : UniqueDiffWithinAt ℝ J t)
    (hu : HasDerivWithinAt (fun r => c.curvatureSq g x r)
      (derivWithin (fun r => c.curvatureSq g x r) J t) J t) :
    derivWithin (fun r => c.regularizedCurvature g ε x r) J t =
      (1 / (2 * c.regularizedCurvature g ε x t)) *
        derivWithin (fun r => c.curvatureSq g x r) J t := by
  have hpos : c.curvatureSq g x t + ε ^ 2 ≠ 0 := by
    have h0 : 0 ≤ c.curvatureSq g x t := c.normSq_nonneg g (c.curvatureVector g) x t
    nlinarith [sq_nonneg ε]
  have h1 : HasDerivWithinAt (fun r => c.curvatureSq g x r + ε ^ 2)
      (derivWithin (fun r => c.curvatureSq g x r) J t) J t :=
    hu.add_const (ε ^ 2)
  have h2 := h1.sqrt hpos
  have hfun : (fun r => c.regularizedCurvature g ε x r) =
      fun r => Real.sqrt (c.curvatureSq g x r + ε ^ 2) := rfl
  rw [hfun, h2.derivWithin huniq]
  simp only [CurveMap.regularizedCurvature]
  ring

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem CurveMap.differentiableAt_ds_curvatureSq (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) (J : Set ℝ) (hc : c.SmoothOn (I := I) J)
    (hi : c.ImmersedOn (I := I) J) (x t : ℝ) (ht : t ∈ J) :
    DifferentiableAt ℝ (fun y => c.ds g (c.curvatureSq g) y t) x := by
  have hu : ContDiff ℝ ∞ (fun y => c.curvatureSq g y t) :=
    c.curvatureSq_contDiff g J hc hi t ht
  have hdu : ContDiff ℝ ∞ (fun y => deriv (fun z => c.curvatureSq g z t) y) := by
    simpa using hu.iterate_deriv 1
  have hs : ContDiff ℝ ∞ (fun y => (c.speed g y t)⁻¹) :=
    (c.speed_contDiff g J hc hi t ht).inv (fun y => ne_of_gt (c.speed_pos g hi y t ht))
  have hmul : ContDiff ℝ ∞ (fun y => (c.speed g y t)⁻¹ *
      deriv (fun z => c.curvatureSq g z t) y) := hs.mul hdu
  have hfun : (fun y => c.ds g (c.curvatureSq g) y t) =
      fun y => (c.speed g y t)⁻¹ * deriv (fun z => c.curvatureSq g z t) y := rfl
  rw [hfun]
  exact hmul.contDiffAt.differentiableAt (by norm_num)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem CurveMap.ds_ds_regularizedCurvature (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) (J : Set ℝ) (hc : c.SmoothOn (I := I) J)
    (hi : c.ImmersedOn (I := I) J) (ε : ℝ) (hε : 0 < ε) (x t : ℝ) (ht : t ∈ J) :
    c.ds g (c.ds g (c.regularizedCurvature g ε)) x t =
      (1 / (2 * c.regularizedCurvature g ε x t)) *
          c.ds g (c.ds g (c.curvatureSq g)) x t -
        (c.ds g (c.curvatureSq g) x t) ^ 2 /
          (4 * c.regularizedCurvature g ε x t ^ 3) := by
  have hdy : DifferentiableAt ℝ (fun y => c.ds g (c.curvatureSq g) y t) x :=
    CurveMap.differentiableAt_ds_curvatureSq g c J hc hi x t ht
  set d : ℝ → ℝ := fun y => c.ds g (c.curvatureSq g) y t with hd
  set f : ℝ → ℝ := fun y => 1 / (2 * c.regularizedCurvature g ε y t) with hfdef
  have hu : ContDiff ℝ ∞ (fun y => c.curvatureSq g y t) :=
    c.curvatureSq_contDiff g J hc hi t ht
  have hdu : DifferentiableAt ℝ (fun y => c.curvatureSq g y t) x :=
    hu.contDiffAt.differentiableAt (by norm_num)
  have hsqpos : 0 < c.curvatureSq g x t + ε ^ 2 := by
    have h0 : 0 ≤ c.curvatureSq g x t := c.normSq_nonneg g (c.curvatureVector g) x t
    nlinarith [sq_nonneg ε]
  have hreg : DifferentiableAt ℝ (fun y => c.regularizedCurvature g ε y t) x := by
    have h1 : HasDerivAt (fun y => Real.sqrt (c.curvatureSq g y t + ε ^ 2))
        (deriv (fun y => c.curvatureSq g y t) x /
          (2 * Real.sqrt (c.curvatureSq g x t + ε ^ 2))) x :=
      (hdu.hasDerivAt.add_const (ε ^ 2)).sqrt (ne_of_gt hsqpos)
    have hfun : (fun y => c.regularizedCurvature g ε y t) =
        fun y => Real.sqrt (c.curvatureSq g y t + ε ^ 2) := rfl
    rw [hfun]
    exact h1.differentiableAt
  have hregne : c.regularizedCurvature g ε x t ≠ 0 := by
    simp only [CurveMap.regularizedCurvature]
    exact ne_of_gt (Real.sqrt_pos.mpr hsqpos)
  have hd' : DifferentiableAt ℝ d x := hdy
  have hsne : c.speed g x t ≠ 0 := ne_of_gt (c.speed_pos g hi x t ht)
  have hu' : deriv (fun y => c.curvatureSq g y t) x =
      c.speed g x t * c.ds g (c.curvatureSq g) x t := by
    have hident : c.ds g (c.curvatureSq g) x t =
        (c.speed g x t)⁻¹ * deriv (fun y => c.curvatureSq g y t) x := rfl
    rw [hident]
    field_simp
  have hreg' : deriv (fun y => c.regularizedCurvature g ε y t) x =
      (1 / (2 * c.regularizedCurvature g ε x t)) *
        (c.speed g x t * c.ds g (c.curvatureSq g) x t) := by
    have h1 : HasDerivAt (fun y => Real.sqrt (c.curvatureSq g y t + ε ^ 2))
        (deriv (fun y => c.curvatureSq g y t) x /
          (2 * Real.sqrt (c.curvatureSq g x t + ε ^ 2))) x :=
      (hdu.hasDerivAt.add_const (ε ^ 2)).sqrt (ne_of_gt hsqpos)
    have hfun : (fun y => c.regularizedCurvature g ε y t) =
        fun y => Real.sqrt (c.curvatureSq g y t + ε ^ 2) := rfl
    rw [hfun, h1.deriv, hu']
    simp only [CurveMap.regularizedCurvature]
    ring
  have hf' : DifferentiableAt ℝ f x := by
    rw [hfdef]
    exact (differentiableAt_const (c := (1 : ℝ))).div
      ((differentiableAt_const (c := (2 : ℝ))).mul hreg)
      (mul_ne_zero two_ne_zero hregne)
  have hfder : deriv f x = -(c.speed g x t * d x) /
      (4 * c.regularizedCurvature g ε x t ^ 3) := by
    rw [hfdef]
    have hfe : (fun y => 1 / (2 * c.regularizedCurvature g ε y t)) =
        fun y => (2 * c.regularizedCurvature g ε y t)⁻¹ := by
      funext y
      rw [one_div]
    rw [hfe, deriv_fun_inv''
      (c := fun y => 2 * c.regularizedCurvature g ε y t)
      ((differentiableAt_const (c := (2 : ℝ))).mul hreg)
      (mul_ne_zero two_ne_zero hregne),
      deriv_const_mul (d := fun y => c.regularizedCurvature g ε y t) (2 : ℝ) hreg, hreg']
    simp only [hd]
    field_simp
    ring
  have hfun : (fun y => c.ds g (c.regularizedCurvature g ε) y t) = f * d := by
    funext y
    simp only [Pi.mul_apply, hfdef, hd]
    exact CurveMap.ds_regularizedCurvature g c J hc hi ε hε y t ht
  have hkey : c.ds g (c.ds g (c.regularizedCurvature g ε)) x t =
      (c.speed g x t)⁻¹ * deriv (fun y => c.ds g (c.regularizedCurvature g ε) y t) x := rfl
  have hder : deriv (fun y => c.ds g (c.regularizedCurvature g ε) y t) x = deriv (f * d) x := by
    rw [hfun]
  have hds2 : c.ds g (c.ds g (c.curvatureSq g)) x t = (c.speed g x t)⁻¹ * deriv d x := by
    rw [hd]
    rfl
  rw [hkey, hder, deriv_mul hf' hd', hds2, hfder]
  have hdval : d x = c.ds g (c.curvatureSq g) x t := by rw [hd]
  have hfval : f x = 1 / (2 * c.regularizedCurvature g ε x t) := by rw [hfdef]
  simp only [hdval, hfval]
  field_simp
  ring

omit [CompleteSpace E] in
theorem CurveMap.derivWithin_curvatureSq_le_regularized
    (g : ℝ → SmoothRiemannianMetric I M) (c : CurveMap M)
    (s u : ℝ) (hsu : s < u) (hc : c.SmoothOn (I := I) (Icc s u))
    (hi : c.ImmersedOn (I := I) (Icc s u)) (ε C : ℝ) (hε : 0 < ε) (hC : 0 ≤ C)
    (x t : ℝ) (ht : t ∈ Icc s u)
    (hu : HasDerivWithinAt (fun r => c.curvatureSq g x r)
      (derivWithin (fun r => c.curvatureSq g x r) (Icc s u) t) (Icc s u) t)
    (hce : derivWithin (fun r => c.curvatureSq g x r) (Icc s u) t ≤
      c.ds g (c.ds g (c.curvatureSq g)) x t -
      2 * c.normSq g (c.normalCurvatureDerivative g) x t +
      2 * c.curvatureSq g x t ^ 2 +
      2 * C * (c.curvatureSq g x t + c.curvature g x t)) :
    derivWithin (fun r => c.regularizedCurvature g ε x r) (Icc s u) t ≤
      c.ds g (c.ds g (c.regularizedCurvature g ε)) x t +
        c.curvatureSq g x t * c.regularizedCurvature g ε x t +
        C * (c.regularizedCurvature g ε x t + 1) := by
  have huniq : UniqueDiffWithinAt ℝ (Icc s u) t := (uniqueDiffOn_Icc hsu) t ht
  have hk2nn : 0 ≤ c.curvatureSq g x t :=
    c.normSq_nonneg g (c.curvatureVector g) x t
  have hN2nn : 0 ≤ c.normSq g (c.normalCurvatureDerivative g) x t :=
    c.normSq_nonneg g (c.normalCurvatureDerivative g) x t
  have hsqpos : 0 < c.curvatureSq g x t + ε ^ 2 := by nlinarith [sq_nonneg ε]
  have hregpos : 0 < c.regularizedCurvature g ε x t := by
    simp only [CurveMap.regularizedCurvature]
    exact Real.sqrt_pos.mpr hsqpos
  have hrsq : c.regularizedCurvature g ε x t ^ 2 = c.curvatureSq g x t + ε ^ 2 :=
    Real.sq_sqrt hsqpos.le
  have hksq : c.curvature g x t ^ 2 = c.curvatureSq g x t := c.curvature_sq g x t
  have hknn : 0 ≤ c.curvature g x t := c.curvature_nonneg g x t
  have hkle : c.curvature g x t ≤ c.regularizedCurvature g ε x t := by
    simp only [CurveMap.regularizedCurvature, CurveMap.curvature]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
  have hchain := CurveMap.derivWithin_regularizedCurvature g c (Icc s u) ε hε x t huniq hu
  have hds2 := CurveMap.ds_ds_regularizedCurvature g c (Icc s u) hc hi ε hε x t ht
  have hcs := CurveMap.ds_curvatureSq_sq_le_mul_normSq_normalCurvatureDerivative
    (g := g) c (Icc s u) hc hi x t ht
  rw [hchain, hds2]
  have hstep : (1 / (2 * c.regularizedCurvature g ε x t)) *
      derivWithin (fun r => c.curvatureSq g x r) (Icc s u) t ≤
      (1 / (2 * c.regularizedCurvature g ε x t)) *
        (c.ds g (c.ds g (c.curvatureSq g)) x t -
          2 * c.normSq g (c.normalCurvatureDerivative g) x t +
          2 * c.curvatureSq g x t ^ 2 +
          2 * C * (c.curvatureSq g x t + c.curvature g x t)) :=
    mul_le_mul_of_nonneg_left hce (by positivity)
  refine hstep.trans ?_
  have hD : 0 ≤ c.regularizedCurvature g ε x t ^ 2 - c.curvatureSq g x t := by
    rw [hrsq]
    nlinarith [sq_nonneg ε]
  have hE : 0 ≤ c.regularizedCurvature g ε x t - c.curvature g x t := by linarith [hkle]
  have hr2 : 0 ≤ c.regularizedCurvature g ε x t ^ 2 := sq_nonneg _
  have hCr2 : 0 ≤ C * c.regularizedCurvature g ε x t ^ 2 := mul_nonneg hC hr2
  have hp1 : 0 ≤ (c.regularizedCurvature g ε x t ^ 2 - c.curvatureSq g x t) *
      c.normSq g (c.normalCurvatureDerivative g) x t := mul_nonneg hD hN2nn
  have hp2 : 0 ≤ (c.regularizedCurvature g ε x t ^ 2 - c.curvatureSq g x t) *
      (c.curvatureSq g x t * c.regularizedCurvature g ε x t ^ 2) :=
    mul_nonneg hD (mul_nonneg hk2nn hr2)
  have hp3 : 0 ≤ (c.regularizedCurvature g ε x t ^ 2 - c.curvatureSq g x t) *
      (C * c.regularizedCurvature g ε x t ^ 2) := mul_nonneg hD hCr2
  have hp4 : 0 ≤ (c.regularizedCurvature g ε x t - c.curvature g x t) *
      (C * c.regularizedCurvature g ε x t ^ 2) := mul_nonneg hE hCr2
  field_simp
  nlinarith [hcs, hp1, hp2, hp3, hp4, hknn, hksq]

end DifferentialGeometry.Geometry.Flow.CurveShortening
