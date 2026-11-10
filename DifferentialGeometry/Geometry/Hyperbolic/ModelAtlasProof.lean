module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
public import DifferentialGeometry.Geometry.Curvature.Metric.SectionalIdentity
public import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalRestriction
public import DifferentialGeometry.Geometry.Exponential.HyperbolicComparisonFirstJet
public import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.ModelAtlas
public import DifferentialGeometry.Geometry.Hyperbolic.Rigidity
public import DifferentialGeometry.Geometry.Thurston.ConstantCurvatureAtlas
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.ENNReal.Operations
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Separation.CompletelyRegular
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

set_option autoImplicit false

attribute [local instance] DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivative

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Hyperbolic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
private theorem riemannOp_eq_of_metric_eqOn_of_sectionalCurvature_eq
    (g g' : SmoothRiemannianMetric I M) {W : Set M} (hW : IsOpen W)
    (heq : ∀ q ∈ W, g'.inner q = g.inner q) (κ : ℝ)
    (hsec : ∀ q ∈ W, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → Riemannian.sectionalCurvature g q v w = κ)
    {q : M} (hq : q ∈ W) (X Y Z : TangentSpace I q) :
    Curvature.riemannOp (Connection.leviCivitaConnection g') q X Y Z =
      κ • (g'.inner q Y Z • X - g'.inner q X Z • Y) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let _ : IsManifold I 2 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let _ : IsManifold I 3 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  apply Curvature.riemannOp_of_rm g' q κ _ X Y Z
  apply Curvature.metricRm_of_sec g' q κ
  intro v w
  rw [DifferentialGeometry.metricRm04StandardAt_congr_metric g g' hW heq hq,
    heq q hq]
  exact Curvature.metricRm04StandardAt_eq_of_sectionalCurvature_eq g κ q (hsec q hq) v w

end DifferentialGeometry.Geometry.Hyperbolic
end

noncomputable section

open scoped Manifold ContDiff Bundle Topology

namespace DifferentialGeometry.Geometry.Hyperbolic

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓘(ℝ, E₃)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M]
  [IsManifold I₃ ∞ M] [T2Space M] [SigmaCompactSpace M]

private theorem model_chart_injective_of_inner_preservation
    (A : E₃ →L[ℝ] E₃) (B C : E₃ →L[ℝ] E₃ →L[ℝ] ℝ)
    (hB : ∀ v : E₃, v ≠ 0 → 0 < B v v)
    (hA : ∀ v : E₃, C (A v) (A v) = B v v) : Function.Injective A := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hz : B v v = 0 := by
    rw [← hA v, hv]
    exact congrArg (fun L : E₃ →L[ℝ] ℝ => L 0) (map_zero C)
  by_contra hne
  exact (ne_of_gt (hB v hne)) hz

private theorem model_chart_isInvertible_of_inner_preservation
    (A : E₃ →L[ℝ] E₃) (B C : E₃ →L[ℝ] E₃ →L[ℝ] ℝ)
    (hB : ∀ v : E₃, v ≠ 0 → 0 < B v v)
    (hA : ∀ v : E₃, C (A v) (A v) = B v v) : A.IsInvertible := by
  have hinj := model_chart_injective_of_inner_preservation A B C hB hA
  have hsurj := LinearMap.surjective_of_injective hinj
  let D : E₃ ≃L[ℝ] E₃ := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  exact ⟨D, rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem model_chart_of_complete_curvature_neg_one_on
    (g : SmoothRiemannianMetric I₃ M) (hg : RiemannianMetricComplete g)
    {W : Set M} (hW : IsOpen W) (p : M) (hp : p ∈ W)
    (hR : ∀ q ∈ W, ∀ X Y Z : TangentSpace I₃ q,
      Curvature.riemannOp (Connection.leviCivitaConnection g) q X Y Z =
        (-1 : ℝ) • (g.inner q Y Z • X - g.inner q X Z • Y)) :
    ∃ Φ : PartialDiffeomorph I₃ I₃ (Hyperboloid E₃) M ∞,
      p ∈ Φ.target ∧ (∀ y ∈ Φ.source, Φ y ∈ W) ∧
      ∀ y ∈ Φ.source, ∀ v w : TangentSpace I₃ y,
        g.inner (Φ y) (mfderiv I₃ I₃ Φ y v) (mfderiv I₃ I₃ Φ y w) =
          Hyperboloid.riemannianMetric.inner y v w := by
  exact exists_local_isometry_to_hyperboloid_of_curvature_neg_one g hg hW p hp hR

end DifferentialGeometry.Geometry.Hyperbolic
end

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Hyperbolic

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓘(ℝ, E₃)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M]
  [IsManifold I₃ ∞ M] [T2Space M] [SigmaCompactSpace M]

private theorem modelAtlas_of_curvature_neg_one_sigmaCompact
    (g : SmoothRiemannianMetric I₃ M)
    (hsec : ∀ q (v w : TangentSpace I₃ q), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature g q v w = -1) :
    DifferentialGeometry.Geometry.ModelAtlas g (Hyperboloid.riemannianMetric (E := E₃)) := by
  intro p
  obtain ⟨g', W, hg', hW, hpW, heq, _⟩ :=
    exists_riemannianMetricComplete_eqOn_of_isCompact g (isCompact_singleton (x := p))
  have hR (q : M) (hq : q ∈ W) (X Y Z : TangentSpace I₃ q) :
      Curvature.riemannOp (Connection.leviCivitaConnection g') q X Y Z =
        (-1 : ℝ) • (g'.inner q Y Z • X - g'.inner q X Z • Y) :=
    riemannOp_eq_of_metric_eqOn_of_sectionalCurvature_eq g g' hW heq (-1)
      (fun z _ => hsec z) hq X Y Z
  obtain ⟨Φ, hpΦ, hΦW, hΦ⟩ := model_chart_of_complete_curvature_neg_one_on
    g' hg' hW p (hpW (Set.mem_singleton p)) hR
  refine ⟨Φ, hpΦ, ?_⟩
  intro y hy v w
  have h := hΦ y hy v w
  rw [heq _ (hΦW y hy)] at h
  exact h

private theorem has_hyperbolic_atlas_of_curvature_neg_one_sigmaCompact
    (g : SmoothRiemannianMetric I₃ M)
    (hsec : ∀ q (v w : TangentSpace I₃ q), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature g q v w = -1) :
    DifferentialGeometry.Geometry.HasThurstonAtlas g .hyperbolic := by
  intro x
  obtain ⟨φ, hx, hφ⟩ := modelAtlas_of_curvature_neg_one_sigmaCompact g hsec x
  obtain ⟨e, he, hmetric⟩ := Hyperboloid.hasThurstonAtlas_riemannianMetric (φ.symm x)
  refine ⟨e.trans φ, ⟨hx, he⟩, ?_⟩
  intro p hp v w
  have hed := e.mdifferentiableAt (by decide) hp.1
  have hep : e p ∈ φ.source := hp.2
  have hφd : MDifferentiableAt I₃ I₃ φ (e p) := φ.mdifferentiableAt (by decide) hep
  change g.inner (φ (e p))
    (mfderiv I₃ I₃ (φ ∘ e) p v) (mfderiv I₃ I₃ (φ ∘ e) p w) =
    DifferentialGeometry.Geometry.coordinateInner .hyperbolic p
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p v) (NormedSpace.fromTangentSpace (𝕜 := ℝ) p w)
  rw [mfderiv_comp_apply p hφd hed, mfderiv_comp_apply p hφd hed,
    hφ (e p) hep]
  exact hmetric p hp.1 v w

end DifferentialGeometry.Geometry.Hyperbolic
end

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Hyperbolic

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓘(ℝ, E₃)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold I₃ ∞ M]

theorem has_hyperbolic_atlas_of_curvature_neg_one
    (g : SmoothRiemannianMetric I₃ M)
    (hcurvature : hasConstantSectionalCurvature g (-1)) :
    DifferentialGeometry.Geometry.HasThurstonAtlas g .hyperbolic := by
  exact DifferentialGeometry.Geometry.hasThurstonAtlas_hyperbolic_of_curvature_neg_one g
    (fun p v w hvw => hcurvature p v w hvw)

end DifferentialGeometry.Geometry.Hyperbolic
end

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Hyperbolic

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓘(ℝ, E₃)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold I₃ ∞ M]

theorem has_hyperbolic_atlas_scaleMetric
    (g : SmoothRiemannianMetric I₃ M) (κ : ℝ) (hκ : κ < 0)
    (hcurvature : hasConstantSectionalCurvature g κ) :
    DifferentialGeometry.Geometry.HasThurstonAtlas (scaleMetric (-κ) (neg_pos.mpr hκ) g) .hyperbolic := by
  apply has_hyperbolic_atlas_of_curvature_neg_one
  intro p v w hvw
  let U : TopologicalSpace.Opens M := ⟨(chartAt E₃ p).source, (chartAt E₃ p).open_source⟩
  let pU : U := ⟨p, mem_chart_source E₃ p⟩
  let A : U ≃ₜ (chartAt E₃ p).target := (chartAt E₃ p).toHomeomorphSourceTarget
  let _ : T2Space U := A.symm.t2Space
  let vU : TangentSpace I₃ pU := v
  let wU : TangentSpace I₃ pU := w
  have hmetric : (scaleMetric (-κ) (neg_pos.mpr hκ) g).restrictOpen U =
      scaleMetric (-κ) (neg_pos.mpr hκ) (g.restrictOpen U) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x a b
    rfl
  calc
    Riemannian.sectionalCurvature (scaleMetric (-κ) (neg_pos.mpr hκ) g) p v w =
        Riemannian.sectionalCurvature
          ((scaleMetric (-κ) (neg_pos.mpr hκ) g).restrictOpen U) pU vU wU :=
      (Riemannian.sectionalCurvature_restrictOpen
        (scaleMetric (-κ) (neg_pos.mpr hκ) g) U pU vU wU).symm
    _ = Riemannian.sectionalCurvature
        (scaleMetric (-κ) (neg_pos.mpr hκ) (g.restrictOpen U)) pU vU wU :=
      congrArg (fun metric : SmoothRiemannianMetric I₃ U =>
        Riemannian.sectionalCurvature metric pU vU wU) hmetric
    _ = (-κ)⁻¹ * Riemannian.sectionalCurvature (g.restrictOpen U) pU vU wU :=
      Riemannian.sectionalCurvature_scaleMetric (-κ) (neg_pos.mpr hκ)
        (g.restrictOpen U) pU vU wU
    _ = (-κ)⁻¹ * Riemannian.sectionalCurvature g p v w :=
      congrArg (fun a : ℝ => (-κ)⁻¹ * a)
        (Riemannian.sectionalCurvature_restrictOpen g U pU vU wU)
    _ = -1 := by
      rw [hcurvature p v w hvw]
      field_simp [ne_of_lt hκ]

end DifferentialGeometry.Geometry.Hyperbolic
end

set_option autoImplicit false
noncomputable section

open DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Hyperbolic

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M]

def hyperbolicGeometricStructure_HGI2
    (g : SmoothRiemannianMetric (𝓡 3) M)
    (hcurvature : hasConstantSectionalCurvature g (-(1 / 4 : ℝ)))
    (hcomplete : RiemannianMetricComplete g)
    (hvolume : Integral.Measure.riemannianVolumeMeasure (𝓡 3) M g Set.univ < ⊤) :
    DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) M where
  model := .hyperbolic
  metric := scaleMetric (1 / 4 : ℝ) (by norm_num) g
  complete := hcomplete.scaleMetric _ (by norm_num)
  atlas := by
    apply DifferentialGeometry.Geometry.hasThurstonAtlas_hyperbolic_of_hasConstantSectionalCurvature
    · exact hcomplete.scaleMetric _ (by norm_num)
    · intro p v w hvw
      rw [Geometry.Riemannian.sectionalCurvature_scaleMetric, hcurvature p v w hvw]
      norm_num
  hyperbolic_finite_volume := by
    intro _
    rw [Integral.Measure.volume_scale_apply]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hvolume

@[simp] theorem hyperbolicGeometricStructure_HGI2_model
    (g : SmoothRiemannianMetric (𝓡 3) M)
    (hcurvature : hasConstantSectionalCurvature g (-(1 / 4 : ℝ)))
    (hcomplete : RiemannianMetricComplete g)
    (hvolume : Integral.Measure.riemannianVolumeMeasure (𝓡 3) M g Set.univ < ⊤) :
    (hyperbolicGeometricStructure_HGI2 g hcurvature hcomplete hvolume).model = .hyperbolic := rfl

end DifferentialGeometry.Geometry.Hyperbolic

end

namespace DifferentialGeometry.Geometry.Hyperbolic

universe u

open scoped _root_.Manifold _root_.ContDiff

end DifferentialGeometry.Geometry.Hyperbolic
