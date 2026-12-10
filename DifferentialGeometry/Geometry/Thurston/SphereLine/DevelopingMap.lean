module

public import DifferentialGeometry.Geometry.Thurston.SphericalProductParallelLine
public import DifferentialGeometry.Geometry.Comparison.BonnetMyers.Compactness
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.RicciScalar
public import DifferentialGeometry.Geometry.Curvature.ModelChange
public import DifferentialGeometry.Geometry.Curvature.ScalarSectional
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
public import DifferentialGeometry.Geometry.Metric.Pullback.Product
public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SimplyConnectedSpaceForm
public import DifferentialGeometry.Geometry.Metric.UniversalCover.ParallelLineSplitting
public import DifferentialGeometry.Topology.Manifold.SmoothTwoSidedCollar
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.LocallyConvex
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.UniformSpace.Pi

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Covering.UniversalCover
open DifferentialGeometry.Geometry.Metric.Product
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Thurston.SphereLine

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CI" => SpatialNeckCylinderModel
local notation "MM2" => DifferentialGeometry.Topology.Morse.MorseModel 2
local notation "MM3" => DifferentialGeometry.Topology.Morse.MorseModel 3

def morseEquivThree : E3 ≃L[ℝ] MM3 := EuclideanSpace.equiv (Fin 3) ℝ

abbrev morseModelThree : ModelWithCorners ℝ MM3 E3 :=
  (𝓡 3).transContinuousLinearEquiv morseEquivThree

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

theorem exists_developing_of_parallelLine (g : SmoothRiemannianMetric (𝓡 3) M)
    (hg : DifferentialGeometry.RiemannianMetricComplete g) (hscal : ∀ x, metricScalarAt g x = 2)
    (S : ContMDiffVectorSubbundle (I := morseModelThree) (F := MM3)
      (V := TangentSpace morseModelThree) (n := (∞ : WithTop ℕ∞)))
    (hS : S.rank = 1)
    (hpar : Connection.IsParallelSubmoduleFamily
      (g.transContinuousLinearEquiv morseEquivThree) S.fiber) :
    ∃ f : SpatialNeckCylinder → M, IsLocalDiffeomorph CI (𝓡 3) ∞ f ∧
      ∀ (x : SpatialNeckCylinder) (v w : TangentSpace CI x),
        g.inner (f x) (mfderiv CI (𝓡 3) f x v) (mfderiv CI (𝓡 3) f x w) =
          sphericalProductModelMetric.inner x v w := by
  let J := morseModelThree
  let gJ := g.transContinuousLinearEquiv morseEquivThree
  let idJ : M ≃ₘ⟮𝓡 3, J⟯ M := ContinuousLinearEquiv.toTransContinuousLinearEquiv (𝓡 3) M
    morseEquivThree
  have hgJ : DifferentialGeometry.RiemannianMetricComplete gJ :=
    DifferentialGeometry.RiemannianMetricComplete.pullbackCross g idJ.symm hg
  let : LocallyPathConnectedSpace E3 := J.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E3 M
  let : DifferentialGeometry.Topology.Covering.SemilocallySimplyConnectedSpace M :=
    DifferentialGeometry.Topology.Covering.manifold_semilocallySimplyConnectedSpace (I := J)
  let : Inhabited M := ⟨Classical.choice (inferInstance : Nonempty M)⟩
  obtain ⟨N, topN, csN, mfdN, t2N, σN, h, hconn, hsc, hcompl, F, -, hiso⟩ :=
    exists_global_product_diffeomorph_of_parallel_line (I := J) (M := M) (m := 2) gJ hgJ S hS
      hpar
  let : TopologicalSpace N := topN
  let : ChartedSpace MM2 N := csN
  let : IsManifold 𝓘(ℝ, MM2) ∞ N := mfdN
  let : T2Space N := t2N
  let : SigmaCompactSpace N := σN
  let : ConnectedSpace N := hconn
  let : SimplyConnectedSpace N := hsc
  have hprod : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (liftedMetric (I := J) gJ) F =
      h.prod (DifferentialGeometry.euclideanMetric (E := ℝ)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro z u v
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.prod_inner]
    have hflat : (DifferentialGeometry.euclideanMetric (E := ℝ)).inner z.2 u.2 v.2 = u.2 * v.2 := by
      change inner ℝ u.2 v.2 = _
      rw [RCLike.inner_apply]
      simp only [conj_trivial]
      ring
    rw [hflat]
    exact hiso z.1 z.2 u.1 v.1 u.2 v.2
  have hdim2 : Module.finrank ℝ MM2 = 2 := by
    simp [DifferentialGeometry.Topology.Morse.MorseModel]
  have hscalN : ∀ y : N, metricScalarAt h y = 2 := by
    intro y
    have h1 := metricScalarAt_productMetric h (DifferentialGeometry.euclideanMetric (E := ℝ)) (y, (0 : ℝ))
    have h2 := metricScalarAt_eq_zero_of_finrank_le_one (DifferentialGeometry.euclideanMetric (E := ℝ))
      (by simp) (0 : ℝ)
    have h3 := DifferentialGeometry.Geometry.Metric.Convergence.Naturality.metricScalar_cross (liftedMetric (I := J) gJ) F
      (y, (0 : ℝ))
    rw [hprod] at h3
    have h4 := metricScalarAt_lifted (I := J) gJ (F (y, 0))
    have h5 := metricScalarAt_transContinuousLinearEquiv g morseEquivThree (proj (F (y, 0)))
    have h6 := hscal (proj (F (y, 0)))
    change metricScalarAt (h.prod (DifferentialGeometry.euclideanMetric (E := ℝ))) (y, (0 : ℝ)) =
      metricScalarAt h y + metricScalarAt (DifferentialGeometry.euclideanMetric (E := ℝ)) (0 : ℝ) at h1
    rw [h2, add_zero] at h1
    exact h1.symm.trans (h3.trans (h4.trans (h5.trans h6)))
  have hsecN : ∀ (x : N) (X Y : TangentSpace 𝓘(ℝ, MM2) x),
      metricRm04StandardAt h x X Y Y X =
        1 * (h.inner x X X * h.inner x Y Y - h.inner x X Y * h.inner x X Y) := by
    intro x X Y
    rw [metricRm04StdAt_eq_scalar_div_two_of_finrank_eq_two h hdim2 x X Y Y X, hscalN,
      h.symm x Y X]
    ring
  have hRic : Comparison.BonnetMyers.RicciBoundedBelow h
      (((Module.finrank ℝ MM2 : ℝ) - 1) * 1) := by
    intro x v
    rw [ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two h hdim2, hscalN, hdim2]
    norm_num
  let : NeZero (Module.finrank ℝ MM2) := ⟨by rw [hdim2]; norm_num⟩
  let : CompactSpace N := Comparison.BonnetMyers.bonnet_myers_compactSpace_of_complete_metric h
    hcompl (by rw [hdim2]) one_pos hRic
  obtain ⟨Φ, hΦ⟩ := exists_isometry_round_sphere_of_constant_positive_sectional_curvature
    (I := 𝓘(ℝ, MM2)) (M := N) (n := 2) (by norm_num) hdim2 h 1 one_pos hsecN
  let Φ' : N ≃ₘ⟮𝓘(ℝ, MM2), 𝓡 2⟯ SpatialNeckSphere := Φ
  have hΦ' : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (roundMetric (E := E3) (n := 2)) Φ' = h := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
    have hx := hΦ x v w
    rw [one_mul] at hx
    exact hx
  have hround : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h Φ'.symm = roundMetric (E := E3) (n := 2) :=
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_symm_eq_iff.mp hΦ'
  let A : SpatialNeckCylinder ≃ₘ⟮CI, 𝓘(ℝ, MM2).prod 𝓘(ℝ, ℝ)⟯ (N × ℝ) :=
    Φ'.symm.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  let Ψ := A.trans F
  have hΨ : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (liftedMetric (I := J) gJ) Ψ =
      sphericalProductModelMetric := by
    rw [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans, hprod, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_prodCongr,
      hround, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_refl, sphericalProductModelMetric_eq_prod]
  let f : SpatialNeckCylinder → M := fun x => proj (Ψ x)
  have hf0 : IsLocalDiffeomorph CI J ∞ f :=
    isLocalDiffeomorph_comp (proj_localDiffeo (I := J)) Ψ.isLocalDiffeomorph
  have hf : IsLocalDiffeomorph CI (𝓡 3) ∞ f := by
    have hf' := isLocalDiffeomorph_comp idJ.symm.isLocalDiffeomorph hf0
    exact hf'
  refine ⟨f, hf, fun x v w => ?_⟩
  have hcomp : mfderiv CI (𝓡 3) f x =
      (mfderiv J (𝓡 3) (id : M → M) (f x)).comp (mfderiv CI J f x) :=
    mfderiv_comp x (idJ.symm.mdifferentiable (by simp) (f x)) ((hf0 x).mdifferentiableAt (by simp))
  have hcompΨ : mfderiv CI J f x =
      (mfderiv J J (proj : DifferentialGeometry.Topology.Covering.UniversalCover M → M) (Ψ x)).comp
        (mfderiv CI J Ψ x) :=
    mfderiv_comp x (proj_hasMFDerivAt_id (I := J) (Ψ x)).mdifferentiableAt
      (Ψ.mdifferentiable (by simp) x)
  rw [(proj_hasMFDerivAt_id (I := J) (Ψ x)).mfderiv] at hcompΨ
  rw [hcomp, DifferentialGeometry.Manifold.mfderiv_id_transContinuousLinearEquiv]
  have hJ := SmoothRiemannianMetric.transContinuousLinearEquiv_inner g morseEquivThree (f x)
    (mfderiv CI J f x v) (mfderiv CI J f x w)
  change g.inner (f x) (morseEquivThree.symm (mfderiv CI J f x v))
    (morseEquivThree.symm (mfderiv CI J f x w)) = _
  rw [← hJ, hcompΨ, ← hΨ, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
  rfl

end DifferentialGeometry.Geometry.Thurston.SphereLine
