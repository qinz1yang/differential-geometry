module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspBoundaryInverse
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspFinitePatch
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspMetricEquivalence
public import DifferentialGeometry.Analysis.LinearAlgebra.Rank
public import DifferentialGeometry.Analysis.Calculus.Taylor.JetProd
public import DifferentialGeometry.Geometry.Metric.Pullback.ChartJet
public import DifferentialGeometry.Geometry.Collapse.CuspNaturality
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Lowered
public import DifferentialGeometry.Topology.UniformSpace.Periodic
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspHeightHessian
public import DifferentialGeometry.Geometry.Curvature.Bounds.SectionalOperatorBound
public import DifferentialGeometry.Geometry.Curvature.FiniteJetTransferInterior
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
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
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter TopologicalSpace Function
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem cusp_metricRm04StandardAt_near_model_boundary (C : ℝ) (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) (K : ℕ) (δ : ℝ) (X : Set W.Carrier)
    (hK : 2 ≤ K) (e : CuspEmbedding W g K δ X)
    (hint : ∀ p : CuspHalfSpace, p ∈ cuspDomain → 0 < p.2.val 0 →
      ∀ v w : TangentSpace halfCollarModel p,
        |metricRm04StandardAt g (e.toFun p) (mfderiv halfCollarModel W.model e.toFun p v)
            (mfderiv halfCollarModel W.model e.toFun p w)
            (mfderiv halfCollarModel W.model e.toFun p w)
            (mfderiv halfCollarModel W.model e.toFun p v) +
          (1 / 4 : ℝ) * (e.cusp.metric.inner p v v * e.cusp.metric.inner p w w -
            (e.cusp.metric.inner p v w) ^ 2)| ≤
        C * δ * e.cusp.metric.inner p v v * e.cusp.metric.inner p w w)
    (p : CuspHalfSpace) (hp : p ∈ cuspDomain) (v w : TangentSpace halfCollarModel p) :
    |metricRm04StandardAt g (e.toFun p) (mfderiv halfCollarModel W.model e.toFun p v)
        (mfderiv halfCollarModel W.model e.toFun p w)
        (mfderiv halfCollarModel W.model e.toFun p w)
        (mfderiv halfCollarModel W.model e.toFun p v) +
      (1 / 4 : ℝ) * (e.cusp.metric.inner p v v * e.cusp.metric.inner p w w -
        (e.cusp.metric.inner p v w) ^ 2)| ≤
    C * δ * e.cusp.metric.inner p v v * e.cusp.metric.inner p w w := by
  let U : Opens CuspHalfSpace := ⟨cuspDomain, isOpen_cuspDomain⟩
  let : T2Space (EuclideanHalfSpace 1) := by
    unfold EuclideanHalfSpace
    infer_instance
  let : T2Space U := inferInstance
  let p₀ : U := ⟨p, hp⟩
  let f : U → W.Carrier := fun q => e.toFun q.val
  have hf : ContMDiff halfCollarModel W.model (K + 1) f := by
    intro q
    rw [contMDiffAt_subtype_iff]
    exact e.contMDiffOn.contMDiffAt (isOpen_cuspDomain.mem_nhds q.property)
  obtain ⟨V, hV⟩ := ContMDiffSection.exists_eq_at (I := halfCollarModel)
    (F := (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
      EuclideanSpace ℝ (Fin 1)) (V := (TangentSpace halfCollarModel : U → Type _))
    (n := (⊤ : ℕ∞)) p₀ v
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := halfCollarModel)
    (F := (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
      EuclideanSpace ℝ (Fin 1)) (V := (TangentSpace halfCollarModel : U → Type _))
    (n := (⊤ : ℕ∞)) p₀ w
  let v' := fun q : U => mfderiv halfCollarModel W.model f q (V q)
  let w' := fun q : U => mfderiv halfCollarModel W.model f q (Y q)
  have hT := hf.continuous_tangentMap (by
    exact_mod_cast Nat.le_succ_of_le ((by norm_num : 1 ≤ 2).trans hK))
  have hv' : Continuous (fun q : U => (⟨f q, v' q⟩ : TangentBundle W.model W.Carrier)) :=
    hT.comp V.contMDiff.continuous
  have hw' : Continuous (fun q : U => (⟨f q, w' q⟩ : TangentBundle W.model W.Carrier)) :=
    hT.comp Y.contMDiff.continuous
  have hR := continuous_sectional_contraction g f hf.continuous v' w' hv' hw'
  let G := e.cusp.metric.restrictOpen U
  have hVV := TangentBundle.continuous_g_inner_of_smooth_sections G V V
  have hYY := TangentBundle.continuous_g_inner_of_smooth_sections G Y Y
  have hVY := TangentBundle.continuous_g_inner_of_smooth_sections G V Y
  let S : Set U := {q | |metricRm04StandardAt g (f q) (v' q) (w' q) (w' q) (v' q) +
      (1 / 4 : ℝ) * (G.inner q (V q) (V q) * G.inner q (Y q) (Y q) -
        (G.inner q (V q) (Y q)) ^ 2)| ≤
      C * δ * G.inner q (V q) (V q) * G.inner q (Y q) (Y q)}
  have hS : IsClosed S := isClosed_le
    ((hR.add (continuous_const.mul ((hVV.mul hYY).sub (hVY.pow 2)))).abs)
    (((continuous_const.mul hVV).mul hYY))
  have hsub : halfCollarModel.interior U ⊆ S := by
    intro q hq
    have hq' : halfCollarModel.IsInteriorPoint (q : CuspHalfSpace) :=
      halfCollarModel.isInteriorPoint_iff_isInteriorPoint_val.mp hq
    change (q : CuspHalfSpace) ∈ halfCollarModel.interior CuspHalfSpace at hq'
    rw [ModelWithCorners.interior_prod] at hq'
    have hz := hq'.2
    change extChartAt (𝓡∂ 1) q.val.2 q.val.2 ∈ interior (range (𝓡∂ 1)) at hz
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at hz
    have h := hint q.val q.property (by simpa using hz) (V q) (Y q)
    have hderiv := mfderiv_restrict_open (I := halfCollarModel) (J := W.model) e.toFun U q
    change mfderiv halfCollarModel W.model f q = _ at hderiv
    simp only [S, Set.mem_ofPred_eq, v', w', G]
    rw [hderiv]
    exact h
  have hpS : p₀ ∈ S := by
    have heq := (ModelWithCorners.dense_interior halfCollarModel (M := U)).closure_eq
    exact closure_minimal hsub hS (by rw [heq]; exact Set.mem_univ p₀)
  have hderiv := mfderiv_restrict_open (I := halfCollarModel) (J := W.model) e.toFun U p₀
  change mfderiv halfCollarModel W.model f p₀ = _ at hderiv
  simp only [S, Set.mem_ofPred_eq, v', w', G] at hpS
  rw [hderiv, hV, hY] at hpS
  exact hpS

local notation "Ec" => (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)

private theorem cuspCurv_finrank : (Module.finrank ℝ Ec : ℝ) = 3 := by
  simp [Module.finrank_prod]

private theorem cuspCurv_point_congr {W : CompactCarrier.{u}}
    (g : SmoothRiemannianMetric W.model W.Carrier) {y y' : W.Carrier} (h : y = y')
    (a b : EuclideanSpace ℝ (Fin 3)) :
    metricRm04StandardAt g y a b b a = metricRm04StandardAt g y' a b b a := by
  subst h
  rfl

private theorem cuspCurv_hmodel (Hc : HyperbolicCusp) (P : Opens CuspHalfSpace) [T2Space P]
    [BoundarylessManifold halfCollarModel P] (x : P) (u v w : TangentSpace halfCollarModel x) :
    let r := riemannOp (leviCivitaConnection (Hc.metric.restrictOpen P)) x u v w
    Real.sqrt ((Hc.metric.restrictOpen P).inner x r r) ≤
      (81 / 2 : ℝ) * Real.sqrt ((Hc.metric.restrictOpen P).inner x u u) *
        Real.sqrt ((Hc.metric.restrictOpen P).inner x v v) *
        Real.sqrt ((Hc.metric.restrictOpen P).inner x w w) := by
  let : T2Space (EuclideanHalfSpace 1) := by
    unfold EuclideanHalfSpace
    infer_instance
  let : IsManifold halfCollarModel ∞ CuspHalfSpace := inferInstance
  let : IsManifold halfCollarModel 1 CuspHalfSpace := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold halfCollarModel 2 CuspHalfSpace := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold halfCollarModel ∞ P := inferInstance
  let : IsManifold halfCollarModel 1 P := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold halfCollarModel 2 P := IsManifold.of_le (n := ∞) (by decide)
  let : ∀ b : P, TopologicalSpace (TangentSpace halfCollarModel b) := fun _ => inferInstance
  let : ∀ b : P, Module ℝ (TangentSpace halfCollarModel b) := fun _ => inferInstance
  have hk : ∀ a b : TangentSpace halfCollarModel x,
      |metricRm04StandardAt (Hc.metric.restrictOpen P) x a b b a| ≤
        (1 / 4 : ℝ) * (Hc.metric.restrictOpen P).inner x a a *
          (Hc.metric.restrictOpen P).inner x b b := by
    intro a b
    rw [metricRm04StandardAt_restrictOpen]
    simp only [DifferentialGeometry.mfderiv_subtype_val_apply]
    have hc := cusp_constant_sectional_curvature Hc (x : CuspHalfSpace) a b
    have hinner (a' b' : TangentSpace halfCollarModel x) :
        (Hc.metric.restrictOpen P).inner x a' b' = Hc.metric.inner x a' b' := rfl
    have haa := hinner a a
    have hbb := hinner b b
    have hcs := DifferentialGeometry.SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq Hc.metric (x : CuspHalfSpace) a b
    have hsq := sq_nonneg (Hc.metric.inner (x : CuspHalfSpace) a b)
    rw [abs_le, haa, hbb]
    constructor <;> linarith
  have h := sqrt_inner_riemannOp_le_of_abs_sectional_le (Hc.metric.restrictOpen P) x
    (by norm_num : (0 : ℝ) ≤ 1 / 4) hk u v w
  have hc : (Module.finrank ℝ Ec : ℝ) ^ 2 * (18 * (1 / 4)) = 81 / 2 := by
    rw [cuspCurv_finrank]
    norm_num
  rw [← hc]
  exact h

theorem CuspEmbedding.abs_metricRm04StandardAt_add_quarter_le_of_height_pos
    {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    {X : Set W.Carrier} (e : CuspEmbedding W g K δ X) (hK : 2 ≤ K) (hδ : δ ≤ 1 / 2)
    {p : CuspHalfSpace} (hp : p ∈ cuspDomain) (hz : 0 < p.2.val 0)
    (v w : TangentSpace halfCollarModel p) :
    |metricRm04StandardAt g (e.toFun p) (mfderiv halfCollarModel W.model e.toFun p v)
        (mfderiv halfCollarModel W.model e.toFun p w)
        (mfderiv halfCollarModel W.model e.toFun p w)
        (mfderiv halfCollarModel W.model e.toFun p v) +
      (1 / 4 : ℝ) * (e.cusp.metric.inner p v v * e.cusp.metric.inner p w w -
        (e.cusp.metric.inner p v w) ^ 2)| ≤
    (360 + 81 / 2 : ℝ) * δ * e.cusp.metric.inner p v v * e.cusp.metric.inner p w w := by
  obtain ⟨P, f, hpP, hPint, hloc, hfp, hmf, hTe, hTf, h0, h1, h2⟩ :=
    e.exists_taylorPatch hK hp hz
  let : T2Space (EuclideanHalfSpace 1) := by
    unfold EuclideanHalfSpace
    infer_instance
  let : T2Space P := inferInstance
  let : BoundarylessManifold halfCollarModel P :=
    ⟨fun x => halfCollarModel.isInteriorPoint_iff_isInteriorPoint_val.mpr (hPint x.property)⟩
  let : IsManifold W.model 1 W.Carrier := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold W.model 2 W.Carrier := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold W.model 3 W.Carrier := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold halfCollarModel ∞ CuspHalfSpace := inferInstance
  let : IsManifold halfCollarModel 1 CuspHalfSpace := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold halfCollarModel 2 CuspHalfSpace := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold halfCollarModel ∞ P := inferInstance
  let : IsManifold halfCollarModel 1 P := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold halfCollarModel 2 P := IsManifold.of_le (n := ∞) (by decide)
  let : ∀ b : P, TopologicalSpace (TangentSpace halfCollarModel b) := fun _ => inferInstance
  let : ∀ b : P, Module ℝ (TangentSpace halfCollarModel b) := fun _ => inferInstance
  have hlocP : IsLocalDiffeomorph halfCollarModel W.model ∞ (fun x : P => f x) :=
    isLocalDiffeomorph_restrict_open P hloc
  let g' := localPullMetric g (fun x : P => f x) hlocP
  let x : P := ⟨p, hpP⟩
  have hpI : halfCollarModel.IsInteriorPoint (x : CuspHalfSpace) :=
    cusp_isInteriorPoint_of_height_pos hz
  have hg' : ∀ z : P, finiteMetricDifference g' (e.cusp.metric.restrictOpen P) z =
      Tensor0SSpace.ofModel (I := halfCollarModel) (x := z)
        (Tensor0SSpace.toModel (cuspMetricError g e.cusp f (z : CuspHalfSpace))) := by
    intro z
    ext m
    rw [finiteMetricDifference_apply, localPullMetric_inner, mfderiv_restrict_open]
    rfl
  have hsmall : ∀ k : ℕ, k ≤ 2 → DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SFiberNorm e.cusp.metric (x : CuspHalfSpace) (2 + k)
      (iteratedMetricCovariantDerivative e.cusp.metric 2 (cuspMetricError g e.cusp e.toFun) k
        (x : CuspHalfSpace)) ≤ δ :=
    fun k hk => e.metric_error k (hk.trans hK) p hp
  have hT := abs_metricRm04_sub_le_of_chart_jet_replacement_interior e.cusp.metric P g'
    (cuspMetricError g e.cusp e.toFun) (cuspMetricError g e.cusp f) x hδ hsmall hpI hTe hTf
    h0 h1 h2 hg' (cuspCurv_hmodel e.cusp P x) v w
  have hnat : metricRm04StandardAt g' x v w w v =
      metricRm04StandardAt g (e.toFun p) (mfderiv halfCollarModel W.model e.toFun p v)
        (mfderiv halfCollarModel W.model e.toFun p w)
        (mfderiv halfCollarModel W.model e.toFun p w)
        (mfderiv halfCollarModel W.model e.toFun p v) := by
    refine (metricRm04StandardAt_localPullMetric g (fun x : P => f x) hlocP x v w w v).trans ?_
    have hd : mfderiv halfCollarModel W.model (fun y : P => f y) x =
        mfderiv halfCollarModel W.model e.toFun p :=
      (mfderiv_restrict_open f P x).trans hmf
    rw [hd]
    exact cuspCurv_point_congr g hfp _ _
  rw [hnat, cusp_constant_sectional_curvature] at hT
  rw [← neg_neg ((1 / 4 : ℝ) * (e.cusp.metric.inner p v v * e.cusp.metric.inner p w w -
      (e.cusp.metric.inner p v w) ^ 2)), ← neg_mul, ← sub_eq_add_neg]
  refine hT.trans (le_of_eq ?_)
  ring

theorem CuspEmbedding.abs_metricRm04StandardAt_add_quarter_le
    {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    {X : Set W.Carrier} (e : CuspEmbedding W g K δ X) (hK : 2 ≤ K) (hδ : δ ≤ 1 / 2)
    {p : CuspHalfSpace} (hp : p ∈ cuspDomain) (v w : TangentSpace halfCollarModel p) :
    |metricRm04StandardAt g (e.toFun p) (mfderiv halfCollarModel W.model e.toFun p v)
        (mfderiv halfCollarModel W.model e.toFun p w)
        (mfderiv halfCollarModel W.model e.toFun p w)
        (mfderiv halfCollarModel W.model e.toFun p v) +
      (1 / 4 : ℝ) * (e.cusp.metric.inner p v v * e.cusp.metric.inner p w w -
        (e.cusp.metric.inner p v w) ^ 2)| ≤
    (360 + 81 / 2 : ℝ) * δ * e.cusp.metric.inner p v v * e.cusp.metric.inner p w w := by
  let : IsManifold W.model 1 W.Carrier := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold W.model 2 W.Carrier := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold halfCollarModel ∞ CuspHalfSpace := inferInstance
  let : IsManifold halfCollarModel 1 CuspHalfSpace := IsManifold.of_le (n := ∞) (by decide)
  let : ∀ b : CuspHalfSpace, TopologicalSpace (TangentSpace halfCollarModel b) :=
    fun _ => inferInstance
  let : ∀ b : CuspHalfSpace, Module ℝ (TangentSpace halfCollarModel b) := fun _ => inferInstance
  exact cusp_metricRm04StandardAt_near_model_boundary (360 + 81 / 2) W g K δ X hK e
    (fun _ hq hz => e.abs_metricRm04StandardAt_add_quarter_le_of_height_pos hK hδ hq hz) p hp v w

theorem cusp_metricRm04StandardAt_near_model :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)
      (K : ℕ) (δ : ℝ) (X : Set W.Carrier), 2 ≤ K → δ ≤ 1 / 2 →
      ∀ (e : CuspEmbedding W g K δ X) (p : CuspHalfSpace), p ∈ cuspDomain → 0 < p.2.val 0 →
      ∀ v w : TangentSpace halfCollarModel p,
        |metricRm04StandardAt g (e.toFun p) (mfderiv halfCollarModel W.model e.toFun p v)
            (mfderiv halfCollarModel W.model e.toFun p w)
            (mfderiv halfCollarModel W.model e.toFun p w)
            (mfderiv halfCollarModel W.model e.toFun p v) +
          (1 / 4 : ℝ) * (e.cusp.metric.inner p v v * e.cusp.metric.inner p w w -
            (e.cusp.metric.inner p v w) ^ 2)| ≤
        C * δ * e.cusp.metric.inner p v v * e.cusp.metric.inner p w w := by
  refine ⟨360 + 81 / 2, by norm_num, ?_⟩
  intro W g K δ X hK hδ e _ hp hz v w
  let : IsManifold W.model 1 W.Carrier := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold W.model 2 W.Carrier := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold halfCollarModel ∞ CuspHalfSpace := inferInstance
  let : IsManifold halfCollarModel 1 CuspHalfSpace := IsManifold.of_le (n := ∞) (by decide)
  let : ∀ b : CuspHalfSpace, TopologicalSpace (TangentSpace halfCollarModel b) :=
    fun _ => inferInstance
  let : ∀ b : CuspHalfSpace, Module ℝ (TangentSpace halfCollarModel b) := fun _ => inferInstance
  exact e.abs_metricRm04StandardAt_add_quarter_le_of_height_pos hK hδ hp hz v w

private theorem cuspCurv_lower_alg {α β x y z R δ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 6408) (hx : (1 - δ) * α ≤ x) (hy : (1 - δ) * β ≤ y)
    (hz : z ^ 2 ≤ δ ^ 2 * (α * β))
    (hR : -(1 / 4 : ℝ) * (α * β) - (360 + 81 / 2) * δ * (α * β) ≤ R) :
    -(1 / 2 : ℝ) * (x * y - z ^ 2) ≤ R := by
  have hP : 0 ≤ α * β := mul_nonneg hα hβ
  have h1 : 0 ≤ (1 - δ) * α := mul_nonneg (by linarith only [hδ]) hα
  have h2 : 0 ≤ (1 - δ) * β := mul_nonneg (by linarith only [hδ]) hβ
  have hprod : (1 - δ) * α * ((1 - δ) * β) ≤ x * y :=
    mul_le_mul hx hy h2 (h1.trans hx)
  have hcoef : 0 ≤ (1 / 2 - 803 * δ) * (α * β) := mul_nonneg (by linarith only [hδ]) hP
  have hd2 : δ ^ 2 * (α * β) ≤ δ * (α * β) := by
    have : δ ^ 2 ≤ δ := by nlinarith only [hδ0, hδ]
    exact mul_le_mul_of_nonneg_right this hP
  linarith only [hprod, hz, hR, hcoef]

private theorem cuspCurv_upper_alg {α β x y z R δ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 6408) (hx : x ≤ (1 + δ) * α) (hy : y ≤ (1 + δ) * β)
    (hy0 : 0 ≤ y) (hR : R ≤ -(1 / 4 : ℝ) * (α * β) + (360 + 81 / 2) * δ * (α * β)) :
    (1 / 8 : ℝ) * (x * y - z ^ 2) ≤ -R := by
  have hP : 0 ≤ α * β := mul_nonneg hα hβ
  have h1 : 0 ≤ (1 + δ) * α := mul_nonneg (by linarith only [hδ0]) hα
  have hprod : x * y ≤ (1 + δ) * α * ((1 + δ) * β) := mul_le_mul hx hy hy0 h1
  have hcoef : 0 ≤ (1 / 4 - (360 + 81 / 2) * δ - (1 / 8) * (1 + δ) ^ 2) * (α * β) :=
    mul_nonneg (by nlinarith only [hδ0, hδ]) hP
  have hz := sq_nonneg z
  linarith only [hprod, hz, hR, hcoef]

private theorem cuspCurv_pullback_form {V U : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
    {B : U → U → U → U → ℝ} (hB : IsAlgCurvForm B) (f : V →ₗ[ℝ] U) :
    IsAlgCurvForm (fun a b c d => B (f a) (f b) (f c) (f d)) :=
  { add_left := fun a b y z t => by
      simp only [map_add]
      exact hB.add_left _ _ _ _ _
    smul_left := fun r a y z t => by
      simp only [map_smul]
      exact hB.smul_left _ _ _ _ _
    anti_first := fun a b z t => hB.anti_first _ _ _ _
    anti_last := fun a b z t => hB.anti_last _ _ _ _
    bianchi := fun a b z t => hB.bianchi _ _ _ _ }

private theorem cuspCurv_neg_form {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : V → V → V → V → ℝ} (hA : IsAlgCurvForm A) :
    IsAlgCurvForm (fun a b c d => -A a b c d) :=
  { add_left := fun a b y z t => by
      rw [hA.add_left a b y z t, neg_add]
    smul_left := fun r a y z t => by
      rw [hA.smul_left r a y z t, mul_neg]
    anti_first := fun a b z t => by
      simp only [hA.anti_first a b z t]
    anti_last := fun a b z t => by
      simp only [hA.anti_last a b z t]
    bianchi := fun a b z t => by
      simpa only [neg_add, neg_zero] using
        congrArg (fun r : ℝ => -r) (hA.bianchi a b z t) }

private theorem cuspCurv_diag_bounds {x α δ : ℝ} (hα : 0 ≤ α)
    (h : |x - α| ≤ δ * Real.sqrt α * Real.sqrt α) :
    (1 - δ) * α ≤ x ∧ x ≤ (1 + δ) * α := by
  rw [mul_assoc, Real.mul_self_sqrt hα] at h
  constructor <;> linarith only [(abs_le.mp h).1, (abs_le.mp h).2]

private theorem cuspCurv_off_bounds {x α β δ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hδ0 : 0 ≤ δ) (h : |x| ≤ δ * Real.sqrt α * Real.sqrt β) :
    x ^ 2 ≤ δ ^ 2 * (α * β) := by
  have h2 := (sq_le_sq₀ (abs_nonneg x)
    (mul_nonneg (mul_nonneg hδ0 (Real.sqrt_nonneg α)) (Real.sqrt_nonneg β))).mpr h
  rw [sq_abs] at h2
  refine h2.trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt hα, Real.sq_sqrt hβ]
  exact mul_assoc _ _ _

private theorem cuspCurv_orth_curv_bounds {R α β δ : ℝ}
    (h : |R + (1 / 4 : ℝ) * (α * β - (0 : ℝ) ^ 2)| ≤
      (360 + 81 / 2 : ℝ) * δ * α * β) :
    -(1 / 4 : ℝ) * (α * β) - (360 + 81 / 2) * δ * (α * β) ≤ R ∧
      R ≤ -(1 / 4 : ℝ) * (α * β) + (360 + 81 / 2) * δ * (α * β) := by
  constructor
  · linarith only [(abs_le.mp h).1]
  · linarith only [(abs_le.mp h).2]

theorem CuspEmbedding.sectional_pinching
    {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    {X : Set W.Carrier} (e : CuspEmbedding W g K δ X) (hK : 2 ≤ K) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 6408) {q : CuspHalfSpace} (hq : q ∈ cuspDomain)
    (u w : TangentSpace W.model (e.toFun q)) :
    -(1 / 2) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2) ≤
        metricRm04StandardAt g (e.toFun q) u w w u ∧
      metricRm04StandardAt g (e.toFun q) u w w u ≤
        -(1 / 8) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2) := by
  let : IsManifold W.model 1 W.Carrier := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold W.model 2 W.Carrier := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold W.model 3 W.Carrier := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold halfCollarModel ∞ CuspHalfSpace := inferInstance
  let : IsManifold halfCollarModel 1 CuspHalfSpace := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold halfCollarModel 2 CuspHalfSpace := IsManifold.of_le (n := ∞) (by decide)
  let : ∀ b : CuspHalfSpace, TopologicalSpace (TangentSpace halfCollarModel b) :=
    fun _ => inferInstance
  let : ∀ b : CuspHalfSpace, Module ℝ (TangentSpace halfCollarModel b) := fun _ => inferInstance
  have hint := e.abs_metricRm04StandardAt_add_quarter_le hK (by linarith only [hδ]) hq
  have hm := e.abs_pullback_inner_sub_le hq
  let A : TangentSpace halfCollarModel q → TangentSpace halfCollarModel q →
      TangentSpace halfCollarModel q → TangentSpace halfCollarModel q → ℝ :=
    fun a b c d => metricRm04StandardAt g (e.toFun q)
      (mfderiv halfCollarModel W.model e.toFun q a) (mfderiv halfCollarModel W.model e.toFun q b)
      (mfderiv halfCollarModel W.model e.toFun q c) (mfderiv halfCollarModel W.model e.toFun q d)
  have hB : IsAlgCurvForm (fun a b c d : TangentSpace W.model (e.toFun q) =>
      metricRm04StandardAt g (e.toFun q) a b c d) := by
    change IsAlgCurvForm (tensor04StandardAt (metricRm04At g (e.toFun q)))
    exact mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g (e.toFun q))
  have hA : IsAlgCurvForm A :=
    cuspCurv_pullback_form hB (mfderiv halfCollarModel W.model e.toFun q).toLinearMap
  have hAn : IsAlgCurvForm (fun a b c d => -A a b c d) := cuspCurv_neg_form hA
  let G' : TangentSpace halfCollarModel q →ₗ[ℝ] TangentSpace halfCollarModel q →ₗ[ℝ] ℝ :=
    { toFun := fun a => (e.cusp.metric.inner q a).toLinearMap
      map_add' := fun a b => LinearMap.ext fun c =>
        congrArg (fun t : TangentSpace halfCollarModel q →L[ℝ] ℝ => t c)
          (map_add (e.cusp.metric.inner q) a b)
      map_smul' := fun r a => LinearMap.ext fun b =>
        congrArg (fun t : TangentSpace halfCollarModel q →L[ℝ] ℝ => t b)
          (map_smul (e.cusp.metric.inner q) r a) }
  let g'' : TangentSpace halfCollarModel q →ₗ[ℝ] TangentSpace halfCollarModel q →ₗ[ℝ] ℝ :=
    { toFun := fun a =>
        (localPullInner (I := halfCollarModel) (J := W.model) g e.toFun q a).toLinearMap
      map_add' := fun a b => LinearMap.ext fun c =>
        congrArg (fun t : TangentSpace halfCollarModel q →L[ℝ] ℝ => t c)
          (map_add (localPullInner (I := halfCollarModel) (J := W.model) g e.toFun q) a b)
      map_smul' := fun r a => LinearMap.ext fun b =>
        congrArg (fun t : TangentSpace halfCollarModel q →L[ℝ] ℝ => t b)
          (map_smul (localPullInner (I := halfCollarModel) (J := W.model) g e.toFun q) r a) }
  have hg'' (a b : TangentSpace halfCollarModel q) : g'' a b =
      g.inner (e.toFun q) (mfderiv halfCollarModel W.model e.toFun q a)
        (mfderiv halfCollarModel W.model e.toFun q b) :=
    localPullInner_apply (I := halfCollarModel) (J := W.model) g e.toFun q a b
  have hgsym (a b : TangentSpace halfCollarModel q) : g'' a b = g'' b a := by
    rw [hg'', hg'']
    exact g.symm _ _ _
  have hGpos (a : TangentSpace halfCollarModel q) (ha : a ≠ 0) : 0 < G' a a :=
    e.cusp.metric.pos q a ha
  have hdiag (a : TangentSpace halfCollarModel q) :
      (1 - δ) * e.cusp.metric.inner q a a ≤ g'' a a ∧
        g'' a a ≤ (1 + δ) * e.cusp.metric.inner q a a := by
    rw [hg'']
    exact cuspCurv_diag_bounds (metric_inner_self_nonneg _ _ _) (hm a a)
  have hoff (a b : TangentSpace halfCollarModel q) (hab : e.cusp.metric.inner q a b = 0) :
      (g'' a b) ^ 2 ≤ δ ^ 2 * (e.cusp.metric.inner q a a * e.cusp.metric.inner q b b) := by
    have h := hm a b
    rw [hab, sub_zero] at h
    rw [hg'']
    exact cuspCurv_off_bounds (metric_inner_self_nonneg _ _ _)
      (metric_inner_self_nonneg _ _ _) hδ0 h
  have hcurv (a b : TangentSpace halfCollarModel q) (hab : e.cusp.metric.inner q a b = 0) :
      -(1 / 4 : ℝ) * (e.cusp.metric.inner q a a * e.cusp.metric.inner q b b) -
          (360 + 81 / 2) * δ * (e.cusp.metric.inner q a a * e.cusp.metric.inner q b b) ≤
        A a b b a ∧
      A a b b a ≤ -(1 / 4 : ℝ) * (e.cusp.metric.inner q a a * e.cusp.metric.inner q b b) +
          (360 + 81 / 2) * δ * (e.cusp.metric.inner q a a * e.cusp.metric.inner q b b) := by
    have h := hint a b
    rw [hab] at h
    exact cuspCurv_orth_curv_bounds h
  have hlow := hA.sectional_lower_bound_of_orthogonal G' g'' hGpos hgsym (c := -(1 / 2)) (by
    intro a b hab
    change e.cusp.metric.inner q a b = 0 at hab
    exact cuspCurv_lower_alg (metric_inner_self_nonneg _ _ _) (metric_inner_self_nonneg _ _ _)
      hδ0 hδ (hdiag a).1 (hdiag b).1 (hoff a b hab) (hcurv a b hab).1)
  have hup := hAn.sectional_lower_bound_of_orthogonal G' g'' hGpos hgsym (c := 1 / 8) (by
    intro a b hab
    change e.cusp.metric.inner q a b = 0 at hab
    have hgb : 0 ≤ g'' b b := by
      rw [hg'']
      exact metric_inner_self_nonneg _ _ _
    exact cuspCurv_upper_alg (metric_inner_self_nonneg _ _ _) (metric_inner_self_nonneg _ _ _)
      hδ0 hδ (hdiag a).2 (hdiag b).2 hgb (hcurv a b hab).2)
  obtain ⟨L, hL⟩ := e.isInvertible_mfderiv hq
  have hsurj (y : TangentSpace W.model (e.toFun q)) :
      mfderiv halfCollarModel W.model e.toFun q (L.symm y) = y := by
    rw [← hL]
    exact L.apply_symm_apply y
  have hl := hlow (L.symm u) (L.symm w)
  have hu' := hup (L.symm u) (L.symm w)
  simp only [hg'', A, hsurj] at hl hu'
  constructor
  · exact hl
  · simpa only [neg_neg, neg_mul] using neg_le_neg hu'

theorem cusp_sectional_pinching :
    ∃ δ₁ > 0, ∀ (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)
      (K : ℕ) (δ : ℝ) (X : Set W.Carrier) (e : CuspEmbedding W g K δ X), 2 ≤ K → 0 ≤ δ →
      δ ≤ δ₁ → ∀ q ∈ cuspDomain, q.2.val 0 ≤ 98 → ∀ u w : TangentSpace W.model (e.toFun q),
        -(1 / 2) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2) ≤
            metricRm04StandardAt g (e.toFun q) u w w u ∧
          metricRm04StandardAt g (e.toFun q) u w w u ≤
            -(1 / 8) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2) := by
  refine ⟨1 / 6408, by norm_num, ?_⟩
  intro W g K δ X e hK h0 h1 _ hq _ u w
  let : IsManifold W.model 1 W.Carrier := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold W.model 2 W.Carrier := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold halfCollarModel ∞ CuspHalfSpace := inferInstance
  let : IsManifold halfCollarModel 1 CuspHalfSpace := IsManifold.of_le (n := ∞) (by decide)
  let : ∀ b : CuspHalfSpace, TopologicalSpace (TangentSpace halfCollarModel b) :=
    fun _ => inferInstance
  let : ∀ b : CuspHalfSpace, Module ℝ (TangentSpace halfCollarModel b) := fun _ => inferInstance
  exact e.sectional_pinching hK h0 h1 hq u w

end DifferentialGeometry.Geometry.Collapse
