module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import DifferentialGeometry.Geometry.MinimalSurface.Width.CanonicalClass
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.GradientFormula
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Components
public import DifferentialGeometry.Topology.Manifold.ConnectedComponentDiffeomorph
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import DifferentialGeometry.Topology.ThreeManifold.Homology
public import DifferentialGeometry.Topology.ThreeManifold.Homology.LocalOrientationDegree
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Int.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.LiminfLimsup
import all Mathlib.Topology.Order.Real
public import DifferentialGeometry.Topology.Order.ENNRealLiminf

@[expose] public section

noncomputable section

universe u v

open Bundle Manifold Set Filter MeasureTheory CategoryTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.MinimalSurface.Width

open DifferentialGeometry.Topology.Manifold.Background

private theorem integralHomologyMap_comp_apply {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (n : ℕ) (f : C(X, Y)) (g : C(Y, Z)) (a : Topology.IntegralHomology X n) :
    Topology.integralHomologyMap n g (Topology.integralHomologyMap n f a) =
      Topology.integralHomologyMap n (g.comp f) a := by
  have h := (Topology.integralHomologyFunctor n).map_comp (TopCat.ofHom f) (TopCat.ofHom g)
  exact congrArg (fun F => F a) h.symm

private theorem integralHomologyMap_id_apply {X : Type u} [TopologicalSpace X]
    (n : ℕ) (a : Topology.IntegralHomology X n) :
    Topology.integralHomologyMap n (ContinuousMap.id X) a = a := by
  have h := (Topology.integralHomologyFunctor n).map_id (TopCat.of X)
  exact congrArg (fun F => F a) h

theorem canonicalWidth_eq_of_isometry
    {M N : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [SimplyConnectedSpace M]
    [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
    [IsManifold ThreeModel ∞ N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] [SimplyConnectedSpace N]
    (g : SmoothRiemannianMetric ThreeModel M) (h : SmoothRiemannianMetric ThreeModel N)
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (e : M ≃ₜ N)
    (he : ∀ x y, riemannianEDistOf h (e x) (e y) = riemannianEDistOf g x y)
    (horient : Topology.integralHomologyMap 3 (e : C(M, N)) (Topology.ThreeManifold.fundamentalClass oM) =
      Topology.ThreeManifold.fundamentalClass oN) : canonicalWidth h oN = canonicalWidth g oM := by
  have hcomp : (e.symm : C(N, M)).comp (e : C(M, N)) = ContinuousMap.id M := by
    ext x
    exact e.symm_apply_apply x
  have hinverse : Topology.integralHomologyMap 3 (e.symm : C(N, M)) (Topology.ThreeManifold.fundamentalClass oN) =
      Topology.ThreeManifold.fundamentalClass oM := by
    rw [← horient, integralHomologyMap_comp_apply, hcomp, integralHomologyMap_id_apply]
  have hdegree : Topology.ThreeManifold.orientedDegree oM oN (e : C(M, N)) = 1 :=
    (Topology.ThreeManifold.orientedDegree_eq_iff oM oN (e : C(M, N)) 1).mpr (by simpa using horient)
  have hdegreeSymm : Topology.ThreeManifold.orientedDegree oN oM (e.symm : C(N, M)) = 1 :=
    (Topology.ThreeManifold.orientedDegree_eq_iff oN oM (e.symm : C(N, M)) 1).mpr (by simpa using hinverse)
  have hforward := rfs_canonical_width_lipschitz g h oM oN (e : C(M, N)) hdegree 1
    (fun x y => calc
      riemannianEDistOf h ((e : C(M, N)) x) ((e : C(M, N)) y) =
          riemannianEDistOf g x y := he x y
      _ ≤ (1 : ℝ≥0∞) * riemannianEDistOf g x y := by simp only [one_mul, le_refl])
  have hbackward := rfs_canonical_width_lipschitz h g oN oM (e.symm : C(N, M)) hdegreeSymm 1
    (fun x y => calc
      riemannianEDistOf g ((e.symm : C(N, M)) x) ((e.symm : C(N, M)) y) =
          riemannianEDistOf h x y := by
        convert! (he (e.symm x) (e.symm y)).symm using 1;
          simp only [e.apply_symm_apply]
      _ ≤ (1 : ℝ≥0∞) * riemannianEDistOf h x y := by simp only [one_mul, le_refl])
  exact le_antisymm (by simpa using hforward) (by simpa using hbackward)

def componentDiffeomorph (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) [ConnectedSpace P.Carrier]
    (c : ConnectedComponents P.Carrier) :
    (P.component c).Carrier ≃ₘ⟮ThreeModel, ThreeModel⟯ P.Carrier :=
  DifferentialGeometry.Topology.Manifold.connectedComponentDiffeomorph ThreeModel P.Carrier c

theorem componentDiffeomorph_metric (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) [ConnectedSpace P.Carrier]
    (g : P.Metric) (c : ConnectedComponents P.Carrier)
    (x : (P.component c).Carrier) (v w : TangentSpace ThreeModel x) :
    g.inner (componentDiffeomorph P c x)
      (mfderiv ThreeModel ThreeModel (componentDiffeomorph P c) x v)
      (mfderiv ThreeModel ThreeModel (componentDiffeomorph P c) x w) =
      (P.componentMetric g c).inner x v w := by
  have hv := mfderiv_subtype_val_apply (I := ThreeModel) (P.componentOpen c) x v
  have hw := mfderiv_subtype_val_apply (I := ThreeModel) (P.componentOpen c) x w
  exact congrArg₂ (fun a b : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace =>
    (g.inner x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ) a b) hv hw

theorem componentDiffeomorph_positive (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) [ConnectedSpace P.Carrier]
    (c : ConnectedComponents P.Carrier) :
    PreservesTangentOrientation (P.component c).orientation P.orientation
      (componentDiffeomorph P c) := by
  refine ⟨(componentDiffeomorph P c).contMDiff, ?_⟩
  intro x
  have hd : mfderiv ThreeModel ThreeModel (componentDiffeomorph P c) x =
      ContinuousLinearMap.id ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace :=
    mfderiv_subtype_val (P.componentOpen c) x
  have hbij : Function.Bijective (mfderiv ThreeModel ThreeModel (componentDiffeomorph P c) x) := by
    rw [hd]
    exact Function.bijective_id
  refine ⟨hbij, ?_⟩
  unfold PreservesTangentOrientationAt
  have he : LinearEquiv.ofBijective
      (mfderiv ThreeModel ThreeModel (componentDiffeomorph P c) x).toLinearMap hbij =
      LinearEquiv.refl ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := by
    ext v
    change mfderiv ThreeModel ThreeModel (componentDiffeomorph P c) x v = v
    rw [hd]
    rfl
  have hm := congrArg (fun e : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace =>
    Orientation.map (Fin 3) e (P.orientation.orientation x.1)) he
  have hr := congrArg (fun e : Orientation ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (Fin 3) ≃
      Orientation ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (Fin 3) => e (P.orientation.orientation x.1))
    (Orientation.map_refl (R := ℝ) (M := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (Fin 3))
  exact hm.trans hr

private theorem le_liminf_of_eventually_le_mul {a : ℝ≥0∞} {t : ℝ}
    {v : ℝ → ℝ≥0∞} {ell : ℝ → ℝ}
    (hell : Tendsto ell (𝓝[<] t) (𝓝 1))
    (h : ∀ᶠ s in 𝓝[<] t, a ≤ ENNReal.ofReal ((ell s) ^ 2) * v s) :
    a ≤ liminf v (𝓝[<] t) := by
  let m : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal ((ell s) ^ 2)
  have hm : Tendsto m (𝓝[<] t) (𝓝 1) := by
    simpa only [m, Function.comp_def, one_pow, _root_.ENNReal.ofReal_one] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hell.pow 2)
  exact ENNReal.le_liminf_of_eventually_le_mul hm h

section FixedCarriers

variable {M N : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [SimplyConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
  [IsManifold ThreeModel ∞ N] [T2Space N] [CompactSpace N]
  [ConnectedSpace N] [SimplyConnectedSpace N]

theorem rfs_comparison_width_transition
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (hcomposition : ∀ (g : SmoothRiemannianMetric ThreeModel M)
      (h : SmoothRiemannianMetric ThreeModel N) (f : C(M, N)) (L : ℝ≥0),
      DifferentialGeometry.Topology.Homotopy.LoopModel.FreeHomotopyClass.map (DifferentialGeometry.Topology.Homotopy.LoopModel.contractibleLoopPostcompose f)
        (Topology.positiveFreeContractibleClass oM) = Topology.positiveFreeContractibleClass oN →
      (∀ x y, riemannianEDistOf h (f x) (f y) ≤
        (L : ℝ≥0∞) * riemannianEDistOf g x y) →
      canonicalWidth h oN ≤ (L : ℝ) ^ 2 * canonicalWidth g oM)
    (g : ℝ → SmoothRiemannianMetric ThreeModel M)
    (h : SmoothRiemannianMetric ThreeModel N) (f : C(M, N))
    (hclass : DifferentialGeometry.Topology.Homotopy.LoopModel.FreeHomotopyClass.map (DifferentialGeometry.Topology.Homotopy.LoopModel.contractibleLoopPostcompose f)
      (Topology.positiveFreeContractibleClass oM) = Topology.positiveFreeContractibleClass oN)
    {t : ℝ} (ell : ℝ → ℝ) (hell : Tendsto ell (𝓝[<] t) (𝓝 1))
    (hlip : ∀ᶠ s in 𝓝[<] t, 0 ≤ ell s ∧
      ∀ x y, riemannianEDistOf h (f x) (f y) ≤
        ENNReal.ofReal (ell s) * riemannianEDistOf (g s) x y) :
    ENNReal.ofReal (canonicalWidth h oN) ≤
      liminf (fun s => ENNReal.ofReal (canonicalWidth (g s) oM)) (𝓝[<] t) := by
  apply le_liminf_of_eventually_le_mul hell
  filter_upwards [hlip] with s hs
  let L : ℝ≥0 := ⟨ell s, hs.1⟩
  have hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤
      (L : ℝ≥0∞) * riemannianEDistOf (g s) x y := by
    have hcast : (L : ℝ≥0∞) = ENNReal.ofReal (ell s) := ENNReal.coe_nnreal_eq L
    intro x y
    calc
      riemannianEDistOf h (f x) (f y) ≤
          ENNReal.ofReal (ell s) * riemannianEDistOf (g s) x y := hs.2 x y
      _ = (L : ℝ≥0∞) * riemannianEDistOf (g s) x y :=
        congrArg (fun z : ℝ≥0∞ => z * riemannianEDistOf (g s) x y) hcast.symm
  have hw := hcomposition (g s) h f L hclass hf
  have he := ENNReal.ofReal_le_ofReal hw
  change ENNReal.ofReal (canonicalWidth h oN) ≤
    ENNReal.ofReal ((ell s) ^ 2 * canonicalWidth (g s) oM) at he
  simpa only [ENNReal.ofReal_mul (sq_nonneg (ell s))] using he

end FixedCarriers

def componentWidth (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (c : ConnectedComponents P.Carrier)
    (hSC : SimplyConnectedSpace (P.component c).Carrier) : ℝ :=
  let := P.component_connected c
  let := hSC
  canonicalWidth (P.componentMetric g c) (P.component c).orientation

theorem componentWidth_nonneg (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (c : ConnectedComponents P.Carrier)
    (hSC : SimplyConnectedSpace (P.component c).Carrier) :
    0 ≤ componentWidth P g c hSC := by
  let := P.component_connected c
  let := hSC
  exact canonicalWidth_nonneg (P.componentMetric g c) (P.component c).orientation

theorem continuousOn_componentWidth_metricFamily (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
    (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval)
    (g : ℝ → P.Metric)
    (hg : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn D g)
    (c : ConnectedComponents P.Carrier)
    (hSC : SimplyConnectedSpace (P.component c).Carrier) :
    ContinuousOn (fun t => componentWidth P (g t) c hSC) D.carrier := by
  let := P.component_connected c
  let := hSC
  apply continuousOn_iff_continuous_domRestrict.mpr
  rw [continuous_iff_continuousAt]
  intro t₀
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let A := componentWidth P (g t₀) c hSC
  have hA : 0 ≤ A := componentWidth_nonneg P (g t₀) c hSC
  let δ := min (1 / 2 : ℝ) (ε / (A + 1))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδone : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδA : δ * A < ε := by
    have hh := (le_div_iff₀ (show 0 < A + 1 by positivity)).mp
      (show δ ≤ ε / (A + 1) from min_le_right _ _)
    nlinarith
  filter_upwards [eventually_uniform_relative_metric_bound D g hg t₀ hδ] with t ht
  have hrestrict : ∀ q (v : TangentSpace ThreeModel q),
      |(P.componentMetric (g t) c).inner q v v -
        (P.componentMetric (g t₀) c).inner q v v| ≤
      δ * (P.componentMetric (g t₀) c).inner q v v := by
    intro q v
    exact ht q.1 v
  rw [Real.dist_eq]
  exact (classWidth_relative_metric_bound (P.componentMetric (g t₀) c)
    (P.componentMetric (g t) c) hδ.le hδone hrestrict
    (Topology.positiveFreeContractibleClass (P.component c).orientation)).trans_lt hδA

section InitialData

variable {M N : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [SimplyConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
  [IsManifold ThreeModel ∞ N] [T2Space N] [CompactSpace N]
  [ConnectedSpace N] [SimplyConnectedSpace N]

omit [ConnectedSpace M] [ConnectedSpace N]
  [SimplyConnectedSpace M] [SimplyConnectedSpace N] in
theorem integralHomologyMap_fundamentalClass_of_preservesTangentOrientation
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (e : M ≃ₜ N) (he : PreservesTangentOrientation oM oN e) :
    Topology.integralHomologyMap 3 (e : C(M, N)) (Topology.ThreeManifold.fundamentalClass oM) = Topology.ThreeManifold.fundamentalClass oN := by
  have hlocOn : IsLocalDiffeomorphOn ThreeModel ThreeModel ∞ (e : M → N) Set.univ :=
    ContMDiffOn.isLocalDiffeomorphOn_of_isInvertible_mfderiv
      (fun x _ => (he.1 x).contMDiffWithinAt) isOpen_univ (by simp)
      (fun x _ => by
        obtain ⟨hbij, -⟩ := he.2 x
        let L : TangentSpace ThreeModel x ≃ₗ[ℝ] TangentSpace ThreeModel (e x) :=
          LinearEquiv.ofBijective
            (mfderiv ThreeModel ThreeModel (e : M → N) x).toLinearMap hbij
        refine ⟨L.toContinuousLinearEquiv,
          ContinuousLinearMap.ext fun v => rfl⟩)
  have hloc : IsLocalDiffeomorph ThreeModel ThreeModel ∞ (e : M → N) :=
    fun x => hlocOn ⟨x, Set.mem_univ x⟩
  let E : M ≃ₘ⟮ThreeModel, ThreeModel⟯ N :=
    hloc.diffeomorphOfBijective e.bijective
  have hE : PreservesTangentOrientation oM oN E := he
  have hcm : (⟨⇑E, E.continuous⟩ : C(M, N)) = (e : C(M, N)) := by
    ext x
    rfl
  have hnat := Topology.ThreeManifold.fundamentalClass_natural_diffeomorph oM oN E hE
  rw [hcm] at hnat
  exact hnat

omit [SimplyConnectedSpace M] in
theorem familyMaximum_scale (g : SmoothRiemannianMetric ThreeModel M)
    (Γ : DifferentialGeometry.Topology.LoopSpace.RegularFamily (I := ThreeModel) (Q := M) (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)) {c : ℝ} (hc : 0 < c) :
    familyMaximum (scaleMetric c hc g) Γ = c * familyMaximum g Γ := by
  have hpoint (k : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
      DifferentialGeometry.Geometry.Measure.Area.regularLeastArea (scaleMetric c hc g) (Γ k) = c * DifferentialGeometry.Geometry.Measure.Area.regularLeastArea g (Γ k) :=
    DifferentialGeometry.Geometry.Measure.Area.leastArea_scale g hc (Γ k).1.toContinuousLoop (Γ k).2 ((Γ k).1.isLipschitz g)
  apply le_antisymm
  · exact familyMaximum_le_mul g (scaleMetric c hc g) hc.le Γ (fun k => (hpoint k).le)
  · obtain ⟨k, hk⟩ := familyMaximum_attained g Γ
    rw [hk, ← hpoint k]
    exact regularLeastArea_le_familyMaximum (scaleMetric c hc g) Γ k

theorem initial_regular_width_data (g₀ : SmoothRiemannianMetric ThreeModel M)
    (o : TangentOrientationSection M) :
    ∃ Γ₀ : DifferentialGeometry.Topology.LoopSpace.RegularRepresentative (I := ThreeModel) (Topology.positiveFreeContractibleClass o),
      0 ≤ canonicalWidth g₀ o ∧ canonicalWidth g₀ o ≤ familyMaximum g₀ Γ₀.1 ∧
      ∀ (lam : ℝ) (hlam : 0 < lam),
        familyMaximum (scaleMetric lam hlam g₀) Γ₀.1 = lam * familyMaximum g₀ Γ₀.1 := by
  obtain ⟨Γ₀⟩ := canonical_regularRepresentative_nonempty o
  exact ⟨Γ₀, canonicalWidth_nonneg g₀ o,
    classWidth_le_familyMaximum g₀ (Topology.positiveFreeContractibleClass o) Γ₀,
    fun _ hlam => familyMaximum_scale g₀ Γ₀.1 hlam⟩

end InitialData

end DifferentialGeometry.Geometry.MinimalSurface.Width
