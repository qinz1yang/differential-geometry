module

public import DifferentialGeometry.Geometry.Metric.Splitting.ProductRegularity
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.ProductCurvature
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.Order.CompletePartialOrder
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
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Group.Units.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.AddGroupWithTop
import all Mathlib.Algebra.Order.Monoid.Canonical.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.WithTop
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.ENat.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Neighborhoods

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter WithLp Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Curvature

section Cross

variable {V E H H' M N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ V H}
  {J : ModelWithCorners ℝ E H'} [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 3 N] {n m : ℕ∞ω}

omit [FiniteDimensional ℝ V] [I.Boundaryless] [J.Boundaryless] [IsManifold I 3 M] in
theorem chartCoefficient_properties
    (h : ContMDiffRiemannianMetric J m E (TangentSpace J : N → Type _)) (hm : (2 : ℕ∞ω) ≤ m)
    (ψ : PartialDiffeomorph 𝓘(ℝ, E) J E N 3) :
    ContDiffOn ℝ 2 (fun z => (by exact h.inner (ψ z) : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp
        (by exact mfderiv 𝓘(ℝ, E) J ψ z : E →L[ℝ] E)
        (by exact mfderiv 𝓘(ℝ, E) J ψ z : E →L[ℝ] E)) ψ.source ∧
      (∀ z ∈ ψ.source, ∀ u v : E,
        (by exact h.inner (ψ z) : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp
          (by exact mfderiv 𝓘(ℝ, E) J ψ z : E →L[ℝ] E)
          (by exact mfderiv 𝓘(ℝ, E) J ψ z : E →L[ℝ] E) u v =
        (by exact h.inner (ψ z) : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp
          (by exact mfderiv 𝓘(ℝ, E) J ψ z : E →L[ℝ] E)
          (by exact mfderiv 𝓘(ℝ, E) J ψ z : E →L[ℝ] E) v u) ∧
      ∀ z ∈ ψ.source, IsCoercive
        ((by exact h.inner (ψ z) : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp
          (by exact mfderiv 𝓘(ℝ, E) J ψ z : E →L[ℝ] E)
          (by exact mfderiv 𝓘(ℝ, E) J ψ z : E →L[ℝ] E)) := by
  refine ⟨h.contDiffOn_pullback_inner hm (by norm_num) ψ.open_source ψ.contMDiffOn, ?_, ?_⟩
  · intro z hz u v
    exact h.symm (ψ z) _ _
  · intro z hz
    obtain ⟨L, hL⟩ := (ψ.isLocalDiffeomorphAt _ _ _ hz).isInvertible_mfderiv (by norm_num)
    apply ContinuousLinearMap.isCoercive_of_posDef
    intro v hv
    apply h.pos
    intro h0
    apply hv
    have hLv : L v = 0 := by
      rw [← ContinuousLinearEquiv.coe_coe, hL]
      exact h0
    exact L.injective (hLv.trans (map_zero L).symm)

theorem sectionalCurvature_eq_of_partialDiffeomorph_pullback_cross
    (g : ContMDiffRiemannianMetric I n V (TangentSpace I : M → Type _))
    (h : ContMDiffRiemannianMetric J m E (TangentSpace J : N → Type _))
    (hn : (2 : ℕ∞ω) ≤ n) (hm : (2 : ℕ∞ω) ≤ m)
    (f : PartialDiffeomorph I J M N 3)
    (hmetric : ∀ q ∈ f.source, ∀ v w : TangentSpace I q,
      g.inner q v w = h.inner (f q) (mfderiv I J f q v) (mfderiv I J f q w))
    {p : M} (hp : p ∈ f.source) (v w : TangentSpace I p) :
    g.sectionalCurvature p v w =
      h.sectionalCurvature (f p) (mfderiv I J f p v) (mfderiv I J f p w) := by
  let κ := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.extChartAt I 3 p
  let ψ := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.extChartAt J 3 (f p)
  let T := (κ.symm.trans f).trans ψ
  have hκp : p ∈ κ.source := mem_extChartAt_source p
  have hψp : f p ∈ ψ.source := mem_extChartAt_source (f p)
  rw [ContMDiffRiemannianMetric.sectionalCurvature_eq_coefficientSectional g hn κ hκp,
    ContMDiffRiemannianMetric.sectionalCurvature_eq_coefficientSectional h hm ψ hψp]
  have hκpp : κ.symm (κ p) = p := κ.left_inv hκp
  have hTx : κ p ∈ T.source := by
    refine ⟨⟨κ.map_source hκp, ?_⟩, ?_⟩
    · change κ.symm (κ p) ∈ f.source
      rw [hκpp]
      exact hp
    · change f (κ.symm (κ p)) ∈ ψ.source
      rw [hκpp]
      exact hψp
  have hTp : T (κ p) = ψ (f p) := by
    change ψ (f (κ.symm (κ p))) = ψ (f p)
    rw [hκpp]
  have hDT : ∀ u : TangentSpace I p,
      fderiv ℝ T (κ p) (mfderiv I 𝓘(ℝ, V) κ p u) = mfderiv J 𝓘(ℝ, E) ψ (f p)
        (mfderiv I J f p u) := by
    intro u
    have heq : T ∘ κ =ᶠ[𝓝 p] ψ ∘ f := by
      filter_upwards [κ.open_source.mem_nhds hκp] with q hq
      exact congrArg (fun x => ψ (f x)) (κ.left_inv hq)
    have h1 := mfderiv_comp p (T.mdifferentiableAt (by norm_num) hTx)
      (κ.mdifferentiableAt (by norm_num) hκp)
    have h2 := mfderiv_comp p (ψ.mdifferentiableAt (by norm_num) hψp)
      (f.mdifferentiableAt (by norm_num) hp)
    have h3 := heq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, E))
    rw [h1, h2, mfderiv_eq_fderiv] at h3
    exact congrArg (fun L => L u) h3
  rw [← hDT v, ← hDT w, ← hTp]
  obtain ⟨hc, hcsymm, hcco⟩ := chartCoefficient_properties h hm ψ.symm
  have hTsrc : ∀ y ∈ T.source, κ.symm y ∈ f.source ∧ f (κ.symm y) ∈ ψ.source :=
    fun y hy => ⟨hy.1.2, hy.2⟩
  apply DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.coefficientSectional_transition_cross T.open_source
    ψ.symm.open_source hc hcsymm hcco T.contMDiffOn.contDiffOn
    (fun y hy => ψ.map_source (hTsrc y hy).2)
    (fun y hy => by
      have h1 := (T.isLocalDiffeomorphAt _ _ _ hy).isInvertible_mfderiv (by norm_num)
      rw [mfderiv_eq_fderiv] at h1
      exact h1)
    _ hTx
  intro y hy u u'
  obtain ⟨hyf, hyψ⟩ := hTsrc y hy
  have hTy : ψ.symm (T y) = f (κ.symm y) := ψ.left_inv hyψ
  have hTyt : T y ∈ ψ.symm.source := ψ.map_source hyψ
  have heq : ψ.symm ∘ T =ᶠ[𝓝 y] f ∘ κ.symm := by
    filter_upwards [T.open_source.mem_nhds hy] with y' hy'
    exact ψ.left_inv hy'.2
  have hd1 := mfderiv_comp y (ψ.symm.mdifferentiableAt (by norm_num) hTyt)
    (T.mdifferentiableAt (by norm_num) hy)
  have hd2 := mfderiv_comp y (f.mdifferentiableAt (by norm_num) hyf)
    (κ.symm.mdifferentiableAt (by norm_num) hy.1.1)
  have hd := heq.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := J)
  rw [hd1, hd2, mfderiv_eq_fderiv] at hd
  have hdu : ∀ a : V, mfderiv 𝓘(ℝ, E) J ψ.symm (T y) (fderiv ℝ T y a) =
      mfderiv I J f (κ.symm y) (mfderiv 𝓘(ℝ, V) I κ.symm y a) := fun a =>
    congrArg (fun L => L a) hd
  change g.inner (κ.symm y) (mfderiv 𝓘(ℝ, V) I κ.symm y u) (mfderiv 𝓘(ℝ, V) I κ.symm y u') =
    h.inner (ψ.symm (T y)) (mfderiv 𝓘(ℝ, E) J ψ.symm (T y) (fderiv ℝ T y u))
      (mfderiv 𝓘(ℝ, E) J ψ.symm (T y) (fderiv ℝ T y u'))
  rw [hmetric _ hyf, hdu u, hdu u', hTy]

end Cross

section ProductChart

variable {F P Z : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace Z] [ChartedSpace P Z] [IsManifold 𝓘(ℝ, P) 3 Z] {n m : ℕ∞ω}

theorem sectionalCurvature_prod_snd_of_inner
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, P) n P (TangentSpace 𝓘(ℝ, P) : Z → Type _))
    (G : ContMDiffRiemannianMetric (𝓘(ℝ, F).prod 𝓘(ℝ, P)) m (F × P)
      (TangentSpace (𝓘(ℝ, F).prod 𝓘(ℝ, P)) : F × Z → Type _))
    (hn : (2 : ℕ∞ω) ≤ n) (hm : (2 : ℕ∞ω) ≤ m)
    (hG : ∀ (q : F × Z) (v w : TangentSpace (𝓘(ℝ, F).prod 𝓘(ℝ, P)) q),
      G.inner q v w = inner ℝ v.1 w.1 + h.inner q.2 v.2 w.2)
    (u : F) (z : Z) (v w : P) :
    G.sectionalCurvature (u, z) (((0 : F), v) : F × P) (((0 : F), w) : F × P) =
      h.sectionalCurvature z v w := by
  let κ := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.extChartAt 𝓘(ℝ, P) 3 z
  let χ := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.extChartAt (𝓘(ℝ, F).prod 𝓘(ℝ, P)) 3 (u, z)
  have hκz : z ∈ κ.source := mem_extChartAt_source z
  have hχz : (u, z) ∈ χ.source := mem_extChartAt_source (u, z)
  have hχd : mfderiv (𝓘(ℝ, F).prod 𝓘(ℝ, P)) 𝓘(ℝ, F × P) χ (u, z) =
      ContinuousLinearMap.id ℝ _ := mfderiv_extChartAt_self
  have hκd : mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P) κ z = ContinuousLinearMap.id ℝ _ :=
    mfderiv_extChartAt_self
  have hχsymm : (χ.symm : F × P → F × Z) = fun y => (y.1, κ.symm y.2) := by
    funext y
    change (extChartAt (𝓘(ℝ, F).prod 𝓘(ℝ, P)) (u, z)).symm y =
      (y.1, (extChartAt 𝓘(ℝ, P) z).symm y.2)
    rw [extChartAt_prod, extChartAt_model_space_eq_id]
    rfl
  have hχpt : χ (u, z) = (u, κ z) := by
    change extChartAt (𝓘(ℝ, F).prod 𝓘(ℝ, P)) (u, z) (u, z) = (u, extChartAt 𝓘(ℝ, P) z z)
    rw [extChartAt_prod, extChartAt_model_space_eq_id]
    rfl
  obtain ⟨hc, hcsymm, hcco⟩ := chartCoefficient_properties h hn κ.symm
  have hb : ∀ y : F × P, y.2 ∈ κ.symm.source → ∀ a a' : F × P,
      (G.inner (χ.symm y) : (F × P) →L[ℝ] (F × P) →L[ℝ] ℝ).bilinearComp
          (mfderiv 𝓘(ℝ, F × P) (𝓘(ℝ, F).prod 𝓘(ℝ, P)) χ.symm y : (F × P) →L[ℝ] (F × P))
          (mfderiv 𝓘(ℝ, F × P) (𝓘(ℝ, F).prod 𝓘(ℝ, P)) χ.symm y : (F × P) →L[ℝ] (F × P)) a a' =
        inner ℝ a.1 a'.1 +
          (h.inner (κ.symm y.2) : P →L[ℝ] P →L[ℝ] ℝ).bilinearComp
            (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P) κ.symm y.2 : P →L[ℝ] P)
            (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P) κ.symm y.2 : P →L[ℝ] P) a.2 a'.2 := by
    intro y hy a a'
    have hκs : MDifferentiableAt 𝓘(ℝ, P) 𝓘(ℝ, P) κ.symm y.2 :=
      κ.symm.mdifferentiableAt (by norm_num) hy
    have hD : ∀ a : F × P, mfderiv 𝓘(ℝ, F × P) (𝓘(ℝ, F).prod 𝓘(ℝ, P)) χ.symm y a =
        (a.1, mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P) κ.symm y.2 a.2) := by
      intro a
      rw [hχsymm]
      have hfst : MDifferentiableAt 𝓘(ℝ, F × P) 𝓘(ℝ, F) (fun y : F × P => y.1) y :=
        (contDiff_fst (𝕜 := ℝ) (E := F) (F := P)).contMDiff.mdifferentiableAt (n := 1)
          one_ne_zero
      have hsn : MDifferentiableAt 𝓘(ℝ, F × P) 𝓘(ℝ, P) (Prod.snd : F × P → P) y :=
        (contDiff_snd (𝕜 := ℝ) (E := F) (F := P)).contMDiff.mdifferentiableAt (n := 1)
          one_ne_zero
      have hsnd : MDifferentiableAt 𝓘(ℝ, F × P) 𝓘(ℝ, P) (fun y : F × P => κ.symm y.2) y :=
        hκs.comp y hsn
      rw [mfderiv_prodMk hfst hsnd,
        show (fun y : F × P => κ.symm y.2) = κ.symm ∘ Prod.snd from rfl,
        mfderiv_comp y hκs hsn, mfderiv_eq_fderiv, mfderiv_eq_fderiv, fderiv_fst, fderiv_snd]
      rfl
    change G.inner (χ.symm y) (mfderiv 𝓘(ℝ, F × P) (𝓘(ℝ, F).prod 𝓘(ℝ, P)) χ.symm y a)
        (mfderiv 𝓘(ℝ, F × P) (𝓘(ℝ, F).prod 𝓘(ℝ, P)) χ.symm y a') = _
    rw [hD a, hD a']
    refine (hG _ _ _).trans ?_
    have hy2 : (χ.symm y).2 = κ.symm y.2 := by rw [hχsymm]
    rw [hy2]
    rfl
  have hzt : (u, κ z).2 ∈ κ.symm.source := κ.map_source hκz
  have hprod := Coordinates.MetricJet.coefficientSectional_prod_snd κ.symm.open_source hc hcsymm hcco
    hb hzt v w
  have hleft := ContMDiffRiemannianMetric.sectionalCurvature_eq_coefficientSectional G hm χ
    hχz (((0 : F), v) : F × P) (((0 : F), w) : F × P)
  have hright := ContMDiffRiemannianMetric.sectionalCurvature_eq_coefficientSectional h hn κ
    hκz v w
  rw [hχd, hχpt] at hleft
  rw [hκd] at hright
  exact hleft.trans (hprod.trans hright.symm)

end ProductChart

section Splitting

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E H M F Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MetricSpace Y] [NeZero (Module.finrank ℝ E)] {r : ℕ∞}

local notation "P" => Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ
local notation "IZ" => 𝓘(ℝ, P)
local notation "IP" => ModelWithCorners.prod (𝓘(ℝ, F)) IZ

omit [CompleteSpace M] in
private theorem factor_two_le_succ (hr : 2 ≤ r) : (2 : ℕ∞ω) ≤ (r : ℕ∞ω) + 1 := by
  have h : ((2 : ℕ∞) : ℕ∞ω) ≤ ((r + 1 : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.mpr (le_add_right hr)
  simpa only [WithTop.coe_ofNat, WithTop.coe_add, WithTop.coe_one] using h

omit [CompleteSpace M] in
private theorem factor_three_le_add_two (hr : 2 ≤ r) : (3 : ℕ∞ω) ≤ (r : ℕ∞ω) + 2 := by
  have h3 : (3 : ℕ∞) ≤ r + 2 := by
    have h1 : (1 : ℕ∞) ≤ r := le_trans (by norm_num) hr
    calc (3 : ℕ∞) = 1 + 2 := by norm_num
      _ ≤ r + 2 := add_le_add_left h1 2
  have h : ((3 : ℕ∞) : ℕ∞ω) ≤ ((r + 2 : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.mpr h3
  simpa only [WithTop.coe_ofNat, WithTop.coe_add] using h

theorem splittingProductMetric_sectionalCurvature_eq
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) :
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
    ∀ (p : F × {x : M // (e x).fst = 0}) (v w : TangentSpace IP p),
      (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductMetric g hr hnorm e).sectionalCurvature p v w =
        g.sectionalCurvature (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e p)
          (mfderiv IP I (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e) p v)
          (mfderiv IP I (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e) p w) := by
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
  let _ : IsManifold IZ ((r : ℕ∞ω) + 2) {x : M // (e x).fst = 0} :=
    DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold g hr hnorm e
  let _ : IsManifold IZ 3 {x : M // (e x).fst = 0} := IsManifold.of_le (factor_three_le_add_two hr)
  intro p v w
  let Ψ := DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e
  let f : PartialDiffeomorph IP I (F × {x : M // (e x).fst = 0}) M 3 :=
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.ofLE Ψ.toPartialDiffeomorph (factor_three_le_add_two hr)
  exact sectionalCurvature_eq_of_partialDiffeomorph_pullback_cross
    (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductMetric g hr hnorm e) g (factor_two_le_succ hr) (factor_two_le_succ hr) f
    (fun q _ v' w' => (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductMetric_inner g hr hnorm e q v' w').trans
      (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph_metric g hr hnorm e q v' w').symm)
    (Set.mem_univ p) v w

omit [IsManifold I ∞ M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NeZero (Module.finrank ℝ E)] in
theorem splittingProductMap_zero (e : M ≃ᵢ WithLp 2 (F × Y)) (z : {x : M // (e x).fst = 0}) :
    DifferentialGeometry.Geometry.Metric.Splitting.splittingProductMap e ((0 : F), z) = z.val := by
  have hz : toLp 2 ((0 : F), (e z.val).snd) = e z.val := by
    obtain ⟨x, hx⟩ := z
    change toLp 2 ((0 : F), (e x).snd) = e x
    rw [← hx]
    rfl
  change e.symm (toLp 2 ((0 : F), (e z.val).snd)) = z.val
  rw [hz, e.symm_apply_apply]

theorem splittingProductDiffeomorph_zero
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) (z : {x : M // (e x).fst = 0}) :
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
    DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e ((0 : F), z) = z.val := by
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
  have h1 : (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e : F × {x : M // (e x).fst = 0} → M) =
      DifferentialGeometry.Geometry.Metric.Splitting.splittingProductMap e := by
    funext p
    change (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e).toEquiv p = _
    rw [DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph_toEquiv]
    rfl
  rw [h1]
  exact splittingProductMap_zero e z

theorem mfderiv_splittingProductDiffeomorph_zero
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) :
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
    ∀ (z : {x : M // (e x).fst = 0}) (v : TangentSpace IZ z),
      mfderiv IP I (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e) ((0 : F), z)
          (((0 : F), v) : F × P) =
        mfderiv IZ I (Subtype.val : {x : M // (e x).fst = 0} → M) z v := by
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
  let _ : IsManifold IZ ((r : ℕ∞ω) + 2) {x : M // (e x).fst = 0} :=
    DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold g hr hnorm e
  intro z v
  let Ψ := DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e
  let ι₀ : {x : M // (e x).fst = 0} → F × {x : M // (e x).fst = 0} := fun z' => ((0 : F), z')
  have hcomp : (Ψ : F × {x : M // (e x).fst = 0} → M) ∘ ι₀ = Subtype.val :=
    funext fun z' => splittingProductDiffeomorph_zero g hr hnorm e z'
  have hΨ : MDifferentiableAt IP I Ψ (ι₀ z) :=
    Ψ.contMDiff.mdifferentiableAt (by simp)
  have hc : MDifferentiableAt IZ 𝓘(ℝ, F) (fun _ : {x : M // (e x).fst = 0} => (0 : F)) z :=
    mdifferentiableAt_const
  have hi : MDifferentiableAt IZ IZ (id : {x : M // (e x).fst = 0} → _) z :=
    mdifferentiableAt_id
  have hι : MDifferentiableAt IZ IP ι₀ z := hc.prodMk hi
  have hd := mfderiv_comp z hΨ hι
  rw [hcomp] at hd
  rw [hd]
  change mfderiv IP I Ψ (ι₀ z) (((0 : F), v) : F × P) =
    mfderiv IP I Ψ (ι₀ z) (mfderiv IZ IP ι₀ z v)
  congr 1
  rw [show ι₀ = fun z' => ((fun _ : {x : M // (e x).fst = 0} => (0 : F)) z', id z') from rfl,
    mfderiv_prodMk hc hi, mfderiv_const, mfderiv_id]
  rfl

theorem inducedMetric_sectionalCurvature_eq
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) :
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
    ∀ (z : {x : M // (e x).fst = 0}) (v w : TangentSpace IZ z),
      (DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric g hr hnorm e).sectionalCurvature z v w =
        g.sectionalCurvature z.val
          (mfderiv IZ I (Subtype.val : {x : M // (e x).fst = 0} → M) z v)
          (mfderiv IZ I (Subtype.val : {x : M // (e x).fst = 0} → M) z w) := by
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
  let _ : IsManifold IZ ((r : ℕ∞ω) + 2) {x : M // (e x).fst = 0} :=
    DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold g hr hnorm e
  let _ : IsManifold IZ 3 {x : M // (e x).fst = 0} := IsManifold.of_le (factor_three_le_add_two hr)
  intro z v w
  have h1 := sectionalCurvature_prod_snd_of_inner (DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric g hr hnorm e)
    (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductMetric g hr hnorm e) (factor_two_le_succ hr) (factor_two_le_succ hr)
    (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductMetric_inner g hr hnorm e) (0 : F) z v w
  have h2 := splittingProductMetric_sectionalCurvature_eq g hr hnorm e ((0 : F), z)
    (((0 : F), v) : F × P) (((0 : F), w) : F × P)
  have key : ∀ p q : M, p = q → ∀ a b : E, g.sectionalCurvature p a b = g.sectionalCurvature q a b :=
    by rintro p q rfl a b; rfl
  refine h1.symm.trans (h2.trans ?_)
  rw [mfderiv_splittingProductDiffeomorph_zero g hr hnorm e z v,
    mfderiv_splittingProductDiffeomorph_zero g hr hnorm e z w]
  exact key _ _ (splittingProductDiffeomorph_zero g hr hnorm e z) _ _

theorem inducedMetric_sectionalCurvature_nonneg
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (e : M ≃ᵢ WithLp 2 (F × Y))
    (hsec : ∀ (x : M) (v w : TangentSpace I x), 0 ≤ g.sectionalCurvature x v w) :
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
    ∀ (z : {x : M // (e x).fst = 0}) (v w : TangentSpace IZ z),
      0 ≤ (DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric g hr hnorm e).sectionalCurvature z v w := by
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
  intro z v w
  rw [inducedMetric_sectionalCurvature_eq g hr hnorm e z v w]
  exact hsec _ _ _

end Splitting

end DifferentialGeometry.Geometry.Curvature
