module

public import DifferentialGeometry.Topology.VectorField.BoundaryOutwardization
public import DifferentialGeometry.Topology.VectorField.InwardCollarIndexSumZeroDimensional
public import DifferentialGeometry.Topology.VectorField.OutwardPoincareHopf
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Int.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.DedekindDomain.Basic
import all Mathlib.RingTheory.Noetherian.Basic
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle Filter Manifold TopologicalSpace
open scoped ContDiff Topology
namespace DifferentialGeometry.VectorField

theorem relativePoincareHopf_one_of_collar
    {E H B : Type*} {M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E]
    [TopologicalSpace H] [TopologicalSpace B] [ChartedSpace H B] [CompactSpace B]
    (J : ModelWithCorners ℝ E H) [IsManifold J 1 B]
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) ∞ M] [T2Space M] [CompactSpace M]
    {ε δ : ℝ} [Fact ((0 : ℝ) < ε)] (hδ : 0 < δ) (hδε : δ < ε) :
    let I := 𝓡∂ 1
    let S : Opens (B × Icc (0 : ℝ) ε) :=
      ⟨{q | q.2.val < δ}, isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩
    ∀ (Y : Opens M), I.boundary M ⊆ Y →
    ∀ e : Diffeomorph (J.prod (𝓡∂ 1)) I S Y ∞,
      (∀ q : S, 0 < q.val.2.val → I.IsInteriorPoint (e q).val) →
    ∀ V : ∀ x : M, TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)) →
    ∀ (hVf : {x | V x = 0}.Finite)
      (hVi : ∀ x, V x = 0 → HasContinuousIsolatedZero I V x)
      (hVI : ∀ x, V x = 0 → I.IsInteriorPoint x),
    let W := _root_.VectorField.mpullback (J.prod (𝓡∂ 1)) I e (fun y : Y => V y.val)
    (∀ q : S, W q ≠ 0) →
    let z : B → S := fun p => ⟨(p, ⟨0, ⟨le_rfl, (Fact.out : (0 : ℝ) < ε).le⟩⟩), hδ⟩
    let T : ∀ p : B, TangentSpace J p := fun p => (W (z p)).1
    let b : B → ℝ := fun p =>
      -(DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc (z p).val.2 (W (z p)).2)
    ∀ (K : Type) [Field K],
      interiorIndexSum I V hVf hVi hVI + (∑ᶠ _ : {p | T p = 0 ∧ b p < 0}, (1 : ℤ)) =
        DifferentialGeometry.Homology.eulerChar K (TopCat.of M) := by
  intro I S Y hY e hi V hV hVf hVi hVI W hn z T b K _
  let _ : DiscreteTopology B := DifferentialGeometry.discrete_topology_of_subsingleton_model J
  let _ : Finite B := DifferentialGeometry.finite_of_compact_subsingleton_model J
  have hTf : {p | T p = 0}.Finite := Set.toFinite _
  have hTi (p : B) (_hp : T p = 0) : HasContinuousIsolatedZero J T p := by
    refine ⟨Subsingleton.elim (α := E) _ _, ⟨univ, univ_mem, ?_⟩, ?_⟩
    · exact continuous_of_discreteTopology.continuousOn
    · filter_upwards [isOpen_discrete {p} |>.mem_nhds (show p ∈ {p} from rfl)] with q hq
      intro _
      exact hq
  let a := δ / 8
  have ha : 0 < a := div_pos hδ (by norm_num)
  have haδ : 4 * a < δ := by dsimp [a]; linarith
  have haε : a ≤ ε := by linarith
  have hW : ContMDiff (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)).tangent ∞
      (fun q => (⟨q, W q⟩ : TangentBundle (J.prod (𝓡∂ 1)) S)) := by
    have hVr := contMDiff_restrict Y hV.contMDiffOn
    intro q
    exact contMDiffAt_mpullback_partialDiffeomorph e.toPartialDiffeomorph (by simp)
      (by trivial) (hVr (e q))
  have hz : ContMDiff J (J.prod (𝓡∂ 1)) ∞ z := by
    apply (ContMDiff.subtypeVal_comp_iff S z).mp
    exact contMDiff_id.prodMk contMDiff_const
  have hcomponents := contMDiff_equivTangentBundleProd.comp
    (((contMDiff_tangentSection_opens_iff S W).mp hW).comp hz)
  have hb : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun p => b p / a) := by
    have hs := DifferentialGeometry.Manifold.Interval.contMDiff_tangentCoordinateIcc.comp hcomponents.snd
    have hl : ContDiff ℝ ∞ (fun t : ℝ => -t / a) := by fun_prop
    exact hl.contMDiff.comp hs
  obtain ⟨L, _, hLinner, G, hGeq, hG, hout, hgerm, hzero, hdis, hbij, hheight, hfinite⟩ :=
    exists_outward_replacement_in_collar hδ hδε ha haδ Y hY e hi V hV hn
  have hGf := hfinite hTf hVf
  have hGi (x : M) (hx : G x = 0) : HasContinuousIsolatedZero I G x := by
    refine ⟨hx, ⟨univ, univ_mem, hG.continuous.continuousOn⟩, ?_⟩
    have hclosed := (show ({y | G y = 0} \ {x}).Finite from hGf.sdiff).isClosed
    filter_upwards [hclosed.isOpen_compl.mem_nhds
      (show x ∈ ({y | G y = 0} \ {x})ᶜ by simp)] with y hy
    intro hyG
    by_contra hne
    exact hy ⟨hyG, hne⟩
  have hGI (x : M) (hx : G x = 0) : I.IsInteriorPoint x := by
    by_contra h
    have hh := hout x ((I.isBoundaryPoint_iff_not_isInteriorPoint x).mpr h)
    rw [hx] at hh
    exact (lt_irrefl 0) hh
  have hχ := interiorIndexSum_eq_eulerChar_of_outward G hG hout hGf hGi hGI K
  subst G
  have hsum := interiorIndexSum_inwardCollar_patch_zeroDimensional J I ha haε S Y e V T (fun p => b p / a) L
    hLinner hheight hbij (hb.of_le (by simp)) hTi hVf hVi hVI hGf hGi hGI hzero hdis hgerm
  have hregion : {p | T p = 0 ∧ b p / a < 0} = {p | T p = 0 ∧ b p < 0} := by
    ext p
    apply and_congr_right
    intro _
    simpa only [zero_mul] using (div_lt_iff₀ ha : b p / a < 0 ↔ b p < 0 * a)
  rw [hregion] at hsum
  exact hsum.symm.trans hχ

end DifferentialGeometry.VectorField
