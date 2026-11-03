module

public import DifferentialGeometry.External.CanonicalTopology.LinearAlgebra.Orientation
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.CliffordGluing
public import Mathlib.RingTheory.TotallySplit
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.LinearAlgebra.Ray
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Metric Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold
universe u

theorem orientation_map_symm_eq_neg_of_det_neg {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {n : ℕ} (hV : Fintype.card (Fin n) = Module.finrank ℝ V)
    (A B : V ≃ₗ[ℝ] W) (o : Orientation ℝ W (Fin n))
    (h : LinearMap.det ((A.trans B.symm : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) < 0) :
    Orientation.map (Fin n) A.symm o = -Orientation.map (Fin n) B.symm o := by
  have hA : A.symm = B.symm.trans (A.trans B.symm).symm := by
    ext w
    simp
  rw [hA, DifferentialGeometry.orientation_map_trans, Orientation.map_eq_neg_iff_det_neg _ _ hV,
    LinearEquiv.det_coe_symm]
  exact inv_lt_zero.mpr h

theorem det_trans_symm_eq_det {V T W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup T]
    [Module ℝ T] [AddCommGroup W] [Module ℝ W] (A B : V ≃ₗ[ℝ] W) (J : V ≃ₗ[ℝ] T)
    (P : T →ₗ[ℝ] T) (S : T →ₗ[ℝ] W) (hA : ∀ v, A v = S (P (J v))) (hB : ∀ v, B v = S (J v)) :
    LinearMap.det ((A.trans B.symm : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) = LinearMap.det P := by
  have heq : ((A.trans B.symm : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) =
      ((J.symm : T ≃ₗ[ℝ] V) : T →ₗ[ℝ] V) ∘ₗ P ∘ₗ ((J.symm.symm : V ≃ₗ[ℝ] T) : V →ₗ[ℝ] T) := by
    ext v
    apply B.injective
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      LinearMap.comp_apply, LinearEquiv.symm_symm]
    rw [hA, hB, LinearEquiv.apply_symm_apply]
  rw [heq, LinearMap.det_conj]

theorem det_prodMap_id_neg (E : Type*) [AddCommGroup E] [Module ℝ E] [Module.Free ℝ E]
    [Module.Finite ℝ E] :
    LinearMap.det ((LinearMap.id : E →ₗ[ℝ] E).prodMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)) = -1 := by
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, ← neg_one_smul ℝ LinearMap.id,
    LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]

def seamReflection (y : Torus × ℝ) : Torus × ℝ := (y.1, -y.2)

theorem contMDiff_seamReflection :
    ContMDiff signedCollarModel signedCollarModel ∞ seamReflection :=
  contMDiff_fst.prodMk contMDiff_snd.neg

theorem mfderiv_neg_real_apply (x w : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun y : ℝ => -y) x w = -w := by
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (fun y : ℝ => -y) x w = -w
  have h : HasFDerivAt (fun y : ℝ => -y) (-ContinuousLinearMap.id ℝ ℝ) x := (hasFDerivAt_id x).neg
  rw [h.fderiv]
  rfl

theorem mfderiv_seamReflection_apply (y : Torus × ℝ) (w : TangentSpace signedCollarModel y) :
    mfderiv signedCollarModel signedCollarModel seamReflection y w = (w.1, -w.2) := by
  have h : seamReflection = Prod.map id (fun s : ℝ => -s) := rfl
  rw [h, mfderiv_prodMap mdifferentiableAt_id
    ((contDiff_neg.contMDiff (n := ∞)).mdifferentiableAt (by simp))]
  change (mfderiv torusModel torusModel id y.1 w.1,
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => -s) y.2 w.2) = (w.1, -w.2)
  rw [mfderiv_id, mfderiv_neg_real_apply]
  rfl

def halfCollarHeight (q : Torus × EuclideanHalfSpace 1) : Torus × ℝ := (q.1, q.2.val 0)

theorem contMDiff_halfCollarHeight :
    ContMDiff halfCollarModel signedCollarModel ∞ halfCollarHeight :=
  contMDiff_fst.prodMk (Manifold.contMDiff_halfSpaceOneCoordinate.comp contMDiff_snd)

def partialDiffeomorphSumInl {E H M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace M'] [ChartedSpace H M'] [Nonempty M] :
    PartialDiffeomorph I I M (M ⊕ M') ∞ where
  toFun := Sum.inl
  invFun := Sum.elim id (fun _ => Classical.arbitrary M)
  source := univ
  target := range Sum.inl
  map_source' x _ := mem_range_self x
  map_target' _ _ := mem_univ _
  left_inv' _ _ := rfl
  right_inv' := by
    rintro _ ⟨x, rfl⟩
    rfl
  open_source := isOpen_univ
  open_target := isOpen_range_inl
  contMDiffOn_toFun := ContMDiff.inl.contMDiffOn
  contMDiffOn_invFun := (ContMDiff.sumElim contMDiff_id contMDiff_const).contMDiffOn

def partialDiffeomorphSumInr {E H M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace M'] [ChartedSpace H M'] [Nonempty M'] :
    PartialDiffeomorph I I M' (M ⊕ M') ∞ where
  toFun := Sum.inr
  invFun := Sum.elim (fun _ => Classical.arbitrary M') id
  source := univ
  target := range Sum.inr
  map_source' x _ := mem_range_self x
  map_target' _ _ := mem_univ _
  left_inv' _ _ := rfl
  right_inv' := by
    rintro _ ⟨x, rfl⟩
    rfl
  open_source := isOpen_univ
  open_target := isOpen_range_inr
  contMDiffOn_toFun := ContMDiff.inr.contMDiffOn
  contMDiffOn_invFun := (ContMDiff.sumElim contMDiff_const contMDiff_id).contMDiffOn

instance : Nonempty solidTorusSet.{u} := ⟨cliffordTorusPoint 1⟩

def cliffordLeftCollar :
    PartialDiffeomorph halfCollarModel (𝓡∂ 3) (Torus × EuclideanHalfSpace 1) CliffordCut.{u} ∞ :=
  solidTorusCollar.trans partialDiffeomorphSumInl

def cliffordRightCollar :
    PartialDiffeomorph halfCollarModel (𝓡∂ 3) (Torus × EuclideanHalfSpace 1) CliffordCut.{u} ∞ :=
  solidTorusCollar.trans partialDiffeomorphSumInr

theorem cliffordLeftCollar_apply (q : Torus × EuclideanHalfSpace 1) :
    cliffordLeftCollar.{u} q = Sum.inl (solidTorusCollar q) := rfl

theorem cliffordRightCollar_apply (q : Torus × EuclideanHalfSpace 1) :
    cliffordRightCollar.{u} q = Sum.inr (solidTorusCollar q) := rfl

theorem cliffordLeftCollar_source : cliffordLeftCollar.{u}.source = halfCollarSource := by
  change solidTorusCollar.{u}.source ∩ _ ⁻¹' univ = _
  rw [preimage_univ, inter_univ]
  rfl

theorem cliffordRightCollar_source : cliffordRightCollar.{u}.source = halfCollarSource := by
  change solidTorusCollar.{u}.source ∩ _ ⁻¹' univ = _
  rw [preimage_univ, inter_univ]
  rfl

theorem sphereSwap_cliffordSeamMap_swap (t : Torus) {s : ℝ} (h₁ : -1 ≤ s) (h₂ : s ≤ 1) :
    sphereSwap (cliffordSeamMap.{u} (t.swap, -s)) = cliffordSeamMap (t, s) := by
  have hs : seamClamp s = s := seamClamp_of_mem h₁ h₂
  have hs' : seamClamp (-s) = -s := seamClamp_of_mem (by linarith) (by linarith)
  apply sphere_ext
  · rw [sphereFirst_sphereSwap, sphereSecond_cliffordSeamMap, sphereFirst_cliffordSeamMap]
    change seamSecond (-s) • (t.1 : ℂ) = seamFirst s • (t.1 : ℂ)
    rw [seamSecond, seamFirst, hs, hs', sub_neg_eq_add]
  · rw [sphereSecond_sphereSwap, sphereFirst_cliffordSeamMap, sphereSecond_cliffordSeamMap]
    change seamFirst (-s) • (t.2 : ℂ) = seamSecond s • (t.2 : ℂ)
    rw [seamSecond, seamFirst, hs, hs', ← sub_eq_add_neg]

def cliffordRightCollarSwapped :
    PartialDiffeomorph halfCollarModel (𝓡∂ 3) (Torus × EuclideanHalfSpace 1) CliffordCut.{u} ∞ :=
  (cliffordMatching.prodCongr
    (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞)).toPartialDiffeomorph.trans
    cliffordRightCollar

theorem cliffordRightCollarSwapped_apply (q : Torus × EuclideanHalfSpace 1) :
    cliffordRightCollarSwapped.{u} q = cliffordRightCollar (cliffordMatching q.1, q.2) := by
  rw [cliffordRightCollarSwapped]
  rfl

theorem cliffordFold_cliffordLeftCollar :
    cliffordFold ∘ cliffordLeftCollar.{u} = cliffordSeam ∘ seamReflection ∘ halfCollarHeight :=
  rfl

theorem cliffordFold_cliffordRightCollarSwapped_eventuallyEq (t : Torus) :
    cliffordFold ∘ cliffordRightCollarSwapped.{u} =ᶠ[𝓝 (t, halfZero)]
      cliffordSeam ∘ halfCollarHeight := by
  have hopen : IsOpen halfCollarSource := by
    rw [← cliffordLeftCollar_source.{u}]
    exact cliffordLeftCollar.open_source
  filter_upwards [hopen.mem_nhds (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.zero_mem_halfCollarSource t)] with q hq
  have hq' : q.2.val 0 < 1 := hq
  have h0 : 0 ≤ q.2.val 0 := q.2.2
  change sphereSwap (cliffordSeamMap ((cliffordMatching q.1), -q.2.val 0)) =
    cliffordSeamMap (q.1, q.2.val 0)
  rw [cliffordMatching_apply]
  exact sphereSwap_cliffordSeamMap_swap q.1 (by linarith) hq'.le

theorem finrank_halfCollarTangent (q : Torus × EuclideanHalfSpace 1) :
    Fintype.card (Fin 3) = Module.finrank ℝ (TangentSpace halfCollarModel q) := by
  change 3 = Module.finrank ℝ
    ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1))
  rw [Module.finrank_prod, Module.finrank_prod, finrank_euclideanSpace_fin]

theorem halfCollarHeight_mem_cliffordSeam_source (t : Torus) :
    halfCollarHeight (t, halfZero) ∈ cliffordSeam.{u}.source := by
  change -1 < halfZero.val 0 ∧ halfZero.val 0 < 1
  rw [show halfZero.val 0 = 0 from rfl]
  norm_num

theorem seamReflection_halfCollarHeight_zero (t : Torus) :
    seamReflection (halfCollarHeight (t, halfZero)) = halfCollarHeight (t, halfZero) := by
  change (t, -halfZero.val 0) = (t, halfZero.val 0)
  rw [show halfZero.val 0 = 0 from rfl, neg_zero]

theorem mfderiv_cliffordSeam_congr (y₁ y₂ : Torus × ℝ) (h : y₁ = y₂)
    (w : TangentSpace signedCollarModel y₁) :
    mfderiv signedCollarModel (𝓡 3) cliffordSeam.{u} y₁ w =
      mfderiv signedCollarModel (𝓡 3) cliffordSeam.{u} y₂ w := by
  subst h
  rfl

theorem mfderiv_cliffordFold_leftCollar_apply (t : Torus)
    (v : TangentSpace halfCollarModel ((t, halfZero) : Torus × EuclideanHalfSpace 1)) :
    mfderiv (𝓡∂ 3) (𝓡 3) cliffordFold (cliffordLeftCollar.{u} (t, halfZero))
      (mfderiv halfCollarModel (𝓡∂ 3) cliffordLeftCollar.{u} (t, halfZero) v) =
      mfderiv signedCollarModel (𝓡 3) cliffordSeam.{u} (halfCollarHeight (t, halfZero))
        (mfderiv signedCollarModel signedCollarModel seamReflection (halfCollarHeight (t, halfZero))
          (mfderiv halfCollarModel signedCollarModel halfCollarHeight (t, halfZero) v)) := by
  have hq0 : ((t, halfZero) : Torus × EuclideanHalfSpace 1) ∈ cliffordLeftCollar.{u}.source := by
    rw [cliffordLeftCollar_source]
    exact DifferentialGeometry.Topology.ThreeManifold.GraphManifold.zero_mem_halfCollarSource t
  have hy0 := halfCollarHeight_mem_cliffordSeam_source.{u} t
  have hfold : MDifferentiableAt (𝓡∂ 3) (𝓡 3) cliffordFold (cliffordLeftCollar.{u} (t, halfZero)) :=
    contMDiff_cliffordFold.mdifferentiableAt (by simp)
  have hl : MDifferentiableAt halfCollarModel (𝓡∂ 3) cliffordLeftCollar.{u} (t, halfZero) :=
    cliffordLeftCollar.mdifferentiableAt (by simp) hq0
  have hj : MDifferentiableAt halfCollarModel signedCollarModel halfCollarHeight (t, halfZero) :=
    contMDiff_halfCollarHeight.mdifferentiableAt (by simp)
  have hρ : MDifferentiableAt signedCollarModel signedCollarModel seamReflection
      (halfCollarHeight (t, halfZero)) :=
    contMDiff_seamReflection.mdifferentiableAt (by simp)
  have hS : MDifferentiableAt signedCollarModel (𝓡 3) cliffordSeam.{u}
      (seamReflection (halfCollarHeight (t, halfZero))) := by
    rw [seamReflection_halfCollarHeight_zero]
    exact cliffordSeam.mdifferentiableAt (by simp) hy0
  have e1 := DFunLike.congr_fun (mfderiv_comp (t, halfZero) hfold hl) v
  have e2 := DFunLike.congr_fun (mfderiv_comp (t, halfZero) hS (hρ.comp (t, halfZero) hj)) v
  have e3 := DFunLike.congr_fun (mfderiv_comp (t, halfZero) hρ hj) v
  rw [cliffordFold_cliffordLeftCollar] at e1
  exact ((e1.symm.trans e2).trans (congrArg (mfderiv signedCollarModel (𝓡 3) cliffordSeam
    (seamReflection (halfCollarHeight (t, halfZero)))) e3)).trans
      (mfderiv_cliffordSeam_congr _ _ (seamReflection_halfCollarHeight_zero t) _)

theorem mfderiv_cliffordFold_rightCollar_apply (t : Torus)
    (v : TangentSpace halfCollarModel ((t, halfZero) : Torus × EuclideanHalfSpace 1)) :
    mfderiv (𝓡∂ 3) (𝓡 3) cliffordFold (cliffordRightCollarSwapped.{u} (t, halfZero))
      (mfderiv halfCollarModel (𝓡∂ 3) cliffordRightCollarSwapped.{u} (t, halfZero) v) =
      mfderiv signedCollarModel (𝓡 3) cliffordSeam.{u} (halfCollarHeight (t, halfZero))
        (mfderiv halfCollarModel signedCollarModel halfCollarHeight (t, halfZero) v) := by
  have hq0 : ((t, halfZero) : Torus × EuclideanHalfSpace 1) ∈
      cliffordRightCollarSwapped.{u}.source := by
    refine ⟨mem_univ _, ?_⟩
    change (cliffordMatching t, halfZero) ∈ cliffordRightCollar.{u}.source
    rw [cliffordRightCollar_source]
    exact DifferentialGeometry.Topology.ThreeManifold.GraphManifold.zero_mem_halfCollarSource _
  have hy0 := halfCollarHeight_mem_cliffordSeam_source.{u} t
  have hfold : MDifferentiableAt (𝓡∂ 3) (𝓡 3) cliffordFold
      (cliffordRightCollarSwapped.{u} (t, halfZero)) :=
    contMDiff_cliffordFold.mdifferentiableAt (by simp)
  have hr : MDifferentiableAt halfCollarModel (𝓡∂ 3) cliffordRightCollarSwapped.{u}
      (t, halfZero) :=
    cliffordRightCollarSwapped.mdifferentiableAt (by simp) hq0
  have hj : MDifferentiableAt halfCollarModel signedCollarModel halfCollarHeight (t, halfZero) :=
    contMDiff_halfCollarHeight.mdifferentiableAt (by simp)
  have hS : MDifferentiableAt signedCollarModel (𝓡 3) cliffordSeam.{u}
      (halfCollarHeight (t, halfZero)) :=
    cliffordSeam.mdifferentiableAt (by simp) hy0
  have e1 := DFunLike.congr_fun (mfderiv_comp (t, halfZero) hfold hr) v
  have e2 := DFunLike.congr_fun (mfderiv_comp (t, halfZero) hS hj) v
  have e4 := DFunLike.congr_fun (Filter.EventuallyEq.mfderiv_eq (I := halfCollarModel)
    (I' := 𝓡 3) (cliffordFold_cliffordRightCollarSwapped_eventuallyEq.{u} t)) v
  exact (e1.symm.trans e4).trans e2

private theorem orientation_pullback_reflection {V T W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup T] [Module ℝ T]
    [AddCommGroup W] [Module ℝ W] {n : ℕ}
    (hV : Fintype.card (Fin n) = Module.finrank ℝ V)
    (L R : V ≃ₗ[ℝ] W) (D₁ D₂ : W ≃ₗ[ℝ] W) (S : T ≃ₗ[ℝ] W)
    (P : T →ₗ[ℝ] T) (j : V →ₗ[ℝ] T) (o : Orientation ℝ W (Fin n))
    (hL : ∀ v, D₁ (L v) = S (P (j v))) (hR : ∀ v, D₂ (R v) = S (j v))
    (hP : LinearMap.det P < 0) :
    Orientation.map (Fin n) L.symm (Orientation.map (Fin n) D₁.symm o) =
      -Orientation.map (Fin n) R.symm (Orientation.map (Fin n) D₂.symm o) := by
  let A : V ≃ₗ[ℝ] W := L.trans D₁
  let B : V ≃ₗ[ℝ] W := R.trans D₂
  let J : V ≃ₗ[ℝ] T := B.trans S.symm
  have hJ : ∀ v : V, J v = j v := by
    intro v
    apply S.injective
    exact (S.apply_symm_apply (B v)).trans (hR v)
  have hA : ∀ v : V, A v = S.toLinearMap (P (J v)) := by
    intro v
    exact (hL v).trans (congrArg (fun w : T => S (P w)) (hJ v).symm)
  have hB : ∀ v : V, B v = S.toLinearMap (J v) := by
    intro v
    exact (hR v).trans (congrArg S (hJ v).symm)
  have hdet : LinearMap.det ((A.trans B.symm : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) < 0 := by
    calc
      LinearMap.det ((A.trans B.symm : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) = LinearMap.det P :=
        det_trans_symm_eq_det A B J P S.toLinearMap hA hB
      _ < 0 := hP
  have hdetBA : LinearMap.det ((B.trans A.symm : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) < 0 := by
    have hsymm : (B.trans A.symm : V ≃ₗ[ℝ] V) = (A.trans B.symm).symm := by
      ext v
      rfl
    rw [hsymm, LinearEquiv.det_coe_symm]
    exact inv_lt_zero.mpr hdet
  have key := (Orientation.map_eq_neg_iff_det_neg
    (x := Orientation.map (Fin n) B.symm o) (f := B.trans A.symm) hV).mpr hdetBA
  have hA' : A.symm = D₁.symm.trans L.symm := LinearEquiv.ext fun _ => rfl
  have hB' : B.symm = D₂.symm.trans R.symm := LinearEquiv.ext fun _ => rfl
  have hleft : Orientation.map (Fin n) (B.trans A.symm)
      (Orientation.map (Fin n) B.symm o) =
      Orientation.map (Fin n) L.symm (Orientation.map (Fin n) D₁.symm o) := by
    calc
      Orientation.map (Fin n) (B.trans A.symm) (Orientation.map (Fin n) B.symm o)
          = Orientation.map (Fin n) A.symm
              (Orientation.map (Fin n) B (Orientation.map (Fin n) B.symm o)) :=
            DifferentialGeometry.orientation_map_trans B A.symm _
      _ = Orientation.map (Fin n) A.symm o := by
            congr 1
            simpa only [Orientation.map_symm] using
              (Orientation.map (Fin n) B).apply_symm_apply o
      _ = Orientation.map (Fin n) L.symm (Orientation.map (Fin n) D₁.symm o) := by
            rw [hA', DifferentialGeometry.orientation_map_trans]
  have hright : Orientation.map (Fin n) B.symm o =
      Orientation.map (Fin n) R.symm (Orientation.map (Fin n) D₂.symm o) := by
    rw [hB', DifferentialGeometry.orientation_map_trans]
  exact hleft.symm.trans (key.trans (congrArg Neg.neg hright))

theorem cliffordReversing :
    ReversesBoundaryOrientation cliffordCutCarrier.{u} cliffordLeftCollar
      (fun p => cliffordRightCollar (cliffordMatching p.1, p.2)) := by
  have closed :
      ReversesBoundaryOrientation cliffordCutCarrier.{u} cliffordLeftCollar
        (fun p => cliffordRightCollar (cliffordMatching p.1, p.2)) := by
    intro t
    let q0 : Torus × EuclideanHalfSpace 1 := (t, halfZero)
    have hq0l : q0 ∈ cliffordLeftCollar.{u}.source := by
      rw [cliffordLeftCollar_source]
      exact DifferentialGeometry.Topology.ThreeManifold.GraphManifold.zero_mem_halfCollarSource t
    have hq0r : q0 ∈ cliffordRightCollarSwapped.{u}.source := by
      refine ⟨mem_univ _, ?_⟩
      change (cliffordMatching t, halfZero) ∈ cliffordRightCollar.{u}.source
      rw [cliffordRightCollar_source]
      exact DifferentialGeometry.Topology.ThreeManifold.GraphManifold.zero_mem_halfCollarSource _
    have hl := cliffordLeftCollar.{u}.isLocalDiffeomorphAt halfCollarModel (𝓡∂ 3) ∞ hq0l
    have hr := cliffordRightCollarSwapped.{u}.isLocalDiffeomorphAt halfCollarModel (𝓡∂ 3) ∞ hq0r
    let L : TangentSpace halfCollarModel q0 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (hl.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
    let R : TangentSpace halfCollarModel q0 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (hr.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
    refine ⟨L, R, fun v => rfl, fun v => rfl, ?_⟩
    have hL : ∀ v : TangentSpace halfCollarModel q0,
        L v = mfderiv halfCollarModel (𝓡∂ 3) cliffordLeftCollar.{u} q0 v := fun _ => rfl
    have hR : ∀ v : TangentSpace halfCollarModel q0,
        R v = mfderiv halfCollarModel (𝓡∂ 3) cliffordRightCollarSwapped.{u} q0 v := fun _ => rfl
    change TangentSpace halfCollarModel q0 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) at L R
    let D : (x : CliffordCut.{u}) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      fun x => (Manifold.differentialEquivOfBijective (𝓡∂ 3) (𝓡 3) cliffordFold
        mfderiv_cliffordFold_bijective x).toLinearEquiv
    have hD : ∀ (x : CliffordCut.{u}) (v : EuclideanSpace ℝ (Fin 3)),
        D x v = mfderiv (𝓡∂ 3) (𝓡 3) cliffordFold x v := fun _ _ => rfl
    have hO : ∀ x : CliffordCut.{u}, cliffordCutOrientation.orientation x =
        Orientation.map (Fin 3) (D x).symm
          (standardThreeSphereLift.{u}.orientation.orientation (cliffordFold x)) := by
      intro x
      rw [← orientation_map_cliffordCutOrientation x]
      exact (Equiv.symm_apply_apply (Orientation.map (Fin 3) (D x)) _).symm
    let y0 : Torus × ℝ := halfCollarHeight q0
    have hS := cliffordSeam.{u}.isLocalDiffeomorphAt signedCollarModel (𝓡 3) ∞
      (halfCollarHeight_mem_cliffordSeam_source.{u} t)
    let dS : TangentSpace signedCollarModel y0 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (hS.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
    have hdS : ∀ w : TangentSpace signedCollarModel y0,
        dS w = mfderiv signedCollarModel (𝓡 3) cliffordSeam.{u} y0 w := fun _ => rfl
    change TangentSpace signedCollarModel y0 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) at dS
    have hleft : ∀ v : TangentSpace halfCollarModel q0,
        D (cliffordLeftCollar q0) (L v) = dS
          (mfderiv signedCollarModel signedCollarModel seamReflection y0
            (mfderiv halfCollarModel signedCollarModel halfCollarHeight q0 v)) := by
      intro v
      exact (hD _ (L v)).trans ((congrArg
        (mfderiv (𝓡∂ 3) (𝓡 3) cliffordFold (cliffordLeftCollar q0)) (hL v)).trans
          ((mfderiv_cliffordFold_leftCollar_apply t v).trans (hdS _).symm))
    have hright : ∀ v : TangentSpace halfCollarModel q0,
        D (cliffordRightCollarSwapped q0) (R v) = dS
          (mfderiv halfCollarModel signedCollarModel halfCollarHeight q0 v) := by
      intro v
      exact (hD _ (R v)).trans ((congrArg
        (mfderiv (𝓡∂ 3) (𝓡 3) cliffordFold (cliffordRightCollarSwapped q0)) (hR v)).trans
          ((mfderiv_cliffordFold_rightCollar_apply t v).trans (hdS _).symm))
    let P : TangentSpace signedCollarModel y0 →ₗ[ℝ] TangentSpace signedCollarModel y0 :=
      (LinearMap.id : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →ₗ[ℝ] _).prodMap
        (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    have hpt : cliffordFold (cliffordRightCollarSwapped.{u} q0) =
        cliffordFold (cliffordLeftCollar.{u} q0) := by
      change sphereSwap (cliffordTorusPoint (cliffordMatching t)).val =
        (cliffordTorusPoint t).val
      rw [sphereSwap_cliffordTorusPoint, cliffordMatching_apply, Prod.swap_swap]
    have hOS : ∀ p₁ p₂ : SphereCarrier.{u}, p₁ = p₂ →
        standardThreeSphereLift.{u}.orientation.orientation p₁ =
          standardThreeSphereLift.{u}.orientation.orientation p₂ := by
      rintro _ _ rfl
      rfl
    let j : TangentSpace halfCollarModel q0 →ₗ[ℝ] TangentSpace signedCollarModel y0 :=
      (mfderiv halfCollarModel signedCollarModel halfCollarHeight q0).toLinearMap
    have hLP : ∀ v : TangentSpace halfCollarModel q0,
        D (cliffordLeftCollar q0) (L v) = dS (P (j v)) := by
      intro v
      exact (hleft v).trans (congrArg dS (mfderiv_seamReflection_apply _ _))
    have hRP : ∀ v : TangentSpace halfCollarModel q0,
        D (cliffordRightCollarSwapped q0) (R v) = dS (j v) := hright
    have hPdet : LinearMap.det P = -1 :=
      det_prodMap_id_neg (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    have hP : LinearMap.det P < 0 := hPdet.trans_lt (by norm_num)
    let o : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3) :=
      standardThreeSphereLift.{u}.orientation.orientation (cliffordFold (cliffordLeftCollar q0))
    have hOL : cliffordCutOrientation.orientation (cliffordLeftCollar q0) =
        Orientation.map (Fin 3) (D (cliffordLeftCollar q0)).symm o := hO _
    have hOR : cliffordCutOrientation.orientation (cliffordRightCollarSwapped q0) =
        Orientation.map (Fin 3) (D (cliffordRightCollarSwapped q0)).symm o :=
      (hO _).trans (congrArg (Orientation.map (Fin 3)
        (D (cliffordRightCollarSwapped q0)).symm) (hOS _ _ hpt))
    have key :
        Orientation.map (Fin 3) L.symm
            (Orientation.map (Fin 3) (D (cliffordLeftCollar q0)).symm o) =
          -Orientation.map (Fin 3) R.symm
            (Orientation.map (Fin 3) (D (cliffordRightCollarSwapped q0)).symm o) :=
      orientation_pullback_reflection
        (V := TangentSpace halfCollarModel q0) (T := TangentSpace signedCollarModel y0)
        (W := EuclideanSpace ℝ (Fin 3)) (n := 3)
        (finrank_halfCollarTangent q0) L R (D (cliffordLeftCollar q0))
        (D (cliffordRightCollarSwapped q0)) dS P j o hLP hRP hP
    have result :
        Orientation.map (Fin 3) L.symm
            (cliffordCutOrientation.orientation (cliffordLeftCollar q0)) =
          -Orientation.map (Fin 3) R.symm
            (cliffordCutOrientation.orientation (cliffordRightCollarSwapped q0)) :=
      (congrArg (Orientation.map (Fin 3) L.symm) hOL).trans
        (key.trans (congrArg (fun z => -Orientation.map (Fin 3) R.symm z) hOR).symm)
    exact result
  exact closed
end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
