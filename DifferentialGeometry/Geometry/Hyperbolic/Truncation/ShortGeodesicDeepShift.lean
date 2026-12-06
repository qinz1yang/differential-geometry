module

public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicDeepFun
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicDeepSet
public import Mathlib.Algebra.Order.PUnit
public import DifferentialGeometry.Topology.Embedding.LocalDiffeomorph
public import DifferentialGeometry.Topology.Manifold.CollarStretch
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.PUnit
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.PUnit
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.AddGroupWithTop
import all Mathlib.Algebra.Order.PUnit
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.MinMax
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.Geometry.Hyperbolic

theorem coordImmersion :
    IsImmersion (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun u : EuclideanHalfSpace 1 => u.val 0) := by
  refine IsImmersionOfComplement.isImmersion (F := PUnit) ?_
  intro x
  let T := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)
  refine IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt
    (contMDiff_halfSpaceOneCoordinate.continuous.continuousAt)
    ((ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin 1)) PUnit).trans T) ?_
  intro y hy
  have hyr : y ∈ range (𝓡∂ 1) := by
    have := (extChartAt_target_subset_range x) hy
    exact this
  change (extChartAt 𝓘(ℝ, ℝ) ((fun u : EuclideanHalfSpace 1 => u.val 0) x))
      ((fun u : EuclideanHalfSpace 1 => u.val 0) ((extChartAt (𝓡∂ 1) x).symm y)) =
    T ((ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin 1)) PUnit) (y, 0))
  simp only [extChartAt_self_apply]
  have h1 : (extChartAt (𝓡∂ 1) x).symm y = (𝓡∂ 1).symm y := rfl
  have h2 : ((𝓡∂ 1).symm y).val = y :=
    (𝓡∂ 1).right_inv hyr
  rw [h1]
  change ((𝓡∂ 1).symm y).val 0 = _
  rw [h2]
  rfl

def translationDiffeomorph (b : ℝ) : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ where
  toEquiv := Equiv.addRight b
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

theorem shiftImmersion (b : ℝ) :
    IsImmersion (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun u : EuclideanHalfSpace 1 => u.val 0 + b) :=
  coordImmersion.comp_diffeomorph (translationDiffeomorph b)

theorem toYImmersion (b : ℝ) :
    IsImmersion halfCollarModel signedCollarModel ∞
      (fun q : CuspHalfSpace => (q.1, q.2.val 0 + b)) :=
  (IsImmersion.id (I := torusModel) (M := Topology.Torus) (n := ∞)).prodMap (shiftImmersion b)

def shift (b : ℝ) (q : CuspHalfSpace) : CuspHalfSpace :=
  (q.1, halfSpaceOneLift (q.2.val 0 + b))

theorem shift_height {b : ℝ} (hb : 0 ≤ b) (q : CuspHalfSpace) :
    (shift b q).2.val 0 = q.2.val 0 + b := by
  have h0 : (0 : ℝ) ≤ q.2.val 0 := q.2.2
  change max (q.2.val 0 + b) 0 = _
  exact max_eq_left (by linarith)

theorem continuous_shift (b : ℝ) : Continuous (shift b) := by
  refine continuous_fst.prodMk ?_
  have h1 : Continuous (fun q : CuspHalfSpace => q.2.val 0 + b) :=
    ((EuclideanSpace.proj 0).continuous.comp (continuous_subtype_val.comp continuous_snd)).add
      continuous_const
  exact Topology.Manifold.continuous_lift.comp h1

theorem isEmbedding_shift {b : ℝ} (hb : 0 ≤ b) : Topology.IsEmbedding (shift b) := by
  let r : CuspHalfSpace → CuspHalfSpace := fun q => (q.1, halfSpaceOneLift (q.2.val 0 - b))
  have hr : Continuous r := by
    refine continuous_fst.prodMk ?_
    have h1 : Continuous (fun q : CuspHalfSpace => q.2.val 0 - b) :=
      ((EuclideanSpace.proj 0).continuous.comp (continuous_subtype_val.comp continuous_snd)).sub
        continuous_const
    exact Topology.Manifold.continuous_lift.comp h1
  have hl : Function.LeftInverse r (shift b) := by
    intro q
    refine Prod.ext rfl ?_
    change halfSpaceOneLift ((shift b q).2.val 0 - b) = q.2
    rw [shift_height hb, add_sub_cancel_right]
    have h0 : (0 : ℝ) ≤ q.2.val 0 := q.2.2
    apply Subtype.ext
    ext i
    rw [Subsingleton.elim i 0]
    change max (q.2.val 0) 0 = _
    exact max_eq_left h0
  exact hl.isEmbedding hr (continuous_shift b)

variable {H : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation H)

def deepCuspMap (b : ℝ) (i : Fin T.count) : CuspHalfSpace → H.Carrier :=
  fun q => T.cuspMap i (shift b q)

def interiorLift :
    PartialDiffeomorph signedCollarModel halfCollarModel (Topology.Torus × ℝ) CuspHalfSpace ∞ :=
  DifferentialGeometry.Topology.PartialDiffeomorph.prod
    (Diffeomorph.refl torusModel Topology.Torus ∞).toPartialDiffeomorph halfSpaceOneInteriorDiffeomorph

theorem interiorLift_apply (y : Topology.Torus × ℝ) :
    interiorLift y = (y.1, halfSpaceOneLift y.2) := by
  simp [interiorLift, DifferentialGeometry.Topology.PartialDiffeomorph.prod,
    Diffeomorph.toPartialDiffeomorph, halfSpaceOneInteriorDiffeomorph]

theorem interiorLift_source :
    interiorLift.source = (univ : Set Topology.Torus) ×ˢ Ioi (0 : ℝ) := by
  have h1 : (Diffeomorph.refl torusModel Topology.Torus ∞).toPartialDiffeomorph.source = univ := rfl
  have h2 : halfSpaceOneInteriorDiffeomorph.source = Ioi (0 : ℝ) := rfl
  change (Diffeomorph.refl torusModel Topology.Torus ∞).toPartialDiffeomorph.source ×ˢ
    halfSpaceOneInteriorDiffeomorph.source = _
  rw [h1, h2]

theorem isSmoothEmbedding_deepCuspMap {b : ℝ} (hb : 0 < b) (i : Fin T.count) :
    IsSmoothEmbedding halfCollarModel (𝓡 3) ∞ (deepCuspMap T b i) := by
  refine ⟨?_, (T.cuspEmbedding i).isEmbedding.comp (isEmbedding_shift hb.le)⟩
  let θ : Topology.Torus × ℝ → H.Carrier := fun y => T.cuspMap i (y.1, halfSpaceOneLift y.2)
  have hθ : IsLocalDiffeomorphOn signedCollarModel (𝓡 3) ∞ θ
      (range fun q : CuspHalfSpace => (q.1, q.2.val 0 + b)) := by
    rintro ⟨y, q, rfl⟩
    have h0 : (0 : ℝ) ≤ q.2.val 0 := q.2.2
    have hy : (q.1, q.2.val 0 + b) ∈ interiorLift.source := by
      rw [interiorLift_source]
      exact ⟨trivial, show (0 : ℝ) < q.2.val 0 + b by linarith⟩
    have hd : interiorLift (q.1, q.2.val 0 + b) ∈ (cuspChartOfTruncation T i).source := by
      rw [cuspChart_source]
      change 0 < max (q.2.val 0 + b) 0
      exact lt_max_of_lt_left (by linarith)
    have h1 := PartialDiffeomorph.isLocalDiffeomorphAt halfCollarModel (𝓡 3) ∞
      (cuspChartOfTruncation T i) hd
    have h2 := PartialDiffeomorph.isLocalDiffeomorphAt signedCollarModel halfCollarModel ∞
      interiorLift hy
    have h3 := IsLocalDiffeomorphAt.comp (hf := h2) (hg := h1)
    have heq : ((cuspChartOfTruncation T i : CuspHalfSpace → H.Carrier) ∘ (interiorLift : Topology.Torus × ℝ → CuspHalfSpace)) = θ := by
      funext z
      change (cuspChartOfTruncation T i) (z.1, halfSpaceOneLift z.2) = T.cuspMap i (z.1, halfSpaceOneLift z.2)
      exact cuspChart_apply T i _
    rw [heq] at h3
    exact h3
  refine DifferentialGeometry.Topology.Manifold.isImmersion_of_isImmersionAt fun q => ?_
  have hf := (toYImmersion b).isImmersionAt q
  have hg := hθ ⟨_, ⟨q, rfl⟩⟩
  exact hf.isLocalDiffeomorphAt_comp_of_ne_zero hg (by simp)

theorem contMDiff_halfShift {b : ℝ} (hb : 0 ≤ b) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (fun u : EuclideanHalfSpace 1 => halfSpaceOneLift (u.val 0 + b)) := by
  have hF : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun u : EuclideanHalfSpace 1 => u.val 0 + b) :=
    contMDiff_halfSpaceOneCoordinate.add contMDiff_const
  have := contMDiffOn_halfSpaceOneLift.comp (hF.contMDiffOn (s := univ))
    (fun u _ => show (0 : ℝ) ≤ u.val 0 + b by have : (0 : ℝ) ≤ u.val 0 := u.2; linarith)
  exact contMDiffOn_univ.mp this

theorem mfderiv_halfShift {b : ℝ} (hb : 0 ≤ b) (u : EuclideanHalfSpace 1) :
    mfderiv (𝓡∂ 1) (𝓡∂ 1) (fun u : EuclideanHalfSpace 1 => halfSpaceOneLift (u.val 0 + b)) u =
      ContinuousLinearMap.id ℝ _ := by
  let T := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)
  let g : EuclideanHalfSpace 1 → EuclideanHalfSpace 1 := fun u => halfSpaceOneLift (u.val 0 + b)
  have hg : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ g := contMDiff_halfShift hb
  have hgd : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) g u := (hg u).mdifferentiableAt (by simp)
  have hc := hasMFDerivAt_halfSpaceOneCoordinate (g u)
  have hcomp := hc.comp u hgd.hasMFDerivAt
  have hid : (fun u' : EuclideanHalfSpace 1 => (g u').val 0) = fun u' => u'.val 0 + b := by
    funext u'
    have h0 : (0 : ℝ) ≤ u'.val 0 := u'.2
    change max (u'.val 0 + b) 0 = _
    exact max_eq_left (by linarith)
  have h1 : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun u' : EuclideanHalfSpace 1 => u'.val 0 + b) u
      T.toContinuousLinearMap := by
    have h5 := (hasMFDerivAt_halfSpaceOneCoordinate u).add (hasMFDerivAt_const b u)
    exact h5.congr_mfderiv (add_zero _)
  have h2 : T.toContinuousLinearMap.comp (mfderiv (𝓡∂ 1) (𝓡∂ 1) g u) = T.toContinuousLinearMap := by
    have h3 : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun u' : EuclideanHalfSpace 1 => (g u').val 0) u
        (T.toContinuousLinearMap.comp (mfderiv (𝓡∂ 1) (𝓡∂ 1) g u)) := by
      have := hcomp
      exact this
    rw [hid] at h3
    exact h3.mfderiv.symm.trans h1.mfderiv
  refine ContinuousLinearMap.ext fun v => ?_
  have := congrArg (fun L => L v) h2
  exact T.injective this

theorem mfderiv_shift {b : ℝ} (hb : 0 ≤ b) (p : CuspHalfSpace) :
    mfderiv halfCollarModel halfCollarModel (shift b) p = ContinuousLinearMap.id ℝ _ := by
  have hg : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1)
      (fun u : EuclideanHalfSpace 1 => halfSpaceOneLift (u.val 0 + b)) p.2 :=
    ((contMDiff_halfShift hb) p.2).mdifferentiableAt (by simp)
  have := mfderiv_prodMap (p := p) (f := (id : Topology.Torus → Topology.Torus))
    (g := fun u : EuclideanHalfSpace 1 => halfSpaceOneLift (u.val 0 + b))
    (show MDifferentiableAt torusModel torusModel (id : Topology.Torus → Topology.Torus) p.1 from mdifferentiableAt_id) hg
  rw [mfderiv_id, mfderiv_halfShift hb] at this
  exact this


namespace HyperbolicTruncation

variable {H : FiniteVolumeHyperbolicModel.{u}}

private theorem mem_deepSet_cuspMap' (T : HyperbolicTruncation H) {b : ℝ} (hb : 1 ≤ b)
    (i : Fin T.count) {q : CuspHalfSpace} (h0 : 0 < q.2.val 0) (h1 : q.2.val 0 ≤ b) :
    T.cuspMap i q ∈ deepSet T b := by
  change deepHeight T b _ ≤ 0
  rw [deepHeight_le_zero_iff T hb]
  intro j q' hq' hqq
  by_cases hij : j = i
  · subst hij
    have := (T.cuspEmbedding j).isEmbedding.injective hqq
    subst this
    exact h1
  · exfalso
    exact Set.disjoint_left.mp (T.cusp_disjoint hij) ⟨q', hqq⟩ ⟨q, rfl⟩

theorem deepCuspMap_zero (T : HyperbolicTruncation H) {b : ℝ} (i : Fin T.count) (x : Torus) :
    deepCuspMap T b i (x, halfZero) = T.cuspMap i (x, halfSpaceOneLift b) := by
  change T.cuspMap i (x, halfSpaceOneLift ((halfZero : EuclideanHalfSpace 1).val 0 + b)) = _
  have : (halfZero : EuclideanHalfSpace 1).val 0 = 0 := rfl
  rw [this, zero_add]

theorem range_deepCuspMap_subset (T : HyperbolicTruncation H) (b : ℝ) (i : Fin T.count) :
    range (deepCuspMap T b i) ⊆ range (T.cuspMap i) := by
  rintro _ ⟨q, rfl⟩
  exact ⟨shift b q, rfl⟩

theorem exists_deepCuspMap_of_tail (T : HyperbolicTruncation H) {b : ℝ} (hb : 0 ≤ b) (i : Fin T.count)
    {q : CuspHalfSpace} (hq : b ≤ q.2.val 0) :
    ∃ q' : CuspHalfSpace, deepCuspMap T b i q' = T.cuspMap i q := by
  have hb_keep := hb
  refine ⟨(q.1, halfSpaceOneLift (q.2.val 0 - b)), ?_⟩
  change T.cuspMap i (shift b _) = _
  congr 1
  refine Prod.ext rfl ?_
  change halfSpaceOneLift (((halfSpaceOneLift (q.2.val 0 - b)).val 0) + b) = q.2
  rw [DifferentialGeometry.Topology.Manifold.lift_val_of_nonneg (by linarith), sub_add_cancel]
  apply Subtype.ext
  ext j
  rw [Subsingleton.elim j 0]
  change max (q.2.val 0) 0 = _
  exact max_eq_left q.2.2

theorem deep_intersection (T : HyperbolicTruncation H) {b : ℝ} (hb : 2 ≤ b) (i : Fin T.count) :
    range (fun x : deepSet T b => x.val) ∩ range (deepCuspMap T b i) =
      range (fun x : Torus => deepCuspMap T b i (x, halfZero)) := by
  have hb0 : (0 : ℝ) ≤ b := by linarith
  ext p
  constructor
  · rintro ⟨⟨x, rfl⟩, q, hq⟩
    have hx := x.2
    have hq0 : 0 < (shift b q).2.val 0 := by
      rw [shift_height hb0]
      have : (0 : ℝ) ≤ q.2.val 0 := q.2.2
      linarith
    have hle := (deepHeight_le_zero_iff T (by linarith) x.val).mp hx i (shift b q) hq0 hq
    rw [shift_height hb0] at hle
    have hz : q.2.val 0 = 0 := le_antisymm (by linarith) q.2.2
    have hq2 : q.2 = halfZero := by
      apply Subtype.ext
      ext i
      rw [Subsingleton.elim i 0]
      exact hz
    refine ⟨q.1, ?_⟩
    rw [← hq]
    change T.cuspMap i (shift b (q.1, halfZero)) = T.cuspMap i (shift b q)
    congr 2
    exact Prod.ext rfl hq2.symm
  · rintro ⟨x, rfl⟩
    refine ⟨⟨⟨deepCuspMap T b i (x, halfZero), ?_⟩, rfl⟩, ⟨(x, halfZero), rfl⟩⟩
    rw [deepCuspMap_zero]
    apply mem_deepSet_cuspMap' T (by linarith) i
    · rw [DifferentialGeometry.Topology.Manifold.lift_val_of_nonneg hb0]; linarith
    · rw [DifferentialGeometry.Topology.Manifold.lift_val_of_nonneg hb0]

theorem deep_exhausts (T : HyperbolicTruncation H) {b : ℝ} (hb : 2 ≤ b) :
    range (fun x : deepSet T b => x.val) ∪ ⋃ i, range (deepCuspMap T b i) = univ := by
  have hb0 : (0 : ℝ) ≤ b := by linarith
  ext p
  simp only [mem_union, mem_iUnion, mem_univ, iff_true]
  by_cases hp : p ∈ deepSet T b
  · exact Or.inl ⟨⟨p, hp⟩, rfl⟩
  · right
    have hp' : ¬ deepHeight T b p ≤ 0 := hp
    rw [deepHeight_le_zero_iff T (by linarith)] at hp'
    push Not at hp'
    obtain ⟨i, q, hq0, hqp, hqb⟩ := hp'
    obtain ⟨q', hq'⟩ := exists_deepCuspMap_of_tail T hb0 i (le_of_lt hqb)
    exact ⟨i, q', by rw [hq', hqp]⟩

end HyperbolicTruncation

end DifferentialGeometry.Geometry.Hyperbolic
