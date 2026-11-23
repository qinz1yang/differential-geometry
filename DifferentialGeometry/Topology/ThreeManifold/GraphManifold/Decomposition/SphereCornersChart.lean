module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimCornerScale
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCircleBase
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import DifferentialGeometry.Geometry.Coordinates.StereographicHeight
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCornerFunctions
public import DifferentialGeometry.Analysis.Calculus.LinearIndependentFunctionals

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local notation "E2" => EuclideanSpace ℝ (Fin 2)

def circCoordL : Bool → (E2 →L[ℝ] ℝ)
  | false => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp sphereCircleEquiv.toContinuousLinearMap
  | true => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp sphereCircleEquiv.toContinuousLinearMap

theorem circCoordL_false (p : E2) : circCoordL false p = (sphereCircleEquiv p).1 :=
  rfl

theorem circCoordL_true (p : E2) : circCoordL true p = (sphereCircleEquiv p).2 :=
  rfl

theorem circCoordL_mem_wide (a : Bool) (c : sphereCircleBaseOpens) :
    circCoordL a c.val ∈ sphereCircleWide := by
  cases a
  · exact c.2.1
  · exact c.2.2

theorem circCoordL_pos (a : Bool) (c : sphereCircleBaseOpens) : 0 < circCoordL a c.val :=
  sphereCircleWide_pos (circCoordL_mem_wide a c)

theorem circCoordL_symm (a : Bool) (u v : ℝ) :
    circCoordL a (sphereCircleEquiv.symm (u, v)) = if a then v else u := by
  cases a <;> simp [circCoordL]

private theorem surjective_circCoordL_base :
    Surjective fun w : E2 => (circCoordL false w, circCoordL true w) := by
  intro q
  refine ⟨sphereCircleEquiv.symm q, ?_⟩
  simp [circCoordL_false, circCoordL_true]

private theorem linearIndependent_circCoordL_base :
    LinearIndependent ℝ ![circCoordL false, circCoordL true] :=
  linearIndependent_of_surjective_prod (circCoordL false) (circCoordL true)
    surjective_circCoordL_base

private theorem linearIndependent_circCoordL_smul_pair {L L' : E2 →L[ℝ] ℝ}
    (h : LinearIndependent ℝ ![L, L']) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    LinearIndependent ℝ ![α • L, β • L'] :=
  (LinearIndependent.pair_smul_smul_iff (isUnit_iff_ne_zero.mpr hα)
    (isUnit_iff_ne_zero.mpr hβ)).2 h

private theorem surjective_circCoordL_pair {a a' : Bool} (h : a ≠ a') {α β : ℝ} (hα : α ≠ 0)
    (hβ : β ≠ 0) : Surjective fun w : E2 => ((α • circCoordL a) w, (β • circCoordL a') w) := by
  have hLI : LinearIndependent ℝ ![α • circCoordL a, β • circCoordL a'] := by
    cases a <;> cases a'
    · exact absurd rfl h
    · exact linearIndependent_circCoordL_smul_pair linearIndependent_circCoordL_base hα hβ
    · exact linearIndependent_circCoordL_smul_pair
        (LinearIndependent.pair_symm_iff.mp linearIndependent_circCoordL_base) hα hβ
    · exact absurd rfl h
  simpa only using surjective_prod_of_linearIndependent
    (α • circCoordL a) (β • circCoordL a') hLI

theorem circCoordL_combination_eq_zero {α β : ℝ}
    (h : α • circCoordL false + β • circCoordL true = 0) : α = 0 ∧ β = 0 :=
  (LinearIndependent.pair_iff.mp linearIndependent_circCoordL_base) α β h

theorem circCoordL_smul_ne_zero (a : Bool) {α : ℝ} (hα : α ≠ 0) : α • circCoordL a ≠ 0 := by
  intro h
  cases a
  · have := (circCoordL_combination_eq_zero (α := α) (β := 0) (by rw [h, zero_smul, add_zero])).1
    exact hα this
  · have := (circCoordL_combination_eq_zero (α := 0) (β := α) (by rw [h, zero_smul, zero_add])).2
    exact hα this

theorem hasMFDerivAt_circAxis (g : ℝ → ℝ) (a : Bool) (c : sphereCircleBaseOpens) {g' : ℝ}
    (hg : HasDerivAt g g' (circCoordL a c.val)) :
    HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun c : sphereCircleBaseOpens => g (circCoordL a c.val)) c
      (g' • circCoordL a) := by
  have hF : HasFDerivAt (fun p : E2 => g (circCoordL a p)) (g' • circCoordL a) c.val := by
    have h := hg.hasFDerivAt.comp c.val (circCoordL a).hasFDerivAt
    refine h.congr_fderiv ?_
    ext v
    simp [smul_eq_mul, mul_comm]
  have hM : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun p : E2 => g (circCoordL a p)) c.val
      (g' • circCoordL a) := hasMFDerivAt_iff_hasFDerivAt.2 hF
  exact hM.comp c (hasMFDerivAt_subtype_val (I := 𝓡 2) sphereCircleBaseOpens c)

theorem contMDiffAt_circAxis (g : ℝ → ℝ) (a : Bool) (c : sphereCircleBaseOpens)
    (hg : ContDiffAt ℝ ∞ g (circCoordL a c.val)) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun c : sphereCircleBaseOpens => g (circCoordL a c.val)) c := by
  have hF : ContDiffAt ℝ ∞ (fun p : E2 => g (circCoordL a p)) c.val :=
    hg.comp c.val (circCoordL a).contDiff.contDiffAt
  exact (contMDiffAt_iff_contDiffAt.2 hF).comp c contMDiff_subtype_val.contMDiffAt

def circFaceFn (a σ : Bool) (c : sphereCircleBaseOpens) : ℝ :=
  -circSlack a σ (circCoordL a c.val)

theorem hasMFDerivAt_circFaceFn (a σ : Bool) (c : sphereCircleBaseOpens) :
    HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (circFaceFn a σ) c
      ((-circSlackDeriv a σ (circCoordL a c.val)) • circCoordL a) :=
  hasMFDerivAt_circAxis (fun t => -circSlack a σ t) a c
    (hasDerivAt_circSlack a σ (circCoordL_pos a c)).neg

theorem contMDiff_circFaceFn (a σ : Bool) : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (circFaceFn a σ) :=
  fun c => contMDiffAt_circAxis (fun t => -circSlack a σ t) a c
    (contDiffAt_circSlack a σ (circCoordL_pos a c)).neg

private theorem circFaceFn_mfderiv_ne_zero (a σ : Bool) (c : sphereCircleBaseOpens) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (circFaceFn a σ) c ≠ 0 := by
  rw [(hasMFDerivAt_circFaceFn a σ c).mfderiv]
  exact circCoordL_smul_ne_zero a (neg_ne_zero.2 (circSlackDeriv_ne_zero a σ (circCoordL_pos a c)))

theorem circFaceFn_eq_zero_iff {a σ : Bool} {c : sphereCircleBaseOpens} :
    circFaceFn a σ c = 0 ↔ circCoordL a c.val = circEndVal σ := by
  rw [circFaceFn, neg_eq_zero]
  exact circSlack_eq_zero_iff a (circCoordL_pos a c)

private theorem circFaceFn_nonpos_false {a : Bool} {c : sphereCircleBaseOpens} :
    circFaceFn a false c ≤ 0 ↔ 1 ≤ circCoordL a c.val := by
  rw [circFaceFn, neg_nonpos]
  exact circSlack_false_nonneg_iff a (circCoordL_pos a c)

private theorem circFaceFn_nonpos_true {a : Bool} {c : sphereCircleBaseOpens} :
    circFaceFn a true c ≤ 0 ↔ circCoordL a c.val ≤ 4 := by
  rw [circFaceFn, neg_nonpos]
  exact circSlack_true_nonneg_iff a (circCoordL_pos a c)

def circFaceEquiv : Bool × Bool ≃ Fin 4 where
  toFun p := ⟨(if p.1 then 2 else 0) + (if p.1 = p.2 then 1 else 0), by
    rcases p with ⟨_ | _, _ | _⟩ <;> decide⟩
  invFun l := (decide (2 ≤ l.val), decide (l.val = 0 ∨ l.val = 3))
  left_inv := by decide
  right_inv := by decide

def circDefining (l : Fin 4) : sphereCircleBaseOpens → ℝ :=
  circFaceFn (circFaceEquiv.symm l).1 (circFaceEquiv.symm l).2

theorem circDefining_face (a σ : Bool) :
    circDefining (circFaceEquiv (a, σ)) = circFaceFn a σ := by
  rw [circDefining, Equiv.symm_apply_apply]

theorem circDefining_smooth (l : Fin 4) : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (circDefining l) :=
  contMDiff_circFaceFn _ _

theorem circDefining_regular (l : Fin 4) (c : sphereCircleBaseOpens) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (circDefining l) c ≠ 0 :=
  circFaceFn_mfderiv_ne_zero _ _ c

private theorem circDefining_zero_index {l : Fin 4} {c : sphereCircleBaseOpens}
    (h : circDefining l c = 0) :
    l = circFaceEquiv ((circFaceEquiv.symm l).1,
      decide (circCoordL (circFaceEquiv.symm l).1 c.val = 4)) := by
  have hz := circFaceFn_eq_zero_iff.1 h
  rw [hz]
  have hσ : decide (circEndVal (circFaceEquiv.symm l).2 = 4) = (circFaceEquiv.symm l).2 := by
    rcases (circFaceEquiv.symm l).2 with _ | _ <;> norm_num [circEndVal]
  rw [hσ, Prod.mk.eta, Equiv.apply_symm_apply]

theorem circDefining_depth (c : sphereCircleBaseOpens) :
    (Finset.univ.filter fun l => circDefining l c = 0).card ≤ 2 := by
  classical
  let A : Finset (Fin 4) :=
    {circFaceEquiv (false, decide (circCoordL false c.val = 4)),
      circFaceEquiv (true, decide (circCoordL true c.val = 4))}
  have hsub : (Finset.univ.filter fun l => circDefining l c = 0) ⊆ A := by
    intro l hl
    have h := circDefining_zero_index (Finset.mem_filter.1 hl).2
    rcases ha : (circFaceEquiv.symm l).1 with _ | _ <;> rw [ha] at h <;> rw [h] <;> simp [A]
  refine (Finset.card_le_card hsub).trans ?_
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem circDefining_axes_ne {l l' : Fin 4} {c : sphereCircleBaseOpens} (hne : l ≠ l')
    (h : circDefining l c = 0) (h' : circDefining l' c = 0) :
    (circFaceEquiv.symm l).1 ≠ (circFaceEquiv.symm l').1 := by
  intro ha
  have e := circDefining_zero_index h
  have e' := circDefining_zero_index h'
  rw [ha] at e
  exact hne (e.trans e'.symm)

theorem circDefining_independent (c : sphereCircleBaseOpens) (l l' : Fin 4) (hne : l ≠ l')
    (h : circDefining l c = 0) (h' : circDefining l' c = 0) :
    Surjective fun w : TangentSpace (𝓡 2) c =>
      (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (circDefining l) c w,
        mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (circDefining l') c w) := by
  have hax := circDefining_axes_ne hne h h'
  rw [circDefining, circDefining, (hasMFDerivAt_circFaceFn _ _ c).mfderiv,
    (hasMFDerivAt_circFaceFn _ _ c).mfderiv]
  exact surjective_circCoordL_pair hax
    (neg_ne_zero.2 (circSlackDeriv_ne_zero _ _ (circCoordL_pos _ c)))
    (neg_ne_zero.2 (circSlackDeriv_ne_zero _ _ (circCoordL_pos _ c)))

theorem sphereCircleCbase_eq :
    sphereCircleCbase = {c | ∀ l, circDefining l c ≤ 0} := by
  ext c
  constructor
  · intro hc l
    obtain ⟨⟨hψ1, hψ4⟩, hr1, hr4⟩ := hc
    rw [← circFaceEquiv.apply_symm_apply l, circDefining_face]
    rcases (circFaceEquiv.symm l) with ⟨_ | _, _ | _⟩
    · exact circFaceFn_nonpos_false.2 hψ1
    · exact circFaceFn_nonpos_true.2 hψ4
    · exact circFaceFn_nonpos_false.2 hr1
    · exact circFaceFn_nonpos_true.2 hr4
  · intro hc
    have h := fun a σ => hc (circFaceEquiv (a, σ))
    simp only [circDefining_face] at h
    exact ⟨⟨circFaceFn_nonpos_false.1 (h false false),
      circFaceFn_nonpos_true.1 (h false true)⟩,
      circFaceFn_nonpos_false.1 (h true false),
      circFaceFn_nonpos_true.1 (h true true)⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
end

end

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local notation "E2" => EuclideanSpace ℝ (Fin 2)

def circPlaneMap (σ σ' : Bool) (v : ℝ × ℝ) : ℝ × ℝ :=
  (circCornerInv false σ v.1, circCornerInv true σ' v.2)

def circPlaneInv (σ σ' : Bool) (u : ℝ × ℝ) : ℝ × ℝ :=
  (16 * circSlack false σ u.1, 16 * circSlack true σ' u.2)

def circPlaneTarget (σ σ' : Bool) : Set (ℝ × ℝ) :=
  {u | 0 < u.1 ∧ 0 < u.2 ∧ |16 * circSlack false σ u.1| < 2 ∧ |16 * circSlack true σ' u.2| < 2}

theorem contDiffOn_circPlaneInv (σ σ' : Bool) :
    ContDiffOn ℝ ∞ (circPlaneInv σ σ') {u | 0 < u.1 ∧ 0 < u.2} := fun u hu =>
  ((contDiffAt_const.mul ((contDiffAt_circSlack false σ hu.1).comp u contDiffAt_fst)).prodMk
    (contDiffAt_const.mul
      ((contDiffAt_circSlack true σ' hu.2).comp u contDiffAt_snd))).contDiffWithinAt

theorem contDiffOn_circPlaneMap (σ σ' : Bool) : ContDiffOn ℝ ∞ (circPlaneMap σ σ') (rimBox 2) :=
  fun v hv => (((contDiffAt_circCornerInv false σ hv.1).comp v contDiffAt_fst).prodMk
    ((contDiffAt_circCornerInv true σ' hv.2).comp v contDiffAt_snd)).contDiffWithinAt

theorem isOpen_circPlaneTarget (σ σ' : Bool) : IsOpen (circPlaneTarget σ σ') := by
  have hQ : IsOpen {u : ℝ × ℝ | 0 < u.1 ∧ 0 < u.2} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  have h := (contDiffOn_circPlaneInv σ σ').continuousOn.isOpen_inter_preimage hQ
    ((isOpen_Ioo (a := (-2 : ℝ)) (b := 2)).prod (isOpen_Ioo (a := (-2 : ℝ)) (b := 2)))
  convert h using 1
  ext u
  simp only [circPlaneTarget, circPlaneInv, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_prod,
    mem_Ioo, abs_lt]
  tauto

theorem sixteen_mul_one_div (s : ℝ) : 16 * (1 / 16 * s) = s := by
  ring

def circPlaneChart (σ σ' : Bool) :
    PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞ where
  toFun := circPlaneMap σ σ'
  invFun := circPlaneInv σ σ'
  source := rimBox 2
  target := circPlaneTarget σ σ'
  map_source' v hv := by
    refine ⟨circCornerInv_pos false σ hv.1, circCornerInv_pos true σ' hv.2, ?_, ?_⟩
    · change |16 * circSlack false σ (circCornerInv false σ v.1)| < 2
      rw [circSlack_circCornerInv false σ hv.1, sixteen_mul_one_div]
      exact hv.1
    · change |16 * circSlack true σ' (circCornerInv true σ' v.2)| < 2
      rw [circSlack_circCornerInv true σ' hv.2, sixteen_mul_one_div]
      exact hv.2
  map_target' u hu := ⟨hu.2.2.1, hu.2.2.2⟩
  left_inv' v hv := by
    change (16 * circSlack false σ (circCornerInv false σ v.1),
      16 * circSlack true σ' (circCornerInv true σ' v.2)) = v
    rw [circSlack_circCornerInv false σ hv.1, circSlack_circCornerInv true σ' hv.2,
      sixteen_mul_one_div, sixteen_mul_one_div]
  right_inv' u hu := by
    change (circCornerInv false σ (16 * circSlack false σ u.1),
      circCornerInv true σ' (16 * circSlack true σ' u.2)) = u
    rw [circCornerInv_circSlack false σ hu.1, circCornerInv_circSlack true σ' hu.2.1]
  open_source := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.isOpen_rimBox 2
  open_target := isOpen_circPlaneTarget σ σ'
  contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.2 (contDiffOn_circPlaneMap σ σ')
  contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.2
    ((contDiffOn_circPlaneInv σ σ').mono fun _ hu => ⟨hu.1, hu.2.1⟩)

def circEquivPD : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (ℝ × ℝ) E2 ∞ where
  toPartialEquiv := sphereCircleEquiv.symm.toHomeomorph.toPartialEquiv
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := sphereCircleEquiv.symm.contDiff.contMDiff.contMDiffOn
  contMDiffOn_invFun := sphereCircleEquiv.contDiff.contMDiff.contMDiffOn

theorem circBase_nonempty : Nonempty sphereCircleBaseOpens :=
  ⟨⟨sphereCircleEquiv.symm (1, 1), sphereCircleEquiv_symm_mem ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩⟩⟩

def circToBase : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (ℝ × ℝ) sphereCircleBaseOpens ∞ :=
  circEquivPD.trans
    (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡 2) sphereCircleBaseOpens
      circBase_nonempty).symm

theorem circToBase_source :
    circToBase.source = sphereCircleEquiv.symm ⁻¹' sphereCircleBaseSet := by
  ext u
  change u ∈ univ ∩ sphereCircleEquiv.symm ⁻¹'
    (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡 2) sphereCircleBaseOpens
      circBase_nonempty).target ↔ _
  rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target, univ_inter]
  rfl

theorem circToBase_val {u : ℝ × ℝ} (hu : sphereCircleEquiv.symm u ∈ sphereCircleBaseSet) :
    (circToBase u).val = sphereCircleEquiv.symm u := by
  change ((DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡 2)
    sphereCircleBaseOpens circBase_nonempty).symm (sphereCircleEquiv.symm u)).val = _
  rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply _ _ _ hu]

theorem circToBase_symm (c : sphereCircleBaseOpens) :
    circToBase.symm c = sphereCircleEquiv c.val :=
  rfl

theorem mem_circToBase_target (c : sphereCircleBaseOpens) : c ∈ circToBase.target := by
  change c ∈ univ ∩ _ ⁻¹' univ
  simp

def circCornerChart (b e : Bool) :
    PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (ℝ × ℝ) sphereCircleBaseOpens ∞ :=
  (circPlaneChart b (b ^^ e)).trans circToBase

theorem circPlaneMap_mem_base {σ σ' : Bool} {v : ℝ × ℝ} (hv : v ∈ rimBox 2) :
    sphereCircleEquiv.symm (circPlaneMap σ σ' v) ∈ sphereCircleBaseSet :=
  sphereCircleEquiv_symm_mem (circCornerInv_mem_wide false σ hv.1)
    (circCornerInv_mem_wide true σ' hv.2)

theorem circCornerChart_source (b e : Bool) : (circCornerChart b e).source = rimBox 2 := by
  ext v
  change v ∈ rimBox 2 ∩ circPlaneMap b (b ^^ e) ⁻¹' circToBase.source ↔ _
  rw [circToBase_source]
  exact ⟨fun h => h.1, fun h => ⟨h, circPlaneMap_mem_base h⟩⟩

theorem circCornerChart_val (b e : Bool) {v : ℝ × ℝ} (hv : v ∈ rimBox 2) :
    (circCornerChart b e v).val = sphereCircleEquiv.symm (circPlaneMap b (b ^^ e) v) :=
  circToBase_val (circPlaneMap_mem_base hv)

theorem circCoordL_circCornerChart (b e : Bool) {v : ℝ × ℝ} (hv : v ∈ rimBox 2) :
    circCoordL false (circCornerChart b e v).val = circCornerInv false b v.1 ∧
      circCoordL true (circCornerChart b e v).val = circCornerInv true (b ^^ e) v.2 := by
  rw [circCornerChart_val b e hv, circCoordL_symm, circCoordL_symm]
  exact ⟨rfl, rfl⟩

theorem mem_circCornerChart_target {b e : Bool} {c : sphereCircleBaseOpens} :
    c ∈ (circCornerChart b e).target ↔ sphereCircleEquiv c.val ∈ circPlaneTarget b (b ^^ e) := by
  change c ∈ circToBase.target ∩ circToBase.symm ⁻¹' circPlaneTarget b (b ^^ e) ↔ _
  rw [mem_inter_iff, mem_preimage, circToBase_symm]
  exact ⟨fun h => h.2, fun h => ⟨mem_circToBase_target c, h⟩⟩

def circCornerEquiv : Bool × Bool ≃ Fin 4 where
  toFun p := ⟨(if p.1 then 2 else 0) + (if p.2 then 1 else 0), by
    rcases p with ⟨_ | _, _ | _⟩ <;> decide⟩
  invFun k := (decide (2 ≤ k.val), decide (k.val % 2 = 1))
  left_inv := by decide
  right_inv := by decide

def circCorner (k : Fin 4) : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (ℝ × ℝ) sphereCircleBaseOpens ∞ :=
  circCornerChart (circCornerEquiv.symm k).1 (circCornerEquiv.symm k).2

def circCornerFirst (k : Fin 4) : Fin 4 :=
  circFaceEquiv (false, (circCornerEquiv.symm k).1)

def circCornerSecond (k : Fin 4) : Fin 4 :=
  circFaceEquiv (true, (circCornerEquiv.symm k).1 ^^ (circCornerEquiv.symm k).2)

theorem circCorner_ne (k : Fin 4) : circCornerFirst k ≠ circCornerSecond k := by
  intro h
  have := congrArg Prod.fst (circFaceEquiv.injective h)
  exact Bool.false_ne_true this

theorem circCorner_source (k : Fin 4) : (circCorner k).source = rimBox 2 :=
  circCornerChart_source _ _

theorem circPlaneTarget_disjoint {σ₁ σ₁' σ₂ σ₂' : Bool} (h : (σ₁, σ₁') ≠ (σ₂, σ₂')) :
    Disjoint (circPlaneTarget σ₁ σ₁') (circPlaneTarget σ₂ σ₂') := by
  refine Set.disjoint_left.2 fun u hu hu' => ?_
  have key : ∀ (a σ τ : Bool) (t : ℝ), 0 < t → |16 * circSlack a σ t| < 2 →
      |16 * circSlack a τ t| < 2 → σ = τ := by
    intro a σ τ t ht h1 h2
    by_contra hne
    have hτ : τ = !σ := by cases σ <;> cases τ <;> simp_all
    have h1' : |circSlack a σ t| < 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)] at h1
      linarith
    have hgt := circSlack_other_gt a σ ht h1'
    rw [← hτ] at hgt
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)] at h2
    linarith [le_abs_self (circSlack a τ t)]
  exact h (Prod.ext (key false σ₁ σ₂ u.1 hu.1 hu.2.2.1 hu'.2.2.1)
    (key true σ₁' σ₂' u.2 hu.2.1 hu.2.2.2 hu'.2.2.2))

theorem circCorner_disjoint : Pairwise fun k k' : Fin 4 =>
    Disjoint (circCorner k).target (circCorner k').target := by
  intro k k' hkk'
  refine Set.disjoint_left.2 fun c hc hc' => ?_
  rw [circCorner, mem_circCornerChart_target] at hc hc'
  have hne : ((circCornerEquiv.symm k).1, (circCornerEquiv.symm k).1 ^^ (circCornerEquiv.symm k).2)
      ≠ ((circCornerEquiv.symm k').1,
        (circCornerEquiv.symm k').1 ^^ (circCornerEquiv.symm k').2) := by
    intro h
    apply hkk'
    apply circCornerEquiv.symm.injective
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [h1] at h2
    have aux : ∀ b e e' : Bool, (b ^^ e) = (b ^^ e') → e = e' := by decide
    exact Prod.ext h1 (aux _ _ _ h2)
  exact Set.disjoint_left.1 (circPlaneTarget_disjoint hne) hc hc'

theorem circCorner_first (k : Fin 4) (v : ℝ × ℝ) (hv : v ∈ rimBox 2) :
    circDefining (circCornerFirst k) (circCorner k v) = -(1 / 16 * v.1) := by
  rw [circCornerFirst, circDefining_face, circFaceFn, circCorner,
    (circCoordL_circCornerChart _ _ hv).1, circSlack_circCornerInv _ _ hv.1]

theorem circCorner_second (k : Fin 4) (v : ℝ × ℝ) (hv : v ∈ rimBox 2) :
    circDefining (circCornerSecond k) (circCorner k v) = -(1 / 16 * v.2) := by
  rw [circCornerSecond, circDefining_face, circFaceFn, circCorner,
    (circCoordL_circCornerChart _ _ hv).2, circSlack_circCornerInv _ _ hv.2]

theorem circCorner_other (k : Fin 4) (l : Fin 4) (v : ℝ × ℝ) (hl : l ≠ circCornerFirst k)
    (hl' : l ≠ circCornerSecond k) (hv : v ∈ rimBox 2) : circDefining l (circCorner k v) < 0 := by
  have small : ∀ (a σ : Bool) (s : ℝ), |s| < 2 →
      1 < circSlack a (!σ) (circCornerInv a σ s) := fun a σ s hs =>
    circSlack_other_gt a σ (circCornerInv_pos a σ hs) (by
      rw [circSlack_circCornerInv a σ hs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
      linarith)
  rw [← circFaceEquiv.apply_symm_apply l] at hl hl' ⊢
  rw [circDefining_face]
  rw [circCornerFirst, circFaceEquiv.injective.ne_iff] at hl
  rw [circCornerSecond, circFaceEquiv.injective.ne_iff] at hl'
  rw [circCorner]
  generalize circCornerEquiv.symm k = p at hl hl' ⊢
  generalize circFaceEquiv.symm l = q at hl hl' ⊢
  obtain ⟨b, e⟩ := p
  obtain ⟨a, σ⟩ := q
  dsimp only at hl hl' ⊢
  have hc := circCoordL_circCornerChart b e hv
  rw [circFaceFn, neg_lt_zero]
  have aux : ∀ σ τ : Bool, σ ≠ τ → σ = !τ := by decide
  cases a
  · have hσ : σ = !b := aux σ b (fun h => hl (by rw [h]))
    rw [hc.1, hσ]
    linarith [small false b v.1 hv.1]
  · have hσ : σ = !(b ^^ e) := aux σ _ (fun h => hl' (by rw [h]))
    rw [hc.2, hσ]
    linarith [small true (b ^^ e) v.2 hv.2]

theorem circCorner_center (c : sphereCircleBaseOpens) (l l' : Fin 4) (hne : l ≠ l')
    (h : circDefining l c = 0) (h' : circDefining l' c = 0) : ∃ k, c = circCorner k (0, 0) := by
  have hax := circDefining_axes_ne hne h h'
  have hz := circFaceFn_eq_zero_iff.1 h
  have hz' := circFaceFn_eq_zero_iff.1 h'
  obtain ⟨σ, τ, hσ, hτ⟩ : ∃ σ τ : Bool, circCoordL false c.val = circEndVal σ ∧
      circCoordL true c.val = circEndVal τ := by
    rcases ha : (circFaceEquiv.symm l).1 with _ | _ <;>
      rcases ha' : (circFaceEquiv.symm l').1 with _ | _ <;> rw [ha, ha'] at hax <;>
      rw [ha] at hz <;> rw [ha'] at hz'
    · exact absurd rfl hax
    · exact ⟨_, _, hz, hz'⟩
    · exact ⟨_, _, hz', hz⟩
    · exact absurd rfl hax
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ rimBox 2 := ⟨by norm_num, by norm_num⟩
  refine ⟨circCornerEquiv (σ, σ ^^ τ), Subtype.ext ?_⟩
  have hx : (σ ^^ (σ ^^ τ)) = τ := by cases σ <;> cases τ <;> rfl
  rw [circCorner, Equiv.symm_apply_apply, circCornerChart_val _ _ h0, circPlaneMap]
  dsimp only
  rw [hx, circCornerInv_zero, circCornerInv_zero, ← hσ, ← hτ]
  exact (sphereCircleEquiv.symm_apply_apply c.val).symm

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
