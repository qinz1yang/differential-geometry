import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Topology.IsLocalHomeomorph
import DifferentialGeometry.Topology.ProjectiveSpace.Projectivization

set_option autoImplicit false
noncomputable section
open Bundle Set Topology

namespace DifferentialGeometry

section

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace Real A]

def realProjectiveTautologicalLine (p : RealProjectiveSpace A) : Submodule Real A :=
  (realProjectiveSpaceToProjectivization p).submodule

@[simp] theorem realProjectiveTautologicalLine_quotientMap
    (y : Metric.sphere (0 : A) 1) :
    realProjectiveTautologicalLine (realProjectiveSpaceQuotientMap y) = Real ∙ (y : A) := rfl

theorem realProjectiveTautologicalLine_finrank (p : RealProjectiveSpace A) :
    Module.finrank Real (realProjectiveTautologicalLine p) = 1 :=
  Projectivization.finrank_submodule _

abbrev RealProjectiveTautologicalSpace (A : Type*) [NormedAddCommGroup A] [NormedSpace Real A] :=
  {z : RealProjectiveSpace A × A // z.2 ∈ realProjectiveTautologicalLine z.1}

def realProjectiveTautologicalQuotientMap (x : Metric.sphere (0 : A) 1 × Real) :
    RealProjectiveTautologicalSpace A :=
  ⟨(realProjectiveSpaceQuotientMap x.1, x.2 • (x.1 : A)),
    Submodule.mem_span_singleton.mpr ⟨x.2, rfl⟩⟩

theorem realProjectiveTautologicalQuotientMap_continuous :
    Continuous (realProjectiveTautologicalQuotientMap (A := A)) := by
  apply Continuous.subtype_mk
  exact (realProjectiveSpaceQuotientMap_isOpenQuotientMap.continuous.comp continuous_fst).prodMk
    (continuous_snd.smul (continuous_subtype_val.comp continuous_fst))

theorem realProjectiveTautologicalQuotientMap_surjective :
    Function.Surjective (realProjectiveTautologicalQuotientMap (A := A)) := by
  rintro ⟨⟨p, v⟩, hv⟩
  induction p using Quotient.inductionOn with
  | _ y =>
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact ⟨(y, s), rfl⟩

theorem realProjectiveTautologicalQuotientMap_eq_iff
    {x y : Metric.sphere (0 : A) 1 × Real} :
    realProjectiveTautologicalQuotientMap x = realProjectiveTautologicalQuotientMap y ↔
      x = y ∨ x = (-y.1, -y.2) := by
  constructor
  · intro h
    have hp : realProjectiveSpaceQuotientMap x.1 = realProjectiveSpaceQuotientMap y.1 :=
      congrArg (fun z => z.1.1) h
    have hv : x.2 • (x.1 : A) = y.2 • (y.1 : A) := congrArg (fun z => z.1.2) h
    rcases realProjectiveSpaceQuotientMap_eq_iff.mp hp with hsphere | hneg
    · left
      apply Prod.ext hsphere
      rw [hsphere] at hv
      exact smul_left_injective Real (ne_zero_of_mem_unit_sphere y.1) hv
    · right
      apply Prod.ext (Subtype.ext hneg)
      rw [hneg, smul_neg, ← neg_smul] at hv
      have hs := smul_left_injective Real (ne_zero_of_mem_unit_sphere y.1) hv
      linarith
  · rintro (rfl | rfl)
    · rfl
    · apply Subtype.ext
      apply Prod.ext
      · exact realProjectiveSpaceQuotientMap_eq_iff.mpr (Or.inr rfl)
      · change (-y.2) • (-(y.1 : A)) = y.2 • (y.1 : A)
        simp

abbrev RealProjectiveTautologicalFiber (p : RealProjectiveSpace A) : Type _ :=
  realProjectiveTautologicalLine p

private def tautologicalTotalEmbedding :
    TotalSpace Real (RealProjectiveTautologicalFiber (A := A)) → RealProjectiveSpace A × A :=
  fun z => (z.1, z.2.1)

instance realProjectiveTautologicalTotalSpaceTopology :
    TopologicalSpace (TotalSpace Real (RealProjectiveTautologicalFiber (A := A))) :=
  TopologicalSpace.induced tautologicalTotalEmbedding inferInstance

private theorem tautologicalTotalEmbedding_isInducing :
    IsInducing (tautologicalTotalEmbedding (A := A)) := IsInducing.induced _

private theorem tautologicalTotalEmbedding_continuous :
    Continuous (tautologicalTotalEmbedding (A := A)) :=
  tautologicalTotalEmbedding_isInducing.continuous

private theorem tautologicalTotal_proj_continuous :
    Continuous (fun z : TotalSpace Real (RealProjectiveTautologicalFiber (A := A)) => z.1) :=
  continuous_fst.comp tautologicalTotalEmbedding_continuous

private theorem tautologicalTotal_vector_continuous :
    Continuous (fun z : TotalSpace Real (RealProjectiveTautologicalFiber (A := A)) => (z.2 : A)) :=
  continuous_snd.comp tautologicalTotalEmbedding_continuous

end

section

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace Real A]

theorem realProjectiveTautologicalLine_inner_smul
    (y : Metric.sphere (0 : A) 1) (v : A)
    (hv : v ∈ realProjectiveTautologicalLine (realProjectiveSpaceQuotientMap y)) :
    (inner Real (y : A) v) • (y : A) = v := by
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have hnorm : inner Real (y : A) (y : A) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y]
    norm_num
  rw [inner_smul_right, hnorm, mul_one]

private def tautologicalSectionTrivializationInv
    (U : Set (RealProjectiveSpace A)) (s : RealProjectiveSpace A → Metric.sphere (0 : A) 1)
    (hq : ∀ p ∈ U, realProjectiveSpaceQuotientMap (s p) = p)
    (z : RealProjectiveSpace A × Real) : TotalSpace Real (RealProjectiveTautologicalFiber (A := A)) := by
  classical
  exact ⟨z.1, if h : z.1 ∈ U then ⟨z.2 • (s z.1 : A), by
    have hm : z.2 • (s z.1 : A) ∈
        realProjectiveTautologicalLine (realProjectiveSpaceQuotientMap (s z.1)) :=
      Submodule.mem_span_singleton.mpr ⟨z.2, rfl⟩
    exact (congrArg realProjectiveTautologicalLine (hq z.1 h)) ▸ hm⟩ else 0⟩

private theorem tautologicalSectionTrivializationInv_apply
    (U : Set (RealProjectiveSpace A)) (s : RealProjectiveSpace A → Metric.sphere (0 : A) 1)
    (hq : ∀ p ∈ U, realProjectiveSpaceQuotientMap (s p) = p)
    (z : RealProjectiveSpace A × Real) (hz : z.1 ∈ U) :
    tautologicalTotalEmbedding (tautologicalSectionTrivializationInv U s hq z) =
      (z.1, z.2 • (s z.1 : A)) := by
  simp only [tautologicalTotalEmbedding, tautologicalSectionTrivializationInv, dite_eq_left hz]

def realProjectiveTautologicalTrivialization
    (U : Set (RealProjectiveSpace A)) (hU : IsOpen U)
    (s : RealProjectiveSpace A → Metric.sphere (0 : A) 1) (hs : ContinuousOn s U)
    (hq : ∀ p ∈ U, realProjectiveSpaceQuotientMap (s p) = p) :
    Trivialization Real (π Real (RealProjectiveTautologicalFiber (A := A))) where
  toFun z := (z.1, inner Real (s z.1 : A) (z.2 : A))
  invFun := tautologicalSectionTrivializationInv U s hq
  source := (fun z => z.1) ⁻¹' U
  target := U ×ˢ univ
  map_source' _ h := ⟨h, mem_univ _⟩
  map_target' _ h := h.1
  left_inv' z hz := by
    classical
    change z.1 ∈ U at hz
    apply TotalSpace.ext
    · rfl
    · apply heq_of_eq
      apply Subtype.ext
      change (if h : z.1 ∈ U then _ else (0 : RealProjectiveTautologicalFiber z.1)).1 = (z.2 : A)
      rw [dite_eq_left hz]
      exact realProjectiveTautologicalLine_inner_smul (s z.1) z.2 (by rw [hq z.1 hz]; exact z.2.property)
  right_inv' z hz := by
    classical
    apply Prod.ext
    · rfl
    · have hnorm : inner Real (s z.1 : A) (s z.1 : A) = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (s z.1)]
        norm_num
      have hv := congrArg Prod.snd (tautologicalSectionTrivializationInv_apply U s hq z hz.1)
      change (tautologicalSectionTrivializationInv U s hq z).2.1 = z.2 • (s z.1 : A) at hv
      change inner Real (s z.1 : A) (tautologicalSectionTrivializationInv U s hq z).2.1 = z.2
      rw [hv, inner_smul_right, hnorm, mul_one]
  open_source := hU.preimage tautologicalTotal_proj_continuous
  open_target := hU.prod isOpen_univ
  continuousOn_toFun := by
    apply tautologicalTotal_proj_continuous.continuousOn.prodMk
    exact (continuous_subtype_val.comp_continuousOn
      (hs.comp tautologicalTotal_proj_continuous.continuousOn (fun _ h => h))).inner
        tautologicalTotal_vector_continuous.continuousOn
  continuousOn_invFun := by
    apply tautologicalTotalEmbedding_isInducing.continuousOn_iff.mpr
    have hsec : ContinuousOn (fun z : RealProjectiveSpace A × Real => (s z.1 : A)) (U ×ˢ univ) :=
      continuous_subtype_val.comp_continuousOn
        (hs.comp continuous_fst.continuousOn (fun _ h => h.1))
    exact (continuous_fst.continuousOn.prodMk
      (continuous_snd.continuousOn.smul hsec)).congr
        (fun z hz => tautologicalSectionTrivializationInv_apply U s hq z hz.1)
  baseSet := U
  open_baseSet := hU
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

instance realProjectiveTautologicalTrivialization_isLinear
    (U : Set (RealProjectiveSpace A)) (hU : IsOpen U)
    (s : RealProjectiveSpace A → Metric.sphere (0 : A) 1) (hs : ContinuousOn s U)
    (hq : ∀ p ∈ U, realProjectiveSpaceQuotientMap (s p) = p) :
    (realProjectiveTautologicalTrivialization U hU s hs hq).IsLinear Real where
  linear p hp :=
    { map_add x y := by
        change inner Real (s p : A) ((x : A) + (y : A)) = _
        exact inner_add_right _ _ _
      map_smul a x := by
        change inner Real (s p : A) (a • (x : A)) = a * inner Real (s p : A) (x : A)
        exact inner_smul_right _ _ _ }

private theorem tautologicalTotal_mk_isInducing (p : RealProjectiveSpace A) :
    IsInducing (TotalSpace.mk p : RealProjectiveTautologicalFiber p →
      TotalSpace Real (RealProjectiveTautologicalFiber (A := A))) := by
  apply tautologicalTotalEmbedding_isInducing.of_comp_iff.mp
  exact (Topology.isInducing_const_prod.mpr IsInducing.subtypeVal)

private theorem projectiveQuotient_isLocalHomeomorph :
    IsLocalHomeomorph (realProjectiveSpaceQuotientMap (E := A)) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro y
  let U : Set (Metric.sphere (0 : A) 1) := {x | 0 < inner Real (y : A) (x : A)}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
  have hy : y ∈ U := by
    change 0 < inner Real (y : A) (y : A)
    exact real_inner_self_pos.mpr (ne_zero_of_mem_unit_sphere y)
  refine ⟨U, hU.mem_nhds hy, ?_⟩
  apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
  refine ⟨realProjectiveSpaceQuotientMap_isOpenQuotientMap.continuous.comp continuous_subtype_val,
    ?_, realProjectiveSpaceQuotientMap_isOpenQuotientMap.isOpenMap.comp hU.isOpenEmbedding_subtypeVal.isOpenMap⟩
  intro x z h
  have hq : realProjectiveSpaceQuotientMap x.1 = realProjectiveSpaceQuotientMap z.1 := h
  rcases realProjectiveSpaceQuotientMap_eq_iff.mp hq with hsame | hneg
  · exact Subtype.ext hsame
  · have hx : 0 < inner Real (y : A) (x.1 : A) := x.2
    have hz : 0 < inner Real (y : A) (z.1 : A) := z.2
    rw [hneg, inner_neg_right] at hx
    linarith

private def tautologicalLocalTrivialization (y : Metric.sphere (0 : A) 1) :
    Trivialization Real (π Real (RealProjectiveTautologicalFiber (A := A))) :=
  realProjectiveTautologicalTrivialization
    (projectiveQuotient_isLocalHomeomorph.localInverseAt y).source
    (projectiveQuotient_isLocalHomeomorph.localInverseAt y).open_source
    (projectiveQuotient_isLocalHomeomorph.localInverseAt y)
    (projectiveQuotient_isLocalHomeomorph.localInverseAt y).continuousOn
    (fun _ h => projectiveQuotient_isLocalHomeomorph.apply_localInverseAt_of_mem h)

instance realProjectiveTautologicalFiberBundle :
    FiberBundle Real (RealProjectiveTautologicalFiber (A := A)) where
  totalSpaceMk_isInducing' := tautologicalTotal_mk_isInducing
  trivializationAtlas' := Set.range tautologicalLocalTrivialization
  trivializationAt' p := tautologicalLocalTrivialization (Quotient.out p)
  mem_baseSet_trivializationAt' p := by
    change p ∈ (projectiveQuotient_isLocalHomeomorph.localInverseAt (Quotient.out p)).source
    have h := projectiveQuotient_isLocalHomeomorph.apply_self_mem_localInverseAt_source
      (x := Quotient.out p)
    change realProjectiveSpaceQuotientMap (Quotient.out p) ∈ _ at h
    simpa only [realProjectiveSpaceQuotientMap, Quotient.out_eq] using h
  trivialization_mem_atlas' p := ⟨_, rfl⟩

private instance tautologicalLocalTrivialization_isLinear (y : Metric.sphere (0 : A) 1) :
    (tautologicalLocalTrivialization y).IsLinear Real :=
  realProjectiveTautologicalTrivialization_isLinear _ _ _ _ _

private theorem tautologicalLocalTrivialization_coordChange
    (x y : Metric.sphere (0 : A) 1)
    (p : RealProjectiveSpace A)
    (hp : p ∈ (tautologicalLocalTrivialization x).baseSet ∩
      (tautologicalLocalTrivialization y).baseSet) :
    (tautologicalLocalTrivialization x).coordChangeL Real (tautologicalLocalTrivialization y) p =
      (inner Real
        (projectiveQuotient_isLocalHomeomorph.localInverseAt y p : A)
        (projectiveQuotient_isLocalHomeomorph.localInverseAt x p : A)) •
          ContinuousLinearMap.id Real Real := by
  apply ContinuousLinearMap.ext
  intro r
  change (tautologicalLocalTrivialization x).coordChangeL Real
    (tautologicalLocalTrivialization y) p r = _
  rw [Trivialization.coordChangeL_apply' _ _ hp]
  have hv := congrArg Prod.snd (tautologicalSectionTrivializationInv_apply
    (projectiveQuotient_isLocalHomeomorph.localInverseAt x).source
    (projectiveQuotient_isLocalHomeomorph.localInverseAt x)
    (fun _ h => projectiveQuotient_isLocalHomeomorph.apply_localInverseAt_of_mem h) (p, r) hp.1)
  change (tautologicalSectionTrivializationInv _ _ _ (p, r)).2.1 =
    r • (projectiveQuotient_isLocalHomeomorph.localInverseAt x p : A) at hv
  change inner Real (projectiveQuotient_isLocalHomeomorph.localInverseAt y p : A)
    (tautologicalSectionTrivializationInv
      (projectiveQuotient_isLocalHomeomorph.localInverseAt x).source
      (projectiveQuotient_isLocalHomeomorph.localInverseAt x)
      (fun _ h => projectiveQuotient_isLocalHomeomorph.apply_localInverseAt_of_mem h) (p, r)).2.1 = _
  rw [hv, inner_smul_right]
  change r * inner Real _ _ = inner Real _ _ * r
  exact mul_comm _ _

instance realProjectiveTautologicalVectorBundle :
    VectorBundle Real Real (RealProjectiveTautologicalFiber (A := A)) where
  trivialization_linear' := by
    rintro _ ⟨y, rfl⟩
    exact realProjectiveTautologicalTrivialization_isLinear _ _ _ _ _
  continuousOn_coordChange' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    have hx : ContinuousOn (fun p => (projectiveQuotient_isLocalHomeomorph.localInverseAt x p : A))
        ((tautologicalLocalTrivialization x).baseSet ∩ (tautologicalLocalTrivialization y).baseSet) :=
      continuous_subtype_val.comp_continuousOn
        ((projectiveQuotient_isLocalHomeomorph.localInverseAt x).continuousOn.mono inter_subset_left)
    have hy : ContinuousOn (fun p => (projectiveQuotient_isLocalHomeomorph.localInverseAt y p : A))
        ((tautologicalLocalTrivialization x).baseSet ∩ (tautologicalLocalTrivialization y).baseSet) :=
      continuous_subtype_val.comp_continuousOn
        ((projectiveQuotient_isLocalHomeomorph.localInverseAt y).continuousOn.mono inter_subset_right)
    have hi : ContinuousOn (fun p => inner Real
        (projectiveQuotient_isLocalHomeomorph.localInverseAt y p : A)
        (projectiveQuotient_isLocalHomeomorph.localInverseAt x p : A))
        ((tautologicalLocalTrivialization x).baseSet ∩ (tautologicalLocalTrivialization y).baseSet) :=
      hy.inner hx
    exact (hi.smul continuousOn_const).congr
      (fun p hp => tautologicalLocalTrivialization_coordChange x y p hp)

end

section

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace Real A]

noncomputable def realProjectiveTautologicalTotalSpaceHomeomorph :
    TotalSpace Real (RealProjectiveTautologicalFiber (A := A)) ≃ₜ RealProjectiveTautologicalSpace A where
  toFun z := ⟨(z.1, z.2.1), z.2.property⟩
  invFun z := ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := tautologicalTotalEmbedding_continuous.subtype_mk _
  continuous_invFun := tautologicalTotalEmbedding_isInducing.continuous_iff.mpr continuous_subtype_val

@[simp] theorem realProjectiveTautologicalTotalSpaceHomeomorph_apply
    (z : TotalSpace Real (RealProjectiveTautologicalFiber (A := A))) :
    (realProjectiveTautologicalTotalSpaceHomeomorph z).1 = (z.1, z.2.1) := rfl

@[simp] theorem realProjectiveTautologicalTotalSpaceHomeomorph_symm_apply
    (z : RealProjectiveTautologicalSpace A) :
    (realProjectiveTautologicalTotalSpaceHomeomorph.symm z).1 = z.1.1 := rfl

end

section

noncomputable def antipodalDiagonal (A : Type*) [NormedAddCommGroup A] :
    Equiv.Perm (Metric.sphere (0 : A) 1 × Real) where
  toFun x := (-x.1, -x.2)
  invFun x := (-x.1, -x.2)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

private theorem antipodalDiagonal_sq (A : Type*) [NormedAddCommGroup A] :
    antipodalDiagonal A ^ 2 = 1 := by
  ext x <;> simp [pow_two, antipodalDiagonal]

private def realProjectiveSpaceSetoid (A : Type*) [NormedAddCommGroup A] :
    Setoid (Metric.sphere (0 : A) 1) :=
  MulAction.orbitRel (realProjectiveSpaceAntipodalGroup A) (Metric.sphere (0 : A) 1)

private noncomputable def realProjectiveSpaceOut (A : Type*) [NormedAddCommGroup A]
    (p : RealProjectiveSpace A) : Metric.sphere (0 : A) 1 :=
  Quotient.out (α := Metric.sphere (0 : A) 1) (s := realProjectiveSpaceSetoid A) p

private theorem realProjectiveSpaceOut_eq (A : Type*) [NormedAddCommGroup A]
    (p : RealProjectiveSpace A) :
    realProjectiveSpaceQuotientMap (realProjectiveSpaceOut A p) = p :=
  Quotient.out_eq (α := Metric.sphere (0 : A) 1) (s := realProjectiveSpaceSetoid A) p

private theorem antipodalDiagonalGroup_eq_one_or_generator
    (A : Type*) [NormedAddCommGroup A] (gamma : Subgroup.zpowers (antipodalDiagonal A)) :
    gamma.1 = 1 ∨ gamma.1 = antipodalDiagonal A := by
  classical
  have hsq : antipodalDiagonal A ^ 2 = 1 := antipodalDiagonal_sq A
  have hfin : IsOfFinOrder (antipodalDiagonal A) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, hsq⟩
  have hdvd : orderOf (antipodalDiagonal A) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one hsq
  have hmem := hfin.mem_zpowers_iff_mem_range_orderOf.mp gamma.2
  rcases Finset.mem_image.mp hmem with ⟨n, hn, hgn⟩
  simp only [Finset.mem_range] at hn
  have hle : n < 2 := lt_of_lt_of_le hn (Nat.le_of_dvd (by norm_num) hdvd)
  rw [← hgn]
  interval_cases n <;> simp

theorem antipodalDiagonalGroup_orbitRel_iff
    (A : Type*) [NormedAddCommGroup A]
    (x y : Metric.sphere (0 : A) 1 × Real) :
    MulAction.orbitRel (Subgroup.zpowers (antipodalDiagonal A))
        (Metric.sphere (0 : A) 1 × Real) x y ↔
      x = y ∨ x = antipodalDiagonal A y := by
  constructor
  · rintro ⟨gamma, hgamma⟩
    have hgamma' : gamma.1 y = x := by
      simpa only [Subgroup.smul_def, Equiv.Perm.smul_def] using hgamma
    rcases antipodalDiagonalGroup_eq_one_or_generator A gamma with hone | hgen
    · left
      rw [hone] at hgamma'
      exact hgamma'.symm
    · right
      rw [hgen] at hgamma'
      exact hgamma'.symm
  · rintro (rfl | h)
    · exact MulAction.mem_orbit_self _
    · rw [h]
      exact ⟨⟨antipodalDiagonal A, Subgroup.mem_zpowers _⟩, rfl⟩

private theorem antipodalDiagonal_mk
    (A : Type*) [NormedAddCommGroup A]
    (x : Metric.sphere (0 : A) 1 × Real) :
    (Quotient.mk'' (antipodalDiagonal A x) :
      Quotient (MulAction.orbitRel (Subgroup.zpowers (antipodalDiagonal A))
        (Metric.sphere (0 : A) 1 × Real))) = Quotient.mk'' x :=
  Quotient.sound ⟨⟨antipodalDiagonal A, Subgroup.mem_zpowers _⟩, rfl⟩

end

section

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace Real A]

private def realProjectiveTautologicalQuotientToIncidence :
    Quotient (MulAction.orbitRel (Subgroup.zpowers (antipodalDiagonal A))
        (Metric.sphere (0 : A) 1 × Real)) →
      RealProjectiveTautologicalSpace A :=
  Quotient.lift realProjectiveTautologicalQuotientMap (by
    intro x y hxy
    rcases hxy with ⟨gamma, hgamma⟩
    have hgamma' : gamma.1 y = x := by
      simpa only [Subgroup.smul_def, Equiv.Perm.smul_def] using hgamma
    rcases antipodalDiagonalGroup_eq_one_or_generator A gamma with hone | hgen
    · rw [hone] at hgamma'
      exact congrArg realProjectiveTautologicalQuotientMap hgamma'.symm
    · rw [hgen] at hgamma'
      rw [← hgamma']
      exact realProjectiveTautologicalQuotientMap_eq_iff.mpr (Or.inr rfl))

private theorem realProjectiveTautologicalQuotientToIncidence_continuous :
    Continuous (realProjectiveTautologicalQuotientToIncidence (A := A)) :=
  continuous_quot_lift _ realProjectiveTautologicalQuotientMap_continuous

private def realProjectiveTautologicalIncidenceToQuotient :
    RealProjectiveTautologicalSpace A →
      Quotient (MulAction.orbitRel (Subgroup.zpowers (antipodalDiagonal A))
        (Metric.sphere (0 : A) 1 × Real)) :=
  fun z =>
    Quotient.mk'' (realProjectiveSpaceOut A z.1.1,
      inner Real (realProjectiveSpaceOut A z.1.1 : A) z.1.2)

private theorem realProjectiveTautologicalIncidenceToQuotient_left_inv :
    Function.LeftInverse
      (realProjectiveTautologicalIncidenceToQuotient (A := A))
      (realProjectiveTautologicalQuotientToIncidence (A := A)) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
    change Quotient.mk'' (realProjectiveSpaceOut A (realProjectiveSpaceQuotientMap x.1),
        inner Real (realProjectiveSpaceOut A (realProjectiveSpaceQuotientMap x.1) : A)
          (x.2 • (x.1 : A))) = Quotient.mk'' x
    have hyq : realProjectiveSpaceQuotientMap
        (realProjectiveSpaceOut A (realProjectiveSpaceQuotientMap x.1)) =
        realProjectiveSpaceQuotientMap x.1 := realProjectiveSpaceOut_eq A _
    rcases realProjectiveSpaceQuotientMap_eq_iff.mp hyq with hy | hy
    · rw [hy]
      have hinner : inner Real (x.1 : A) (x.2 • (x.1 : A)) = x.2 := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
        norm_num
      rw [hinner]
    · have hyneg : (realProjectiveSpaceOut A (realProjectiveSpaceQuotientMap x.1) : A) =
          -(x.1 : A) := hy
      have hinner : inner Real
          (realProjectiveSpaceOut A (realProjectiveSpaceQuotientMap x.1) : A)
          (x.2 • (x.1 : A)) = -x.2 := by
        rw [hyneg, inner_neg_left, inner_smul_right,
          real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
        ring
      rw [hinner]
      have hy' : realProjectiveSpaceOut A (realProjectiveSpaceQuotientMap x.1) = -x.1 :=
        Subtype.ext hyneg
      rw [hy']
      change (Quotient.mk'' (antipodalDiagonal A (x.1, x.2)) :
        Quotient (MulAction.orbitRel (Subgroup.zpowers (antipodalDiagonal A))
          (Metric.sphere (0 : A) 1 × Real))) = Quotient.mk'' (x.1, x.2)
      exact antipodalDiagonal_mk A (x.1, x.2)

private theorem realProjectiveTautologicalIncidenceToQuotient_right_inv :
    Function.RightInverse
      (realProjectiveTautologicalIncidenceToQuotient (A := A))
      (realProjectiveTautologicalQuotientToIncidence (A := A)) := by
  intro z
  change realProjectiveTautologicalQuotientToIncidence (A := A)
      (Quotient.mk'' (realProjectiveSpaceOut A z.1.1,
        inner Real (realProjectiveSpaceOut A z.1.1 : A) z.1.2)) = z
  apply Subtype.ext
  apply Prod.ext
  · exact realProjectiveSpaceOut_eq A _
  · exact realProjectiveTautologicalLine_inner_smul
      (realProjectiveSpaceOut A z.1.1)
      z.1.2 (by
        rw [realProjectiveSpaceOut_eq A z.1.1]
        exact z.2)

private theorem realProjectiveTautologicalIncidenceToQuotient_continuous :
    Continuous (realProjectiveTautologicalIncidenceToQuotient (A := A)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let p := z.1.1
  let y : Metric.sphere (0 : A) 1 := realProjectiveSpaceOut A p
  have hy : realProjectiveSpaceQuotientMap y = p := realProjectiveSpaceOut_eq A _
  let hlocal := projectiveQuotient_isLocalHomeomorph (A := A)
  let s := hlocal.localInverseAt y
  have hsource : p ∈ s.source := by
    rw [← hy]
    exact hlocal.apply_self_mem_localInverseAt_source
  have hs : ContinuousAt s p :=
    s.continuousOn.continuousAt (s.open_source.mem_nhds hsource)
  let F : RealProjectiveTautologicalSpace A →
      Quotient (MulAction.orbitRel (Subgroup.zpowers (antipodalDiagonal A))
        (Metric.sphere (0 : A) 1 × Real)) :=
    fun w => Quotient.mk'' (s w.1.1, inner Real (s w.1.1 : A) w.1.2)
  have hbase : ContinuousAt (fun w : RealProjectiveTautologicalSpace A => w.1.1) z :=
    continuous_fst.continuousAt.comp continuous_subtype_val.continuousAt
  have hs_at : ContinuousAt (fun w : RealProjectiveTautologicalSpace A => s w.1.1) z :=
    hs.comp hbase
  have hcoe : ContinuousAt
      (fun w : RealProjectiveTautologicalSpace A => (s w.1.1 : A)) z :=
    continuous_subtype_val.continuousAt.comp hs_at
  have hvec : ContinuousAt (fun w : RealProjectiveTautologicalSpace A => w.1.2) z :=
    continuous_snd.continuousAt.comp continuous_subtype_val.continuousAt
  have hinner : ContinuousAt
      (fun w : RealProjectiveTautologicalSpace A =>
        inner Real (s w.1.1 : A) w.1.2) z :=
    hcoe.inner hvec
  have hF : ContinuousAt F z :=
    continuous_quot_mk.continuousAt.comp (hs_at.prodMk hinner)
  have hopen : IsOpen
      {w : RealProjectiveTautologicalSpace A | w.1.1 ∈ s.source} :=
    s.open_source.preimage (continuous_fst.comp continuous_subtype_val)
  have hzmem : z ∈ {w : RealProjectiveTautologicalSpace A | w.1.1 ∈ s.source} :=
    hsource
  have hEq : F =ᶠ[𝓝 z] realProjectiveTautologicalIncidenceToQuotient (A := A) := by
    filter_upwards [hopen.mem_nhds hzmem] with w hw
    change Quotient.mk'' (s w.1.1, inner Real (s w.1.1 : A) w.1.2) =
      Quotient.mk'' (realProjectiveSpaceOut A w.1.1,
        inner Real (realProjectiveSpaceOut A w.1.1 : A) w.1.2)
    have hrq : realProjectiveSpaceQuotientMap
        (realProjectiveSpaceOut A w.1.1) =
          w.1.1 := realProjectiveSpaceOut_eq A _
    have hsq : realProjectiveSpaceQuotientMap (s w.1.1) = w.1.1 :=
      hlocal.apply_localInverseAt_of_mem hw
    have hrep : realProjectiveSpaceOut A w.1.1 =
          s w.1.1 ∨
        (realProjectiveSpaceOut A w.1.1 : A) =
          -(s w.1.1 : A) :=
      realProjectiveSpaceQuotientMap_eq_iff.mp (hrq.trans hsq.symm)
    rcases hrep with hrep | hrep
    · rw [hrep]
    · have hinner' : inner Real
          (realProjectiveSpaceOut A w.1.1 : A)
          w.1.2 = -inner Real (s w.1.1 : A) w.1.2 := by
        rw [hrep, inner_neg_left]
      have hpair :
          (realProjectiveSpaceOut A w.1.1,
            inner Real
              (realProjectiveSpaceOut A w.1.1 : A)
              w.1.2) =
          antipodalDiagonal A
            (s w.1.1, inner Real (s w.1.1 : A) w.1.2) := by
        apply Prod.ext
        · exact Subtype.ext hrep
        · rw [hinner']
          rfl
      rw [hpair, antipodalDiagonal_mk]
  exact hF.congr hEq

private noncomputable def realProjectiveTautologicalQuotientIncidenceHomeomorph :
    Quotient (MulAction.orbitRel (Subgroup.zpowers (antipodalDiagonal A))
        (Metric.sphere (0 : A) 1 × Real)) ≃ₜ
      RealProjectiveTautologicalSpace A where
  toFun := realProjectiveTautologicalQuotientToIncidence (A := A)
  invFun := realProjectiveTautologicalIncidenceToQuotient (A := A)
  left_inv := realProjectiveTautologicalIncidenceToQuotient_left_inv (A := A)
  right_inv := realProjectiveTautologicalIncidenceToQuotient_right_inv (A := A)
  continuous_toFun := realProjectiveTautologicalQuotientToIncidence_continuous (A := A)
  continuous_invFun := realProjectiveTautologicalIncidenceToQuotient_continuous (A := A)

noncomputable def realProjectiveTautologicalQuotientHomeomorph :
    Quotient (MulAction.orbitRel (Subgroup.zpowers (antipodalDiagonal A))
        (Metric.sphere (0 : A) 1 × Real)) ≃ₜ
      Bundle.TotalSpace Real (RealProjectiveTautologicalFiber (A := A)) :=
  (realProjectiveTautologicalQuotientIncidenceHomeomorph (A := A)).trans
    realProjectiveTautologicalTotalSpaceHomeomorph.symm

@[simp] theorem realProjectiveTautologicalQuotientHomeomorph_mk
    (x : Metric.sphere (0 : A) 1 × Real) :
    realProjectiveTautologicalQuotientHomeomorph (Quotient.mk'' x) =
      realProjectiveTautologicalTotalSpaceHomeomorph.symm
        (realProjectiveTautologicalQuotientMap x) := rfl

end

end DifferentialGeometry
