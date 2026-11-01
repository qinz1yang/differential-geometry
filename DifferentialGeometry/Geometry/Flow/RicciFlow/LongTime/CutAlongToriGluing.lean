import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutAlongToriCarrier
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PlanarModels
import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarLevelTorus

set_option autoImplicit false
noncomputable section
open Set Function Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

section Param

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] {F : CollaredTorusFamily N}

def sideParam (ε h : ℝ) : ℝ := ε * (1/2 + h/2)

theorem sideParam_mem_source {ε h : ℝ} (hε : ε = 1 ∨ ε = -1) (t : Torus) (h0 : 0 ≤ h)
    (h1 : h < 1) : (t, sideParam ε h) ∈ signedCollarSource := by
  rcases hε with rfl | rfl <;> exact ⟨by simp only [sideParam]; linarith,
    by simp only [sideParam]; linarith⟩

theorem sideParam_abs {ε h : ℝ} (hε : ε = 1 ∨ ε = -1) (h0 : 0 ≤ h) :
    1/2 ≤ |sideParam ε h| := by
  rcases hε with rfl | rfl
  · simp only [sideParam]; rw [abs_of_nonneg (by linarith)]; linarith
  · simp only [sideParam]; rw [abs_of_nonpos (by linarith)]; linarith

theorem sideParam_zero {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    sideParam ε 0 = 1/2 ∨ sideParam ε 0 = -1/2 := by
  rcases hε with rfl | rfl
  · left; simp [sideParam]
  · right; simp [sideParam]; norm_num

end Param

section SideCollar

variable {M : ConnectedClosedOrientedManifold.{u} 3} (F : CollaredTorusFamily M.Carrier)
  (i : Fin F.count) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)

include hε in
theorem sideMem (t : Torus) {h : ℝ} (h0 : 0 ≤ h) (h1 : h < 1) :
    F.collar i (t, sideParam ε h) ∈ cutSet F :=
  collar_mem_cutSet i (sideParam_mem_source hε t h0 h1) (sideParam_abs hε h0)

def sideTorus (t : Torus) : ↥(cutSet F) :=
  ⟨F.collar i (t, sideParam ε 0), sideMem F i hε t le_rfl zero_lt_one⟩

def sideFun (p : Torus × EuclideanHalfSpace 1) : ↥(cutSet F) :=
  if hp : p.2.val 0 < 1 then
    ⟨F.collar i (p.1, sideParam ε (p.2.val 0)), sideMem F i hε p.1 p.2.2 hp⟩
  else sideTorus F i hε p.1

def sideInv (x : ↥(cutSet F)) : Torus × EuclideanHalfSpace 1 :=
  (((F.collar i).symm x.1).1, halfSpaceOneLift (2 * (ε * ((F.collar i).symm x.1).2) - 1))

def sideTarget : Set ↥(cutSet F) :=
  {x | x.1 ∈ F.collar i '' (univ ×ˢ {s : ℝ | 1/4 < ε * s ∧ ε * s < 1})}

include hε in
theorem sideTarget_param {x : ↥(cutSet F)} (hx : x ∈ sideTarget (ε := ε) F i) :
    (F.collar i).symm x.1 ∈ signedCollarSource ∧ F.collar i ((F.collar i).symm x.1) = x.1 ∧
      1/2 ≤ ε * ((F.collar i).symm x.1).2 ∧ ε * ((F.collar i).symm x.1).2 < 1 := by
  obtain ⟨q, ⟨-, h1, h2⟩, hq⟩ := hx
  have hqs : q ∈ signedCollarSource := by
    rcases hε with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  have hqsrc : q ∈ (F.collar i).source := by rw [F.source_eq]; exact hqs
  have hsymm : (F.collar i).symm x.1 = q := by
    rw [← hq]; exact (F.collar i).left_inv hqsrc
  rw [hsymm]
  refine ⟨hqs, hq, ?_, h2⟩
  have hK : x.1 ∈ cutSet F := x.2
  have hnot : ¬ (-1/2 < q.2 ∧ q.2 < 1/2) := by
    rw [← collar_mem_tubeOpen_iff i hqs, hq]
    intro h; exact (mem_compl_iff _ _).mp hK (mem_iUnion.mpr ⟨i, h⟩)
  rcases hε with rfl | rfl
  · simp only [one_mul] at h1 h2 ⊢
    by_contra hc; exact hnot ⟨by linarith, by linarith⟩
  · simp only [neg_mul, one_mul] at h1 h2 ⊢
    by_contra hc; exact hnot ⟨by linarith, by linarith⟩

include hε in
theorem eps_mul_sideParam (h : ℝ) : ε * sideParam ε h = 1/2 + h/2 := by
  rcases hε with rfl | rfl <;> simp only [sideParam] <;> ring

include hε in
theorem sideParam_inv (s : ℝ) : sideParam ε (2 * (ε * s) - 1) = s := by
  rcases hε with rfl | rfl <;> simp only [sideParam] <;> ring

theorem sideFun_val {p : Torus × EuclideanHalfSpace 1} (hp : p.2.val 0 < 1) :
    (sideFun F i hε p).1 = F.collar i (p.1, sideParam ε (p.2.val 0)) := by
  unfold sideFun; rw [dite_eq_left hp]

include hε in
theorem sideTarget_subset_target {x : ↥(cutSet F)}
    (hx : x ∈ sideTarget (ε := ε) F i) : x.1 ∈ (F.collar i).target := by
  obtain ⟨q, hq, hqx⟩ := hx
  rw [← hqx]
  refine (F.collar i).map_source (by rw [F.source_eq]; obtain ⟨-, h1, h2⟩ := hq; rcases hε with rfl | rfl <;> exact ⟨by linarith, by linarith⟩)

def sideHomeo : OpenPartialHomeomorph (Torus × EuclideanHalfSpace 1) ↥(cutSet F) where
  toFun := sideFun F i hε
  invFun := sideInv F i (ε := ε)
  source := halfCollarSource
  target := sideTarget (ε := ε) F i
  map_source' := by
    intro p hp
    have hp' : p.2.val 0 < 1 := hp
    refine ⟨(p.1, sideParam ε (p.2.val 0)), ⟨trivial, ?_, ?_⟩, ?_⟩
    · change 1/4 < ε * sideParam ε (p.2.val 0)
      rw [eps_mul_sideParam hε]; have := p.2.2; change 0 ≤ p.2.val 0 at this; linarith
    · change ε * sideParam ε (p.2.val 0) < 1
      rw [eps_mul_sideParam hε]; linarith
    · rw [sideFun_val F i hε hp']
  map_target' := by
    intro x hx
    obtain ⟨-, -, h1, h2⟩ := sideTarget_param F i hε hx
    change (halfSpaceOneLift _).val 0 < 1
    rw [DifferentialGeometry.Geometry.Collapse.halfSpaceOneLift_val_zero]
    exact max_lt (by linarith) one_pos
  left_inv' := by
    intro p hp
    have hp' : p.2.val 0 < 1 := hp
    have h0 : 0 ≤ p.2.val 0 := p.2.2
    have hs := sideParam_mem_source hε p.1 h0 hp'
    have hs' : (p.1, sideParam ε (p.2.val 0)) ∈ (F.collar i).source := by
      rw [F.source_eq]; exact hs
    change sideInv F i (sideFun F i hε p) = p
    unfold sideInv
    have hl : (F.collar i).symm.toPartialEquiv ((F.collar i).toPartialEquiv (p.1, sideParam ε (p.2.val 0))) = (p.1, sideParam ε (p.2.val 0)) := (F.collar i).left_inv hs'
    rw [sideFun_val F i hε hp']
    simp only [hl]
    refine Prod.ext rfl ?_
    change halfSpaceOneLift (2 * (ε * sideParam ε (p.2.val 0)) - 1) = p.2
    rw [eps_mul_sideParam hε]
    have : 2 * (1/2 + p.2.val 0 / 2) - 1 = p.2.val 0 := by ring
    rw [this]; exact DifferentialGeometry.Topology.ThreeManifold.Seifert.halfSpaceOneLift_coord p.2
  right_inv' := by
    intro x hx
    obtain ⟨hqs, hq, h1, h2⟩ := sideTarget_param F i hε hx
    set q := (F.collar i).symm x.1 with hqdef
    have hlift : (halfSpaceOneLift (2 * (ε * q.2) - 1)).val 0 = 2 * (ε * q.2) - 1 := by
      rw [DifferentialGeometry.Geometry.Collapse.halfSpaceOneLift_val_zero]; exact max_eq_left (by linarith)
    have hlt : (halfSpaceOneLift (2 * (ε * q.2) - 1)).val 0 < 1 := by rw [hlift]; linarith
    apply Subtype.ext
    have hinv : sideInv F i (ε := ε) x = (q.1, halfSpaceOneLift (2 * (ε * q.2) - 1)) := rfl
    rw [hinv, sideFun_val F i hε (p := (q.1, halfSpaceOneLift (2 * (ε * q.2) - 1))) hlt]
    change F.collar i (q.1, sideParam ε ((halfSpaceOneLift (2 * (ε * q.2) - 1)).val 0)) = x.1
    rw [hlift, sideParam_inv hε]
    exact hq
  open_source := isOpen_lt ((EuclideanSpace.proj 0).continuous.comp (continuous_subtype_val.comp continuous_snd)) continuous_const
  open_target := by
    have : sideTarget (ε := ε) F i =
        Subtype.val ⁻¹' (F.collar i '' (univ ×ˢ {s : ℝ | 1/4 < ε * s ∧ ε * s < 1})) := rfl
    rw [this]
    refine IsOpen.preimage continuous_subtype_val ?_
    refine (F.collar i).toOpenPartialHomeomorph.isOpen_image_of_subset_source ?_ ?_
    · exact isOpen_univ.prod (isOpen_lt continuous_const (continuous_const.mul continuous_id) |>.inter
        (isOpen_lt (continuous_const.mul continuous_id) continuous_const))
    · change _ ⊆ (F.collar i).source
      rw [F.source_eq]
      rintro ⟨t, s⟩ ⟨-, h1, h2⟩
      rcases hε with rfl | rfl <;> exact ⟨by simp at h1 h2 ⊢; linarith, by simp at h1 h2 ⊢; linarith⟩
  continuousOn_toFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have hρ : Continuous (fun p : Torus × EuclideanHalfSpace 1 =>
        ((p.1, sideParam ε (p.2.val 0)) : Torus × ℝ)) := by
      refine continuous_fst.prodMk ?_
      have hc : Continuous (fun p : Torus × EuclideanHalfSpace 1 => p.2.val 0) :=
        (EuclideanSpace.proj 0).continuous.comp (continuous_subtype_val.comp continuous_snd)
      exact continuous_const.mul (continuous_const.add (hc.div_const 2))
    have h1 : ContinuousOn (fun p : Torus × EuclideanHalfSpace 1 =>
        F.collar i (p.1, sideParam ε (p.2.val 0))) halfCollarSource := by
      refine ContinuousOn.comp (g := F.collar i) (F.collar i).toOpenPartialHomeomorph.continuousOn
        hρ.continuousOn ?_
      intro p hp
      have hp' : p.2.val 0 < 1 := hp
      have h0 : 0 ≤ p.2.val 0 := p.2.2
      change _ ∈ (F.collar i).source
      rw [F.source_eq]; exact sideParam_mem_source hε p.1 h0 hp'
    refine h1.congr ?_
    intro p hp
    exact sideFun_val F i hε hp
  continuousOn_invFun := by
    have hsym : ContinuousOn (fun x : ↥(cutSet F) => (F.collar i).symm x.1)
        (sideTarget (ε := ε) F i) :=
      (F.collar i).symm.toOpenPartialHomeomorph.continuousOn.comp
        continuous_subtype_val.continuousOn
        (fun x hx => sideTarget_subset_target F i hε hx)
    refine hsym.fst.prodMk ?_
    refine ContinuousOn.comp (g := halfSpaceOneLift) contMDiffOn_halfSpaceOneLift.continuousOn
      (continuousOn_const.mul hsym.snd |>.const_smul (2 : ℝ) |>.sub continuousOn_const) ?_
    intro x hx
    obtain ⟨-, -, h1, -⟩ := sideTarget_param F i hε hx
    change 0 ≤ 2 * (ε * ((F.collar i).symm x.1).2) - 1
    linarith

def sideCollar : PartialDiffeomorph halfCollarModel (cutCarrier F).model
    (Torus × EuclideanHalfSpace 1) (cutCarrier F).Carrier ∞ :=
  { sideHomeo F i hε with
    contMDiffOn_toFun := by
      refine ((cutAtlas F).contMDiffOn_iff_subtype_val _ _).mpr ?_
      have hcoord : ContMDiff halfCollarModel 𝓘(ℝ, ℝ) ∞
          (fun p : Torus × EuclideanHalfSpace 1 => p.2.val 0) :=
        contMDiff_halfSpaceOneCoordinate.comp contMDiff_snd
      have hρ : ContMDiff halfCollarModel signedCollarModel ∞
          (fun p : Torus × EuclideanHalfSpace 1 =>
            ((p.1, sideParam ε (p.2.val 0)) : Torus × ℝ)) := by
        refine contMDiff_fst.prodMk ?_
        exact ((contDiff_const.mul (contDiff_const.add (contDiff_id.div_const 2))).contMDiff
          (f := fun r : ℝ => ε * (1/2 + r/2))).comp hcoord
      have h1 : ContMDiffOn halfCollarModel (𝓡 3) ∞
          (fun p : Torus × EuclideanHalfSpace 1 =>
            F.collar i (p.1, sideParam ε (p.2.val 0))) halfCollarSource := by
        refine ContMDiffOn.comp (g := F.collar i) (F.collar i).contMDiffOn hρ.contMDiffOn ?_
        intro p hp
        have hp' : p.2.val 0 < 1 := hp
        have h0 : 0 ≤ p.2.val 0 := p.2.2
        change _ ∈ (F.collar i).source
        rw [F.source_eq]; exact sideParam_mem_source hε p.1 h0 hp'
      refine h1.congr ?_
      intro p hp
      exact sideFun_val F i hε hp
    contMDiffOn_invFun := by
      let _ : ChartedSpace (EuclideanHalfSpace 3) ↥(cutSet F) := (cutAtlas F).toChartedSpace
      have hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞
          (Subtype.val : ↥(cutSet F) → M.Carrier) :=
        (cutAtlas F).contMDiff_subtype_val
      have hsym : ContMDiffOn (𝓡∂ 3) signedCollarModel ∞
          (fun x : ↥(cutSet F) => (F.collar i).symm x.1) (sideTarget (ε := ε) F i) :=
        ContMDiffOn.comp (g := (F.collar i).symm) (F.collar i).symm.contMDiffOn
          hval.contMDiffOn (fun x hx => sideTarget_subset_target F i hε hx)
      refine ContMDiffOn.prodMk (contMDiff_fst.comp_contMDiffOn hsym) ?_
      have h2 : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
          (fun x : ↥(cutSet F) => 2 * (ε * ((F.collar i).symm x.1).2) - 1)
          (sideTarget (ε := ε) F i) :=
        ((contDiff_const.mul (contDiff_const.mul contDiff_id)).sub contDiff_const).contMDiff.comp_contMDiffOn
          (contMDiff_snd.comp_contMDiffOn hsym)
      refine ContMDiffOn.comp (g := halfSpaceOneLift) contMDiffOn_halfSpaceOneLift h2 ?_
      intro x hx
      obtain ⟨-, -, h1, -⟩ := sideTarget_param F i hε hx
      change 0 ≤ 2 * (ε * ((F.collar i).symm x.1).2) - 1
      linarith }

theorem sideCollar_source : (sideCollar F i hε).source = halfCollarSource := rfl

theorem sideCollar_zero (t : Torus) :
    sideCollar F i hε (t, halfZero) = sideTorus F i hε t := by
  apply Subtype.ext
  change (sideFun F i hε (t, halfZero)).1 = _
  rw [sideFun_val F i hε (p := (t, halfZero)) (by change (0:ℝ) < 1; norm_num)]
  rfl

theorem sideCollar_val {p : Torus × EuclideanHalfSpace 1} (hp : p ∈ halfCollarSource) :
    (sideCollar F i hε p).1 = F.collar i (p.1, sideParam ε (p.2.val 0)) :=
  sideFun_val F i hε hp

include hε in
theorem sideTorus_val (t : Torus) : (sideTorus F i hε t).1 =
    F.collar i (t, sideParam ε 0) := rfl

theorem continuous_sideTorus : Continuous (sideTorus F i hε) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun t : Torus => ((t, sideParam ε 0) : Torus × ℝ)) :=
    continuous_id.prodMk continuous_const
  refine ContinuousOn.comp_continuous (F.collar i).toOpenPartialHomeomorph.continuousOn h1 ?_
  intro t
  change _ ∈ (F.collar i).source
  rw [F.source_eq]; exact sideParam_mem_source hε t le_rfl zero_lt_one

theorem injective_sideTorus : Function.Injective (sideTorus F i hε) := by
  intro t t' h
  have h1 : F.collar i (t, sideParam ε 0) = F.collar i (t', sideParam ε 0) :=
    congrArg Subtype.val h
  have hs := fun t : Torus => show (t, sideParam ε 0) ∈ (F.collar i).source by
    rw [F.source_eq]; exact sideParam_mem_source hε t le_rfl zero_lt_one
  have := (F.collar i).toOpenPartialHomeomorph.injOn (hs t) (hs t') h1
  exact (Prod.ext_iff.mp this).1

def sideSet : Set ↥(cutSet F) := range (sideTorus F i hε)

def sideParamHomeo : Torus ≃ₜ sideSet F i hε :=
  ((continuous_sideTorus F i hε).isClosedEmbedding (injective_sideTorus F i hε)).isEmbedding.toHomeomorph

theorem sideParamHomeo_val (t : Torus) :
    ((sideParamHomeo F i hε) t).1 = sideTorus F i hε t := rfl

end SideCollar

section Gluing

variable {M : ConnectedClosedOrientedManifold.{u} 3} (F : CollaredTorusFamily M.Carrier)

theorem neg_one_eq_one_or_eq_neg_one : ((-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) := Or.inr rfl
theorem one_eq_one_or_eq_neg_one : ((1 : ℝ) = 1 ∨ (1 : ℝ) = -1) := Or.inl rfl

theorem sideSet_val (i : Fin F.count) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {x : ↥(cutSet F)}
    (hx : x ∈ sideSet F i hε) : ∃ t, x.1 = F.collar i (t, ε / 2) := by
  obtain ⟨t, rfl⟩ := hx
  refine ⟨t, ?_⟩
  rcases hε with rfl | rfl <;> simp [sideTorus, sideParam]; try norm_num

theorem sideSet_disjoint (i : Fin F.count) :
    Disjoint (sideSet F i (neg_one_eq_one_or_eq_neg_one)) (sideSet F i (one_eq_one_or_eq_neg_one)) := by
  rw [Set.disjoint_left]
  rintro x ⟨t, rfl⟩ ⟨t', h⟩
  have h1 : F.collar i (t', sideParam 1 0) = F.collar i (t, sideParam (-1) 0) :=
    congrArg Subtype.val h
  have hs : ∀ (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (t : Torus),
      (t, sideParam ε 0) ∈ (F.collar i).source := fun ε hε t => by
    rw [F.source_eq]; exact sideParam_mem_source hε t le_rfl zero_lt_one
  have := (F.collar i).toOpenPartialHomeomorph.injOn (hs 1 one_eq_one_or_eq_neg_one t') (hs (-1) neg_one_eq_one_or_eq_neg_one t) h1
  have h2 := (Prod.ext_iff.mp this).2
  simp [sideParam] at h2
  norm_num at h2

theorem sideSet_closed (i : Fin F.count) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    IsClosed (sideSet F i hε) :=
  (isCompact_range (continuous_sideTorus F i hε)).isClosed

theorem sideSet_subset_target (i : Fin F.count) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {x : ↥(cutSet F)} (hx : x ∈ sideSet F i hε) : x.1 ∈ (F.collar i).target := by
  obtain ⟨t, rfl⟩ := hx
  exact (F.collar i).map_source (by rw [F.source_eq]; exact sideParam_mem_source hε t le_rfl zero_lt_one)

theorem sideSet_blocks_disjoint {i j : Fin F.count} (hij : i ≠ j) :
    Disjoint (sideSet F i neg_one_eq_one_or_eq_neg_one ∪ sideSet F i one_eq_one_or_eq_neg_one)
      (sideSet F j neg_one_eq_one_or_eq_neg_one ∪ sideSet F j one_eq_one_or_eq_neg_one) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have hi : x.1 ∈ (F.collar i).target := by
    rcases hx with h | h
    · exact sideSet_subset_target F i neg_one_eq_one_or_eq_neg_one h
    · exact sideSet_subset_target F i one_eq_one_or_eq_neg_one h
  have hj : x.1 ∈ (F.collar j).target := by
    rcases hx' with h | h
    · exact sideSet_subset_target F j neg_one_eq_one_or_eq_neg_one h
    · exact sideSet_subset_target F j one_eq_one_or_eq_neg_one h
  exact (Set.disjoint_left.mp (F.disjoint hij)) hi hj

def cutGluing : TorusGluing (cutCarrier F) where
  count := F.count
  gluing :=
    { left := fun i => sideSet F i neg_one_eq_one_or_eq_neg_one
      right := fun i => sideSet F i one_eq_one_or_eq_neg_one
      attaching := fun i => (sideParamHomeo F i neg_one_eq_one_or_eq_neg_one).symm.trans (sideParamHomeo F i one_eq_one_or_eq_neg_one)
      isClosed_left := fun i => sideSet_closed F i neg_one_eq_one_or_eq_neg_one
      isClosed_right := fun i => sideSet_closed F i one_eq_one_or_eq_neg_one
      disjoint_left_right := fun i => sideSet_disjoint F i
      disjoint_blocks := fun i j hij => sideSet_blocks_disjoint F hij }
  leftParam := fun i => sideParamHomeo F i neg_one_eq_one_or_eq_neg_one
  rightParam := fun i => sideParamHomeo F i one_eq_one_or_eq_neg_one
  matching := fun _ => Diffeomorph.refl torusModel Torus ∞
  matching_eq := fun i t => by
    change (sideParamHomeo F i one_eq_one_or_eq_neg_one) ((sideParamHomeo F i neg_one_eq_one_or_eq_neg_one).symm
      ((sideParamHomeo F i neg_one_eq_one_or_eq_neg_one) t)) = (sideParamHomeo F i one_eq_one_or_eq_neg_one) t
    rw [Homeomorph.symm_apply_apply]
  torusOrientation := fun _ => DifferentialGeometry.Topology.ThreeManifold.Seifert.productTorusOrientation
  leftCollar := fun i => sideCollar F i neg_one_eq_one_or_eq_neg_one
  rightCollar := fun i => sideCollar F i one_eq_one_or_eq_neg_one
  left_source := fun i => rfl
  right_source := fun i => rfl
  left_zero := fun i t => by
    rw [sideCollar_zero]; rfl
  right_zero := fun i t => by
    rw [sideCollar_zero]; rfl
  boundary_exhausted := by
    ext x
    rw [cutIncl_boundary_iff_exists_collar_eq F x, Set.mem_iUnion]
    constructor
    · rintro ⟨i, ⟨t, ht⟩ | ⟨t, ht⟩⟩
      · exact ⟨i, Or.inr ⟨t, Subtype.ext (by rw [ht]; simp [sideTorus, sideParam])⟩⟩
      · exact ⟨i, Or.inl ⟨t, Subtype.ext (by rw [ht]; simp [sideTorus, sideParam]; norm_num)⟩⟩
    · rintro ⟨i, h | h⟩
      · obtain ⟨t, ht⟩ := sideSet_val F i neg_one_eq_one_or_eq_neg_one h
        exact ⟨i, Or.inr ⟨t, by rw [ht]⟩⟩
      · obtain ⟨t, ht⟩ := sideSet_val F i one_eq_one_or_eq_neg_one h
        exact ⟨i, Or.inl ⟨t, by rw [ht]⟩⟩

theorem cutGluing_count : (cutGluing F).count = F.count := rfl

theorem cutGluing_leftCollar_val (i : Fin F.count) {p : Torus × EuclideanHalfSpace 1}
    (hp : p ∈ halfCollarSource) :
    ((cutGluing F).leftCollar i p).1 = F.collar i (p.1, -(1/2 + p.2.val 0 / 2)) := by
  change (sideCollar F i neg_one_eq_one_or_eq_neg_one p).1 = _
  rw [sideCollar_val F i neg_one_eq_one_or_eq_neg_one hp]; simp [sideParam]

theorem cutGluing_rightCollar_val (i : Fin F.count) {p : Torus × EuclideanHalfSpace 1}
    (hp : p ∈ halfCollarSource) :
    ((cutGluing F).rightCollar i p).1 = F.collar i (p.1, 1/2 + p.2.val 0 / 2) := by
  change (sideCollar F i one_eq_one_or_eq_neg_one p).1 = _
  rw [sideCollar_val F i one_eq_one_or_eq_neg_one hp]; simp [sideParam]

end Gluing

end DifferentialGeometry.RicciFlow.LongTime
