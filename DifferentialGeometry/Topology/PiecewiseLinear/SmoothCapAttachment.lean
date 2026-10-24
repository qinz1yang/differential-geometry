/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import DifferentialGeometry.Topology.Handle.SmoothStage
import DifferentialGeometry.Topology.InvarianceOfDomainManifold
import DifferentialGeometry.Topology.Manifold.Attachment.AdjunctionSeparation
import DifferentialGeometry.Topology.Handle.SmoothAttachment

open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Topology.Manifold.Attachment (adjunctionLower_injective
  adjunctionCell_eq_lower_iff adjunction_inclusions_cover adjunction_t2Space
  isClosedEmbedding_adjunctionLower isClosedEmbedding_adjunctionCell)

noncomputable def halfSpaceShiftFun (s : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanHalfSpace 3 :=
  if h : 0 ≤ v 0 + s then ⟨v + EuclideanSpace.single 0 s, by simpa using h⟩
  else ⟨0, by simp⟩

theorem halfSpaceShiftFun_val {s : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (h : 0 ≤ v 0 + s) :
    (halfSpaceShiftFun s v).val = v + EuclideanSpace.single 0 s := by
  simp only [halfSpaceShiftFun, dite_eq_left h]

noncomputable def halfSpaceShift (s : ℝ) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanHalfSpace 3) where
  toFun := halfSpaceShiftFun s
  invFun y := y.val - EuclideanSpace.single 0 s
  source := {v | 0 < v 0 + s}
  target := {y | 0 < y.val 0}
  map_source' := by
    intro v hv
    have hv' : 0 < v 0 + s := hv
    change 0 < (halfSpaceShiftFun s v).val 0
    rw [halfSpaceShiftFun_val hv'.le]
    simpa using hv'
  map_target' := by
    intro y hy
    have hy' : 0 < y.val 0 := hy
    change 0 < (y.val - EuclideanSpace.single 0 s : EuclideanSpace ℝ (Fin 3)) 0 + s
    simpa using hy'
  left_inv' := by
    intro v hv
    have hv' : 0 < v 0 + s := hv
    change (halfSpaceShiftFun s v).val - EuclideanSpace.single 0 s = v
    rw [halfSpaceShiftFun_val hv'.le, add_sub_cancel_right]
  right_inv' := by
    intro y _
    have h : 0 ≤ (y.val - EuclideanSpace.single 0 s : EuclideanSpace ℝ (Fin 3)) 0 + s := by
      simpa using y.2
    apply Subtype.ext
    rw [halfSpaceShiftFun_val h, sub_add_cancel]
  open_source := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).add continuous_const)
  open_target := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_subtype_val)
  continuousOn_toFun := by
    have hc : Continuous (fun v : {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0 + s} =>
        (⟨v.val + EuclideanSpace.single 0 s, by simpa using v.2.le⟩ : EuclideanHalfSpace 3)) :=
      (continuous_subtype_val.add continuous_const).subtype_mk _
    rw [continuousOn_iff_continuous_domRestrict]
    refine hc.congr fun v => ?_
    apply Subtype.ext
    exact (halfSpaceShiftFun_val v.2.le).symm
  continuousOn_invFun := (Continuous.sub (f := fun y : EuclideanHalfSpace 3 => y.val)
    (g := fun _ => EuclideanSpace.single 0 s) continuous_subtype_val continuous_const).continuousOn

theorem halfSpaceShift_val {s : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (h : 0 < v 0 + s) :
    (halfSpaceShift s v).val = v + EuclideanSpace.single 0 s :=
  halfSpaceShiftFun_val h.le

theorem halfSpaceShift_contMDiffOn (s : ℝ) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞ (halfSpaceShift s)
      (halfSpaceShift s).source := by
  intro v hv
  have hv' : 0 < v 0 + s := hv
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff]
  refine ⟨(halfSpaceShift s).continuousOn.continuousAt
    ((halfSpaceShift s).open_source.mem_nhds hv), ?_⟩
  simp only [extChartAt_self_eq, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id, id_eq]
  apply ContDiffAt.contDiffWithinAt
  have ha : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) => w + EuclideanSpace.single 0 s) :=
    contDiff_id.add contDiff_const
  apply ha.contDiffAt.congr_of_eventuallyEq
  filter_upwards [(halfSpaceShift s).open_source.mem_nhds hv] with w hw
  exact halfSpaceShift_val hw

theorem halfSpaceShift_symm_contMDiff (s : ℝ) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (halfSpaceShift s).symm := by
  have h : ContMDiff (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun y : EuclideanHalfSpace 3 => (𝓡∂ 3) y - EuclideanSpace.single 0 s) :=
    (𝓡∂ 3).contMDiff.sub contMDiff_const
  exact h

theorem exists_isManifold_of_isOpenEmbedding_of_ballChart
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {X : Type} [TopologicalSpace X]
    (U : TopologicalSpace.Opens M) (ι : M → X) (hι : IsOpenEmbedding (fun p : U => ι p.val))
    (κ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3))) {R : ℝ}
    (hκt : κ.target = Metric.ball 0 R) (hcov : ∀ x, x ∈ ι '' U ∨ x ∈ κ.source)
    (hfwd : ∀ m ∈ U, ι m ∈ κ.source →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun m => κ (ι m)) m)
    (Θ : EuclideanSpace ℝ (Fin 3) → M)
    (hbwd : ∀ v ∈ κ.target, κ.symm v ∈ ι '' U →
      Θ v ∈ U ∧ κ.symm v = ι (Θ v) ∧
        ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞ Θ v) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 3) X,
      letI := cs
      IsManifold (𝓡∂ 3) ∞ X ∧ (𝓡∂ 3).boundary X = ι '' (U ∩ (𝓡∂ 3).boundary M) := by
  classical
  have hshift : ∀ x ∈ κ.source, 0 < (κ x) 0 + (R + 1) := by
    intro x hx
    have hb : κ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R := hκt ▸ κ.map_source hx
    have h1 := PiLp.norm_apply_le (κ x) 0
    rw [Real.norm_eq_abs] at h1
    have h2 := neg_abs_le ((κ x) 0)
    rw [mem_ball_zero_iff] at hb
    linarith
  let κ' : OpenPartialHomeomorph X (EuclideanHalfSpace 3) := κ.trans (halfSpaceShift (R + 1))
  have hcov' : ∀ x, x ∈ ι '' U ∨ ∃ j : Unit, x ∈ ((fun _ => κ') j).source := by
    intro x
    rcases hcov x with hx | hx
    · exact Or.inl hx
    · exact Or.inr ⟨(), hx, hshift x hx⟩
  have hκκ' : ∀ j k : Unit, ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞
      (((fun _ => κ') j).symm.trans ((fun _ => κ') k))
      ((((fun _ => κ') j).symm.trans ((fun _ => κ') k)).source) := by
    intro j k
    exact contMDiffOn_id.congr fun y hy => κ'.right_inv hy.1
  have hfwd' : ∀ j : Unit, ∀ m ∈ U, ι m ∈ ((fun _ => κ') j).source →
      ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (fun m => ((fun _ => κ') j) (ι m)) m := by
    intro j m hm hmS
    have h1 : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun m => κ (ι m)) m := hfwd m hm hmS.1
    have h2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞
        (halfSpaceShift (R + 1)) (κ (ι m)) :=
      (halfSpaceShift_contMDiffOn (R + 1)).contMDiffAt
        ((halfSpaceShift (R + 1)).open_source.mem_nhds hmS.2)
    have hcomp : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞
        (fun m => halfSpaceShift (R + 1) (κ (ι m))) m :=
      ContMDiffAt.comp (f := fun m => κ (ι m)) (g := halfSpaceShift (R + 1)) m h2 h1
    simpa only [κ', OpenPartialHomeomorph.coe_trans, Function.comp_apply] using hcomp
  have hbwd' : ∀ j : Unit, ∀ y ∈ ((fun _ => κ') j).target,
      ((fun _ => κ') j).symm y ∈ ι '' U →
      (fun _ : Unit => fun y : EuclideanHalfSpace 3 => Θ ((halfSpaceShift (R + 1)).symm y)) j y ∈ U ∧
      ((fun _ => κ') j).symm y =
        ι ((fun _ : Unit => fun y : EuclideanHalfSpace 3 => Θ ((halfSpaceShift (R + 1)).symm y)) j y) ∧
      ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞
        ((fun _ : Unit => fun y : EuclideanHalfSpace 3 => Θ ((halfSpaceShift (R + 1)).symm y)) j) y := by
    intro j y hy hyU
    have hyU' : κ.symm ((halfSpaceShift (R + 1)).symm y) ∈ ι '' U := hyU
    obtain ⟨hU, heq, hs⟩ := hbwd _ hy.2 hyU'
    refine ⟨hU, ?_, ?_⟩
    · exact heq
    · exact hs.comp y (halfSpaceShift_symm_contMDiff (R + 1)).contMDiffAt
  obtain ⟨cs, hman, hbd⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_isManifold_of_isOpenEmbedding_of_chartFamily
      (n := 3) U ι hι (fun _ : Unit => κ') hcov' hκκ' hfwd' _ hbwd'
  refine ⟨cs, hman, ?_⟩
  ext x
  constructor
  · intro hx
    rcases hcov x with hxU | hxS
    · obtain ⟨m, hm, rfl⟩ := hxU
      exact ⟨m, ⟨hm, (hbd m hm).mp hx⟩, rfl⟩
    · have hxS' : x ∈ κ'.source := ⟨hxS, hshift x hxS⟩
      have hnb : ¬ (𝓡∂ 3).IsBoundaryPoint x := by
        intro hb
        rw [isBoundaryPoint_iff_any_chart_real (𝓡∂ 3) hxS'] at hb
        rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hb
        have hpos : 0 < (κ' x).val 0 := (κ'.map_source hxS').1
        exact (ne_of_gt hpos) hb.symm
      exact absurd hx hnb
  · rintro ⟨m, ⟨hm, hmb⟩, rfl⟩
    exact (hbd m hm).mpr hmb

theorem isSmoothHandleStage_adjunction_of_radialCollar
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    {A P : Type} [TopologicalSpace A] [TopologicalSpace P] [CompactSpace A] [CompactSpace P]
    [T2Space P] {i : A → P} (hi : IsClosedEmbedding i) {ψ : A → M}
    (hψ : IsClosedEmbedding ψ) (Ext : P ≃ₜ ClosedCell 3)
    (hExt : ∀ z, ‖(Ext z : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔ z ∈ range i)
    {a : ℝ} {V : Set M} {θ : M → EuclideanSpace ℝ (Fin 3)}
    {Θ : EuclideanSpace ℝ (Fin 3) → M} (ha : 0 < a) (hV : IsOpen V)
    (hθV : ∀ m ∈ V, 1 ≤ ‖θ m‖ ∧ ‖θ m‖ < 1 + a)
    (hΘV : ∀ v, 1 ≤ ‖v‖ → ‖v‖ < 1 + a → Θ v ∈ V)
    (hΘθ : ∀ m ∈ V, Θ (θ m) = m) (hθΘ : ∀ v, 1 ≤ ‖v‖ → ‖v‖ < 1 + a → θ (Θ v) = v)
    (hΘi : ∀ z, Θ (Ext (i z)) = ψ z)
    (hθs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ θ V)
    (hΘs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞ Θ
      {v | 1 ≤ ‖v‖ ∧ ‖v‖ < 1 + a}) :
    IsSmoothHandleStage (AdjunctionSpace i ψ)
      (adjunctionLower ψ '' ((𝓡∂ 3).boundary M \ range ψ)) := by
  classical
  let shift : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 + a)
  let ExtZ : P → EuclideanSpace ℝ (Fin 3) := fun z => (Ext z : EuclideanSpace ℝ (Fin 3))
  let O : Set (EuclideanSpace ℝ (Fin 3)) := {v | 1 ≤ ‖v‖ ∧ ‖v‖ < 1 + a}
  have hExtRange : range ExtZ = {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ ≤ 1} := by
    ext v
    constructor
    · rintro ⟨z, rfl⟩
      exact (Ext z).2
    · intro hv
      obtain ⟨z, hz⟩ := Ext.surjective (⟨v, hv⟩ : ClosedCell 3)
      exact ⟨z, by change (Ext z : EuclideanSpace ℝ (Fin 3)) = v; rw [hz]⟩
  have hExt' : IsClosedEmbedding ExtZ := by
    refine Continuous.isClosedEmbedding ?_ ?_
    · exact continuous_subtype_val.comp Ext.continuous
    · intro x y h
      exact Ext.injective (Subtype.ext h)
  have hHO : ∀ p ∈ O, p ∈ range ExtZ → p ∈ range (ExtZ ∘ i) := by
    rintro p ⟨hp1, -⟩ hpR
    obtain ⟨b, rfl⟩ := hpR
    have hb : (ExtZ b) ∈ {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ ≤ 1} := by
      rw [← hExtRange]
      exact ⟨b, rfl⟩
    have hn : ‖ExtZ b‖ = 1 := le_antisymm hb hp1
    obtain ⟨z, hz⟩ := (hExt b).mp hn
    exact ⟨z, by simp only [Function.comp_apply, hz]⟩
  have hiO : ∀ z, ExtZ (i z) ∈ O := by
    intro z
    have hn : ‖ExtZ (i z)‖ = 1 := (hExt (i z)).mpr ⟨z, rfl⟩
    exact ⟨hn.ge, by rw [hn]; linarith⟩
  have hOcl : closure O ∩ range ExtZ ⊆ O := by
    rintro p ⟨hpc, hpR⟩
    rw [hExtRange] at hpR
    have hcl : closure O ⊆ {v : EuclideanSpace ℝ (Fin 3) | 1 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + a} := by
      refine closure_minimal ?_ ?_
      · rintro v ⟨h1, h2⟩
        exact ⟨h1, h2.le⟩
      · exact (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
    obtain ⟨h1, -⟩ := hcl hpc
    exact ⟨h1, lt_of_le_of_lt hpR (by linarith)⟩
  have hθVO : MapsTo θ V O := hθV
  have hΘOV : MapsTo Θ O V := fun p hp => hΘV p hp.1 hp.2
  let D : Unit → Set (EuclideanSpace ℝ (Fin 3)) := fun _ => Metric.ball 0 (1 + a)
  have hD : ∀ j : Unit, IsOpen (D j) := fun _ => Metric.isOpen_ball
  let Tg : Unit → Set (EuclideanHalfSpace 3) := fun _ => {y | ‖y.val - shift‖ < 1 + a}
  have hTg : ∀ j : Unit, IsOpen (Tg j) := by
    intro j
    exact isOpen_lt (continuous_norm.comp (continuous_subtype_val.sub continuous_const))
      continuous_const
  let ζ : Unit → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun _ p => p + shift
  let ζinv : Unit → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun _ y => y - shift
  have hcoord : ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ < 1 + a → 0 ≤ (p + shift) 0 := by
    intro p hp
    have h1 : ‖p 0‖ ≤ ‖p‖ := PiLp.norm_apply_le p 0
    rw [Real.norm_eq_abs] at h1
    have h2 := neg_abs_le (p 0)
    have h3 : 0 < p 0 + (1 + a) := by linarith
    have h4 : (p + shift) 0 = p 0 + (1 + a) := by simp [shift]
    rw [h4]
    exact h3.le
  have hζ : ∀ j : Unit, ∀ p ∈ D j, p ∈ range ExtZ ∪ O →
      0 ≤ ζ j p 0 ∧ toHalfSpace (ζ j p) ∈ Tg j := by
    intro j p hp _
    have hp' : ‖p‖ < 1 + a := by simpa [D] using hp
    have h0 := hcoord p hp'
    refine ⟨by simpa [ζ] using h0, ?_⟩
    have hval : (toHalfSpace (ζ j p)).val = p + shift :=
      toHalfSpace_val (by simpa [ζ] using h0)
    simp only [Tg, Set.mem_ofPred_eq]
    rw [hval]
    simpa [ζ] using hp'
  have hζinv : ∀ j : Unit, ∀ y ∈ Tg j,
      ζinv j y.val ∈ D j ∧ ζinv j y.val ∈ range ExtZ ∪ O := by
    intro j y hy
    have hy' : ‖y.val - shift‖ < 1 + a := hy
    refine ⟨by simpa [D, ζinv] using hy', ?_⟩
    by_cases hle : ‖y.val - shift‖ ≤ 1
    · exact Or.inl (by rw [hExtRange]; simpa [ζinv] using hle)
    · exact Or.inr ⟨(not_le.mp hle).le, by simpa [ζinv] using hy'⟩
  have hleft : ∀ j : Unit, ∀ p ∈ D j, p ∈ range ExtZ ∪ O → ζinv j (ζ j p) = p := by
    intro j p _ _
    simp [ζ, ζinv]
  have hright : ∀ j : Unit, ∀ y ∈ Tg j, ζ j (ζinv j y.val) = y.val := by
    intro j y _
    simp [ζ, ζinv]
  have hζc : ∀ j : Unit, ContinuousOn (ζ j) (D j ∩ (range ExtZ ∪ O)) := by
    intro j
    exact (continuous_id.add continuous_const).continuousOn
  have hζinvc : ∀ j : Unit,
      ContinuousOn (fun y : EuclideanHalfSpace 3 => ζinv j y.val) (Tg j) := by
    intro j
    exact (continuous_subtype_val.sub continuous_const).continuousOn
  have hA : ∀ j : Unit, ∀ y ∈ Tg j, ζinv j y.val ∉ (∅ : Set (EuclideanSpace ℝ (Fin 3))) →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun y : EuclideanHalfSpace 3 => ζinv j y.val) y := by
    intro j y _ _
    have h : ContMDiff (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun y : EuclideanHalfSpace 3 => y.val - shift) :=
      (𝓡∂ 3).contMDiff.sub contMDiff_const
    exact h.contMDiffAt
  have hB : ∀ j : Unit, ∀ p ∈ D j, p ∈ range ExtZ ∪ O →
      p ∉ (∅ : Set (EuclideanSpace ℝ (Fin 3))) → ContDiffAt ℝ ∞ (ζ j) p := by
    intro j p _ _ _
    exact (contDiff_id.add contDiff_const).contDiffAt
  have hDcov : ∀ b, ExtZ b ∈ D () := by
    intro b
    have hb : ExtZ b ∈ {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ ≤ 1} := by
      rw [← hExtRange]
      exact ⟨b, rfl⟩
    simpa [D] using lt_of_le_of_lt hb (by linarith)
  have hFr : ∀ j : Unit, ∀ b, ExtZ b ∈ D j →
      (ζ j (ExtZ b) 0 = 0 ↔ b ∈ (∅ : Set P)) := by
    intro j b _
    have hb : ExtZ b ∈ {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ ≤ 1} := by
      rw [← hExtRange]
      exact ⟨b, rfl⟩
    have hle : |(ExtZ b) 0| ≤ 1 := by
      have h1 : ‖(ExtZ b) 0‖ ≤ ‖ExtZ b‖ := PiLp.norm_apply_le (ExtZ b) 0
      rw [Real.norm_eq_abs] at h1
      exact le_trans h1 hb
    have hpos : 0 < (ζ j (ExtZ b)) 0 := by
      have h2 := neg_abs_le ((ExtZ b) 0)
      have h3 : 0 < (ExtZ b) 0 + (1 + a) := by linarith
      simpa [ζ, shift] using h3
    constructor
    · intro hzero
      exact (ne_of_gt hpos) hzero
    · intro hempty
      exact absurd hempty (by simp)
  simpa only [Set.image_empty, Set.union_empty] using
    isSmoothHandleStage_adjunction_of_collared_boundaryEmbedding hi hψ hExt' hHO hiO hOcl
    hV hθVO hΘOV hΘθ (fun p hp => hθΘ p hp.1 hp.2) hΘi hθs hΘs D hD Tg hTg ζ ζinv hζ hζinv hleft hright hζc hζinvc
    (Rim := ∅) (by simp) hA hB (fun _ => ()) (by
      intro j p _ hp
      exact absurd hp (by simp)) (fun b => ⟨(), hDcov b⟩) (Fr := ∅) hFr

end DifferentialGeometry.Topology.PiecewiseLinear
