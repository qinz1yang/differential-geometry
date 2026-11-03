module

public import Mathlib.Topology.VectorBundle.Riemannian

@[expose] public section

noncomputable section

open Bundle Filter Set
open scoped Topology

namespace Bundle.Trivialization

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {B : Type*} [TopologicalSpace B]
variable {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E]

omit [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E] in
private lemma continuousLinearMapAt_eq_coordChangeL_comp
    (e e' : Trivialization F (Bundle.TotalSpace.proj (F := F) (E := E)))
    [e.IsLinear ℝ] [e'.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet ∩ e'.baseSet) :
    e'.continuousLinearMapAt ℝ b =
      (e.coordChangeL ℝ e' b : F →L[ℝ] F).comp (e.continuousLinearMapAt ℝ b) := by
  ext v
  rw [ContinuousLinearMap.comp_apply,
    show (e.coordChangeL ℝ e' b : F →L[ℝ] F) ((e.continuousLinearMapAt ℝ b) v) =
      coordChangeL ℝ e e' b ((e.continuousLinearMapAt ℝ b) v) from rfl,
    coordChangeL_apply e e' hb,
    continuousLinearMapAt_apply_of_mem (R := ℝ) e' hb.2 v]
  have hsymm : e.symm b (e.continuousLinearMapAt ℝ b v) = v := by
    rw [← symmL_apply (R := ℝ) e hb.1 (e.continuousLinearMapAt ℝ b v)]
    exact symmL_continuousLinearMapAt (R := ℝ) e hb.1 v
  rw [hsymm]

omit [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E] in
private lemma symmL_eq_symmL_comp_coordChangeL
    (e e' : Trivialization F (Bundle.TotalSpace.proj (F := F) (E := E)))
    [e.IsLinear ℝ] [e'.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet ∩ e'.baseSet) :
    e.symmL ℝ b = (e'.symmL ℝ b).comp (e.coordChangeL ℝ e' b : F →L[ℝ] F) := by
  ext w
  rw [ContinuousLinearMap.comp_apply,
    show (e.coordChangeL ℝ e' b : F →L[ℝ] F) w = coordChangeL ℝ e e' b w from rfl,
    coordChangeL_apply e e' hb,
    ← continuousLinearMapAt_apply_of_mem (R := ℝ) e' hb.2 (e.symm b w),
    symmL_continuousLinearMapAt (R := ℝ) e' hb.2,
    ← symmL_apply (R := ℝ) e hb.1 w]

private lemma exists_isOpen_opNorm_le
    (e : Trivialization F (Bundle.TotalSpace.proj (F := F) (E := E)))
    [e.IsLinear ℝ] [MemTrivializationAtlas e] {y : B} (hy : y ∈ e.baseSet) :
    ∃ W : Set B, IsOpen W ∧ y ∈ W ∧ ∃ N : ℝ, 0 < N ∧
      ∀ b ∈ W, ‖e.continuousLinearMapAt ℝ b‖ ≤ N ∧ ‖e.symmL ℝ b‖ ≤ N := by
  classical
  set ey := trivializationAt F E y with hey_def
  have hey : y ∈ ey.baseSet := FiberBundle.mem_baseSet_trivializationAt' y
  have hmem : y ∈ ey.baseSet ∩ e.baseSet := ⟨hey, hy⟩
  obtain ⟨C₁, hC₁_pos, hC₁_ev⟩ := eventually_norm_trivializationAt_lt (F := F) (E := E) y
  obtain ⟨C₂, hC₂_pos, hC₂_ev⟩ := eventually_norm_symmL_trivializationAt_lt (F := F) (E := E) y
  have hcont₁ : ContinuousAt (fun b => (ey.coordChangeL ℝ e b : F →L[ℝ] F)) y :=
    (continuousOn_coordChange (R := ℝ) ey e).continuousAt
      ((ey.open_baseSet.inter e.open_baseSet).mem_nhds hmem)
  have hcont₂ : ContinuousAt (fun b => (e.coordChangeL ℝ ey b : F →L[ℝ] F)) y :=
    (continuousOn_coordChange (R := ℝ) e ey).continuousAt
      ((e.open_baseSet.inter ey.open_baseSet).mem_nhds ⟨hy, hey⟩)
  obtain ⟨C₃, hC₃_gt, hC₃_ev⟩ : ∃ C₃ : ℝ, ‖(ey.coordChangeL ℝ e y : F →L[ℝ] F)‖ < C₃ ∧
      ∀ᶠ b in 𝓝 y, ‖(ey.coordChangeL ℝ e b : F →L[ℝ] F)‖ < C₃ := by
    refine ⟨‖(ey.coordChangeL ℝ e y : F →L[ℝ] F)‖ + 1, lt_add_one _,
      hcont₁.norm.eventually (Iio_mem_nhds (lt_add_one _))⟩
  obtain ⟨C₄, hC₄_gt, hC₄_ev⟩ : ∃ C₄ : ℝ, ‖(e.coordChangeL ℝ ey y : F →L[ℝ] F)‖ < C₄ ∧
      ∀ᶠ b in 𝓝 y, ‖(e.coordChangeL ℝ ey b : F →L[ℝ] F)‖ < C₄ := by
    refine ⟨‖(e.coordChangeL ℝ ey y : F →L[ℝ] F)‖ + 1, lt_add_one _,
      hcont₂.norm.eventually (Iio_mem_nhds (lt_add_one _))⟩
  have hC₃_pos : 0 < C₃ := lt_of_le_of_lt (norm_nonneg _) hC₃_gt
  have hC₄_pos : 0 < C₄ := lt_of_le_of_lt (norm_nonneg _) hC₄_gt
  have hev : ∀ᶠ b in 𝓝 y, b ∈ ey.baseSet ∧ b ∈ e.baseSet ∧
      ‖ey.continuousLinearMapAt ℝ b‖ < C₁ ∧ ‖ey.symmL ℝ b‖ < C₂ ∧
      ‖(ey.coordChangeL ℝ e b : F →L[ℝ] F)‖ < C₃ ∧
      ‖(e.coordChangeL ℝ ey b : F →L[ℝ] F)‖ < C₄ := by
    filter_upwards [ey.open_baseSet.mem_nhds hey, e.open_baseSet.mem_nhds hy,
      hC₁_ev, hC₂_ev, hC₃_ev, hC₄_ev] with b hb₁ hb₂ hb₃ hb₄ hb₅ hb₆
    exact ⟨hb₁, hb₂, hb₃, hb₄, hb₅, hb₆⟩
  rcases Eventually.exists_mem hev with ⟨W, hyW, hW⟩
  rcases mem_nhds_iff.mp hyW with ⟨U, hUW, hU_open, hyU⟩
  refine ⟨U, hU_open, hyU, max (C₁ * C₃) (C₂ * C₄),
    lt_max_of_lt_left (mul_pos hC₁_pos hC₃_pos), ?_⟩
  intro b hbU
  obtain ⟨hbey, hbe, hb₁, hb₂, hb₃, hb₄⟩ := hW b (hUW hbU)
  constructor
  · have hcomp : e.continuousLinearMapAt ℝ b =
        (ey.coordChangeL ℝ e b : F →L[ℝ] F).comp (ey.continuousLinearMapAt ℝ b) :=
      continuousLinearMapAt_eq_coordChangeL_comp ey e ⟨hbey, hbe⟩
    calc ‖e.continuousLinearMapAt ℝ b‖
        = ‖(ey.coordChangeL ℝ e b : F →L[ℝ] F).comp (ey.continuousLinearMapAt ℝ b)‖ := by
          rw [hcomp]
      _ ≤ ‖(ey.coordChangeL ℝ e b : F →L[ℝ] F)‖ * ‖ey.continuousLinearMapAt ℝ b‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C₃ * C₁ := mul_le_mul hb₃.le hb₁.le (norm_nonneg _) hC₃_pos.le
      _ = C₁ * C₃ := by ring
      _ ≤ max (C₁ * C₃) (C₂ * C₄) := le_max_left _ _
  · have hcomp : e.symmL ℝ b =
        (ey.symmL ℝ b).comp (e.coordChangeL ℝ ey b : F →L[ℝ] F) :=
      symmL_eq_symmL_comp_coordChangeL e ey ⟨hbe, hbey⟩
    calc ‖e.symmL ℝ b‖
        = ‖(ey.symmL ℝ b).comp (e.coordChangeL ℝ ey b : F →L[ℝ] F)‖ := by
          rw [hcomp]
      _ ≤ ‖ey.symmL ℝ b‖ * ‖(e.coordChangeL ℝ ey b : F →L[ℝ] F)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C₂ * C₄ := mul_le_mul hb₂.le hb₄.le (norm_nonneg _) hC₂_pos.le
      _ ≤ max (C₁ * C₃) (C₂ * C₄) := le_max_right _ _

theorem exists_opNorm_le_on_compact
    (e : Trivialization F (Bundle.TotalSpace.proj (F := F) (E := E)))
    [e.IsLinear ℝ] [MemTrivializationAtlas e]
    {K : Set B} (hK : IsCompact K) (hKsub : K ⊆ e.baseSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ b ∈ K,
      ‖e.continuousLinearMapAt ℝ b‖ ≤ C ∧ ‖e.symmL ℝ b‖ ≤ C := by
  classical
  have hKbase : ∀ y ∈ K, y ∈ e.baseSet := fun y hy => hKsub hy
  let W : B → Set B := fun y =>
    if hy : y ∈ K then (exists_isOpen_opNorm_le e (hKbase y hy)).choose else ∅
  have hW_open : ∀ y, IsOpen (W y) := by
    intro y; simp only [W]
    split_ifs with hy
    · exact (exists_isOpen_opNorm_le e (hKbase y hy)).choose_spec.1
    · exact isOpen_empty
  have hW_mem : ∀ y, y ∈ K → y ∈ W y := by
    intro y hy; simp only [W, dite_eq_left hy]
    exact (exists_isOpen_opNorm_le e (hKbase y hy)).choose_spec.2.1
  let N : B → ℝ := fun y =>
    if hy : y ∈ K then (exists_isOpen_opNorm_le e (hKbase y hy)).choose_spec.2.2.choose
    else 1
  have hN_pos : ∀ y, 0 < N y := by
    intro y; simp only [N]
    split_ifs with hy
    · exact (exists_isOpen_opNorm_le e (hKbase y hy)).choose_spec.2.2.choose_spec.1
    · exact one_pos
  have hN_bound : ∀ y, y ∈ K → ∀ b ∈ W y,
      ‖e.continuousLinearMapAt ℝ b‖ ≤ N y ∧ ‖e.symmL ℝ b‖ ≤ N y := by
    intro y hy b hb
    simp only [W, dite_eq_left hy] at hb
    simp only [N, dite_eq_left hy]
    exact (exists_isOpen_opNorm_le e (hKbase y hy)).choose_spec.2.2.choose_spec.2 b hb
  have h_cover : K ⊆ ⋃ y ∈ K, W y := fun b hb =>
    Set.mem_iUnion₂.mpr ⟨b, hb, hW_mem b hb⟩
  rcases hK.elim_finite_subcover_image (b := K) (c := W)
    (fun y _ => hW_open y) h_cover with ⟨S, hS_sub, hS_finite, hS_cover⟩
  set S' : Finset B := hS_finite.toFinset with hS'_def
  have hS_cover' : K ⊆ ⋃ y ∈ S', W y := by
    intro b hb
    rcases Set.mem_iUnion.mp (hS_cover hb) with ⟨y, hy⟩
    rcases Set.mem_iUnion.mp hy with ⟨hy_S, hb_in⟩
    refine Set.mem_iUnion.mpr ⟨y, ?_⟩
    refine Set.mem_iUnion.mpr ⟨?_, hb_in⟩
    rw [hS'_def]; exact hS_finite.mem_toFinset.mpr hy_S
  have hS_sub_K : ∀ y ∈ S', y ∈ K := by
    intro y hy; rw [hS'_def] at hy
    exact hS_sub (hS_finite.mem_toFinset.mp hy)
  by_cases hS_empty : S' = ∅
  · refine ⟨1, one_pos, ?_⟩
    intro b hb
    have : b ∈ ⋃ y ∈ S', W y := hS_cover' hb
    rw [hS_empty] at this
    simp at this
  have hS_nonempty : S'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
  set C : ℝ := S'.sup' hS_nonempty N with hC_def
  have hC_pos : 0 < C := by
    rcases hS_nonempty with ⟨y, hy⟩
    exact (hN_pos y).trans_le (Finset.le_sup' (f := N) hy)
  refine ⟨C, hC_pos, ?_⟩
  intro b hb
  rcases Set.mem_iUnion.mp (hS_cover' hb) with ⟨y, hy⟩
  rcases Set.mem_iUnion.mp hy with ⟨hy_S, hb_in⟩
  have hbound := hN_bound y (hS_sub_K y hy_S) b hb_in
  exact ⟨hbound.1.trans (Finset.le_sup' (f := N) hy_S),
    hbound.2.trans (Finset.le_sup' (f := N) hy_S)⟩

end Bundle.Trivialization
