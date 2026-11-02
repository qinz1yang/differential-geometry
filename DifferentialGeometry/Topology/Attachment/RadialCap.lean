import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import DifferentialGeometry.Topology.Attachment.Union

set_option autoImplicit false
noncomputable section
open Set Function
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.Attachment

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev S (n : ℕ) := Metric.sphere (0 : E n) 1
private abbrev Cap (n : ℕ) (L : ℝ) := {x : E n // ‖x‖ ≤ L}
private abbrev Retained (n : ℕ) (B : ℝ) := S n × Ico (0 : ℝ) B
private abbrev Ball (n : ℕ) (L B : ℝ) := {x : E n // ‖x‖ < L + B}
private abbrev Shell (n : ℕ) (L B : ℝ) := {x : Ball n L B // L ≤ ‖x.val‖}

def radialCapBoundary {n : ℕ} {L : ℝ} (hL : 0 < L) : S n → Cap n L :=
  fun y => ⟨L • (y : E n), by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL,
      mem_sphere_zero_iff_norm.mp y.property, mul_one]⟩

def retainedBoundary {n : ℕ} {B : ℝ} (hB : 0 < B) : S n → Retained n B :=
  fun y => (y, ⟨0, ⟨le_rfl, hB⟩⟩)

private def retainedRadial {n : ℕ} {L B : ℝ} (q : Retained n B) : E n :=
  (L + q.2.val) • (q.1 : E n)

private theorem retainedRadial_norm {n : ℕ} {L B : ℝ} (hL : 0 < L) (q : Retained n B) :
    ‖retainedRadial (L := L) q‖ = L + q.2.val := by
  change ‖(L + q.2.val) • (q.1 : E n)‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (add_pos_of_pos_of_nonneg hL q.2.property.1),
    mem_sphere_zero_iff_norm.mp q.1.property, mul_one]

private def retainedToShell {n : ℕ} {L B : ℝ} (hL : 0 < L) (q : Retained n B) : Shell n L B :=
  ⟨⟨retainedRadial (L := L) q, by
    rw [retainedRadial_norm hL]
    linarith [q.2.property.2]⟩, by
    rw [retainedRadial_norm hL]
    exact le_add_of_nonneg_right q.2.property.1⟩

private def shellPunctured {n : ℕ} {L B : ℝ} (hL : 0 < L) (x : Shell n L B) : ({0}ᶜ : Set (E n)) :=
  ⟨x.val.val, by
    simpa only [mem_compl_iff, mem_singleton_iff] using
      norm_pos_iff.mp (hL.trans_le x.property)⟩

private def shellToRetained {n : ℕ} {L B : ℝ} (hL : 0 < L) (x : Shell n L B) : Retained n B :=
  ((homeomorphUnitSphereProd (E n) (shellPunctured hL x)).1,
    ⟨‖x.val.val‖ - L, ⟨sub_nonneg.mpr x.property, by linarith [x.val.property]⟩⟩)

def retainedCylinderHomeomorphShell {n : ℕ} {L B : ℝ} (hL : 0 < L) :
    Retained n B ≃ₜ Shell n L B where
  toFun := retainedToShell hL
  invFun := shellToRetained hL
  left_inv q := by
    apply Prod.ext
    · change (homeomorphUnitSphereProd (E n)
        ((homeomorphUnitSphereProd (E n)).symm
          (q.1, ⟨L + q.2.val, add_pos_of_pos_of_nonneg hL q.2.property.1⟩))).1 = q.1
      rw [Homeomorph.apply_symm_apply]
    · apply Subtype.ext
      change ‖retainedRadial (L := L) q‖ - L = q.2.val
      rw [retainedRadial_norm hL]
      ring
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change (L + (‖x.val.val‖ - L)) •
      ((homeomorphUnitSphereProd (E n) (shellPunctured hL x)).1 : E n) = x.val.val
    rw [show L + (‖x.val.val‖ - L) = ‖x.val.val‖ by ring]
    have h := congrArg (fun y : ({0}ᶜ : Set (E n)) => y.val)
      ((homeomorphUnitSphereProd (E n)).symm_apply_apply
        (shellPunctured hL x))
    simpa only [homeomorphUnitSphereProd_symm_apply_coe,
      homeomorphUnitSphereProd_apply_snd_coe, shellPunctured] using h
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_const.add (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_subtype_val.comp continuous_fst)
  continuous_invFun := by
    apply Continuous.prodMk
    · exact continuous_fst.comp ((homeomorphUnitSphereProd (E n)).continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
    · exact ((continuous_norm.comp
        (continuous_subtype_val.comp continuous_subtype_val)).sub continuous_const).subtype_mk _

theorem retainedCylinderHomeomorphShell_apply {n : ℕ} {L B : ℝ} (hL : 0 < L)
    (q : Retained n B) :
    ((retainedCylinderHomeomorphShell hL q).val : E n) =
      (L + q.2.val) • (q.1 : E n) := rfl

theorem retainedCylinderHomeomorphShell_symm_snd {n : ℕ} {L B : ℝ} (hL : 0 < L)
    (x : Shell n L B) :
    ((retainedCylinderHomeomorphShell hL).symm x).2.val = ‖x.val.val‖ - L := rfl

private def capInclusion {n : ℕ} {L B : ℝ} (hB : 0 < B) : Cap n L → Ball n L B :=
  fun x => ⟨x.val, by linarith [x.property]⟩

private theorem capInclusion_injective {n : ℕ} {L B : ℝ} (hB : 0 < B) :
    Injective (capInclusion (n := n) (L := L) hB) := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : Ball n L B => z.val) h)

private theorem capInclusion_continuous {n : ℕ} {L B : ℝ} (hB : 0 < B) :
    Continuous (capInclusion (n := n) (L := L) hB) :=
  continuous_subtype_val.subtype_mk _

private theorem shell_isClosed (n : ℕ) (L B : ℝ) :
    IsClosed {x : Ball n L B | L ≤ ‖x.val‖} :=
  isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)

private theorem cap_isCompact (n : ℕ) (L : ℝ) : IsCompact {x : E n | ‖x‖ ≤ L} := by
  have he : {x : E n | ‖x‖ ≤ L} = Metric.closedBall (0 : E n) L := by
    ext x
    simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  rw [he]
  exact isCompact_closedBall 0 L

private theorem capInclusion_boundary {n : ℕ} {L B : ℝ} (hL : 0 < L) (hB : 0 < B)
    (x : Cap n L) (hx : L ≤ ‖(capInclusion hB x).val‖) :
    x ∈ range (radialCapBoundary (n := n) hL) := by
  have hxnorm : ‖x.val‖ = L := le_antisymm x.property hx
  let p : ({0}ᶜ : Set (E n)) :=
    ⟨x.val, by simpa only [mem_compl_iff, mem_singleton_iff] using
      norm_pos_iff.mp (by rw [hxnorm]; exact hL)⟩
  refine ⟨(homeomorphUnitSphereProd (E n) p).1, ?_⟩
  apply Subtype.ext
  change L • ((homeomorphUnitSphereProd (E n) p).1 : E n) = x.val
  have h := congrArg (fun y : ({0}ᶜ : Set (E n)) => y.val)
    ((homeomorphUnitSphereProd (E n)).symm_apply_apply p)
  simpa only [homeomorphUnitSphereProd_symm_apply_coe,
    homeomorphUnitSphereProd_apply_snd_coe, p, hxnorm] using h

private theorem shell_union_range_capInclusion {n : ℕ} {L B : ℝ} (hB : 0 < B) :
    {x : Ball n L B | L ≤ ‖x.val‖} ∪ range (capInclusion (n := n) (L := L) hB) = univ := by
  ext x
  constructor
  · intro _
    exact mem_univ x
  · intro _
    by_cases hx : L ≤ ‖x.val‖
    · exact Or.inl hx
    · exact Or.inr ⟨⟨x.val, (lt_of_not_ge hx).le⟩, Subtype.ext rfl⟩

private theorem retainedBoundary_capInclusion {n : ℕ} {L B : ℝ} (hL : 0 < L) (hB : 0 < B)
    (y : S n) :
    (retainedCylinderHomeomorphShell hL (retainedBoundary hB y)).val =
      capInclusion hB (radialCapBoundary hL y) := by
  apply Subtype.ext
  change (L + 0) • (y : E n) = L • (y : E n)
  rw [add_zero]

def radialCapAttachmentHomeomorph {n : ℕ} {L B : ℝ} (hL : 0 < L) (hB : 0 < B) :
    AdjunctionSpace (radialCapBoundary (n := n) hL) (retainedBoundary (n := n) hB) ≃ₜ
      Metric.ball (0 : E n) (L + B) := by
  letI : CompactSpace (Cap n L) := isCompact_iff_compactSpace.mp (cap_isCompact n L)
  let H := retainedCylinderHomeomorphShell (n := n) (B := B) hL
  let i := radialCapBoundary (n := n) hL
  let φ := retainedBoundary (n := n) hB
  let c := capInclusion (n := n) (L := L) hB
  let Q := adjunctionHomeomorphUnionImage i (H ∘ φ) c
    (retainedBoundary_capInclusion hL hB)
    (capInclusion_injective hB) (capInclusion_continuous hB)
    (capInclusion_boundary hL hB) (shell_isClosed n L B)
  exact (((adjunctionHomeoOfLowerEquiv i φ H).symm.trans Q).trans
    ((Homeomorph.setCongr (shell_union_range_capInclusion (n := n) (L := L) hB)).trans
      (Homeomorph.Set.univ (Ball n L B)))).trans
    (Homeomorph.setCongr (by
      ext x
      change ‖x‖ < L + B ↔ dist x 0 < L + B
      rw [dist_zero_right]))

theorem radialCapAttachmentHomeomorph_cap {n : ℕ} {L B : ℝ} (hL : 0 < L) (hB : 0 < B)
    (x : Cap n L) :
    (radialCapAttachmentHomeomorph (n := n) hL hB
      (adjunctionCell (radialCapBoundary (n := n) hL) (retainedBoundary (n := n) hB) x) : E n) = x.val := rfl

theorem radialCapAttachmentHomeomorph_retained {n : ℕ} {L B : ℝ} (hL : 0 < L) (hB : 0 < B)
    (q : Retained n B) :
    (radialCapAttachmentHomeomorph (n := n) hL hB
      (adjunctionLower (i := radialCapBoundary (n := n) hL) (retainedBoundary (n := n) hB) q) : E n) =
      (L + q.2.val) • (q.1 : E n) := rfl

end DifferentialGeometry.Topology.Attachment
