module

public import DifferentialGeometry.Topology.Attachment.Basic
public import DifferentialGeometry.Topology.Handle.Duality
public import DifferentialGeometry.Topology.Homotopy.ClosedCell
public import DifferentialGeometry.Topology.Homotopy.Interval
public import DifferentialGeometry.Topology.MetricSpace.RadialCollar

@[expose] public section

namespace DifferentialGeometry.Topology.Handle

open DifferentialGeometry.Topology.Homotopy
open ContinuousMap
open unitInterval

theorem radialStep_cellBoundary_norm (k : ℕ) (t : Set.Ico (0 : ℝ) 1)
    (u : CellBoundary k) :
    ‖(radialStep k (icoToI t) (cellBoundaryInclusion k u) : EuclideanSpace ℝ (Fin k))‖ =
      1 - (t : ℝ) := by
  rw [radialStep_norm]
  have hb : ‖(cellBoundaryInclusion k u : EuclideanSpace ℝ (Fin k))‖ = 1 := by
    simpa [cellBoundaryInclusion] using u.2
  simp [hb]

theorem radialStep_cellBoundary_ne_zero (k : ℕ) (t : Set.Ico (0 : ℝ) 1)
    (u : CellBoundary k) :
    (radialStep k (icoToI t) (cellBoundaryInclusion k u) : EuclideanSpace ℝ (Fin k)) ≠ 0 := by
  intro hz
  have hnorm := radialStep_cellBoundary_norm k t u
  rw [hz, norm_zero] at hnorm
  have ht : (t : ℝ) < 1 := t.2.2
  linarith

private theorem norm_smul_cellBoundary {k : ℕ} (t : Set.Ico (0 : ℝ) 1) (u : CellBoundary k) :
    ‖(1 - (t : ℝ)) • (u : EuclideanSpace ℝ (Fin k))‖ = 1 - (t : ℝ) := by
  have ht : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := le_of_lt t.2.2
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hb : ‖(u : EuclideanSpace ℝ (Fin k))‖ = 1 := u.2
  rw [hb]
  ring

theorem not_mem_cocore_of_ne_zero (k l : ℕ) {p : StandardHandle k l}
    (hne : (p.1 : EuclideanSpace ℝ (Fin k)) ≠ 0) :
    p ∉ cocoreDisk k l := by
  intro hp
  apply hne
  have hp' := congrArg (fun q : ClosedCell k => (q : EuclideanSpace ℝ (Fin k))) hp
  simpa [closedCellCenter] using hp'

theorem ne_zero_of_not_mem_cocore (k l : ℕ) {p : StandardHandle k l}
    (hp : p ∉ cocoreDisk k l) :
    (p.1 : EuclideanSpace ℝ (Fin k)) ≠ 0 := by
  intro hz
  exact hp (Subtype.ext (by simpa [closedCellCenter] using hz))

theorem not_mem_core_of_ne_zero (k l : ℕ) {p : StandardHandle k l}
    (hne : (p.2 : EuclideanSpace ℝ (Fin l)) ≠ 0) :
    p ∉ coreDisk k l := by
  intro hp
  apply hne
  have hp' := congrArg (fun q : ClosedCell l => (q : EuclideanSpace ℝ (Fin l))) hp
  simpa [closedCellCenter] using hp'

theorem ne_zero_of_not_mem_core (k l : ℕ) {p : StandardHandle k l}
    (hp : p ∉ coreDisk k l) :
    (p.2 : EuclideanSpace ℝ (Fin l)) ≠ 0 := by
  intro hz
  exact hp (Subtype.ext (by simpa [closedCellCenter] using hz))

private theorem radialStep_boundaryNormalize {k : ℕ} (x : EuclideanSpace ℝ (Fin k))
    (hx : x ≠ 0) (hle : ‖x‖ ≤ 1) :
    radialStep k (icoToI ⟨1 - ‖x‖, by
      constructor
      · linarith
      · have hlt : 0 < ‖x‖ := norm_pos_iff.mpr hx
        linarith⟩) (cellBoundaryInclusion k (boundaryNormalize x hx)) = ⟨x, hle⟩ := by
  apply Subtype.ext
  change (1 - (1 - ‖x‖)) • (‖x‖⁻¹ • x) = x
  have hsub : 1 - (1 - ‖x‖) = ‖x‖ := by ring
  rw [hsub]
  rw [smul_smul]
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
  simp

noncomputable def metricSphereHomeomorphCellBoundary (k : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ≃ₜ CellBoundary k where
  toFun x := ⟨(x : EuclideanSpace ℝ (Fin k)), by
    simp⟩
  invFun x := ⟨(x : EuclideanSpace ℝ (Fin k)), by
    simpa [Metric.mem_sphere, dist_eq_norm] using x.2⟩
  left_inv x := by rfl
  right_inv x := by rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val

noncomputable def unitBallPuncturedHomeomorph (k : ℕ) :
    {p : EuclideanSpace ℝ (Fin k) // p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ∧ p ≠ 0} ≃ₜ
      CellBoundary k × Set.Ico (0 : ℝ) 1 :=
  (Metric.puncturedUnitBallHomeomorph (EuclideanSpace ℝ (Fin k))).trans
    ((metricSphereHomeomorphCellBoundary k).prodCongr (Homeomorph.refl (Set.Ico (0 : ℝ) 1)))

private theorem unitBallPuncturedHomeomorph_fst (k : ℕ)
    (p : {p : EuclideanSpace ℝ (Fin k) // p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ∧ p ≠ 0}) :
    ((unitBallPuncturedHomeomorph k) p).1 =
      boundaryNormalize (p : EuclideanSpace ℝ (Fin k)) p.2.2 := by
  rfl

private theorem unitBallPuncturedHomeomorph_snd (k : ℕ)
    (p : {p : EuclideanSpace ℝ (Fin k) // p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ∧ p ≠ 0}) :
    ((unitBallPuncturedHomeomorph k) p).2 =
      (⟨1 - ‖(p : EuclideanSpace ℝ (Fin k))‖,
        one_minus_norm_mem_Ico
          (x := (⟨(p : EuclideanSpace ℝ (Fin k)), by
            simpa [Metric.mem_closedBall, dist_eq_norm] using p.2.1⟩ : ClosedCell k)) p.2.2⟩ :
        Set.Ico (0 : ℝ) 1) := by
  rfl

noncomputable def attachingCollarInvFun (k l : ℕ) :
    {p : StandardHandle k l // p ∉ cocoreDisk k l} →
      AttachingRegion k l × Set.Ico (0 : ℝ) 1 :=
  fun p =>
    let q : {q : EuclideanSpace ℝ (Fin k) //
        q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ∧ q ≠ 0} :=
      ⟨(p : StandardHandle k l).1, by
        constructor
        · rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
          exact (p : StandardHandle k l).1.2
        · exact ne_zero_of_not_mem_cocore k l p.2⟩
    let z := (unitBallPuncturedHomeomorph k) q
    ((z.1, (p : StandardHandle k l).2), z.2)

theorem continuous_attachingCollarInvFun (k l : ℕ) :
    Continuous (attachingCollarInvFun k l) := by
  have hq : Continuous (fun p : {p : StandardHandle k l // p ∉ cocoreDisk k l} =>
      (⟨(p : StandardHandle k l).1, by
        constructor
        · rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
          exact (p : StandardHandle k l).1.2
        · exact ne_zero_of_not_mem_cocore k l p.2⟩ :
        {q : EuclideanSpace ℝ (Fin k) //
          q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ∧ q ≠ 0})) := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hz := (unitBallPuncturedHomeomorph k).continuous.comp hq
  exact (hz.fst.prodMk (continuous_snd.comp continuous_subtype_val)).prodMk hz.snd

private theorem attachingCollarInvFun_apply (k l : ℕ)
    (p : {p : StandardHandle k l // p ∉ cocoreDisk k l}) :
    attachingCollarInvFun k l p =
      ((boundaryNormalize ((p : StandardHandle k l).1 : EuclideanSpace ℝ (Fin k))
          (ne_zero_of_not_mem_cocore k l p.2), (p : StandardHandle k l).2),
        (⟨1 - ‖((p : StandardHandle k l).1 : EuclideanSpace ℝ (Fin k))‖,
          one_minus_norm_mem_Ico (ne_zero_of_not_mem_cocore k l p.2)⟩ :
          Set.Ico (0 : ℝ) 1)) := by
  apply Prod.ext
  · apply Prod.ext
    · dsimp [attachingCollarInvFun]
      rw [unitBallPuncturedHomeomorph_fst]
    · rfl
  · apply Subtype.ext
    dsimp [attachingCollarInvFun]
    rw [unitBallPuncturedHomeomorph_snd]

noncomputable def attachingCollar (k l : ℕ) :
    (AttachingRegion k l × Set.Ico (0 : ℝ) 1) ≃ₜ
      {p : StandardHandle k l // p ∉ cocoreDisk k l} where
  toFun := fun z => ⟨(radialStep k (icoToI z.2) (cellBoundaryInclusion k z.1.1), z.1.2), by
    exact not_mem_cocore_of_ne_zero k l (radialStep_cellBoundary_ne_zero k z.2 z.1.1)⟩
  invFun := attachingCollarInvFun k l
  left_inv := by
    intro z
    rcases z with ⟨⟨u, y⟩, t⟩
    apply Prod.ext
    · apply Prod.ext
      · apply Subtype.ext
        have hx : (radialStep k (icoToI t) (cellBoundaryInclusion k u) :
            EuclideanSpace ℝ (Fin k)) = (1 - (t : ℝ)) • (u : EuclideanSpace ℝ (Fin k)) := by
          simp [radialStep, icoToI, cellBoundaryInclusion]
        rw [attachingCollarInvFun_apply]
        dsimp [boundaryNormalize]
        rw [hx]
        rw [norm_smul_cellBoundary t u]
        rw [smul_smul]
        have h : (1 : ℝ) - (t : ℝ) ≠ 0 := by
          have ht : (t : ℝ) < 1 := t.2.2
          linarith
        rw [inv_mul_cancel₀ h]
        simp
      · rfl
    · apply Subtype.ext
      rw [attachingCollarInvFun_apply]
      change 1 - ‖(radialStep k (icoToI t) (cellBoundaryInclusion k u) :
        EuclideanSpace ℝ (Fin k))‖ = (t : ℝ)
      rw [radialStep_cellBoundary_norm]
      ring
  right_inv := by
    intro p
    rcases p with ⟨q, hq⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rw [attachingCollarInvFun_apply]
      exact congrArg (fun z : ClosedCell k => (z : EuclideanSpace ℝ (Fin k)))
        (radialStep_boundaryNormalize (q.1 : EuclideanSpace ℝ (Fin k))
          (ne_zero_of_not_mem_cocore k l hq) q.1.2)
    · rfl
  continuous_toFun := by
    have h₁ : Continuous (fun z : AttachingRegion k l × Set.Ico (0 : ℝ) 1 =>
        radialStep k (icoToI z.2) (cellBoundaryInclusion k z.1.1)) := by
      exact (continuous_radialStep k).comp
        ((continuous_icoToI.comp continuous_snd).prodMk
          ((continuous_cellBoundaryInclusion k).comp (continuous_fst.comp continuous_fst)))
    have h₂ : Continuous (fun z : AttachingRegion k l × Set.Ico (0 : ℝ) 1 => z.1.2) :=
      continuous_snd.comp continuous_fst
    exact Continuous.subtype_mk
      (h₁.prodMk h₂)
      (by
        intro z
        exact not_mem_cocore_of_ne_zero k l (radialStep_cellBoundary_ne_zero k z.2 z.1.1))
  continuous_invFun := continuous_attachingCollarInvFun k l

noncomputable def beltCollarInvFun (k l : ℕ) :
    {p : StandardHandle k l // p ∉ coreDisk k l} →
      BeltRegion k l × Set.Ico (0 : ℝ) 1 :=
  fun p =>
    let q : {q : EuclideanSpace ℝ (Fin l) //
        q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin l)) 1 ∧ q ≠ 0} :=
      ⟨(p : StandardHandle k l).2, by
        constructor
        · rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
          exact (p : StandardHandle k l).2.2
        · exact ne_zero_of_not_mem_core k l p.2⟩
    let z := (unitBallPuncturedHomeomorph l) q
    (((p : StandardHandle k l).1, z.1), z.2)

theorem continuous_beltCollarInvFun (k l : ℕ) :
    Continuous (beltCollarInvFun k l) := by
  have hq : Continuous (fun p : {p : StandardHandle k l // p ∉ coreDisk k l} =>
      (⟨(p : StandardHandle k l).2, by
        constructor
        · rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
          exact (p : StandardHandle k l).2.2
        · exact ne_zero_of_not_mem_core k l p.2⟩ :
        {q : EuclideanSpace ℝ (Fin l) //
          q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin l)) 1 ∧ q ≠ 0})) := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hz := (unitBallPuncturedHomeomorph l).continuous.comp hq
  exact ((continuous_fst.comp continuous_subtype_val).prodMk hz.fst).prodMk hz.snd

private theorem beltCollarInvFun_apply (k l : ℕ)
    (p : {p : StandardHandle k l // p ∉ coreDisk k l}) :
    beltCollarInvFun k l p =
      (((p : StandardHandle k l).1,
        boundaryNormalize ((p : StandardHandle k l).2 : EuclideanSpace ℝ (Fin l))
          (ne_zero_of_not_mem_core k l p.2)),
        (⟨1 - ‖((p : StandardHandle k l).2 : EuclideanSpace ℝ (Fin l))‖,
          one_minus_norm_mem_Ico (ne_zero_of_not_mem_core k l p.2)⟩ :
          Set.Ico (0 : ℝ) 1)) := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · dsimp [beltCollarInvFun]
      rw [unitBallPuncturedHomeomorph_fst]
  · apply Subtype.ext
    dsimp [beltCollarInvFun]
    rw [unitBallPuncturedHomeomorph_snd]

noncomputable def beltCollar (k l : ℕ) :
    (BeltRegion k l × Set.Ico (0 : ℝ) 1) ≃ₜ
      {p : StandardHandle k l // p ∉ coreDisk k l} where
  toFun := fun z => ⟨(z.1.1, radialStep l (icoToI z.2) (cellBoundaryInclusion l z.1.2)), by
    exact not_mem_core_of_ne_zero k l (radialStep_cellBoundary_ne_zero l z.2 z.1.2)⟩
  invFun := beltCollarInvFun k l
  left_inv := by
    intro z
    rcases z with ⟨⟨x, v⟩, t⟩
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Subtype.ext
        have hx : (radialStep l (icoToI t) (cellBoundaryInclusion l v) :
            EuclideanSpace ℝ (Fin l)) = (1 - (t : ℝ)) • (v : EuclideanSpace ℝ (Fin l)) := by
          simp [radialStep, icoToI, cellBoundaryInclusion]
        rw [beltCollarInvFun_apply]
        dsimp [boundaryNormalize]
        rw [hx]
        rw [norm_smul_cellBoundary t v]
        rw [smul_smul]
        have h : (1 : ℝ) - (t : ℝ) ≠ 0 := by
          have ht : (t : ℝ) < 1 := t.2.2
          linarith
        rw [inv_mul_cancel₀ h]
        simp
    · apply Subtype.ext
      rw [beltCollarInvFun_apply]
      change 1 - ‖(radialStep l (icoToI t) (cellBoundaryInclusion l v) :
        EuclideanSpace ℝ (Fin l))‖ = (t : ℝ)
      rw [radialStep_cellBoundary_norm]
      ring
  right_inv := by
    intro p
    rcases p with ⟨q, hq⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      rw [beltCollarInvFun_apply]
      exact congrArg (fun z : ClosedCell l => (z : EuclideanSpace ℝ (Fin l)))
        (radialStep_boundaryNormalize (q.2 : EuclideanSpace ℝ (Fin l))
          (ne_zero_of_not_mem_core k l hq) q.2.2)
  continuous_toFun := by
    have h₁ : Continuous (fun z : BeltRegion k l × Set.Ico (0 : ℝ) 1 =>
        radialStep l (icoToI z.2) (cellBoundaryInclusion l z.1.2)) := by
      exact (continuous_radialStep l).comp
        ((continuous_icoToI.comp continuous_snd).prodMk
          ((continuous_cellBoundaryInclusion l).comp (continuous_snd.comp continuous_fst)))
    have h₂ : Continuous (fun z : BeltRegion k l × Set.Ico (0 : ℝ) 1 => z.1.1) :=
      continuous_fst.comp continuous_fst
    exact Continuous.subtype_mk
      (h₂.prodMk h₁)
      (by
        intro z
        exact not_mem_core_of_ne_zero k l (radialStep_cellBoundary_ne_zero l z.2 z.1.2))
  continuous_invFun := continuous_beltCollarInvFun k l

noncomputable def bicollarInvFun (k l : ℕ) :
    {p : StandardHandle k l // p ∉ coreDisk k l ∧ p ∉ cocoreDisk k l} →
      Corner k l × Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 :=
  fun p =>
    let q₁ : {q : EuclideanSpace ℝ (Fin k) //
        q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ∧ q ≠ 0} :=
      ⟨(p : StandardHandle k l).1, by
        constructor
        · rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
          exact (p : StandardHandle k l).1.2
        · exact ne_zero_of_not_mem_cocore k l p.2.2⟩
    let q₂ : {q : EuclideanSpace ℝ (Fin l) //
        q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin l)) 1 ∧ q ≠ 0} :=
      ⟨(p : StandardHandle k l).2, by
        constructor
        · rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
          exact (p : StandardHandle k l).2.2
        · exact ne_zero_of_not_mem_core k l p.2.1⟩
    let z₁ := (unitBallPuncturedHomeomorph k) q₁
    let z₂ := (unitBallPuncturedHomeomorph l) q₂
    ((z₁.1, z₂.1), z₁.2, z₂.2)

theorem continuous_bicollarInvFun (k l : ℕ) :
    Continuous (bicollarInvFun k l) := by
  have hq₁ : Continuous (fun p : {p : StandardHandle k l // p ∉ coreDisk k l ∧ p ∉ cocoreDisk k l} =>
      (⟨(p : StandardHandle k l).1, by
        constructor
        · rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
          exact (p : StandardHandle k l).1.2
        · exact ne_zero_of_not_mem_cocore k l p.2.2⟩ :
        {q : EuclideanSpace ℝ (Fin k) //
          q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ∧ q ≠ 0})) := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hq₂ : Continuous (fun p : {p : StandardHandle k l // p ∉ coreDisk k l ∧ p ∉ cocoreDisk k l} =>
      (⟨(p : StandardHandle k l).2, by
        constructor
        · rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
          exact (p : StandardHandle k l).2.2
        · exact ne_zero_of_not_mem_core k l p.2.1⟩ :
        {q : EuclideanSpace ℝ (Fin l) //
          q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin l)) 1 ∧ q ≠ 0})) := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hz₁ := (unitBallPuncturedHomeomorph k).continuous.comp hq₁
  have hz₂ := (unitBallPuncturedHomeomorph l).continuous.comp hq₂
  exact (hz₁.fst.prodMk hz₂.fst).prodMk (hz₁.snd.prodMk hz₂.snd)

private theorem bicollarInvFun_apply (k l : ℕ)
    (p : {p : StandardHandle k l // p ∉ coreDisk k l ∧ p ∉ cocoreDisk k l}) :
    bicollarInvFun k l p =
      ((boundaryNormalize ((p : StandardHandle k l).1 : EuclideanSpace ℝ (Fin k))
          (ne_zero_of_not_mem_cocore k l p.2.2),
        boundaryNormalize ((p : StandardHandle k l).2 : EuclideanSpace ℝ (Fin l))
          (ne_zero_of_not_mem_core k l p.2.1)),
        (⟨1 - ‖((p : StandardHandle k l).1 : EuclideanSpace ℝ (Fin k))‖,
            one_minus_norm_mem_Ico (ne_zero_of_not_mem_cocore k l p.2.2)⟩,
          ⟨1 - ‖((p : StandardHandle k l).2 : EuclideanSpace ℝ (Fin l))‖,
            one_minus_norm_mem_Ico (ne_zero_of_not_mem_core k l p.2.1)⟩)) := by
  apply Prod.ext
  · apply Prod.ext
    · dsimp [bicollarInvFun]
      rw [unitBallPuncturedHomeomorph_fst]
    · dsimp [bicollarInvFun]
      rw [unitBallPuncturedHomeomorph_fst]
  · apply Prod.ext
    · apply Subtype.ext
      dsimp [bicollarInvFun]
      rw [unitBallPuncturedHomeomorph_snd]
    · apply Subtype.ext
      dsimp [bicollarInvFun]
      rw [unitBallPuncturedHomeomorph_snd]

noncomputable def bicollar (k l : ℕ) :
    (Corner k l × Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1) ≃ₜ
      {p : StandardHandle k l // p ∉ coreDisk k l ∧ p ∉ cocoreDisk k l} where
  toFun := fun z => ⟨(radialStep k (icoToI z.2.1) (cellBoundaryInclusion k z.1.1),
    radialStep l (icoToI z.2.2) (cellBoundaryInclusion l z.1.2)), by
    constructor
    · exact not_mem_core_of_ne_zero k l (radialStep_cellBoundary_ne_zero l z.2.2 z.1.2)
    · exact not_mem_cocore_of_ne_zero k l (radialStep_cellBoundary_ne_zero k z.2.1 z.1.1)⟩
  invFun := bicollarInvFun k l
  left_inv := by
    intro z
    rcases z with ⟨⟨u, v⟩, ⟨t₁, t₂⟩⟩
    apply Prod.ext
    · apply Prod.ext
      · apply Subtype.ext
        have hx₁ : (radialStep k (icoToI t₁) (cellBoundaryInclusion k u) :
            EuclideanSpace ℝ (Fin k)) = (1 - (t₁ : ℝ)) • (u : EuclideanSpace ℝ (Fin k)) := by
          simp [radialStep, icoToI, cellBoundaryInclusion]
        rw [bicollarInvFun_apply]
        dsimp [boundaryNormalize]
        rw [hx₁]
        rw [norm_smul_cellBoundary t₁ u]
        rw [smul_smul]
        have h₁ : (1 : ℝ) - (t₁ : ℝ) ≠ 0 := by
          have ht : (t₁ : ℝ) < 1 := t₁.2.2
          linarith
        rw [inv_mul_cancel₀ h₁]
        simp
      · apply Subtype.ext
        have hx₂ : (radialStep l (icoToI t₂) (cellBoundaryInclusion l v) :
            EuclideanSpace ℝ (Fin l)) = (1 - (t₂ : ℝ)) • (v : EuclideanSpace ℝ (Fin l)) := by
          simp [radialStep, icoToI, cellBoundaryInclusion]
        rw [bicollarInvFun_apply]
        dsimp [boundaryNormalize]
        rw [hx₂]
        rw [norm_smul_cellBoundary t₂ v]
        rw [smul_smul]
        have h₂ : (1 : ℝ) - (t₂ : ℝ) ≠ 0 := by
          have ht : (t₂ : ℝ) < 1 := t₂.2.2
          linarith
        rw [inv_mul_cancel₀ h₂]
        simp
    · apply Prod.ext
      · apply Subtype.ext
        rw [bicollarInvFun_apply]
        change 1 - ‖(radialStep k (icoToI t₁) (cellBoundaryInclusion k u) :
          EuclideanSpace ℝ (Fin k))‖ = (t₁ : ℝ)
        rw [radialStep_cellBoundary_norm]
        ring
      · apply Subtype.ext
        rw [bicollarInvFun_apply]
        change 1 - ‖(radialStep l (icoToI t₂) (cellBoundaryInclusion l v) :
          EuclideanSpace ℝ (Fin l))‖ = (t₂ : ℝ)
        rw [radialStep_cellBoundary_norm]
        ring
  right_inv := by
    intro p
    rcases p with ⟨q, hq⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rw [bicollarInvFun_apply]
      exact congrArg (fun z : ClosedCell k => (z : EuclideanSpace ℝ (Fin k)))
        (radialStep_boundaryNormalize (q.1 : EuclideanSpace ℝ (Fin k))
          (ne_zero_of_not_mem_cocore k l hq.2) q.1.2)
    · apply Subtype.ext
      rw [bicollarInvFun_apply]
      exact congrArg (fun z : ClosedCell l => (z : EuclideanSpace ℝ (Fin l)))
        (radialStep_boundaryNormalize (q.2 : EuclideanSpace ℝ (Fin l))
          (ne_zero_of_not_mem_core k l hq.1) q.2.2)
  continuous_toFun := by
    have h₁ : Continuous (fun z : Corner k l × Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 =>
        radialStep k (icoToI z.2.1) (cellBoundaryInclusion k z.1.1)) := by
      exact (continuous_radialStep k).comp
        ((continuous_icoToI.comp (continuous_fst.comp continuous_snd)).prodMk
          ((continuous_cellBoundaryInclusion k).comp (continuous_fst.comp continuous_fst)))
    have h₂ : Continuous (fun z : Corner k l × Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 =>
        radialStep l (icoToI z.2.2) (cellBoundaryInclusion l z.1.2)) := by
      exact (continuous_radialStep l).comp
        ((continuous_icoToI.comp (continuous_snd.comp continuous_snd)).prodMk
          ((continuous_cellBoundaryInclusion l).comp (continuous_snd.comp continuous_fst)))
    exact Continuous.subtype_mk
      (h₁.prodMk h₂)
      (by
        intro z
        constructor
        · exact not_mem_core_of_ne_zero k l (radialStep_cellBoundary_ne_zero l z.2.2 z.1.2)
        · exact not_mem_cocore_of_ne_zero k l (radialStep_cellBoundary_ne_zero k z.2.1 z.1.1))
  continuous_invFun := continuous_bicollarInvFun k l

theorem attachingCollar_zero (k l : ℕ) (a : AttachingRegion k l) :
    ((attachingCollar k l) (a, ⟨0, by norm_num⟩) : StandardHandle k l) =
      attachingInclusion k l a := by
  rcases a with ⟨u, y⟩
  simp [attachingCollar, attachingInclusion, icoToI, Set.inclusion, radialStep]

theorem beltCollar_zero (k l : ℕ) (a : BeltRegion k l) :
    ((beltCollar k l) (a, ⟨0, by norm_num⟩) : StandardHandle k l) =
      beltInclusion k l a := by
  rcases a with ⟨x, v⟩
  simp [beltCollar, beltInclusion, icoToI, Set.inclusion, radialStep]

theorem bicollar_zero (k l : ℕ) (c : Corner k l) :
    ((bicollar k l) (c, (⟨0, by norm_num⟩, ⟨0, by norm_num⟩)) : StandardHandle k l) =
      cornerInclusion k l c := by
  rcases c with ⟨u, v⟩
  simp [bicollar, cornerInclusion, icoToI, Set.inclusion, radialStep]

theorem attachingCollar_apply (k l : ℕ) (a : AttachingRegion k l) (t : Set.Ico (0 : ℝ) 1) :
    ((attachingCollar k l) (a, t) : StandardHandle k l) =
      (radialStep k (icoToI t) (cellBoundaryInclusion k a.1), a.2) := by
  rcases a with ⟨u, y⟩
  rfl

theorem beltCollar_apply (k l : ℕ) (a : BeltRegion k l) (t : Set.Ico (0 : ℝ) 1) :
    ((beltCollar k l) (a, t) : StandardHandle k l) =
      (a.1, radialStep l (icoToI t) (cellBoundaryInclusion l a.2)) := by
  rcases a with ⟨x, v⟩
  rfl

theorem bicollar_apply (k l : ℕ) (c : Corner k l) (t₁ t₂ : Set.Ico (0 : ℝ) 1) :
    ((bicollar k l) (c, (t₁, t₂)) : StandardHandle k l) =
      (radialStep k (icoToI t₁) (cellBoundaryInclusion k c.1),
        radialStep l (icoToI t₂) (cellBoundaryInclusion l c.2)) := by
  rcases c with ⟨u, v⟩
  rfl

theorem attachingCollar_symm_apply (k l : ℕ) (p : {p : StandardHandle k l // p ∉ cocoreDisk k l}) :
    (attachingCollar k l).symm p =
      ((boundaryNormalize ((p : StandardHandle k l).1 : EuclideanSpace ℝ (Fin k))
          (ne_zero_of_not_mem_cocore k l p.2), (p : StandardHandle k l).2),
        ⟨1 - ‖((p : StandardHandle k l).1 : EuclideanSpace ℝ (Fin k))‖,
          one_minus_norm_mem_Ico (ne_zero_of_not_mem_cocore k l p.2)⟩) := by
  exact attachingCollarInvFun_apply k l p

theorem beltCollar_symm_apply (k l : ℕ) (p : {p : StandardHandle k l // p ∉ coreDisk k l}) :
    (beltCollar k l).symm p =
      (((p : StandardHandle k l).1,
        boundaryNormalize ((p : StandardHandle k l).2 : EuclideanSpace ℝ (Fin l))
          (ne_zero_of_not_mem_core k l p.2)),
        ⟨1 - ‖((p : StandardHandle k l).2 : EuclideanSpace ℝ (Fin l))‖,
          one_minus_norm_mem_Ico (ne_zero_of_not_mem_core k l p.2)⟩) := by
  exact beltCollarInvFun_apply k l p

theorem bicollar_symm_apply (k l : ℕ) (p : {p : StandardHandle k l //
      p ∉ coreDisk k l ∧ p ∉ cocoreDisk k l}) :
    (bicollar k l).symm p =
      ((boundaryNormalize ((p : StandardHandle k l).1 : EuclideanSpace ℝ (Fin k))
          (ne_zero_of_not_mem_cocore k l p.2.2),
        boundaryNormalize ((p : StandardHandle k l).2 : EuclideanSpace ℝ (Fin l))
          (ne_zero_of_not_mem_core k l p.2.1)),
        (⟨1 - ‖((p : StandardHandle k l).1 : EuclideanSpace ℝ (Fin k))‖,
            one_minus_norm_mem_Ico (ne_zero_of_not_mem_cocore k l p.2.2)⟩,
          ⟨1 - ‖((p : StandardHandle k l).2 : EuclideanSpace ℝ (Fin l))‖,
            one_minus_norm_mem_Ico (ne_zero_of_not_mem_core k l p.2.1)⟩)) := by
  exact bicollarInvFun_apply k l p

theorem swap_attachingCollar (k l : ℕ) (a : AttachingRegion k l) (t : Set.Ico (0 : ℝ) 1) :
    (swap k l ((attachingCollar k l) (a, t)) : StandardHandle l k) =
      (beltCollar l k (Prod.swap a, t) : StandardHandle l k) := by
  rcases a with ⟨u, y⟩
  simp [attachingCollar_apply, beltCollar_apply]

theorem swap_beltCollar (k l : ℕ) (a : BeltRegion k l) (t : Set.Ico (0 : ℝ) 1) :
    (swap k l ((beltCollar k l) (a, t)) : StandardHandle l k) =
      (attachingCollar l k (Prod.swap a, t) : StandardHandle l k) := by
  rcases a with ⟨x, v⟩
  simp [beltCollar_apply, attachingCollar_apply]

theorem swap_bicollar (k l : ℕ) (c : Corner k l) (t₁ t₂ : Set.Ico (0 : ℝ) 1) :
    (swap k l ((bicollar k l) (c, (t₁, t₂))) : StandardHandle l k) =
      (bicollar l k (Prod.swap c, (t₂, t₁)) : StandardHandle l k) := by
  rcases c with ⟨u, v⟩
  simp [bicollar_apply]

theorem bicollar_eq_attaching_belt (k l : ℕ) (c : Corner k l) (t₁ t₂ : Set.Ico (0 : ℝ) 1) :
    ((bicollar k l (c, (t₁, t₂))) : StandardHandle k l) =
      ((attachingCollar k l
        ((c.1, radialStep l (icoToI t₂) (cellBoundaryInclusion l c.2)), t₁)) :
        StandardHandle k l) := by
  rcases c with ⟨u, v⟩
  simp [bicollar_apply, attachingCollar_apply]

theorem bicollar_eq_belt_attaching (k l : ℕ) (c : Corner k l) (t₁ t₂ : Set.Ico (0 : ℝ) 1) :
    ((bicollar k l (c, (t₁, t₂))) : StandardHandle k l) =
      ((beltCollar k l
        ((radialStep k (icoToI t₁) (cellBoundaryInclusion k c.1), c.2), t₂)) :
        StandardHandle k l) := by
  rcases c with ⟨u, v⟩
  simp [bicollar_apply, beltCollar_apply]

theorem swap_attachingCollar_symm (k l : ℕ) (p : {p : StandardHandle k l // p ∉ cocoreDisk k l}) :
    (attachingCollar k l).symm p =
      (Prod.map (Prod.swap : BeltRegion l k → AttachingRegion k l)
        (id : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1))
        ((beltCollar l k).symm (swapCocoreComplement k l p)) := by
  rw [attachingCollar_symm_apply, beltCollar_symm_apply]
  simp

theorem swap_beltCollar_symm (k l : ℕ) (p : {p : StandardHandle k l // p ∉ coreDisk k l}) :
    (beltCollar k l).symm p =
      (Prod.map (Prod.swap : AttachingRegion l k → BeltRegion k l)
        (id : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1))
        ((attachingCollar l k).symm (swapCoreComplement k l p)) := by
  rw [beltCollar_symm_apply, attachingCollar_symm_apply]
  simp

theorem swap_bicollar_symm (k l : ℕ) (p : {p : StandardHandle k l //
      p ∉ coreDisk k l ∧ p ∉ cocoreDisk k l}) :
    (bicollar k l).symm p =
      (Prod.map (Prod.swap : Corner l k → Corner k l)
        (fun r : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 => (r.2, r.1)))
        ((bicollar l k).symm (swapCoreCocoreComplement k l p)) := by
  rw [bicollar_symm_apply, bicollar_symm_apply]
  simp

theorem attachingCollar_range (k l : ℕ) :
    ((fun z : AttachingRegion k l × Set.Ico (0 : ℝ) 1 =>
      ((attachingCollar k l) z : StandardHandle k l)) '' Set.univ) =
      {p : StandardHandle k l | p ∉ cocoreDisk k l} := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (attachingCollar k l z).2
  · intro hp
    refine ⟨(attachingCollar k l).symm ⟨p, hp⟩, trivial, ?_⟩
    exact congrArg (fun q : {p : StandardHandle k l // p ∉ cocoreDisk k l} =>
      (q : StandardHandle k l)) ((attachingCollar k l).right_inv ⟨p, hp⟩)

theorem beltCollar_range (k l : ℕ) :
    ((fun z : BeltRegion k l × Set.Ico (0 : ℝ) 1 =>
      ((beltCollar k l) z : StandardHandle k l)) '' Set.univ) =
      {p : StandardHandle k l | p ∉ coreDisk k l} := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (beltCollar k l z).2
  · intro hp
    refine ⟨(beltCollar k l).symm ⟨p, hp⟩, trivial, ?_⟩
    exact congrArg (fun q : {p : StandardHandle k l // p ∉ coreDisk k l} =>
      (q : StandardHandle k l)) ((beltCollar k l).right_inv ⟨p, hp⟩)

theorem bicollar_range (k l : ℕ) :
    ((fun z : Corner k l × Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 =>
      ((bicollar k l) z : StandardHandle k l)) '' Set.univ) =
      {p : StandardHandle k l | p ∉ coreDisk k l ∧ p ∉ cocoreDisk k l} := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (bicollar k l z).2
  · intro hp
    refine ⟨(bicollar k l).symm ⟨p, hp⟩, trivial, ?_⟩
    exact congrArg (fun q : {p : StandardHandle k l //
      p ∉ coreDisk k l ∧ p ∉ cocoreDisk k l} => (q : StandardHandle k l))
      ((bicollar k l).right_inv ⟨p, hp⟩)

theorem isClosed_cocoreDisk (k l : ℕ) : IsClosed (cocoreDisk k l) := by
  have h : cocoreDisk k l = (fun p : StandardHandle k l =>
      ((p.1 : ClosedCell k) : EuclideanSpace ℝ (Fin k))) ⁻¹' ({0} : Set (EuclideanSpace ℝ (Fin k))) := by
    ext p
    constructor
    · intro hp
      have hp' : p.1 = closedCellCenter k := by simpa [cocoreDisk] using hp
      have hval := congrArg (fun q : ClosedCell k => (q : EuclideanSpace ℝ (Fin k))) hp'
      simpa [closedCellCenter] using hval
    · intro hp
      simpa [cocoreDisk] using (Subtype.ext (by simpa [closedCellCenter] using hp))
  rw [h]
  exact isClosed_singleton.preimage (continuous_subtype_val.comp continuous_fst)

theorem isClosed_coreDisk (k l : ℕ) : IsClosed (coreDisk k l) := by
  have h : coreDisk k l = (fun p : StandardHandle k l =>
      ((p.2 : ClosedCell l) : EuclideanSpace ℝ (Fin l))) ⁻¹' ({0} : Set (EuclideanSpace ℝ (Fin l))) := by
    ext p
    constructor
    · intro hp
      have hp' : p.2 = closedCellCenter l := by simpa [coreDisk] using hp
      have hval := congrArg (fun q : ClosedCell l => (q : EuclideanSpace ℝ (Fin l))) hp'
      simpa [closedCellCenter] using hval
    · intro hp
      simpa [coreDisk] using (Subtype.ext (by simpa [closedCellCenter] using hp))
  rw [h]
  exact isClosed_singleton.preimage (continuous_subtype_val.comp continuous_snd)

theorem isOpen_attachingCollarSet (k l : ℕ) :
    IsOpen {p : StandardHandle k l | p ∉ cocoreDisk k l} := by
  rw [show {p : StandardHandle k l | p ∉ cocoreDisk k l} = (cocoreDisk k l)ᶜ by rfl]
  exact (isClosed_cocoreDisk k l).isOpen_compl

theorem isOpen_beltCollarSet (k l : ℕ) :
    IsOpen {p : StandardHandle k l | p ∉ coreDisk k l} := by
  rw [show {p : StandardHandle k l | p ∉ coreDisk k l} = (coreDisk k l)ᶜ by rfl]
  exact (isClosed_coreDisk k l).isOpen_compl

theorem isOpen_bicollarSet (k l : ℕ) :
    IsOpen {p : StandardHandle k l | p ∉ coreDisk k l ∧ p ∉ cocoreDisk k l} := by
  rw [show {p : StandardHandle k l | p ∉ coreDisk k l ∧ p ∉ cocoreDisk k l} =
      (coreDisk k l)ᶜ ∩ (cocoreDisk k l)ᶜ by
    ext p
    simp]
  exact (isClosed_coreDisk k l).isOpen_compl.inter (isClosed_cocoreDisk k l).isOpen_compl

end DifferentialGeometry.Topology.Handle
