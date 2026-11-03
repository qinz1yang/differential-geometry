module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import DifferentialGeometry.Topology.Ehresmann.CompletionCharts
public import DifferentialGeometry.Topology.Ehresmann.IntervalCompletionInterior
public import DifferentialGeometry.Topology.Manifold.HalfLine

@[expose] public section

noncomputable section
open Set Topology Manifold
open scoped ContDiff

namespace DifferentialGeometry.Topology.Ehresmann

open DifferentialGeometry.Topology.Manifold

variable {E F H G B M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace B] [TopologicalSpace M]
  [ChartedSpace H B] [ChartedSpace G M]
  {J : ModelWithCorners ℝ E H} {I : ModelWithCorners ℝ F G}

set_option backward.isDefEq.respectTransparency false in
theorem exists_lower_smooth_completionChart
    {u : M → ℝ} {a b ε : ℝ} {K : Set B} {i : B → M}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hK : IsOpen K) (hKne : K.Nonempty) (hε : 0 < ε) (hgap : a + ε < b)
    (c : PartialDiffeomorph (J.prod (𝓡∂ 1)) I (B × EuclideanHalfSpace 1) M ∞)
    (hsource : c.source = K ×ˢ {t : EuclideanHalfSpace 1 | t.1 0 < ε})
    (hzero : ∀ x ∈ K, c (x, 0) = i x)
    (hheight : ∀ z ∈ c.source, u (c z) = a + z.2.1 0) :
    ∃ d : OpenPartialHomeomorph (B × ℝ) (IntervalCompletionSpace u a b),
      d.source = K ×ˢ Iio ε ∧ d.target = {q | q.1.1 ∈ c.target} ∧
      (∀ z ∈ d.source, (d z).1 = (c (z.1, halfSpaceOneLift z.2), a + z.2)) ∧
      (∀ q ∈ d.target, d.symm q = ((c.symm q.1.1).1, q.1.2 - a)) ∧
      ContMDiffOn (J.prod 𝓘(ℝ)) I ∞
        (d.trans (intervalCompletionInterior hu.continuous a b).symm)
        (d.trans (intervalCompletionInterior hu.continuous a b).symm).source ∧
      ContMDiffOn I (J.prod 𝓘(ℝ)) ∞
        ((intervalCompletionInterior hu.continuous a b).trans d.symm)
        ((intervalCompletionInterior hu.continuous a b).trans d.symm).source := by
  let T := (Homeomorph.refl B).prodCongr halfSpaceOneHomeomorph
  let k := T.symm.transOpenPartialHomeomorph c.toOpenPartialHomeomorph
  have hk : k.source = K ×ˢ {t : Ici (0 : ℝ) | t.1 < ε} := by
    change T.symm ⁻¹' c.source = _
    rw [hsource]
    rfl
  have hkz : ∀ x ∈ K, k (x, ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩) = i x := by
    intro x hx
    change c (x, 0) = i x
    exact hzero x hx
  have hkh : ∀ z ∈ k.source, u (k z) = a + z.2.1 := by
    intro z hz
    exact hheight (T.symm z) hz
  obtain ⟨d, hdS, hdT, hdf, hdi⟩ :=
    exists_lower_completionChart hK hKne hε hgap k hk hkz hkh
  have hdf' : ∀ z ∈ d.source,
      (d z).1 = (c (z.1, halfSpaceOneLift z.2), a + z.2) := by
    intro z hz
    rw [hdf z hz, halfSpaceOneLift_eq]
    rfl
  have hdi' : ∀ q ∈ d.target, d.symm q = ((c.symm q.1.1).1, q.1.2 - a) := hdi
  refine ⟨d, hdS, hdT, hdf', hdi', ?_, ?_⟩
  · let S := (d.trans (intervalCompletionInterior hu.continuous a b).symm).source
    have htime : ∀ z ∈ S, 0 < z.2 := by
      intro z hz
      have hh : a < (d z).1.2 := hz.2.1
      rw [hdf' z hz.1] at hh
      linarith
    have hpair : ContMDiffOn (J.prod 𝓘(ℝ)) (J.prod (𝓡∂ 1)) ∞
        (fun z : B × ℝ ↦ (z.1, halfSpaceOneLift z.2)) S :=
      contMDiffOn_fst.prodMk (contMDiffOn_halfSpaceOneLift.comp contMDiffOn_snd
        (fun z hz ↦ (htime z hz).le))
    have hmap : MapsTo (fun z : B × ℝ ↦ (z.1, halfSpaceOneLift z.2)) S c.source := by
      intro z hz
      have hz' : z ∈ K ×ˢ Iio ε := hdS ▸ hz.1
      rw [hsource]
      exact ⟨hz'.1, by
        change max z.2 0 < ε
        rw [max_eq_left (htime z hz).le]
        exact hz'.2⟩
    apply (c.contMDiffOn.comp hpair hmap).congr
    intro z hz
    exact congrArg (fun p : M × ℝ ↦ p.1) (hdf' z hz.1)
  · let S := ((intervalCompletionInterior hu.continuous a b).trans d.symm).source
    have hmap : S ⊆ c.target := by
      intro y hy
      have hh : intervalCompletionInclusion u a b y ∈ d.target := hy.2
      rw [hdT] at hh
      exact hh
    have hp : ContMDiffOn I (J.prod 𝓘(ℝ)) ∞
        (fun y : M ↦ ((c.symm y).1, u y - a)) S :=
      (contMDiff_fst.comp_contMDiffOn (c.symm.contMDiffOn.mono hmap)).prodMk
        (hu.contMDiffOn.sub contMDiffOn_const)
    apply hp.congr
    intro y hy
    exact hdi' _ hy.2

set_option backward.isDefEq.respectTransparency false in
theorem exists_upper_smooth_completionChart
    {u : M → ℝ} {a b ε : ℝ} {K : Set B} {i : B → M}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hK : IsOpen K) (hKne : K.Nonempty) (hε : 0 < ε) (hgap : a + ε < b)
    (c : PartialDiffeomorph (J.prod (𝓡∂ 1)) I (B × EuclideanHalfSpace 1) M ∞)
    (hsource : c.source = K ×ˢ {t : EuclideanHalfSpace 1 | t.1 0 < ε})
    (hzero : ∀ x ∈ K, c (x, 0) = i x)
    (hheight : ∀ z ∈ c.source, u (c z) = b - z.2.1 0) :
    ∃ d : OpenPartialHomeomorph (B × ℝ) (IntervalCompletionSpace u a b),
      d.source = K ×ˢ Ioi (-ε) ∧ d.target = {q | q.1.1 ∈ c.target} ∧
      (∀ z ∈ d.source, (d z).1 = (c (z.1, halfSpaceOneLift (-z.2)), b + z.2)) ∧
      (∀ q ∈ d.target, d.symm q = ((c.symm q.1.1).1, q.1.2 - b)) ∧
      ContMDiffOn (J.prod 𝓘(ℝ)) I ∞
        (d.trans (intervalCompletionInterior hu.continuous a b).symm)
        (d.trans (intervalCompletionInterior hu.continuous a b).symm).source ∧
      ContMDiffOn I (J.prod 𝓘(ℝ)) ∞
        ((intervalCompletionInterior hu.continuous a b).trans d.symm)
        ((intervalCompletionInterior hu.continuous a b).trans d.symm).source := by
  let R : Ioi (-ε) ≃ₜ Iio ε :=
    { toFun := fun t =>
        ⟨-t.1, by have ht := t.2; change -ε < t.1 at ht; change -t.1 < ε; linarith⟩
      invFun := fun t =>
        ⟨-t.1, by have ht := t.2; change t.1 < ε at ht; change -ε < -t.1; linarith⟩
      left_inv := fun t => Subtype.ext (neg_neg t.1)
      right_inv := fun t => Subtype.ext (neg_neg t.1)
      continuous_toFun := continuous_subtype_val.neg.subtype_mk (fun t => by
        have ht := t.2
        change -ε < t.1 at ht
        change -t.1 < ε
        linarith)
      continuous_invFun := continuous_subtype_val.neg.subtype_mk (fun t => by
        have ht := t.2
        change t.1 < ε at ht
        change -ε < -t.1
        linarith) }
  have hdiff : ContMDiff I 𝓘(ℝ) ∞ (fun x => -u x) := hu.neg
  have hheight' : ∀ z ∈ c.source, (fun x => -u x) (c z) = -b + z.2.1 0 := by
    intro z hz
    change -u (c z) = -b + z.2.1 0
    rw [hheight z hz]
    ring
  obtain ⟨d', hd'S, hd'T, hd'f, hd'i, hd'sm, hd'sm2⟩ :=
    exists_lower_smooth_completionChart (u := fun x => -u x) (a := -b) (b := -a)
      hdiff hK hKne hε (by linarith) c hsource hzero hheight'
  let U : TopologicalSpace.Opens (B × ℝ) :=
    ⟨(univ : Set B) ×ˢ Iio ε, isOpen_univ.prod isOpen_Iio⟩
  have hUne : Nonempty U := ⟨⟨(hKne.some, 0), ⟨trivial, hε⟩⟩⟩
  let dsub := d'.subtypeRestr (s := U) hUne
  let e : B × Ioi (-ε) ≃ₜ U :=
    { toFun := fun z =>
        ⟨(z.1, -z.2.1), ⟨trivial, by
          have hz : -ε < (z.2 : ℝ) := z.2.2
          change -z.2.1 < ε
          linarith⟩⟩
      invFun := fun z =>
        (z.1.1, ⟨-z.1.2, by
          have hz := z.2.2
          change z.1.2 < ε at hz
          change -ε < -z.1.2
          linarith⟩)
      left_inv := fun z => Prod.ext rfl (Subtype.ext (neg_neg z.2.1))
      right_inv := fun z => Subtype.ext (Prod.ext rfl (neg_neg z.1.2))
      continuous_toFun := Continuous.subtype_mk
        (((continuous_fst (X := B) (Y := Ioi (-ε))).prodMk
          ((continuous_subtype_val.comp
            (continuous_snd (X := B) (Y := Ioi (-ε)))).neg)) :
          Continuous (fun z : B × Ioi (-ε) => (z.1, -z.2.1))) (fun z => by
            refine ⟨trivial, ?_⟩
            have hz : -ε < (z.2 : ℝ) := z.2.2
            change -z.2.1 < ε
            linarith)
      continuous_invFun := Continuous.prodMk
        (continuous_fst.comp continuous_subtype_val)
        (Continuous.subtype_mk
          ((continuous_snd.comp continuous_subtype_val).neg)
          (fun z => by
            have hz := z.2.2
            change z.1.2 < ε at hz
            change -ε < -z.1.2
            linarith)) }
  let d0 := e.transOpenPartialHomeomorph dsub
  let d1 := d0.trans (intervalCompletionReflect u a b).symm.toOpenPartialHomeomorph
  let emb : B × Ioi (-ε) → B × ℝ := fun z => (z.1, z.2.1)
  have hemb : Topology.IsOpenEmbedding emb :=
    Topology.IsOpenEmbedding.prodMap Topology.IsOpenEmbedding.id
      isOpen_Ioi.isOpenEmbedding_subtypeVal
  let _ : Nonempty (IntervalCompletionSpace u a b) :=
    ⟨intervalCompletionInclusion u a b (i hKne.some)⟩
  let d := d1.lift_openEmbedding hemb
  have hdS : d.source = K ×ˢ Ioi (-ε) := by
    rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    have hd1 : d1.source = e ⁻¹' (Subtype.val ⁻¹' (K ×ˢ Iio ε)) := by
      simp [d1, d0, dsub, hd'S, Homeomorph.transOpenPartialHomeomorph_eq_trans]
    rw [hd1]
    ext z
    simp only [Set.mem_image, Set.mem_preimage, Prod.exists]
    constructor
    · rintro ⟨a, b, h, hz⟩
      have hz' : (a, (b : ℝ)) = z := hz
      change a ∈ K ∧ -(b : ℝ) < ε at h
      rw [← hz']
      exact ⟨h.1, b.2⟩
    · rintro ⟨ha, hb⟩
      refine ⟨z.1, ⟨z.2, hb⟩, ?_, rfl⟩
      have hb' : -ε < z.2 := hb
      exact ⟨ha, by change -z.2 < ε; linarith⟩
  have hdT : d.target = {q | q.1.1 ∈ c.target} := by
    rw [OpenPartialHomeomorph.lift_openEmbedding_target]
    have hdsubT : dsub.target = d'.target := by
      apply Set.Subset.antisymm (d'.subtypeRestr_target_subset hUne)
      intro q hq
      have hq0 : d'.symm q ∈ d'.source := d'.map_target hq
      have hq0U : d'.symm q ∈ U := by
        rw [hd'S] at hq0
        exact ⟨trivial, hq0.2⟩
      let x : U := ⟨d'.symm q, hq0U⟩
      have hx : x ∈ dsub.source := by
        rw [OpenPartialHomeomorph.subtypeRestr_source]
        exact hq0
      have hxq : dsub x = q := by
        change d' (x : B × ℝ) = q
        exact d'.right_inv hq
      rw [← OpenPartialHomeomorph.image_source_eq_target dsub]
      exact ⟨x, hx, hxq⟩
    have hd0T : d0.target = {q | q.1.1 ∈ c.target} := by
      rw [show d0.target = dsub.target from rfl, hdsubT, hd'T]
    have hd1T : d1.target = {q | q.1.1 ∈ c.target} := by
      rw [show d1 = d0.trans
        (intervalCompletionReflect u a b).symm.toOpenPartialHomeomorph from rfl,
        OpenPartialHomeomorph.trans_target]
      ext q
      simp only [Set.mem_inter_iff, Set.mem_preimage, Homeomorph.toOpenPartialHomeomorph_target,
        Set.mem_univ, true_and, Set.mem_ofPred_eq,
        Homeomorph.toOpenPartialHomeomorph_symm_apply]
      rw [hd0T]
      exact Iff.rfl
    exact hd1T
  have hdf : ∀ z ∈ d.source,
      (d z).1 = (c (z.1, halfSpaceOneLift (-z.2)), b + z.2) := by
    intro z hz
    rw [hdS] at hz
    let w : B × Ioi (-ε) := ⟨z.1, ⟨z.2, hz.2⟩⟩
    have hzw : emb w = z := rfl
    have hd1w : d1 w =
        (intervalCompletionReflect u a b).symm (dsub (e w)) := by
      rw [show d1 = d0.trans
        (intervalCompletionReflect u a b).symm.toOpenPartialHomeomorph from rfl,
        OpenPartialHomeomorph.trans_apply]
      rfl
    have hdsubw : dsub (e w) = d' (e w) := by
      rw [OpenPartialHomeomorph.subtypeRestr_coe]
      rfl
    have hmem : (e w : B × ℝ) ∈ d'.source := by
      rw [hd'S]
      refine ⟨hz.1, ?_⟩
      have hz2 : -ε < z.2 := hz.2
      change -(z.2 : ℝ) < ε
      linarith
    have hf := hd'f (e w : B × ℝ) hmem
    rw [← hzw, OpenPartialHomeomorph.lift_openEmbedding_apply, hd1w, hdsubw]
    have hf' : (d' (e w : B × ℝ)).1 =
        (c (z.1, halfSpaceOneLift (-z.2)), -b + -(z.2)) := by
      simpa [e, w] using hf
    change ((d' (e w : B × ℝ)).1.1, -((d' (e w : B × ℝ)).1.2)) =
      (c (z.1, halfSpaceOneLift (-z.2)), b + z.2)
    rw [hf']
    apply Prod.ext
    · rfl
    · change -(-b + -(z.2 : ℝ)) = b + z.2
      ring
  have hdi : ∀ q ∈ d.target,
      d.symm q = ((c.symm q.1.1).1, q.1.2 - b) := by
    intro q hq
    have hq' : q.1.1 ∈ c.target := by
      simpa [hdT] using hq
    let q' := intervalCompletionReflect u a b q
    have hq't : q' ∈ d'.target := by
      rw [hd'T]
      change q.1.1 ∈ c.target
      exact hq'
    have hq'U : d'.symm q' ∈ U := by
      have hsrc := d'.map_target hq't
      rw [hd'S] at hsrc
      exact ⟨trivial, hsrc.2⟩
    have hsymm : d.symm q = emb (d0.symm q') := by
      rw [OpenPartialHomeomorph.lift_openEmbedding_symm]
      rfl
    have hd0symm : d0.symm q' = e.symm ⟨d'.symm q', hq'U⟩ := by
      rw [show d0 = e.toOpenPartialHomeomorph.trans dsub from
        Homeomorph.transOpenPartialHomeomorph_eq_trans e dsub]
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.trans_apply]
      change e.symm (dsub.symm q') = e.symm ⟨d'.symm q', hq'U⟩
      congr 1
      change (d'.subtypeRestr hUne).symm q' = ⟨d'.symm q', hq'U⟩
      rw [OpenPartialHomeomorph.subtypeRestr_def,
        OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.trans_apply]
      apply Subtype.ext
      have hq'U' : d'.symm q' ∈ (U.openPartialHomeomorphSubtypeCoe hUne).target := by
        simpa using hq'U
      exact (U.openPartialHomeomorphSubtypeCoe hUne).right_inv hq'U'
    rw [hsymm, hd0symm]
    change ((d'.symm q').1, -((d'.symm q').2)) =
      ((c.symm q.1.1).1, q.1.2 - b)
    rw [hd'i q' hq't]
    change ((c.symm q.1.1).1, -(-q.1.2 - -b)) =
      ((c.symm q.1.1).1, q.1.2 - b)
    congr 1
    ring
  refine ⟨d, hdS, hdT, hdf, hdi, ?_, ?_⟩
  · let S := (d.trans (intervalCompletionInterior hu.continuous a b).symm).source
    have htime : ∀ z ∈ S, z.2 < 0 := by
      intro z hz
      have hh : (d z).1.2 < b := hz.2.2
      rw [hdf z hz.1] at hh
      linarith
    have hpair : ContMDiffOn (J.prod 𝓘(ℝ)) (J.prod (𝓡∂ 1)) ∞
        (fun z : B × ℝ => (z.1, halfSpaceOneLift (-z.2))) S :=
      contMDiffOn_fst.prodMk (contMDiffOn_halfSpaceOneLift.comp contMDiffOn_snd.neg
        (fun z hz => neg_nonneg.mpr (htime z hz).le))
    have hmap : MapsTo (fun z : B × ℝ => (z.1, halfSpaceOneLift (-z.2))) S c.source := by
      intro z hz
      have hz' : z ∈ K ×ˢ Ioi (-ε) := hdS ▸ hz.1
      rw [hsource]
      exact ⟨hz'.1, by
        change max (-z.2) 0 < ε
        rw [max_eq_left (neg_nonneg.mpr (htime z hz).le)]
        have hh := hz'.2
        change -ε < z.2 at hh
        linarith⟩
    apply (c.contMDiffOn.comp hpair hmap).congr
    intro z hz
    exact congrArg (fun p : M × ℝ => p.1) (hdf z hz.1)
  · let S := ((intervalCompletionInterior hu.continuous a b).trans d.symm).source
    have hmap : S ⊆ c.target := by
      intro y hy
      have hh : intervalCompletionInclusion u a b y ∈ d.target := hy.2
      rw [hdT] at hh
      exact hh
    have hp : ContMDiffOn I (J.prod 𝓘(ℝ)) ∞
        (fun y : M => ((c.symm y).1, u y - b)) S :=
      (contMDiff_fst.comp_contMDiffOn (c.symm.contMDiffOn.mono hmap)).prodMk
        (hu.contMDiffOn.sub contMDiffOn_const)
    apply hp.congr
    intro y hy
    exact hdi _ hy.2

end DifferentialGeometry.Topology.Ehresmann
