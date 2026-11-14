module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutAlongToriCarrier
public import DifferentialGeometry.Analysis.Calculus.SmoothTransitionStretch
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false
noncomputable section
open Set Function Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

def rhoDiffeo : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ where
  toEquiv := ⟨collarStretchSymm, Analysis.Calculus.collarStretch, psi_rho, rho_psi⟩
  contMDiff_toFun := contDiff_rho.contMDiff
  contMDiff_invFun := contDiff_psi.contMDiff

def rhoNegDiffeo : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ where
  toEquiv := ⟨fun s => -collarStretchSymm (-s), fun s => -Analysis.Calculus.collarStretch (-s),
    fun s => by simp [psi_rho], fun s => by simp [rho_psi]⟩
  contMDiff_toFun := (contDiff_id.neg.comp (contDiff_rho.comp contDiff_id.neg)).contMDiff
  contMDiff_invFun := (contDiff_id.neg.comp (contDiff_psi.comp contDiff_id.neg)).contMDiff

variable {M : ConnectedClosedOrientedManifold.{u} 3} (F : CollaredTorusFamily M.Carrier)

def phiPlus : Diffeomorph signedCollarModel signedCollarModel (Torus × ℝ) (Torus × ℝ) ∞ :=
  (Diffeomorph.refl torusModel Torus ∞).prodCongr rhoDiffeo

def phiMinus : Diffeomorph signedCollarModel signedCollarModel (Torus × ℝ) (Torus × ℝ) ∞ :=
  (Diffeomorph.refl torusModel Torus ∞).prodCongr rhoNegDiffeo

def gPlus (i : Fin F.count) : PartialDiffeomorph (𝓡 3) (𝓡 3) M.Carrier M.Carrier ∞ :=
  ((F.collar i).symm.trans phiPlus.toPartialDiffeomorph).trans (F.collar i)

def gMinus (i : Fin F.count) : PartialDiffeomorph (𝓡 3) (𝓡 3) M.Carrier M.Carrier ∞ :=
  ((F.collar i).symm.trans phiMinus.toPartialDiffeomorph).trans (F.collar i)

variable {F}

theorem collar_symm_apply (i : Fin F.count) {q : Torus × ℝ} (hq : q ∈ signedCollarSource) :
    (F.collar i).symm (F.collar i q) = q :=
  (F.collar i).left_inv (by rw [F.source_eq]; exact hq)

theorem collar_mem_target (i : Fin F.count) {q : Torus × ℝ} (hq : q ∈ signedCollarSource) :
    F.collar i q ∈ (F.collar i).target :=
  (F.collar i).map_source (by rw [F.source_eq]; exact hq)

theorem mem_source_gPlus (i : Fin F.count) {q : Torus × ℝ} (hq : q ∈ signedCollarSource)
    (h : -1 < collarStretchSymm q.2) (h' : collarStretchSymm q.2 < 1) :
    F.collar i q ∈ (gPlus F i).source := by
  refine ⟨⟨collar_mem_target i hq, trivial⟩, ?_⟩
  change phiPlus ((F.collar i).symm (F.collar i q)) ∈ (F.collar i).source
  rw [collar_symm_apply i hq, F.source_eq]
  exact ⟨h, h'⟩

theorem gPlus_apply (i : Fin F.count) {q : Torus × ℝ} (hq : q ∈ signedCollarSource) :
    gPlus F i (F.collar i q) = F.collar i (q.1, collarStretchSymm q.2) := by
  change F.collar i (phiPlus ((F.collar i).symm (F.collar i q))) = _
  rw [collar_symm_apply i hq]; rfl

theorem mem_source_gMinus (i : Fin F.count) {q : Torus × ℝ} (hq : q ∈ signedCollarSource)
    (h : -1 < -collarStretchSymm (-q.2)) (h' : -collarStretchSymm (-q.2) < 1) :
    F.collar i q ∈ (gMinus F i).source := by
  refine ⟨⟨collar_mem_target i hq, trivial⟩, ?_⟩
  change phiMinus ((F.collar i).symm (F.collar i q)) ∈ (F.collar i).source
  rw [collar_symm_apply i hq, F.source_eq]
  exact ⟨h, h'⟩

theorem gMinus_apply (i : Fin F.count) {q : Torus × ℝ} (hq : q ∈ signedCollarSource) :
    gMinus F i (F.collar i q) = F.collar i (q.1, -collarStretchSymm (-q.2)) := by
  change F.collar i (phiMinus ((F.collar i).symm (F.collar i q))) = _
  rw [collar_symm_apply i hq]; rfl

def rhoHat (s : ℝ) : ℝ := if 0 ≤ s then collarStretchSymm s else -collarStretchSymm (-s)

theorem rhoHat_of_nonneg {s : ℝ} (hs : 0 ≤ s) : rhoHat s = collarStretchSymm s := by
  unfold rhoHat; simp only [hs, ↓reduceIte]

theorem rhoHat_of_neg {s : ℝ} (hs : s < 0) : rhoHat s = -collarStretchSymm (-s) := by
  unfold rhoHat; simp only [not_le.mpr hs, ↓reduceIte]

theorem rhoHat_of_abs_ge {s : ℝ} (hs : 7 / 8 ≤ |s|) : rhoHat s = s := by
  rcases le_or_gt 0 s with h | h
  · rw [rhoHat_of_nonneg h, rho_of_ge (by rwa [abs_of_nonneg h] at hs)]
  · rw [rhoHat_of_neg h, rho_of_ge (by rw [abs_of_neg h] at hs; exact hs)]; ring

open Classical in
def rmap (x : ↥(cutSet F)) : M.Carrier :=
  if h : ∃ i, x.1 ∈ (F.collar i).target then
    F.collar h.choose (((F.collar h.choose).symm x.1).1,
      rhoHat ((F.collar h.choose).symm x.1).2)
  else x.1

theorem rmap_of_mem {x : ↥(cutSet F)} (i : Fin F.count)
    (hx : x.1 ∈ (F.collar i).target) :
    rmap x = F.collar i (((F.collar i).symm x.1).1, rhoHat ((F.collar i).symm x.1).2) := by
  have h : ∃ i, x.1 ∈ (F.collar i).target := ⟨i, hx⟩
  unfold rmap
  simp only [h, ↓reduceDIte]
  have : h.choose = i := by
    by_contra hne
    exact (Set.disjoint_left.mp (F.disjoint hne)) h.choose_spec hx
  rw [this]

theorem rmap_of_not_mem {x : ↥(cutSet F)} (hx : ∀ i, x.1 ∉ (F.collar i).target) :
    rmap x = x.1 := by
  unfold rmap
  have hneg : ¬ ∃ i, x.1 ∈ (F.collar i).target := by push Not; exact hx
  simp only [hneg, ↓reduceDIte]

theorem rmap_collar {x : ↥(cutSet F)} (i : Fin F.count) {q : Torus × ℝ}
    (hq : q ∈ signedCollarSource) (hx : x.1 = F.collar i q) :
    rmap x = F.collar i (q.1, rhoHat q.2) := by
  have ht : x.1 ∈ (F.collar i).target := by rw [hx]; exact collar_mem_target i hq
  rw [rmap_of_mem i ht, hx, collar_symm_apply i hq]

theorem rmap_eq_val {x : ↥(cutSet F)}
    (hx : ∀ i, x.1 ∉ F.collar i '' (univ ×ˢ Icc (-7 / 8 : ℝ) (7 / 8))) : rmap x = x.1 := by
  by_cases h : ∃ i, x.1 ∈ (F.collar i).target
  · obtain ⟨i, hi⟩ := h
    have hq : (F.collar i).symm x.1 ∈ signedCollarSource := by
      have := (F.collar i).map_target hi
      rwa [F.source_eq] at this
    have hxq : F.collar i ((F.collar i).symm x.1) = x.1 := (F.collar i).right_inv hi
    rw [rmap_collar i hq hxq.symm]
    have hge : 7/8 ≤ |((F.collar i).symm x.1).2| := by
      by_contra hlt
      push Not at hlt
      apply hx i
      refine ⟨(F.collar i).symm x.1, ⟨trivial, ?_, ?_⟩, hxq⟩ <;> [linarith [(abs_lt.mp hlt).1]; linarith [(abs_lt.mp hlt).2]]
    rw [rhoHat_of_abs_ge hge]
    conv_rhs => rw [← hxq]
  · push Not at h
    exact rmap_of_not_mem h

theorem rmap_eq_gPlus {x : ↥(cutSet F)} (i : Fin F.count) {q : Torus × ℝ}
    (hq : q ∈ signedCollarSource) (hq0 : 0 < q.2) (hx : x.1 = F.collar i q) :
    rmap x = gPlus F i x.1 := by
  rw [rmap_collar i hq hx, hx, gPlus_apply i hq, rhoHat_of_nonneg hq0.le]

theorem rmap_eq_gMinus {x : ↥(cutSet F)} (i : Fin F.count) {q : Torus × ℝ}
    (hq : q ∈ signedCollarSource) (hq0 : q.2 < 0) (hx : x.1 = F.collar i q) :
    rmap x = gMinus F i x.1 := by
  rw [rmap_collar i hq hx, hx, gMinus_apply i hq, rhoHat_of_neg hq0]

section Smooth

def slab (F : CollaredTorusFamily M.Carrier) (i : Fin F.count) : Set M.Carrier :=
  F.collar i '' (univ ×ˢ Icc (-7/8 : ℝ) (7/8))

theorem Icc_subset_source {a b : ℝ} (ha : -1 < a) (hb : b < 1) :
    (univ ×ˢ Icc a b : Set (Torus × ℝ)) ⊆ signedCollarSource := by
  rintro ⟨t, s⟩ ⟨-, h1, h2⟩
  exact ⟨by linarith [h1], by linarith [h2]⟩

theorem isClosed_slab (i : Fin F.count) : IsClosed (slab F i) := by
  have hc : IsCompact (univ ×ˢ Icc (-7/8 : ℝ) (7/8) : Set (Torus × ℝ)) :=
    isCompact_univ.prod isCompact_Icc
  refine (hc.image_of_continuousOn ?_).isClosed
  exact (F.collar i).toOpenPartialHomeomorph.continuousOn.mono
    (by change _ ⊆ (F.collar i).source; rw [F.source_eq]
        exact Icc_subset_source (by norm_num) (by norm_num))

theorem isOpen_collarImage (i : Fin F.count) {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) :
    IsOpen (F.collar i '' (univ ×ˢ Ioo a b)) := by
  refine (F.collar i).toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (isOpen_univ.prod isOpen_Ioo) ?_
  change _ ⊆ (F.collar i).source
  rw [F.source_eq]; exact Seifert.TorusPresentation.prod_univ_Ioo_subset_signedCollarSource ha hb

theorem rho_gt_neg_one {s : ℝ} (hs : 0 ≤ s) : -1 < collarStretchSymm s := by
  have := strictMono_rho.monotone hs
  rw [rho_zero] at this; linarith

theorem neg_rho_neg_lt_one {s : ℝ} (hs : s ≤ 0) : -collarStretchSymm (-s) < 1 := by
  have := rho_gt_neg_one (show 0 ≤ -s by linarith)
  linarith

theorem neg_rho_neg_gt {s : ℝ} (hs : -1 < s) : -1 < -collarStretchSymm (-s) := by
  have := rho_lt_one (show -s < 1 by linarith)
  linarith

variable (F)

theorem half_le_abs_of_mem_cut {x : ↥(cutSet F)} (i : Fin F.count) {q : Torus × ℝ}
    (hq : q ∈ signedCollarSource) (hx : x.1 = F.collar i q) : 1/2 ≤ |q.2| := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have : x.1 ∈ tubeOpen F i := by
    rw [hx, collar_mem_tubeOpen_iff i hq]; exact ⟨by linarith, by linarith⟩
  exact (mem_compl_iff _ _).mp x.2 (mem_iUnion.mpr ⟨i, this⟩)

theorem contMDiff_cutIncl :
    ContMDiff (cutCarrier F).model (𝓡 3) ∞ (cutIncl F) := by
  let _ : ChartedSpace (EuclideanHalfSpace 3) ↥(cutSet F) := (cutAtlas F).toChartedSpace
  exact (cutAtlas F).contMDiff_subtype_val

def rmapK : (cutCarrier F).Carrier → M.Carrier := rmap

theorem contMDiff_rmapK :
    ContMDiff (cutCarrier F).model (𝓡 3) ∞ (rmapK F) := by
  have hval := contMDiff_cutIncl F
  refine contMDiff_of_locally_contMDiffOn fun x => ?_
  by_cases hs : ∃ i, cutIncl F x ∈ slab F i
  · obtain ⟨i, q, ⟨-, hq1, hq2⟩, hxq⟩ := hs
    have hqs : q ∈ signedCollarSource := ⟨by linarith [hq1], by linarith [hq2]⟩
    have hge := half_le_abs_of_mem_cut F (x := x) i hqs hxq.symm
    rcases lt_or_gt_of_ne (show q.2 ≠ 0 by
      intro h0; rw [h0, abs_zero] at hge; linarith) with hneg | hpos
    · refine ⟨cutIncl F ⁻¹' (F.collar i '' (univ ×ˢ Ioo (-1 : ℝ) 0)), ?_,
        ⟨q, ⟨trivial, hqs.1, hneg⟩, hxq⟩, ?_⟩
      · exact (isOpen_collarImage i le_rfl (by norm_num)).preimage hval.continuous
      · have hG : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (gMinus F i) (gMinus F i).source :=
          (gMinus F i).contMDiffOn
        refine (hG.comp hval.contMDiffOn ?_).congr ?_
        · rintro y ⟨q', ⟨-, h1, h2⟩, hyq⟩
          have hq' : q' ∈ signedCollarSource := ⟨h1, by linarith⟩
          change cutIncl F y ∈ (gMinus F i).source
          rw [← hyq]
          exact mem_source_gMinus i hq' (neg_rho_neg_gt h1) (neg_rho_neg_lt_one h2.le)
        · rintro y ⟨q', ⟨-, h1, h2⟩, hyq⟩
          have hq' : q' ∈ signedCollarSource := ⟨h1, by linarith⟩
          exact rmap_eq_gMinus (x := y) i hq' h2 hyq.symm
    · refine ⟨cutIncl F ⁻¹' (F.collar i '' (univ ×ˢ Ioo (0 : ℝ) 1)), ?_,
        ⟨q, ⟨trivial, hpos, hqs.2⟩, hxq⟩, ?_⟩
      · exact (isOpen_collarImage i (by norm_num) le_rfl).preimage hval.continuous
      · have hG : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (gPlus F i) (gPlus F i).source :=
          (gPlus F i).contMDiffOn
        refine (hG.comp hval.contMDiffOn ?_).congr ?_
        · rintro y ⟨q', ⟨-, h1, h2⟩, hyq⟩
          have hq' : q' ∈ signedCollarSource := ⟨by linarith, h2⟩
          change cutIncl F y ∈ (gPlus F i).source
          rw [← hyq]
          exact mem_source_gPlus i hq' (rho_gt_neg_one h1.le) (rho_lt_one h2)
        · rintro y ⟨q', ⟨-, h1, h2⟩, hyq⟩
          have hq' : q' ∈ signedCollarSource := ⟨by linarith, h2⟩
          exact rmap_eq_gPlus (x := y) i hq' h1 hyq.symm
  · refine ⟨cutIncl F ⁻¹' (⋃ i, slab F i)ᶜ, ?_, ?_, ?_⟩
    · exact (isClosed_iUnion_of_finite isClosed_slab).isOpen_compl.preimage hval.continuous
    · intro h; exact hs (mem_iUnion.mp h)
    · refine hval.contMDiffOn.congr ?_
      intro y hy
      exact rmap_eq_val (x := y) (fun i h => hy (mem_iUnion.mpr ⟨i, h⟩))

end Smooth

end DifferentialGeometry.RicciFlow.LongTime
