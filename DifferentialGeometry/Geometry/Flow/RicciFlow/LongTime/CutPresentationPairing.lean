module

public import DifferentialGeometry.Analysis.Calculus.SmoothTransitionStretch
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutAlongToriGluing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutPresentationMapOrient
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.LensGluing

@[expose] public section

section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false
noncomputable section
open Set Function Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

section Param

def smoothSideParam (ε h : ℝ) : ℝ := ε * Analysis.Calculus.collarStretch h

theorem smoothSideParam_mem_source {ε h : ℝ} (hε : ε = 1 ∨ ε = -1) (t : Torus) (h0 : 0 ≤ h)
    (h1 : h < 1) : (t, smoothSideParam ε h) ∈ signedCollarSource := by
  have a := half_le_psi h0
  have b := psi_lt_one h1
  rcases hε with rfl | rfl <;> exact ⟨by simp only [smoothSideParam]; linarith,
    by simp only [smoothSideParam]; linarith⟩

theorem smoothSideParam_abs {ε h : ℝ} (hε : ε = 1 ∨ ε = -1) (h0 : 0 ≤ h) :
    1/2 ≤ |smoothSideParam ε h| := by
  have a := half_le_psi h0
  rcases hε with rfl | rfl
  · simp only [smoothSideParam]; rw [abs_of_nonneg (by linarith)]; linarith
  · simp only [smoothSideParam]; rw [abs_of_nonpos (by linarith)]; linarith

theorem smoothSideParam_zero (ε : ℝ) : smoothSideParam ε 0 = ε * (1/2 + 0/2) := by
  simp only [smoothSideParam, psi_zero]; ring

theorem eps_mul_smoothSideParam {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (h : ℝ) :
    ε * smoothSideParam ε h = Analysis.Calculus.collarStretch h := by
  rcases hε with rfl | rfl <;> simp only [smoothSideParam] <;> ring

theorem smoothSideParam_inv {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (s : ℝ) :
    smoothSideParam ε (collarStretchSymm (ε * s)) = s := by
  rw [smoothSideParam, psi_rho]
  rcases hε with rfl | rfl <;> ring

end Param

section SideCollar

variable {M : ConnectedClosedOrientedManifold.{u} 3} (F : CollaredTorusFamily M.Carrier)
  (i : Fin F.count) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)

include hε in
theorem smoothSideMem (t : Torus) {h : ℝ} (h0 : 0 ≤ h) (h1 : h < 1) :
    F.collar i (t, smoothSideParam ε h) ∈ cutSet F :=
  collar_mem_cutSet i (smoothSideParam_mem_source hε t h0 h1) (smoothSideParam_abs hε h0)

def smoothSideFun (p : Torus × EuclideanHalfSpace 1) : ↥(cutSet F) :=
  if hp : p.2.val 0 < 1 then
    ⟨F.collar i (p.1, smoothSideParam ε (p.2.val 0)), smoothSideMem F i hε p.1 p.2.2 hp⟩
  else sideTorus F i hε p.1

def smoothSideInv (x : ↥(cutSet F)) : Torus × EuclideanHalfSpace 1 :=
  (((F.collar i).symm x.1).1, halfSpaceOneLift (collarStretchSymm (ε * ((F.collar i).symm x.1).2)))

theorem smoothSideFun_val {p : Torus × EuclideanHalfSpace 1} (hp : p.2.val 0 < 1) :
    (smoothSideFun F i hε p).1 = F.collar i (p.1, smoothSideParam ε (p.2.val 0)) := by
  unfold smoothSideFun; rw [dite_eq_left hp]

def smoothSideHomeo : OpenPartialHomeomorph (Torus × EuclideanHalfSpace 1) ↥(cutSet F) where
  toFun := smoothSideFun F i hε
  invFun := smoothSideInv F i (ε := ε)
  source := halfCollarSource
  target := sideTarget (ε := ε) F i
  map_source' := by
    intro p hp
    have hp' : p.2.val 0 < 1 := hp
    have h0 : 0 ≤ p.2.val 0 := p.2.2
    have a := half_le_psi h0
    have b := psi_lt_one hp'
    refine ⟨(p.1, smoothSideParam ε (p.2.val 0)), ⟨trivial, ?_, ?_⟩, ?_⟩
    · change 1/4 < ε * smoothSideParam ε (p.2.val 0)
      rw [eps_mul_smoothSideParam hε]; linarith
    · change ε * smoothSideParam ε (p.2.val 0) < 1
      rw [eps_mul_smoothSideParam hε]; exact b
    · rw [smoothSideFun_val F i hε hp']
  map_target' := by
    intro x hx
    obtain ⟨-, -, h1, h2⟩ := sideTarget_param F i hε hx
    change (halfSpaceOneLift _).val 0 < 1
    rw [DifferentialGeometry.Geometry.Collapse.halfSpaceOneLift_val_zero]
    exact max_lt (rho_lt_one h2) one_pos
  left_inv' := by
    intro p hp
    have hp' : p.2.val 0 < 1 := hp
    have h0 : 0 ≤ p.2.val 0 := p.2.2
    have hs := smoothSideParam_mem_source hε p.1 h0 hp'
    have hs' : (p.1, smoothSideParam ε (p.2.val 0)) ∈ (F.collar i).source := by
      rw [F.source_eq]; exact hs
    change smoothSideInv F i (smoothSideFun F i hε p) = p
    unfold smoothSideInv
    have hl : (F.collar i).symm.toPartialEquiv ((F.collar i).toPartialEquiv (p.1, smoothSideParam ε (p.2.val 0))) = (p.1, smoothSideParam ε (p.2.val 0)) := (F.collar i).left_inv hs'
    rw [smoothSideFun_val F i hε hp']
    simp only [hl]
    refine Prod.ext rfl ?_
    change halfSpaceOneLift (collarStretchSymm (ε * smoothSideParam ε (p.2.val 0))) = p.2
    rw [eps_mul_smoothSideParam hε, rho_psi]
    exact DifferentialGeometry.Topology.Manifold.halfSpaceOneLift_val_zero_self p.2
  right_inv' := by
    intro x hx
    obtain ⟨hqs, hq, h1, h2⟩ := sideTarget_param F i hε hx
    set q := (F.collar i).symm x.1 with hqdef
    have hlift : (halfSpaceOneLift (collarStretchSymm (ε * q.2))).val 0 = collarStretchSymm (ε * q.2) := by
      rw [DifferentialGeometry.Geometry.Collapse.halfSpaceOneLift_val_zero]; exact max_eq_left (rho_nonneg h1)
    have hlt : (halfSpaceOneLift (collarStretchSymm (ε * q.2))).val 0 < 1 := by
      rw [hlift]; exact rho_lt_one h2
    apply Subtype.ext
    have hinv : smoothSideInv F i (ε := ε) x = (q.1, halfSpaceOneLift (collarStretchSymm (ε * q.2))) := rfl
    rw [hinv, smoothSideFun_val F i hε (p := (q.1, halfSpaceOneLift (collarStretchSymm (ε * q.2)))) hlt]
    change F.collar i (q.1, smoothSideParam ε ((halfSpaceOneLift (collarStretchSymm (ε * q.2))).val 0)) = x.1
    rw [hlift, smoothSideParam_inv hε]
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
    have hc : Continuous (fun p : Torus × EuclideanHalfSpace 1 => p.2.val 0) :=
      (EuclideanSpace.proj 0).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have hρ : Continuous (fun p : Torus × EuclideanHalfSpace 1 =>
        ((p.1, smoothSideParam ε (p.2.val 0)) : Torus × ℝ)) := by
      refine continuous_fst.prodMk ?_
      exact continuous_const.mul (contDiff_psi.continuous.comp hc)
    have h1 : ContinuousOn (fun p : Torus × EuclideanHalfSpace 1 =>
        F.collar i (p.1, smoothSideParam ε (p.2.val 0))) halfCollarSource := by
      refine ContinuousOn.comp (g := F.collar i) (F.collar i).toOpenPartialHomeomorph.continuousOn
        hρ.continuousOn ?_
      intro p hp
      have hp' : p.2.val 0 < 1 := hp
      have h0 : 0 ≤ p.2.val 0 := p.2.2
      change _ ∈ (F.collar i).source
      rw [F.source_eq]; exact smoothSideParam_mem_source hε p.1 h0 hp'
    refine h1.congr ?_
    intro p hp
    exact smoothSideFun_val F i hε hp
  continuousOn_invFun := by
    have hsym : ContinuousOn (fun x : ↥(cutSet F) => (F.collar i).symm x.1)
        (sideTarget (ε := ε) F i) :=
      (F.collar i).symm.toOpenPartialHomeomorph.continuousOn.comp
        continuous_subtype_val.continuousOn
        (fun x hx => sideTarget_subset_target F i hε hx)
    refine hsym.fst.prodMk ?_
    refine ContinuousOn.comp (g := halfSpaceOneLift) contMDiffOn_halfSpaceOneLift.continuousOn
      (contDiff_rho.continuous.comp_continuousOn (continuousOn_const.mul hsym.snd)) ?_
    intro x hx
    obtain ⟨-, -, h1, -⟩ := sideTarget_param F i hε hx
    exact rho_nonneg h1

def smoothSideCollar : PartialDiffeomorph halfCollarModel (cutCarrier F).model
    (Torus × EuclideanHalfSpace 1) (cutCarrier F).Carrier ∞ :=
  { smoothSideHomeo F i hε with
    contMDiffOn_toFun := by
      refine ((cutAtlas F).contMDiffOn_iff_subtype_val _ _).mpr ?_
      have hcoord : ContMDiff halfCollarModel 𝓘(ℝ, ℝ) ∞
          (fun p : Torus × EuclideanHalfSpace 1 => p.2.val 0) :=
        contMDiff_halfSpaceOneCoordinate.comp contMDiff_snd
      have hρ : ContMDiff halfCollarModel signedCollarModel ∞
          (fun p : Torus × EuclideanHalfSpace 1 =>
            ((p.1, smoothSideParam ε (p.2.val 0)) : Torus × ℝ)) := by
        refine contMDiff_fst.prodMk ?_
        exact ((contDiff_const.mul contDiff_psi).contMDiff
          (f := fun r : ℝ => ε * Analysis.Calculus.collarStretch r)).comp hcoord
      have h1 : ContMDiffOn halfCollarModel (𝓡 3) ∞
          (fun p : Torus × EuclideanHalfSpace 1 =>
            F.collar i (p.1, smoothSideParam ε (p.2.val 0))) halfCollarSource := by
        refine ContMDiffOn.comp (g := F.collar i) (F.collar i).contMDiffOn hρ.contMDiffOn ?_
        intro p hp
        have hp' : p.2.val 0 < 1 := hp
        have h0 : 0 ≤ p.2.val 0 := p.2.2
        change _ ∈ (F.collar i).source
        rw [F.source_eq]; exact smoothSideParam_mem_source hε p.1 h0 hp'
      refine h1.congr ?_
      intro p hp
      exact smoothSideFun_val F i hε hp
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
          (fun x : ↥(cutSet F) => collarStretchSymm (ε * ((F.collar i).symm x.1).2))
          (sideTarget (ε := ε) F i) :=
        (contDiff_rho.contMDiff).comp_contMDiffOn
          ((contDiff_const.mul contDiff_id).contMDiff.comp_contMDiffOn
            (contMDiff_snd.comp_contMDiffOn hsym))
      refine ContMDiffOn.comp (g := halfSpaceOneLift) contMDiffOn_halfSpaceOneLift h2 ?_
      intro x hx
      obtain ⟨-, -, h1, -⟩ := sideTarget_param F i hε hx
      exact rho_nonneg h1 }

theorem smoothSideCollar_source : (smoothSideCollar F i hε).source = halfCollarSource := rfl

theorem smoothSideCollar_val {p : Torus × EuclideanHalfSpace 1} (hp : p ∈ halfCollarSource) :
    (smoothSideCollar F i hε p).1 = F.collar i (p.1, ε * Analysis.Calculus.collarStretch (p.2.val 0)) :=
  smoothSideFun_val F i hε hp

theorem smoothSideCollar_zero (t : Torus) :
    smoothSideCollar F i hε (t, halfZero) = sideTorus F i hε t := by
  apply Subtype.ext
  change (smoothSideFun F i hε (t, halfZero)).1 = _
  rw [smoothSideFun_val F i hε (p := (t, halfZero)) (by change (0:ℝ) < 1; norm_num)]
  change F.collar i (t, smoothSideParam ε 0) = F.collar i (t, sideParam ε 0)
  rw [smoothSideParam_zero]; rfl

end SideCollar

end DifferentialGeometry.RicciFlow.LongTime
end
end

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false
noncomputable section
open Set Function Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

variable {M : ConnectedClosedOrientedManifold.{u} 3} (F : CollaredTorusFamily M.Carrier)

theorem rmapK_leftCollar (i : Fin F.count) {y : Torus × EuclideanHalfSpace 1}
    (hy : y ∈ halfCollarSource) :
    rmapK F (smoothSideCollar F i neg_one_eq_one_or_eq_neg_one y) = F.collar i (y.1, -(y.2.val 0)) := by
  have h0 : 0 ≤ y.2.val 0 := y.2.2
  have hq : (y.1, smoothSideParam (-1) (y.2.val 0)) ∈ signedCollarSource :=
    smoothSideParam_mem_source neg_one_eq_one_or_eq_neg_one y.1 h0 hy
  have hx : (smoothSideCollar F i neg_one_eq_one_or_eq_neg_one y).1 = F.collar i (y.1, smoothSideParam (-1) (y.2.val 0)) :=
    smoothSideCollar_val F i neg_one_eq_one_or_eq_neg_one hy
  change rmap (smoothSideCollar F i neg_one_eq_one_or_eq_neg_one y) = _
  rw [rmap_collar i hq hx]
  have hneg : smoothSideParam (-1) (y.2.val 0) < 0 := by
    have := half_le_psi h0
    simp only [smoothSideParam]; linarith
  rw [rhoHat_of_neg hneg]
  have : -(smoothSideParam (-1) (y.2.val 0)) = Analysis.Calculus.collarStretch (y.2.val 0) := by
    simp only [smoothSideParam]; ring
  rw [this, rho_psi]

theorem rmapK_rightCollar (i : Fin F.count) {y : Torus × EuclideanHalfSpace 1}
    (hy : y ∈ halfCollarSource) :
    rmapK F (smoothSideCollar F i one_eq_one_or_eq_neg_one y) = F.collar i (y.1, y.2.val 0) := by
  have h0 : 0 ≤ y.2.val 0 := y.2.2
  have hq : (y.1, smoothSideParam 1 (y.2.val 0)) ∈ signedCollarSource :=
    smoothSideParam_mem_source one_eq_one_or_eq_neg_one y.1 h0 hy
  have hx : (smoothSideCollar F i one_eq_one_or_eq_neg_one y).1 = F.collar i (y.1, smoothSideParam 1 (y.2.val 0)) :=
    smoothSideCollar_val F i one_eq_one_or_eq_neg_one hy
  change rmap (smoothSideCollar F i one_eq_one_or_eq_neg_one y) = _
  rw [rmap_collar i hq hx]
  have hpos : 0 ≤ smoothSideParam 1 (y.2.val 0) := by
    have := half_le_psi h0
    simp only [smoothSideParam]; linarith
  rw [rhoHat_of_nonneg hpos]
  have : smoothSideParam 1 (y.2.val 0) = Analysis.Calculus.collarStretch (y.2.val 0) := by
    simp only [smoothSideParam]; ring
  change F.collar i (y.1, collarStretchSymm (smoothSideParam 1 (y.2.val 0))) = _
  rw [this, rho_psi]

def cutPairing : DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.TorusPairing (cutCarrier F) where
  count := F.count
  gluing := (cutGluing F).gluing
  leftParam := (cutGluing F).leftParam
  rightParam := (cutGluing F).rightParam
  matching := (cutGluing F).matching
  matching_eq := (cutGluing F).matching_eq
  leftCollar := fun i => smoothSideCollar F i neg_one_eq_one_or_eq_neg_one
  rightCollar := fun i => smoothSideCollar F i one_eq_one_or_eq_neg_one
  left_source := fun i => rfl
  right_source := fun i => rfl
  left_zero := fun i t => by
    rw [smoothSideCollar_zero]; rfl
  right_zero := fun i t => by
    rw [smoothSideCollar_zero]; rfl
  reversing := fun i =>
    DifferentialGeometry.Topology.ThreeManifold.GraphManifold.reversesBoundaryOrientation_of_seam (contMDiff_rmapK F)
      (rmapK_mfderiv_bijective F) M.orientation (rmapK_oriented F)
      (l := smoothSideCollar F i neg_one_eq_one_or_eq_neg_one) (r := smoothSideCollar F i one_eq_one_or_eq_neg_one)
      (smoothSideCollar_source F i neg_one_eq_one_or_eq_neg_one) (smoothSideCollar_source F i one_eq_one_or_eq_neg_one)
      ((cutGluing F).matching i) (S := F.collar i) (F.source_eq i)
      (fun y hy => rmapK_leftCollar F i hy)
      (fun y hy => rmapK_rightCollar F i hy)

end DifferentialGeometry.RicciFlow.LongTime
