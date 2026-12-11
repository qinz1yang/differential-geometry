module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FibrePlugCapRadial
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FibrePlugCapShell
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCapComponents
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutComponents
public import DifferentialGeometry.Analysis.Complex.Circle
public import DifferentialGeometry.Analysis.Complex.Inversion
public import DifferentialGeometry.Analysis.Complex.NormSq
public import DifferentialGeometry.Analysis.Convex.Connected
public import DifferentialGeometry.Topology.Connected.TwoOpenSides
public import DifferentialGeometry.Topology.Manifold.AddCircle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FibrePlugSphere
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FillingProduct
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedSideModelCoverPlanar
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedSideModelFill
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedSideModelPorts
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Order.IntermediateValue

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

@[expose] public section

set_option autoImplicit false

noncomputable section


section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

variable {W : CompactCarrier.{u}} (E : ElementaryPresentation W)
variable {j : Fin E.toTorus.pairing.count} {b : Bool}
variable (h : E.IsSplitSeam j b) (hc : E.toTorus.components.count = 2)

include h hc in
theorem fibrePlug_piece_exhaustion (k : Fin E.toTorus.components.count) :
    k = E.seamPiece j b ∨ k = E.hostPiece j b := by
  have hn := E.seamPiece_ne_hostPiece h
  have hvh : (E.seamPiece j b).val ≠ (E.hostPiece j b).val := fun he => hn (Fin.ext he)
  have hv := (E.seamPiece j b).isLt
  have hh := (E.hostPiece j b).isLt
  have hk := k.isLt
  by_cases hvk : k.val = (E.seamPiece j b).val
  · exact Or.inl (Fin.ext hvk)
  · right
    apply Fin.ext
    omega

include h hc in
theorem fibrePlug_cut_cover (x : E.toTorus.cutCarrier.Carrier) :
    x ∈ E.toTorus.components.piece (E.seamPiece j b) ∨
      x ∈ E.toTorus.components.piece (E.hostPiece j b) := by
  have hx : x ∈ ⋃ k, (E.toTorus.components.piece k : Set E.toTorus.cutCarrier.Carrier) := by
    rw [E.toTorus.components.covers]
    trivial
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  rcases E.fibrePlug_piece_exhaustion h hc k with rfl | rfl
  · exact Or.inl hk
  · exact Or.inr hk

include h hc in
theorem fibrePlug_external_owner (r : Fin E.toTorus.externalCount) :
    E.toTorus.externalPiece r = E.hostPiece j b := by
  rcases E.fibrePlug_piece_exhaustion h hc (E.toTorus.externalPiece r) with he | he
  · have hs : Subsingleton (E.toTorus.OwnedSide (E.seamPiece j b)) :=
      Fintype.card_le_one_iff_subsingleton.mp (E.card_ownedSide_seamPiece h).le
    have hp := congrArg Subtype.val (Subsingleton.elim
      (⟨.inr (.inr r), he⟩ : E.toTorus.OwnedSide (E.seamPiece j b))
      ⟨E.seamSide j b, E.sidePiece_seamSide j b⟩)
    cases b <;> cases hp
  · exact he

include hc in
theorem fibrePlug_product_cover (x : W.Carrier) :
    (∃ q : (discPlanarBase.{u} 1).surface.Carrier × Circle,
      E.toTorus.cutMap ((E.splitData h).ΘV q).val = x) ∨
    (∃ q : pantsPlanarBase.{u}.surface.Carrier × Circle,
      E.toTorus.cutMap ((E.splitData h).ΘH q).val = x) := by
  obtain ⟨q, rfl⟩ := E.toTorus.reconstruction.surjective x
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q
  rcases E.fibrePlug_cut_cover h hc y with hv | hh
  · obtain ⟨q, hq⟩ := (E.splitData h).ΘV.surjective ⟨y, hv⟩
    exact Or.inl ⟨q, congrArg (fun z => E.toTorus.cutMap z.val) hq⟩
  · obtain ⟨q, hq⟩ := (E.splitData h).ΘH.surjective ⟨y, hh⟩
    exact Or.inr ⟨q, congrArg (fun z => E.toTorus.cutMap z.val) hq⟩

def fibrePlugFilledHostPort : Fin 3 :=
  (E.standardPort (E.hostPiece j b) h.2.1).symm
    ⟨E.seamSide j (!b), E.sidePiece_seamSide j (!b)⟩

def fibrePlugExternalHostPort (r : Fin E.toTorus.externalCount) : Fin 3 :=
  (E.standardPort (E.hostPiece j b) h.2.1).symm
    ⟨.inr (.inr r), E.fibrePlug_external_owner h hc r⟩

theorem fibrePlugExternalHostPort_injective : Injective (E.fibrePlugExternalHostPort h hc) := by
  intro r s he
  have hp := (E.standardPort (E.hostPiece j b) h.2.1).symm.injective he
  have hv := congrArg Subtype.val hp
  exact Sum.inr.inj (Sum.inr.inj hv)

theorem fibrePlugExternalHostPort_ne (r : Fin E.toTorus.externalCount) :
    E.fibrePlugExternalHostPort h hc r ≠ E.fibrePlugFilledHostPort h := by
  intro he
  have hp := (E.standardPort (E.hostPiece j b) h.2.1).symm.injective he
  have hv := congrArg Subtype.val hp
  cases b <;> cases hv

theorem fibrePlugExternalHostPort_surjective
    (hn : E.toTorus.pairing.count = 1)
    (l : Fin 3) (hl : l ≠ E.fibrePlugFilledHostPort h) :
    ∃ r, E.fibrePlugExternalHostPort h hc r = l := by
  let s := E.standardPort (E.hostPiece j b) h.2.1 l
  have hj (c : Fin E.toTorus.pairing.count) : c = j := by
    apply Fin.ext
    have hc1 := c.isLt
    have hj1 := j.isLt
    omega
  rcases hs : s.val with c | c | r
  · have hcj := hj c
    subst c
    have hp : E.toTorus.sidePiece (.inl j) = E.hostPiece j b := by
      rw [← hs]
      exact s.property
    cases b
    · exfalso
      apply hl
      apply (E.standardPort (E.hostPiece j false) h.2.1).injective
      rw [fibrePlugFilledHostPort, Equiv.apply_symm_apply]
      exact Subtype.ext hs
    · exact (E.seamPiece_ne_hostPiece h hp).elim
  · have hcj := hj c
    subst c
    have hp : E.toTorus.sidePiece (.inr (.inl j)) = E.hostPiece j b := by
      rw [← hs]
      exact s.property
    cases b
    · exact (E.seamPiece_ne_hostPiece h hp).elim
    · exfalso
      apply hl
      apply (E.standardPort (E.hostPiece j true) h.2.1).injective
      rw [fibrePlugFilledHostPort, Equiv.apply_symm_apply]
      exact Subtype.ext hs
  · refine ⟨r, ?_⟩
    apply (E.standardPort (E.hostPiece j b) h.2.1).injective
    rw [fibrePlugExternalHostPort, Equiv.apply_symm_apply]
    exact Subtype.ext hs.symm

def fibrePlugExternalHostPortEquiv (hn : E.toTorus.pairing.count = 1) :
    Fin E.toTorus.externalCount ≃ {l : Fin 3 // l ≠ E.fibrePlugFilledHostPort h} :=
  Equiv.ofBijective
    (fun r => ⟨E.fibrePlugExternalHostPort h hc r, E.fibrePlugExternalHostPort_ne h hc r⟩)
    ⟨fun r s he => E.fibrePlugExternalHostPort_injective h hc (congrArg Subtype.val he),
      fun l => by
        obtain ⟨r, hr⟩ := E.fibrePlugExternalHostPort_surjective h hc hn l.val l.property
        exact ⟨r, Subtype.ext hr⟩⟩

theorem fibrePlug_external_germ (r : Fin E.toTorus.externalCount)
    (p : Torus × EuclideanHalfSpace 1) (hp : p ∈ halfCollarSource)
    (hs : p.2.val 0 < (E.splitData h).δ) :
    E.toTorus.external.collar r p = E.toTorus.cutMap
      ((E.splitData h).ΘH
        (pantsPlanarBase.collar (E.fibrePlugExternalHostPort h hc r) (p.1.1, p.2), p.1.2)).val := by
  have he := (E.splitData h).hH (E.fibrePlugExternalHostPort h hc r) p hp hs
  rw [fibrePlugExternalHostPort, Equiv.apply_symm_apply] at he
  have he' := congrArg (fun z => E.toTorus.cutMap z.val) he
  rw [E.toTorus.pieceCollar_apply _ _ hp] at he'
  exact (E.toTorus.marked_collar r p hp).symm.trans he'

theorem fibrePlug_external_zero (r : Fin E.toTorus.externalCount) (t : Torus) :
    E.toTorus.external.collar r (t, halfZero) = E.toTorus.cutMap
      ((E.splitData h).ΘH
        (pantsPlanarBase.collar (E.fibrePlugExternalHostPort h hc r)
          (t.1, halfZero), t.2)).val := by
  have he := (E.splitData h).hH (E.fibrePlugExternalHostPort h hc r)
    (t, halfZero) (zero_mem_halfCollarSource t) (E.splitData h).hδ
  rw [fibrePlugExternalHostPort, Equiv.apply_symm_apply] at he
  have he' := congrArg (fun z => E.toTorus.cutMap z.val) he
  rw [E.toTorus.pieceCollar_apply _ _ (zero_mem_halfCollarSource t)] at he'
  exact (E.toTorus.marked_collar r (t, halfZero) (zero_mem_halfCollarSource t)).symm.trans he'

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

def fibrePlugSidePortEquiv (l : Fin 3) : Bool ≃ {p : Fin 3 // p ≠ l} where
  toFun t := ⟨sidePort l t, sidePort_ne l t⟩
  invFun p := decide (p.val = sidePort l true)
  left_inv t := by
    fin_cases l <;> cases t <;> simp [sidePort]
  right_inv p := by
    apply Subtype.ext
    rcases p with ⟨p, hp⟩
    fin_cases l <;> fin_cases p <;> first | exact (hp rfl).elim | decide +revert

theorem fibrePlug_band_level (l : Fin 3) (x s : ℝ) :
    stripLevel l (hostInv l (MoveSplitCappedModel.bandBase l (x, s))) = s := by
  rw [MoveSplitCappedModel.bandBase, hostInv_hostChart, stripLevel_strip]

theorem fibrePlug_retained_port_level (l : Fin 3) (t : Bool) (θ : Circle) :
    3 < MoveSplitCappedCharts.sgnR t * stripLevel l
      (hostInv l (planarCollarFormula 3 (sidePort l t) ((θ : ℂ), 0))) := by
  exact (lt_sgnR_mul_stripLevel l t
    (planarCollarFormula_mem_outerCollarRegion (sidePort l t) θ le_rfl (by norm_num))).2

theorem fibrePlug_cap_fibre_zero (e : ℤ) (he : e = 1 ∨ e = -1) (t : Bool) :
    ((MoveSplitCappedCharts.tubeFibre e t 0 : Circle) : ℂ).re = 0 := by
  rcases he with rfl | rfl <;> cases t <;>
    simp [MoveSplitCappedCharts.tubeFibre, MoveSplitCappedProfile.hostTheta, Circle.coe_exp]

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

variable {W : CompactCarrier.{u}} (E : ElementaryPresentation W)
variable {j : Fin E.toTorus.pairing.count} {b : Bool}
variable (h : E.IsSplitSeam j b) (hc : E.toTorus.components.count = 2)
variable (hn : E.toTorus.pairing.count = 1)

def fibrePlugSideExternalEquiv : Bool ≃ Fin E.toTorus.externalCount :=
  (GraphManifold.Decomposition.fibrePlugSidePortEquiv (E.fibrePlugFilledHostPort h)).trans
    (E.fibrePlugExternalHostPortEquiv h hc hn).symm

theorem fibrePlugSideExternalEquiv_port (t : Bool) :
    E.fibrePlugExternalHostPort h hc (E.fibrePlugSideExternalEquiv h hc hn t) =
      Seifert.sidePort (E.fibrePlugFilledHostPort h) t := by
  exact congrArg Subtype.val ((E.fibrePlugExternalHostPortEquiv h hc hn).apply_symm_apply
    (GraphManifold.Decomposition.fibrePlugSidePortEquiv (E.fibrePlugFilledHostPort h) t))

theorem fibrePlug_side_external_zero (t : Bool) (τ : Torus) :
    E.toTorus.external.collar (E.fibrePlugSideExternalEquiv h hc hn t) (τ, halfZero) =
      E.toTorus.cutMap ((E.splitData h).ΘH
        (pantsPlanarBase.collar (Seifert.sidePort (E.fibrePlugFilledHostPort h) t)
          (τ.1, halfZero), τ.2)).val := by
  rw [E.fibrePlug_external_zero h hc, E.fibrePlugSideExternalEquiv_port h hc hn]

include hc hn in
theorem fibrePlug_side_external_level (t : Bool) (θ : Circle) :
    3 < MoveSplitCappedCharts.sgnR t * Seifert.stripLevel (E.fibrePlugFilledHostPort h)
      (Seifert.hostInv (E.fibrePlugFilledHostPort h)
        (pantsPlanarBase.{u}.collar
          (E.fibrePlugExternalHostPort h hc (E.fibrePlugSideExternalEquiv h hc hn t))
          (θ, halfZero)).val.down) := by
  rw [E.fibrePlugSideExternalEquiv_port h hc hn]
  change 3 < MoveSplitCappedCharts.sgnR t * Seifert.stripLevel (E.fibrePlugFilledHostPort h)
    (Seifert.hostInv (E.fibrePlugFilledHostPort h)
      (planarCollarMap.{u} 3 (Or.inr rfl)
        (Seifert.sidePort (E.fibrePlugFilledHostPort h) t) (θ, halfZero)).val.down)
  rw [planarCollarMap_val (Or.inr rfl) _ (by change (0 : ℝ) < 1; norm_num)]
  exact GraphManifold.Decomposition.fibrePlug_retained_port_level (E.fibrePlugFilledHostPort h) t θ

theorem fibrePlug_middle_band (hlin : E.IsLinearSeam j) (z : SphereTwo)
    (hz : 0 < MoveSplitCappedProfile.seamHeight (MoveSplitCappedCharts.heightOf z)) :
    E.boundedSplitTubeMap h hlin (z, 0) = E.toTorus.pieceChart (E.hostPiece j b)
      pantsPlanarBase (E.splitData h).ΘH clampPants
        (MoveSplitCappedModel.bandModel (E.boundedSplitCharts h hlin).e₀
          (E.boundedSplitCharts h hlin).e₁ (E.boundedSplitCharts h hlin).d
          (E.boundedSplitCharts h hlin).host (z, 0)) ∧
    Seifert.stripLevel (E.fibrePlugFilledHostPort h)
      (Seifert.hostInv (E.fibrePlugFilledHostPort h)
        (MoveSplitCappedModel.bandModel (E.boundedSplitCharts h hlin).e₀
          (E.boundedSplitCharts h hlin).e₁ (E.boundedSplitCharts h hlin).d
          (E.boundedSplitCharts h hlin).host (z, 0)).1) = 0 := by
  constructor
  · have hm := (Seifert.hostChart_strip_mem (E.boundedSplitCharts h hlin).host
      (Seifert.abs_heightOf_lt_of_seamHeight_pos hz) hz
      (by norm_num : |(0 : ℝ)| < 3)).1
    unfold boundedSplitTubeMap Seifert.SplitCharts.tubeMap
    simp only [Function.comp_apply, not_lt_of_ge hz.le, hz, ite_eq_left]
    exact E.boundedSplitCharts_host_val h hlin _ hm
  · change Seifert.stripLevel (E.fibrePlugFilledHostPort h)
      (Seifert.hostInv (E.fibrePlugFilledHostPort h)
        (MoveSplitCappedModel.bandBase (E.fibrePlugFilledHostPort h) (MoveSplitCappedCharts.heightOf z, 0))) = 0
    exact GraphManifold.Decomposition.fibrePlug_band_level _ _ _

theorem fibrePlug_middle_cap (hlin : E.IsLinearSeam j) (z : SphereTwo)
    (hz : MoveSplitCappedProfile.seamHeight (MoveSplitCappedCharts.heightOf z) < 0) :
    E.boundedSplitTubeMap h hlin (z, 0) = E.toTorus.pieceChart (E.seamPiece j b)
      (discPlanarBase 1) (E.splitData h).ΘV clampDisc
        (MoveSplitCappedModel.capModel (E.boundedSplitCharts h hlin).e₀
          (Seifert.SplitCharts.side (z, 0)) (z, 0)) ∧
    (((MoveSplitCappedModel.capModel (E.boundedSplitCharts h hlin).e₀
      (Seifert.SplitCharts.side (z, 0)) (z, 0)).2 : Circle) : ℂ).re = 0 := by
  constructor
  · have hm : ‖(MoveSplitCappedModel.capModel (E.boundedSplitCharts h hlin).e₀
        (Seifert.SplitCharts.side (z, 0)) (z, 0)).1‖ < 3 := by
      change ‖(6 : ℝ) • MoveSplitCappedCharts.planeOf z‖ < 3
      have hn := (Seifert.seamHeight_neg_iff z).mp hz
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    unfold boundedSplitTubeMap Seifert.SplitCharts.tubeMap
    simp only [Function.comp_apply, hz, ite_eq_left]
    exact E.boundedSplitCharts_solid_val h hlin _ hm
  · exact GraphManifold.Decomposition.fibrePlug_cap_fibre_zero _ (E.boundedSplitCharts h hlin).he₀ _

def fibrePlugHostSide (t : Bool) : Set W.Carrier :=
  (fun q : pantsPlanarBase.{u}.surface.Carrier × Circle =>
    E.toTorus.cutMap ((E.splitData h).ΘH q).val) ''
      {q | 0 < MoveSplitCappedCharts.sgnR t * Seifert.stripLevel (E.fibrePlugFilledHostPort h)
        (Seifert.hostInv (E.fibrePlugFilledHostPort h) q.1.val.down)}

def fibrePlugSolidSide (hlin : E.IsLinearSeam j) (t : Bool) : Set W.Carrier :=
  (fun q : (discPlanarBase.{u} 1).surface.Carrier × Circle =>
    E.toTorus.cutMap ((E.splitData h).ΘV q).val) ''
      {q | 0 < MoveSplitCappedCharts.sgnR t *
        (-(((q.2 ^ (E.boundedSplitCharts h hlin).e₀ : Circle) : ℂ).re))}

def fibrePlugSide (hlin : E.IsLinearSeam j) (t : Bool) : Set W.Carrier :=
  E.fibrePlugHostSide h t ∪ E.fibrePlugSolidSide h hlin t

include hc hn in
theorem fibrePlug_external_mem_side (hlin : E.IsLinearSeam j) (t : Bool) (τ : Torus) :
    E.toTorus.external.collar (E.fibrePlugSideExternalEquiv h hc hn t) (τ, halfZero) ∈
      E.fibrePlugSide h hlin t := by
  left
  let q : pantsPlanarBase.{u}.surface.Carrier × Circle :=
    (pantsPlanarBase.collar (Seifert.sidePort (E.fibrePlugFilledHostPort h) t)
      (τ.1, halfZero), τ.2)
  refine ⟨q, ?_, (E.fibrePlug_side_external_zero h hc hn t τ).symm⟩
  have hp := E.fibrePlug_side_external_level h hc hn t τ.1
  rw [E.fibrePlugSideExternalEquiv_port h hc hn] at hp
  change 0 < MoveSplitCappedCharts.sgnR t * Seifert.stripLevel (E.fibrePlugFilledHostPort h)
    (Seifert.hostInv (E.fibrePlugFilledHostPort h) q.1.val.down)
  exact lt_trans (by norm_num : (0 : ℝ) < 3) hp

include hc hn in
theorem fibrePlug_external_range_side (hlin : E.IsLinearSeam j) (t : Bool) :
    range (fun τ : Torus =>
      E.toTorus.external.collar (E.fibrePlugSideExternalEquiv h hc hn t) (τ, halfZero)) ⊆
        E.fibrePlugSide h hlin t := by
  rintro x ⟨τ, rfl⟩
  exact E.fibrePlug_external_mem_side h hc hn hlin t τ

include h in
theorem fibrePlug_host_cutMap_injective (hn : E.toTorus.pairing.count = 1) :
    InjOn E.toTorus.cutMap (E.toTorus.components.piece (E.hostPiece j b)) := by
  have hne : E.toTorus.leftPiece j ≠ E.toTorus.rightPiece j := by
    have hne' := E.seamPiece_ne_hostPiece h
    cases b
    · exact fun he => hne' (by simpa [hostPiece, seamPiece] using he.symm)
    · exact fun he => hne' (by simpa [hostPiece, seamPiece] using he)
  exact DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.cutMap_injOn_piece
    E.toTorus hn hne (E.hostPiece j b)

theorem fibrePlugHostSide_disjoint (hn : E.toTorus.pairing.count = 1) :
    Disjoint (E.fibrePlugHostSide h false) (E.fibrePlugHostSide h true) := by
  rw [disjoint_left]
  rintro x ⟨q, hq, rfl⟩ ⟨r, hr, he⟩
  have hp := E.fibrePlug_host_cutMap_injective h hn
    ((E.splitData h).ΘH r).property ((E.splitData h).ΘH q).property he
  have hqr := (E.splitData h).ΘH.injective (Subtype.ext hp)
  rw [hqr] at hr
  change 0 < -1 * Seifert.stripLevel (E.fibrePlugFilledHostPort h)
    (Seifert.hostInv (E.fibrePlugFilledHostPort h) q.1.val.down) at hq
  change 0 < 1 * Seifert.stripLevel (E.fibrePlugFilledHostPort h)
    (Seifert.hostInv (E.fibrePlugFilledHostPort h) q.1.val.down) at hr
  linarith

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

end

section

open Set Function Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

def fibrePlugPlanarSide (l : Fin 3) (t : Bool) : Set ℂ :=
  {z | z ∈ planarModel 3 ∧ 0 < MoveSplitCappedCharts.sgnR t * stripLevel l (hostInv l z)}

theorem fibrePlugPlanarSide_zero_false_eq :
    fibrePlugPlanarSide 0 false =
      {z : ℂ | ‖z‖ ≤ 3 ∧ 0 < z.re ∧
        1 / 2 ≤ ‖z - ((3 / 2 : ℝ) : ℂ)‖} := by
  ext z
  have hd : 0 < MoveSplitCappedProfile.tubeSlope * MoveSplitCappedProfile.stripWidth z.im :=
    mul_pos (by norm_num [MoveSplitCappedProfile.tubeSlope]) (stripWidth_pos z.im)
  have he : 0 < MoveSplitCappedCharts.sgnR false * stripLevel 0 (hostInv 0 z) ↔ 0 < z.re := by
    change 0 < -1 * ((0 * MoveSplitCappedProfile.stripBump z.im - z.re) /
      (MoveSplitCappedProfile.tubeSlope * MoveSplitCappedProfile.stripWidth z.im)) ↔ _
    have hf : -1 * ((0 * MoveSplitCappedProfile.stripBump z.im - z.re) /
        (MoveSplitCappedProfile.tubeSlope * MoveSplitCappedProfile.stripWidth z.im)) = z.re / (MoveSplitCappedProfile.tubeSlope * MoveSplitCappedProfile.stripWidth z.im) := by ring
    rw [hf, div_pos_iff_of_pos_right hd]
  simp only [fibrePlugPlanarSide, mem_ofPred_eq, mem_planarModel_three, he]
  constructor
  · rintro ⟨⟨hz, hp, hn⟩, hr⟩
    exact ⟨hz, hr, hp⟩
  · rintro ⟨hz, hr, hp⟩
    have hb := Complex.re_le_norm (z - ((-(3 / 2) : ℝ) : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at hb
    exact ⟨⟨hz, hp, by linarith⟩, hr⟩

theorem fibrePlugPlanarSide_zero_false_connected :
    IsConnected (fibrePlugPlanarSide 0 false) := by
  let A : Set ℂ := {z | ‖z‖ ≤ 3 ∧ 0 < z.re}
  have hA : Convex ℝ A := by
    have hb := convex_closedBall (0 : ℂ) (3 : ℝ)
    have hh := convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear (0 : ℝ)
    convert hb.inter hh using 1
    ext z
    simp [A]
  have hs : sphere (((3 / 2 : ℝ) : ℂ)) (1 / 2) ⊆ A := by
    intro z hz
    have he := mem_sphere_iff_norm.mp hz
    have hn := norm_add_le (z - ((3 / 2 : ℝ) : ℂ)) (((3 / 2 : ℝ) : ℂ))
    have hc : ‖((3 / 2 : ℝ) : ℂ)‖ = 3 / 2 := by norm_num
    have hb := Complex.re_le_norm (-(z - ((3 / 2 : ℝ) : ℂ)))
    rw [norm_neg, he] at hb
    simp only [Complex.neg_re, Complex.sub_re, Complex.ofReal_re] at hb
    rw [sub_add_cancel, he, hc] at hn
    exact ⟨by linarith, by linarith⟩
  let c : ℂ := ((3 / 2 : ℝ) : ℂ)
  have hset : {z : ℂ | ‖z‖ ≤ 3 ∧ 0 < z.re ∧ 1 / 2 ≤ ‖z - c‖} =
      A \ Metric.ball c (1 / 2) := by
    ext z
    simp only [A, c, mem_ofPred_eq, mem_sdiff, Metric.mem_ball, not_lt, dist_eq_norm]
    tauto
  have hsphere : IsPathConnected (Metric.sphere c (1 / 2)) :=
    isPathConnected_sphere (x := c) (r := 1 / 2)
      (by rw [Complex.rank_real_complex]; norm_num) (by norm_num)
  have h := Convex.isConnected_sdiff_ball
    (A := A) hA (c := c) (r := 1 / 2) (by norm_num) hsphere hs
  rw [fibrePlugPlanarSide_zero_false_eq]
  rw [hset]
  exact h

theorem fibrePlugPlanarSide_zero_true_eq :
    fibrePlugPlanarSide 0 true = Neg.neg '' fibrePlugPlanarSide 0 false := by
  have sign : ∀ z : ℂ, 0 < MoveSplitCappedCharts.sgnR true * stripLevel 0 (hostInv 0 z) ↔ z.re < 0 := by
    intro z
    have hd : 0 < MoveSplitCappedProfile.tubeSlope * MoveSplitCappedProfile.stripWidth z.im :=
      mul_pos (by norm_num [MoveSplitCappedProfile.tubeSlope]) (stripWidth_pos z.im)
    change 0 < 1 * ((0 * MoveSplitCappedProfile.stripBump z.im - z.re) /
      (MoveSplitCappedProfile.tubeSlope * MoveSplitCappedProfile.stripWidth z.im)) ↔ _
    rw [one_mul, zero_mul, zero_sub, div_pos_iff_of_pos_right hd]
    exact neg_pos
  have sign' : ∀ z : ℂ, 0 < MoveSplitCappedCharts.sgnR false * stripLevel 0 (hostInv 0 z) ↔ 0 < z.re := by
    intro z
    have hd : 0 < MoveSplitCappedProfile.tubeSlope * MoveSplitCappedProfile.stripWidth z.im :=
      mul_pos (by norm_num [MoveSplitCappedProfile.tubeSlope]) (stripWidth_pos z.im)
    change 0 < -1 * ((0 * MoveSplitCappedProfile.stripBump z.im - z.re) /
      (MoveSplitCappedProfile.tubeSlope * MoveSplitCappedProfile.stripWidth z.im)) ↔ _
    have he : -1 * ((0 * MoveSplitCappedProfile.stripBump z.im - z.re) /
        (MoveSplitCappedProfile.tubeSlope * MoveSplitCappedProfile.stripWidth z.im)) = z.re / (MoveSplitCappedProfile.tubeSlope * MoveSplitCappedProfile.stripWidth z.im) := by ring
    rw [he, div_pos_iff_of_pos_right hd]
  ext z
  constructor
  · intro hz
    refine ⟨-z, ⟨_root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation.cappingPants_neg_mem z hz.1, ?_⟩, neg_neg z⟩
    rw [sign', Complex.neg_re, neg_pos]
    exact (sign z).mp hz.2
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation.cappingPants_neg_mem x hx.1, ?_⟩
    rw [sign, Complex.neg_re, neg_lt_zero]
    exact (sign' x).mp hx.2

theorem fibrePlugPlanarSide_zero_connected (t : Bool) :
    IsConnected (fibrePlugPlanarSide 0 t) := by
  cases t
  · exact fibrePlugPlanarSide_zero_false_connected
  · rw [fibrePlugPlanarSide_zero_true_eq]
    exact fibrePlugPlanarSide_zero_false_connected.image Neg.neg continuous_neg.continuousOn

theorem fibrePlug_inner_chart_domain {w : ℂ} (hw : w ≠ 0) :
    MoveSplitCappedProfile.hostChart 1 w ∈ planarModel 3 ↔
      ‖w‖ ≤ 2 ∧ 4 / 9 ≤ ‖w - ((2 / 9 : ℝ) : ℂ)‖ ∧
        2 / 35 ≤ ‖w - ((-(12 / 35) : ℝ) : ℂ)‖ := by
  have hn := Complex.normSq_pos.mpr hw
  have hn0 := norm_pos_iff.mpr hw
  have he0 := Complex.normSq_add_inv_mul (3 / 2) hw
  have he2 := Complex.normSq_add_inv_mul 3 hw
  have hf0 := Complex.normSq_sub_ofReal w (2 / 9)
  have hf2 := Complex.normSq_sub_ofReal w (-(12 / 35))
  rw [← _root_.Complex.sq_norm] at hf0 hf2
  rw [← _root_.Complex.sq_norm ((3 / 2 : ℝ) + w⁻¹)] at he0
  rw [← _root_.Complex.sq_norm ((3 : ℝ) + w⁻¹)] at he2
  norm_num at he2
  have h0 : ‖((3 / 2 : ℝ) : ℂ) + w⁻¹‖ ≤ 3 ↔
      4 / 9 ≤ ‖w - ((2 / 9 : ℝ) : ℂ)‖ := by
    constructor
    · intro h
      have hsq : ‖((3 / 2 : ℝ) : ℂ) + w⁻¹‖ ^ 2 ≤ 9 := by
        nlinarith [norm_nonneg (((3 / 2 : ℝ) : ℂ) + w⁻¹)]
      have hm := mul_le_mul_of_nonneg_right hsq hn.le
      nlinarith [norm_nonneg (w - ((2 / 9 : ℝ) : ℂ))]
    · intro h
      apply (DifferentialGeometry.Analysis.norm_add_inv_le_iff (3 / 2) 3 (by norm_num) hw).mpr
      have hsq : (4 / 9 : ℝ) ^ 2 ≤ ‖w - ((2 / 9 : ℝ) : ℂ)‖ ^ 2 := by
        nlinarith [norm_nonneg (w - ((2 / 9 : ℝ) : ℂ))]
      nlinarith
  have h2 : 1 / 2 ≤ ‖(3 : ℂ) + w⁻¹‖ ↔
      2 / 35 ≤ ‖w - ((-(12 / 35) : ℝ) : ℂ)‖ := by
    constructor
    · intro h
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖(3 : ℂ) + w⁻¹‖ ^ 2 := by
        nlinarith [norm_nonneg ((3 : ℂ) + w⁻¹)]
      have hm := mul_le_mul_of_nonneg_right hsq hn.le
      nlinarith [norm_nonneg (w - ((-(12 / 35) : ℝ) : ℂ))]
    · intro h
      apply (DifferentialGeometry.Analysis.le_norm_add_inv_iff 3 (1 / 2) (by norm_num) hw).mpr
      have hsq : (2 / 35 : ℝ) ^ 2 ≤ ‖w - ((-(12 / 35) : ℝ) : ℂ)‖ ^ 2 := by
        nlinarith [norm_nonneg (w - ((-(12 / 35) : ℝ) : ℂ))]
      nlinarith
  rw [mem_planarModel_three]
  have hchart : MoveSplitCappedProfile.hostChart 1 w = ((3 / 2 : ℝ) : ℂ) + w⁻¹ := by
    simp [MoveSplitCappedProfile.hostChart, planarCenter]
  rw [hchart, add_sub_cancel_left, norm_inv, h0]
  have hs : ((3 / 2 : ℝ) : ℂ) + w⁻¹ - ((-(3 / 2) : ℝ) : ℂ) =
      (3 : ℂ) + w⁻¹ := by push_cast; ring
  rw [hs, h2]
  have hi : (1 / 2 : ℝ) ≤ ‖w‖⁻¹ ↔ ‖w‖ ≤ 2 := by
    rw [le_inv_comm₀ (by norm_num) hn0]
    norm_num
  rw [hi]
  tauto

def fibrePlugInnerChartSide (t : Bool) : Set ℂ :=
  {w | ‖w‖ ≤ 2 ∧ 4 / 9 ≤ ‖w - ((2 / 9 : ℝ) : ℂ)‖ ∧
    2 / 35 ≤ ‖w - ((-(12 / 35) : ℝ) : ℂ)‖ ∧ 0 < MoveSplitCappedCharts.sgnR t * stripLevel 1 w}

def fibrePlugInnerCentral (t : Bool) : Set ℂ :=
  {w | ‖w‖ ≤ 2 ∧ |w.im| ≤ 1 / 2 ∧ 0 < MoveSplitCappedCharts.sgnR t * (-(1 / 4) - w.re)}

theorem fibrePlugInnerCentral_convex (t : Bool) : Convex ℝ (fibrePlugInnerCentral t) := by
  have hb := convex_closedBall (0 : ℂ) (2 : ℝ)
  have hi := (convex_halfSpace_ge Complex.imCLM.toLinearMap.isLinear (-(1 / 2) : ℝ)).inter
    (convex_halfSpace_le Complex.imCLM.toLinearMap.isLinear (1 / 2 : ℝ))
  cases t
  · have hr := convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear (-(1 / 4) : ℝ)
    convert hb.inter (hi.inter hr) using 1
    ext w
    simp only [mem_inter_iff, mem_closedBall, dist_zero_right, mem_ofPred_eq]
    change (‖w‖ ≤ 2 ∧ |w.im| ≤ 1 / 2 ∧ 0 < -1 * (-(1 / 4) - w.re)) ↔
      (‖w‖ ≤ 2 ∧ (-(1 / 2) ≤ w.im ∧ w.im ≤ 1 / 2) ∧ -(1 / 4) < w.re)
    rw [abs_le]
    constructor <;> rintro ⟨hN, hI, hR⟩ <;> exact ⟨hN, hI, by linarith⟩
  · have hr := convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear (-(1 / 4) : ℝ)
    convert hb.inter (hi.inter hr) using 1
    ext w
    simp only [mem_inter_iff, mem_closedBall, dist_zero_right, mem_ofPred_eq]
    change (‖w‖ ≤ 2 ∧ |w.im| ≤ 1 / 2 ∧ 0 < 1 * (-(1 / 4) - w.re)) ↔
      (‖w‖ ≤ 2 ∧ (-(1 / 2) ≤ w.im ∧ w.im ≤ 1 / 2) ∧ w.re < -(1 / 4))
    rw [abs_le]
    constructor <;> rintro ⟨hN, hI, hR⟩ <;> exact ⟨hN, hI, by linarith⟩

theorem fibrePlugInnerCentral_sphere (t : Bool) :
    sphere ((if t then -(12 / 35) else 2 / 9 : ℝ) : ℂ)
      (if t then 2 / 35 else 4 / 9) ⊆ fibrePlugInnerCentral t := by
  intro w hw
  have he := mem_sphere_iff_norm.mp hw
  have hn := norm_add_le
    (w - ((if t then -(12 / 35) else 2 / 9 : ℝ) : ℂ))
    (((if t then -(12 / 35) else 2 / 9 : ℝ) : ℂ))
  rw [sub_add_cancel, he] at hn
  have hr := Complex.abs_re_le_norm
    (w - ((if t then -(12 / 35) else 2 / 9 : ℝ) : ℂ))
  have hi := Complex.abs_im_le_norm
    (w - ((if t then -(12 / 35) else 2 / 9 : ℝ) : ℂ))
  rw [he] at hr hi
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
    sub_zero] at hr hi
  have hr' := abs_le.mp hr
  cases t <;> norm_num [fibrePlugInnerCentral, MoveSplitCappedCharts.sgnR] at hn hi hr' ⊢ <;>
    exact ⟨by linarith, hi.trans (by norm_num), by linarith⟩

theorem fibrePlugInnerChartSide_central_eq (t : Bool) :
    fibrePlugInnerChartSide t ∩ {w : ℂ | |w.im| ≤ 1 / 2} =
      {w : ℂ | w ∈ fibrePlugInnerCentral t ∧
        (if t then 2 / 35 else 4 / 9) ≤
          ‖w - ((if t then -(12 / 35) else 2 / 9 : ℝ) : ℂ)‖} := by
  ext w
  have hsign (hi : |w.im| ≤ 1 / 2) :
      0 < MoveSplitCappedCharts.sgnR t * stripLevel 1 w ↔ 0 < MoveSplitCappedCharts.sgnR t * (-(1 / 4) - w.re) := by
    rw [stripLevel_eq, stripBump_of_le_half hi]
    have hd : 0 < MoveSplitCappedProfile.tubeSlope * MoveSplitCappedProfile.stripWidth w.im :=
      mul_pos (by norm_num [MoveSplitCappedProfile.tubeSlope]) (stripWidth_pos w.im)
    simp only [MoveSplitCappedProfile.stripCenter, Fin.val_one, ↓reduceIte, mul_one]
    rw [← mul_div_assoc, div_pos_iff_of_pos_right hd]
  cases t
  · constructor
    · rintro ⟨⟨hN, hR, hL, hS⟩, hI⟩
      exact ⟨⟨hN, hI, (hsign hI).mp hS⟩, hR⟩
    · rintro ⟨⟨hN, hI, hS⟩, hR⟩
      have hr : -(1 / 4 : ℝ) < w.re := by
        change 0 < -1 * (-(1 / 4) - w.re) at hS
        linarith
      have hb := Complex.re_le_norm (w - ((-(12 / 35) : ℝ) : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re] at hb
      exact ⟨⟨hN, hR, by linarith, (hsign hI).mpr hS⟩, hI⟩
  · constructor
    · rintro ⟨⟨hN, hR, hL, hS⟩, hI⟩
      exact ⟨⟨hN, hI, (hsign hI).mp hS⟩, hL⟩
    · rintro ⟨⟨hN, hI, hS⟩, hL⟩
      have hr : w.re < -(1 / 4 : ℝ) := by simpa [MoveSplitCappedCharts.sgnR] using hS
      have hb := Complex.re_le_norm (-(w - ((2 / 9 : ℝ) : ℂ)))
      rw [norm_neg] at hb
      simp only [Complex.neg_re, Complex.sub_re, Complex.ofReal_re] at hb
      exact ⟨⟨hN, by linarith, hL, (hsign hI).mpr hS⟩, hI⟩

theorem fibrePlugInnerChartSide_central_connected (t : Bool) :
    IsConnected (fibrePlugInnerChartSide t ∩ {w : ℂ | |w.im| ≤ 1 / 2}) := by
  rw [fibrePlugInnerChartSide_central_eq]
  let c : ℂ := ((if t then -(12 / 35) else 2 / 9 : ℝ) : ℂ)
  let r : ℝ := if t then 2 / 35 else 4 / 9
  have hset : {w : ℂ | w ∈ fibrePlugInnerCentral t ∧ r ≤ ‖w - c‖} =
      fibrePlugInnerCentral t \ Metric.ball c r := by
    ext w
    simp only [c, r, mem_ofPred_eq, mem_sdiff, Metric.mem_ball, not_lt, dist_eq_norm]
  have hsphere : IsPathConnected (Metric.sphere c r) :=
    isPathConnected_sphere (x := c) (r := r)
      (by rw [Complex.rank_real_complex]; norm_num) (by cases t <;> norm_num [r])
  have h := Convex.isConnected_sdiff_ball
    (A := fibrePlugInnerCentral t) (fibrePlugInnerCentral_convex t) (c := c) (r := r)
    (by cases t <;> norm_num [r]) hsphere
    (by simpa only [c, r] using fibrePlugInnerCentral_sphere t)
  rw [hset]
  exact h

def fibrePlugInnerArc (t : Bool) (Y : ℝ) : ℂ :=
  ⟨-MoveSplitCappedCharts.sgnR t * Real.sqrt (4 - Y ^ 2), Y⟩

theorem fibrePlugInnerArc_norm (t : Bool) {Y : ℝ} (hY : |Y| ≤ 2) :
    ‖fibrePlugInnerArc t Y‖ = 2 := by
  have hY2 : Y ^ 2 ≤ 4 := by nlinarith [sq_abs Y, abs_nonneg Y]
  have hs := Real.sq_sqrt (show 0 ≤ 4 - Y ^ 2 by linarith)
  have ht := MoveSplitCappedCharts.sgnR_mul_self t
  have hn := _root_.Complex.sq_norm (fibrePlugInnerArc t Y)
  simp only [Complex.normSq_apply, fibrePlugInnerArc] at hn
  have hsg : (-MoveSplitCappedCharts.sgnR t) ^ 2 = 1 := by nlinarith
  have he : -MoveSplitCappedCharts.sgnR t * √(4 - Y ^ 2) * (-MoveSplitCappedCharts.sgnR t * √(4 - Y ^ 2)) + Y * Y =
      (-MoveSplitCappedCharts.sgnR t * √(4 - Y ^ 2)) ^ 2 + Y ^ 2 := by ring
  rw [he, mul_pow, hsg, one_mul, hs] at hn
  change ‖fibrePlugInnerArc t Y‖ ^ 2 = 4 - Y ^ 2 + Y ^ 2 at hn
  nlinarith [norm_nonneg (fibrePlugInnerArc t Y)]

theorem fibrePlugInnerArc_mem (t : Bool) {Y : ℝ} (hY : |Y| < 2) :
    fibrePlugInnerArc t Y ∈ fibrePlugInnerChartSide t := by
  have hn := fibrePlugInnerArc_norm t hY.le
  have hb0 := norm_sub_norm_le (fibrePlugInnerArc t Y) (((2 / 9 : ℝ) : ℂ))
  have hb2 := norm_sub_norm_le (fibrePlugInnerArc t Y) (((-(12 / 35) : ℝ) : ℂ))
  have hc0 : ‖((2 / 9 : ℝ) : ℂ)‖ = 2 / 9 := by norm_num
  have hc2 : ‖((-(12 / 35) : ℝ) : ℂ)‖ = 12 / 35 := by norm_num
  rw [hn, hc0] at hb0
  rw [hn, hc2] at hb2
  refine ⟨hn.le, by linarith, by linarith, ?_⟩
  have hd : 0 < MoveSplitCappedProfile.tubeSlope * MoveSplitCappedProfile.stripWidth Y :=
    mul_pos (by norm_num [MoveSplitCappedProfile.tubeSlope]) (stripWidth_pos Y)
  rw [stripLevel_eq]
  change 0 < MoveSplitCappedCharts.sgnR t * ((-(1 / 4) * MoveSplitCappedProfile.stripBump Y -
    (-MoveSplitCappedCharts.sgnR t * √(4 - Y ^ 2))) / (MoveSplitCappedProfile.tubeSlope * MoveSplitCappedProfile.stripWidth Y))
  rw [← mul_div_assoc, div_pos_iff_of_pos_right hd]
  have he : MoveSplitCappedCharts.sgnR t * (-(1 / 4) * MoveSplitCappedProfile.stripBump Y - (-MoveSplitCappedCharts.sgnR t * √(4 - Y ^ 2))) =
      MoveSplitCappedCharts.sgnR t * (-(1 / 4) * MoveSplitCappedProfile.stripBump Y) + √(4 - Y ^ 2) := by
    linear_combination (√(4 - Y ^ 2)) * MoveSplitCappedCharts.sgnR_mul_self t
  rw [he]
  by_cases h1 : 1 ≤ |Y|
  · rw [stripBump_of_one_le h1, mul_zero, mul_zero, zero_add]
    apply Real.sqrt_pos.mpr
    nlinarith [sq_abs Y, abs_nonneg Y]
  · have h1' : |Y| < 1 := lt_of_not_ge h1
    have hs : 1 < √(4 - Y ^ 2) := by
      apply (Real.lt_sqrt (by norm_num)).mpr
      nlinarith [sq_abs Y, abs_nonneg Y]
    rcases MoveSplitCappedCharts.sgnR_eq t with ht | ht <;> rw [ht] <;>
      nlinarith [stripBump_le_one Y, stripBump_nonneg Y]

theorem fibrePlugInnerChartSide_height {t : Bool} {w : ℂ}
    (hw : w ∈ fibrePlugInnerChartSide t) : |w.im| < 2 := by
  have hle := (Complex.abs_im_le_norm w).trans hw.1
  by_contra h
  have he : |w.im| = 2 := le_antisymm hle (le_of_not_gt h)
  have hn := _root_.Complex.sq_norm w
  rw [Complex.normSq_apply] at hn
  have him : w.im ^ 2 = 4 := by nlinarith [sq_abs w.im]
  have hre : w.re = 0 := by nlinarith [norm_nonneg w, hw.1]
  have hs := hw.2.2.2
  rw [stripLevel_eq, stripBump_of_one_le (by rw [he]; norm_num), hre] at hs
  simp at hs

theorem fibrePlugInnerChartSide_far_segment {t : Bool} {w : ℂ}
    (hw : w ∈ fibrePlugInnerChartSide t) (hI : 1 / 2 < |w.im|) :
    segment ℝ w (fibrePlugInnerArc t w.im) ⊆ fibrePlugInnerChartSide t := by
  have hy := fibrePlugInnerArc_mem t (fibrePlugInnerChartSide_height hw)
  intro z hz
  have hN : ‖z‖ ≤ 2 := by
    have hconv := convex_closedBall (0 : ℂ) (2 : ℝ)
    exact mem_closedBall_zero_iff.mp (hconv.segment_subset
      (mem_closedBall_zero_iff.mpr hw.1) (mem_closedBall_zero_iff.mpr hy.1) hz)
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  have hIm : (a • w + b • fibrePlugInnerArc t w.im).im = w.im := by
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, fibrePlugInnerArc]
    rw [← add_mul, hab, one_mul]
  have hR := Complex.abs_im_le_norm
    (a • w + b • fibrePlugInnerArc t w.im - ((2 / 9 : ℝ) : ℂ))
  have hL := Complex.abs_im_le_norm
    (a • w + b • fibrePlugInnerArc t w.im - ((-(12 / 35) : ℝ) : ℂ))
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, hIm] at hR hL
  refine ⟨hN, by linarith, by linarith, ?_⟩
  rw [stripLevel_affine 1 (by rfl) hab]
  have he : MoveSplitCappedCharts.sgnR t * (a * stripLevel 1 w +
      b * stripLevel 1 (fibrePlugInnerArc t w.im)) =
      a * (MoveSplitCappedCharts.sgnR t * stripLevel 1 w) +
        b * (MoveSplitCappedCharts.sgnR t * stripLevel 1 (fibrePlugInnerArc t w.im)) := by ring
  rw [he]
  have hp := hw.2.2.2
  have hq := hy.2.2.2
  rcases eq_or_lt_of_le ha with hzero | hpos
  · rw [← hzero] at hab ⊢
    rw [zero_add] at hab
    rw [hab]
    linarith
  · nlinarith [mul_pos hpos hp, mul_nonneg hb hq.le]

theorem fibrePlugInnerChartSide_connected (t : Bool) :
    IsConnected (fibrePlugInnerChartSide t) := by
  let Γ := fibrePlugInnerArc t '' Ioo (-2 : ℝ) 2
  have hcont : Continuous (fibrePlugInnerArc t) := by
    have he : fibrePlugInnerArc t = fun Y : ℝ =>
        ((-MoveSplitCappedCharts.sgnR t * √(4 - Y ^ 2) : ℝ) : ℂ) + (Y : ℂ) * Complex.I := by
      funext Y
      apply Complex.ext <;> simp [fibrePlugInnerArc]
    rw [he]
    fun_prop
  have hΓc : IsPreconnected Γ := isPreconnected_Ioo.image _ hcont.continuousOn
  have hΓs : Γ ⊆ fibrePlugInnerChartSide t := by
    rintro z ⟨Y, hY, rfl⟩
    exact fibrePlugInnerArc_mem t (abs_lt.mpr hY)
  have ha : fibrePlugInnerArc t 0 ∈ Γ := ⟨0, by norm_num, rfl⟩
  have hAc : IsPreconnected
      ((fibrePlugInnerChartSide t ∩ {w : ℂ | |w.im| ≤ 1 / 2}) ∪ Γ) :=
    (fibrePlugInnerChartSide_central_connected t).isPreconnected.union
      (fibrePlugInnerArc t 0) ⟨hΓs ha, by simp [fibrePlugInnerArc]⟩ ha hΓc
  refine ⟨⟨fibrePlugInnerArc t 0, hΓs ha⟩,
    isPreconnected_of_forall (fibrePlugInnerArc t 0) ?_⟩
  intro w hw
  by_cases hI : |w.im| ≤ 1 / 2
  · exact ⟨(fibrePlugInnerChartSide t ∩ {w : ℂ | |w.im| ≤ 1 / 2}) ∪ Γ,
      union_subset inter_subset_left hΓs, Or.inr ha, Or.inl ⟨hw, hI⟩, hAc⟩
  · have hy : fibrePlugInnerArc t w.im ∈ Γ :=
      ⟨w.im, abs_lt.mp (fibrePlugInnerChartSide_height hw), rfl⟩
    refine ⟨Γ ∪ segment ℝ w (fibrePlugInnerArc t w.im),
      union_subset hΓs (fibrePlugInnerChartSide_far_segment hw (lt_of_not_ge hI)),
      Or.inl ha, Or.inr (left_mem_segment ℝ w (fibrePlugInnerArc t w.im)), ?_⟩
    exact hΓc.union (fibrePlugInnerArc t w.im) hy (right_mem_segment ℝ _ _)
      (convex_segment w (fibrePlugInnerArc t w.im)).isPreconnected

theorem fibrePlugInnerChartSide_ne_zero {t : Bool} {w : ℂ}
    (hw : w ∈ fibrePlugInnerChartSide t) : w ≠ 0 := by
  intro he
  have h := hw.2.1
  rw [he] at h
  norm_num at h

theorem fibrePlugPlanarSide_one_eq (t : Bool) :
    fibrePlugPlanarSide 1 t = MoveSplitCappedProfile.hostChart 1 '' fibrePlugInnerChartSide t := by
  ext z
  constructor
  · intro hz
    have hn : hostInv 1 z ≠ 0 := by
      have hp := ((mem_planarModel_three z).mp hz.1).2.1
      change (z - ((3 / 2 : ℝ) : ℂ))⁻¹ ≠ 0
      exact inv_ne_zero (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hp))
    refine ⟨hostInv 1 z, ?_, hostChart_hostInv 1 z⟩
    have hd := (fibrePlug_inner_chart_domain hn).mp
      (by rw [hostChart_hostInv]; exact hz.1)
    exact ⟨hd.1, hd.2.1, hd.2.2, hz.2⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(fibrePlug_inner_chart_domain (fibrePlugInnerChartSide_ne_zero hw)).mpr
      ⟨hw.1, hw.2.1, hw.2.2.1⟩, ?_⟩
    rw [hostInv_hostChart]
    exact hw.2.2.2

theorem fibrePlugPlanarSide_one_connected (t : Bool) :
    IsConnected (fibrePlugPlanarSide 1 t) := by
  have he : MoveSplitCappedProfile.hostChart 1 = fun w : ℂ => ((3 / 2 : ℝ) : ℂ) + w⁻¹ := by
    funext w
    simp [MoveSplitCappedProfile.hostChart, planarCenter]
  have hc : ContinuousOn (MoveSplitCappedProfile.hostChart 1) (fibrePlugInnerChartSide t) := by
    rw [he]
    exact continuousOn_const.add (continuousOn_id.inv₀
      fun w hw => fibrePlugInnerChartSide_ne_zero hw)
  rw [fibrePlugPlanarSide_one_eq]
  exact (fibrePlugInnerChartSide_connected t).image _ hc

theorem fibrePlug_strip_neg (w : ℂ) : stripLevel 2 (-w) = -stripLevel 1 w := by
  have hb : MoveSplitCappedProfile.stripBump (-w.im) = MoveSplitCappedProfile.stripBump w.im := by simp [MoveSplitCappedProfile.stripBump]
  have hW : MoveSplitCappedProfile.stripWidth (-w.im) = MoveSplitCappedProfile.stripWidth w.im := by simp [MoveSplitCappedProfile.stripWidth, hb]
  rw [stripLevel_eq, stripLevel_eq]
  simp only [MoveSplitCappedProfile.stripCenter, Complex.neg_re, Complex.neg_im, hb, hW]
  norm_num
  ring

theorem fibrePlug_hostInv_neg (z : ℂ) : hostInv 2 (-z) = -hostInv 1 z := by
  change (-z - ((-(3 / 2) : ℝ) : ℂ))⁻¹ = -(z - ((3 / 2 : ℝ) : ℂ))⁻¹
  rw [show -z - ((-(3 / 2) : ℝ) : ℂ) = -(z - ((3 / 2 : ℝ) : ℂ)) by push_cast; ring]
  exact inv_neg

theorem fibrePlugPlanarSide_two_eq (t : Bool) :
    fibrePlugPlanarSide 2 t = Neg.neg '' fibrePlugPlanarSide 1 (!t) := by
  have hs : MoveSplitCappedCharts.sgnR (!t) = -MoveSplitCappedCharts.sgnR t := by cases t <;> simp [MoveSplitCappedCharts.sgnR]
  have hf (z : ℂ) :
      MoveSplitCappedCharts.sgnR t * stripLevel 2 (hostInv 2 (-z)) =
        MoveSplitCappedCharts.sgnR (!t) * stripLevel 1 (hostInv 1 z) := by
    rw [fibrePlug_hostInv_neg, fibrePlug_strip_neg, hs]
    ring
  ext z
  constructor
  · intro hz
    refine ⟨-z, ⟨_root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation.cappingPants_neg_mem z hz.1, ?_⟩, neg_neg z⟩
    rw [← hf, neg_neg]
    exact hz.2
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation.cappingPants_neg_mem w hw.1, by rw [hf]; exact hw.2⟩

theorem fibrePlugPlanarSide_connected (l : Fin 3) (t : Bool) :
    IsConnected (fibrePlugPlanarSide l t) := by
  fin_cases l
  · exact fibrePlugPlanarSide_zero_connected t
  · exact fibrePlugPlanarSide_one_connected t
  · change IsConnected (fibrePlugPlanarSide 2 t)
    rw [fibrePlugPlanarSide_two_eq]
    exact (fibrePlugPlanarSide_one_connected (!t)).image Neg.neg continuous_neg.continuousOn

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

universe u

variable {W : CompactCarrier.{u}} (E : ElementaryPresentation W)
variable {j : Fin E.toTorus.pairing.count} {b : Bool} (h : E.IsSplitSeam j b)

theorem fibrePlugHostSide_connected (t : Bool) : IsConnected (E.fibrePlugHostSide h t) := by
  let A := GraphManifold.Decomposition.fibrePlugPlanarSide (E.fibrePlugFilledHostPort h) t
  let : ConnectedSpace A := isConnected_iff_connectedSpace.mp
    (GraphManifold.Decomposition.fibrePlugPlanarSide_connected (E.fibrePlugFilledHostPort h) t)
  let g : A × Circle → pantsPlanarBase.{u}.surface.Carrier × Circle := fun q =>
    (⟨ULift.up q.1.val, (mem_planarSet_iff.{u} (Or.inr rfl) (ULift.up q.1.val)).mpr
      q.1.property.1⟩, q.2)
  have hg : Continuous g := by
    exact ((contMDiff_planeLift_up.continuous.comp
      (continuous_subtype_val.comp continuous_fst)).subtype_mk
      fun q => (mem_planarSet_iff (Or.inr rfl) (ULift.up q.1.val)).mpr
        q.1.property.1).prodMk continuous_snd
  let f : A × Circle → W.Carrier := fun q =>
    E.toTorus.cutMap ((E.splitData h).ΘH (g q)).val
  have hf : Continuous f := E.toTorus.quotient_smooth.continuous.comp
    (continuous_subtype_val.comp ((E.splitData h).ΘH.continuous.comp hg))
  have he : range f = E.fibrePlugHostSide h t := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨g q, q.1.property.2, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      let z : A := ⟨q.1.val.down, ⟨(mem_planarSet_iff (Or.inr rfl) q.1.val).mp
        q.1.property, hq⟩⟩
      refine ⟨(z, q.2), ?_⟩
      have hgz : g (z, q.2) = q := by
        apply Prod.ext
        · exact Subtype.ext (ULift.ext rfl)
        · rfl
      change E.toTorus.cutMap ((E.splitData h).ΘH (g (z, q.2))).val = _
      rw [hgz]
  rw [← he]
  exact isConnected_range hf

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

end

section

open Set Function Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem fibrePlug_circleHalf_connected (t : Bool) :
    IsConnected {ν : Circle | 0 < MoveSplitCappedCharts.sgnR t * (-((ν : ℂ).re))} := by
  let A : Set ℂ := {z | 0 < MoveSplitCappedCharts.sgnR t * (-z.re)}
  have hA : Convex ℝ A := by
    cases t
    · have h := convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear (0 : ℝ)
      convert h using 1
      ext z
      simp [A, MoveSplitCappedCharts.sgnR]
    · have h := convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear (0 : ℝ)
      convert h using 1
      ext z
      simp [A, MoveSplitCappedCharts.sgnR]
  have hne : A.Nonempty := by
    refine ⟨((-MoveSplitCappedCharts.sgnR t : ℝ) : ℂ), ?_⟩
    change 0 < MoveSplitCappedCharts.sgnR t * (-(-MoveSplitCappedCharts.sgnR t))
    rw [neg_neg, MoveSplitCappedCharts.sgnR_mul_self]
    norm_num
  have hzero : ∀ z ∈ A, z ≠ 0 := by
    intro z hz he
    rw [he] at hz
    change 0 < MoveSplitCappedCharts.sgnR t * (-0) at hz
    simp at hz
  have hcont : ContinuousOn unitOf A := contMDiffOn_unitOf.continuousOn.mono hzero
  have he : unitOf '' A = {ν : Circle | 0 < MoveSplitCappedCharts.sgnR t * (-((ν : ℂ).re))} := by
    ext ν
    constructor
    · rintro ⟨z, hz, rfl⟩
      change 0 < MoveSplitCappedCharts.sgnR t * (-((unitOf z : ℂ).re))
      rw [coe_unitOf (hzero z hz)]
      have hr : (((‖z‖⁻¹ : ℝ) • z) : ℂ).re = ‖z‖⁻¹ * z.re := by
        simp [Complex.real_smul]
      rw [hr]
      have hm : MoveSplitCappedCharts.sgnR t * (-(‖z‖⁻¹ * z.re)) = ‖z‖⁻¹ * (MoveSplitCappedCharts.sgnR t * (-z.re)) := by ring
      rw [hm]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hzero z hz))) hz
    · intro hν
      refine ⟨(ν : ℂ), hν, ?_⟩
      apply Subtype.ext
      have hn : (ν : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; norm_num)
      rw [coe_unitOf hn, Circle.norm_coe, inv_one, one_smul]
  rw [← he]
  exact ⟨hne.image unitOf, hA.isPreconnected.image _ hcont⟩

theorem fibrePlug_strip_boundary_sign (l : Fin 3) (t : Bool) {R : ℝ}
    (hR : 2 ≤ R) (θ : Circle) :
    (0 < MoveSplitCappedCharts.sgnR t * stripLevel l (R • (θ : ℂ))) ↔
      0 < MoveSplitCappedCharts.sgnR t * (-((θ : ℂ).re)) := by
  let w : ℂ := R • (θ : ℂ)
  have hRp : 0 < R := by linarith
  have hre : w.re = R * (θ : ℂ).re := by simp [w, Complex.real_smul]
  have hn : ‖w‖ = R := by rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hRp.le]
  have hd : 0 < MoveSplitCappedProfile.tubeSlope * MoveSplitCappedProfile.stripWidth w.im :=
    mul_pos (by norm_num [MoveSplitCappedProfile.tubeSlope]) (stripWidth_pos w.im)
  change (0 < MoveSplitCappedCharts.sgnR t * stripLevel l w) ↔ _
  rw [stripLevel_eq, ← mul_div_assoc, div_pos_iff_of_pos_right hd]
  by_cases hY : 1 ≤ |w.im|
  · rw [stripBump_of_one_le hY, mul_zero, zero_sub]
    have he : MoveSplitCappedCharts.sgnR t * (-w.re) = R * (MoveSplitCappedCharts.sgnR t * (-((θ : ℂ).re))) := by rw [hre]; ring
    rw [he]
    exact mul_pos_iff_of_pos_left hRp
  · have hY' : |w.im| < 1 := lt_of_not_ge hY
    have hs := Complex.sq_norm w
    rw [hn, Complex.normSq_apply] at hs
    have hy2 : w.im ^ 2 < 1 := by nlinarith [sq_abs w.im, abs_nonneg w.im]
    have hx2 : 3 < w.re ^ 2 := by nlinarith
    have hx : 1 < |w.re| := by nlinarith [sq_abs w.re, abs_nonneg w.re]
    have hc : |MoveSplitCappedProfile.stripCenter l * MoveSplitCappedProfile.stripBump w.im| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_nonneg (stripBump_nonneg w.im)]
      nlinarith [abs_stripCenter_le l, stripBump_le_one w.im, stripBump_nonneg w.im,
        abs_nonneg (MoveSplitCappedProfile.stripCenter l)]
    have hc' := abs_le.mp hc
    rcases lt_abs.mp hx with hpos | hneg
    all_goals cases t <;> simp only [MoveSplitCappedCharts.sgnR, Bool.false_eq_true, ↓reduceIte]
    all_goals constructor <;> intro h <;> nlinarith

theorem fibrePlug_hostInv_boundary (l : Fin 3) (θ : Circle) :
    hostInv l (planarCircleMap 3 l θ) = MoveSplitCappedProfile.hostRadius l.val 0 • (θ : ℂ) := by
  fin_cases l
  · simp [hostInv, MoveSplitCappedProfile.hostRadius, planarCircleMap, planarCenter, planarRadius,
      Complex.real_smul]
  · simp only [hostInv, ↓reduceIte, planarCircleMap, planarCenter,
      planarRadius, MoveSplitCappedProfile.hostRadius]
    have he : (((1 / 2 : ℝ) : ℂ) * starRingEnd ℂ (θ : ℂ))⁻¹ = 2 * (θ : ℂ) := by
      rw [mul_inv_rev]
      have hc : (starRingEnd ℂ (θ : ℂ))⁻¹ = (θ : ℂ) := by
        rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_inv]
      rw [hc]
      norm_num [mul_comm]
    convert he using 1 <;> norm_num [Complex.real_smul]
  · simp only [hostInv, planarCircleMap, planarCenter, planarRadius, MoveSplitCappedProfile.hostRadius]
    norm_num
    have he : (((1 / 2 : ℝ) : ℂ) * starRingEnd ℂ (θ : ℂ))⁻¹ = 2 * (θ : ℂ) := by
      rw [mul_inv_rev]
      have hc : (starRingEnd ℂ (θ : ℂ))⁻¹ = (θ : ℂ) := by
        rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_inv]
      rw [hc]
      norm_num [mul_comm]
    convert he using 1; norm_num [Complex.real_smul]

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

universe u

variable {W : CompactCarrier.{u}} (E : ElementaryPresentation W)
variable {j : Fin E.toTorus.pairing.count} {b : Bool} (h : E.IsSplitSeam j b)
variable (hlin : E.IsLinearSeam j)

theorem fibrePlugSolidSide_connected (t : Bool) :
    IsConnected (E.fibrePlugSolidSide h hlin t) := by
  let A : Set Circle := {ν | 0 < MoveSplitCappedCharts.sgnR t * (-((ν : ℂ).re))}
  let : ConnectedSpace A := isConnected_iff_connectedSpace.mp
    (GraphManifold.Decomposition.fibrePlug_circleHalf_connected t)
  let g : (discPlanarBase.{u} 1).surface.Carrier × A →
      (discPlanarBase.{u} 1).surface.Carrier × Circle := fun q => (q.1, q.2.val)
  have hg : Continuous g := continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)
  let f : (discPlanarBase.{u} 1).surface.Carrier × A → W.Carrier := fun q =>
    E.toTorus.cutMap ((E.splitData h).ΘV (g q)).val
  have hf : Continuous f := E.toTorus.quotient_smooth.continuous.comp
    (continuous_subtype_val.comp ((E.splitData h).ΘV.continuous.comp hg))
  have he : range f = E.fibrePlugSolidSide h hlin t := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨g q, ?_, rfl⟩
      change 0 < MoveSplitCappedCharts.sgnR t *
        (-(((q.2.val ^ (E.boundedSplitCharts h hlin).e₀ : Circle) : ℂ).re))
      rw [AddCircle.pow_re_of_eq_one_or_neg_one _ (E.boundedSplitCharts h hlin).he₀]
      exact q.2.property
    · rintro ⟨q, hq, rfl⟩
      change 0 < MoveSplitCappedCharts.sgnR t *
        (-(((q.2 ^ (E.boundedSplitCharts h hlin).e₀ : Circle) : ℂ).re)) at hq
      rw [AddCircle.pow_re_of_eq_one_or_neg_one _ (E.boundedSplitCharts h hlin).he₀] at hq
      refine ⟨(q.1, (⟨q.2, hq⟩ : A)), ?_⟩
      rfl
  rw [← he]
  exact isConnected_range hf

theorem fibrePlug_product_boundary_pair (τ : Torus) :
    E.toTorus.cutMap ((E.splitData h).ΘV
      ((discPlanarBase.{u} 1).collar 0 (τ.1, halfZero), τ.2)).val =
      E.toTorus.cutMap ((E.splitData h).ΘH
        (pantsPlanarBase.{u}.collar (E.fibrePlugFilledHostPort h)
          ((E.crossMap j b τ).1, halfZero), (E.crossMap j b τ).2)).val := by
  have hpV : E.standardPort (E.seamPiece j b) h.1 0 =
      ⟨E.seamSide j b, E.sidePiece_seamSide j b⟩ := by
    let : Subsingleton (E.toTorus.OwnedSide (E.seamPiece j b)) :=
      Fintype.card_le_one_iff_subsingleton.mp (E.card_ownedSide_seamPiece h).le
    exact Subsingleton.elim _ _
  have hpH : E.standardPort (E.hostPiece j b) h.2.1 (E.fibrePlugFilledHostPort h) =
      ⟨E.seamSide j (!b), E.sidePiece_seamSide j (!b)⟩ := Equiv.apply_symm_apply _ _
  have hV := (E.splitData h).hV 0 (τ, halfZero)
    (zero_mem_halfCollarSource τ) (E.splitData h).hδ
  have hH := (E.splitData h).hH (E.fibrePlugFilledHostPort h)
    (E.crossMap j b τ, halfZero) (zero_mem_halfCollarSource _) (E.splitData h).hδ
  rw [← hV, ← hH, hpV, hpH,
    E.toTorus.pieceCollar_apply _ _ (zero_mem_halfCollarSource τ),
    E.toTorus.pieceCollar_apply _ _ (zero_mem_halfCollarSource (E.crossMap j b τ))]
  exact E.cutMap_sideCollar_cross j b τ

theorem fibrePlugSide_connected (t : Bool) :
    IsConnected (E.fibrePlugSide h hlin t) := by
  obtain ⟨ν, hν⟩ := (GraphManifold.Decomposition.fibrePlug_circleHalf_connected t).nonempty
  let qV := ((discPlanarBase.{u} 1).collar 0 ((1 : Circle), halfZero), ν)
  let qH := (pantsPlanarBase.{u}.collar (E.fibrePlugFilledHostPort h)
    ((E.crossMap j b (1, ν)).1, halfZero), (E.crossMap j b (1, ν)).2)
  have hV : E.toTorus.cutMap ((E.splitData h).ΘV qV).val ∈
      E.fibrePlugSolidSide h hlin t := by
    refine ⟨qV, ?_, rfl⟩
    change 0 < MoveSplitCappedCharts.sgnR t *
      (-(((ν ^ (E.boundedSplitCharts h hlin).e₀ : Circle) : ℂ).re))
    rw [AddCircle.pow_re_of_eq_one_or_neg_one _ (E.boundedSplitCharts h hlin).he₀]
    exact hν
  have hfirst : (E.crossMap j b (1, ν)).1 = ν ^ (E.boundedSplitCharts h hlin).e₀ := by
    rw [hlin.crossMap_apply]
    simp [linearTorusMap]
    rfl
  have hH : E.toTorus.cutMap ((E.splitData h).ΘH qH).val ∈
      E.fibrePlugHostSide h t := by
    refine ⟨qH, ?_, rfl⟩
    change 0 < MoveSplitCappedCharts.sgnR t * Seifert.stripLevel (E.fibrePlugFilledHostPort h)
      (Seifert.hostInv (E.fibrePlugFilledHostPort h)
        (pantsPlanarBase.{u}.collar (E.fibrePlugFilledHostPort h)
          ((E.crossMap j b (1, ν)).1, halfZero)).val.down)
    have hz : (pantsPlanarBase.{u}.collar (E.fibrePlugFilledHostPort h)
        ((E.crossMap j b (1, ν)).1, halfZero)).val.down =
          planarCircleMap 3 (E.fibrePlugFilledHostPort h) (E.crossMap j b (1, ν)).1 :=
      planarCollar_zero_val (Or.inr rfl) _ _
    rw [hz, GraphManifold.Decomposition.fibrePlug_hostInv_boundary]
    apply (GraphManifold.Decomposition.fibrePlug_strip_boundary_sign _ t
      (Seifert.two_le_hostRadius _) _).mpr
    rw [hfirst, AddCircle.pow_re_of_eq_one_or_neg_one _ (E.boundedSplitCharts h hlin).he₀]
    exact hν
  have he := E.fibrePlug_product_boundary_pair h (1, ν)
  change E.toTorus.cutMap ((E.splitData h).ΘV qV).val =
    E.toTorus.cutMap ((E.splitData h).ΘH qH).val at he
  exact IsConnected.union ⟨E.toTorus.cutMap ((E.splitData h).ΘV qV).val,
    he ▸ hH, hV⟩ (E.fibrePlugHostSide_connected h t) (E.fibrePlugSolidSide_connected h hlin t)

theorem fibrePlug_product_cross_of_cutMap_eq (hn : E.toTorus.pairing.count = 1)
    (q : (discPlanarBase.{u} 1).surface.Carrier × Circle)
    (r : pantsPlanarBase.{u}.surface.Carrier × Circle)
    (he : E.toTorus.cutMap ((E.splitData h).ΘV q).val =
      E.toTorus.cutMap ((E.splitData h).ΘH r).val) :
    ∃ τ : Torus, q = ((discPlanarBase.{u} 1).collar 0 (τ.1, halfZero), τ.2) ∧
      r = (pantsPlanarBase.{u}.collar (E.fibrePlugFilledHostPort h)
        ((E.crossMap j b τ).1, halfZero), (E.crossMap j b τ).2) := by
  have hx := ((E.splitData h).ΘV q).property
  have hy := ((E.splitData h).ΘH r).property
  have hi : ∀ a : Fin E.toTorus.pairing.count, a = j := by
    intro a
    apply Fin.ext
    have ha1 := a.isLt
    have hj1 := j.isLt
    omega
  have hb : ∃ τ : Torus, E.toTorus.sideCollar (E.seamSide j b) (τ, halfZero) =
      ((E.splitData h).ΘV q).val := by
    rcases E.toTorus.cutMap_eq_cases he with hxy | ⟨a, hleft | hright⟩
    · have hvh := E.toTorus.eq_of_mem_piece (hxy ▸ hx) hy
      exact (E.seamPiece_ne_hostPiece h hvh).elim
    · rw [hi a] at hleft
      cases b
      · exact (E.seamPiece_ne_hostPiece h
          (E.toTorus.eq_of_mem_piece hx (E.toTorus.left_owned j hleft.1))).elim
      · refine ⟨(E.toTorus.pairing.leftParam j).symm
          ⟨((E.splitData h).ΘV q).val, hleft.1⟩, ?_⟩
        change E.toTorus.pairing.leftCollar j
          ((E.toTorus.pairing.leftParam j).symm ⟨_, hleft.1⟩, halfZero) = _
        rw [E.toTorus.pairing.left_zero, Homeomorph.apply_symm_apply]
    · rw [hi a] at hright
      cases b
      · refine ⟨(E.toTorus.pairing.rightParam j).symm
          ⟨((E.splitData h).ΘV q).val, hright.1⟩, ?_⟩
        change E.toTorus.pairing.rightCollar j
          ((E.toTorus.pairing.rightParam j).symm ⟨_, hright.1⟩, halfZero) = _
        rw [E.toTorus.pairing.right_zero, Homeomorph.apply_symm_apply]
      · exact (E.seamPiece_ne_hostPiece h
          (E.toTorus.eq_of_mem_piece hx (E.toTorus.right_owned j hright.1))).elim
  obtain ⟨τ, hτ⟩ := hb
  have hpV : E.standardPort (E.seamPiece j b) h.1 0 =
      ⟨E.seamSide j b, E.sidePiece_seamSide j b⟩ := by
    let : Subsingleton (E.toTorus.OwnedSide (E.seamPiece j b)) :=
      Fintype.card_le_one_iff_subsingleton.mp (E.card_ownedSide_seamPiece h).le
    exact Subsingleton.elim _ _
  have hV := (E.splitData h).hV 0 (τ, halfZero)
    (zero_mem_halfCollarSource τ) (E.splitData h).hδ
  have hv : ((E.splitData h).ΘV
      ((discPlanarBase.{u} 1).collar 0 (τ.1, halfZero), τ.2)).val =
        ((E.splitData h).ΘV q).val := by
    rw [← hV, hpV, E.toTorus.pieceCollar_apply _ _ (zero_mem_halfCollarSource τ)]
    exact hτ
  have hq := (E.splitData h).ΘV.injective (Subtype.ext hv)
  have hp := E.fibrePlug_product_boundary_pair h τ
  rw [hq] at hp
  have hh := E.fibrePlug_host_cutMap_injective h hn
    ((E.splitData h).ΘH r).property
    ((E.splitData h).ΘH (pantsPlanarBase.{u}.collar (E.fibrePlugFilledHostPort h)
      ((E.crossMap j b τ).1, halfZero), (E.crossMap j b τ).2)).property (he.symm.trans hp)
  exact ⟨τ, hq.symm, (E.splitData h).ΘH.injective (Subtype.ext hh)⟩

theorem fibrePlug_product_sign_compatible (hn : E.toTorus.pairing.count = 1)
    (q : (discPlanarBase.{u} 1).surface.Carrier × Circle)
    (r : pantsPlanarBase.{u}.surface.Carrier × Circle)
    (he : E.toTorus.cutMap ((E.splitData h).ΘV q).val =
      E.toTorus.cutMap ((E.splitData h).ΘH r).val) (t : Bool) :
    (0 < MoveSplitCappedCharts.sgnR t * Seifert.stripLevel (E.fibrePlugFilledHostPort h)
      (Seifert.hostInv (E.fibrePlugFilledHostPort h) r.1.val.down)) ↔
      0 < MoveSplitCappedCharts.sgnR t * (-(((q.2 ^ (E.boundedSplitCharts h hlin).e₀ : Circle) : ℂ).re)) := by
  obtain ⟨τ, hq, hr⟩ := E.fibrePlug_product_cross_of_cutMap_eq h hn q r he
  rw [hq, hr]
  have hz : (pantsPlanarBase.{u}.collar (E.fibrePlugFilledHostPort h)
      ((E.crossMap j b τ).1, halfZero)).val.down =
        planarCircleMap 3 (E.fibrePlugFilledHostPort h) (E.crossMap j b τ).1 :=
    planarCollar_zero_val (Or.inr rfl) _ _
  have h0 := h.2.2
  rw [fillingDistance_eq_crossUnit, delta_smul_meridianSlope, Int.natAbs_eq_zero] at h0
  have hf : (E.crossMap j b τ).1 = τ.2 ^ (E.boundedSplitCharts h hlin).e₀ := by
    rw [hlin.crossMap_apply]
    simp [linearTorusMap, h0]
    rfl
  change (0 < MoveSplitCappedCharts.sgnR t * Seifert.stripLevel (E.fibrePlugFilledHostPort h)
    (Seifert.hostInv (E.fibrePlugFilledHostPort h)
      (pantsPlanarBase.{u}.collar (E.fibrePlugFilledHostPort h)
        ((E.crossMap j b τ).1, halfZero)).val.down)) ↔ _
  rw [hz, GraphManifold.Decomposition.fibrePlug_hostInv_boundary,
    GraphManifold.Decomposition.fibrePlug_strip_boundary_sign _ _ (Seifert.two_le_hostRadius _), hf]

include h in
theorem fibrePlug_solid_cutMap_injective (hn : E.toTorus.pairing.count = 1) :
    InjOn E.toTorus.cutMap (E.toTorus.components.piece (E.seamPiece j b)) := by
  have hne : E.toTorus.leftPiece j ≠ E.toTorus.rightPiece j := by
    have hne' := E.seamPiece_ne_hostPiece h
    cases b
    · exact fun he => hne' (by simpa [hostPiece, seamPiece] using he.symm)
    · exact fun he => hne' (by simpa [hostPiece, seamPiece] using he)
  exact DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.cutMap_injOn_piece
    E.toTorus hn hne (E.seamPiece j b)

theorem fibrePlugSolidSide_disjoint (hn : E.toTorus.pairing.count = 1) :
    Disjoint (E.fibrePlugSolidSide h hlin false) (E.fibrePlugSolidSide h hlin true) := by
  rw [disjoint_left]
  rintro x ⟨q, hq, rfl⟩ ⟨r, hr, he⟩
  have hp := E.fibrePlug_solid_cutMap_injective h hn
    ((E.splitData h).ΘV r).property ((E.splitData h).ΘV q).property he
  have hqr := (E.splitData h).ΘV.injective (Subtype.ext hp)
  rw [hqr] at hr
  change 0 < -1 * (-(((q.2 ^ (E.boundedSplitCharts h hlin).e₀ : Circle) : ℂ).re)) at hq
  change 0 < 1 * (-(((q.2 ^ (E.boundedSplitCharts h hlin).e₀ : Circle) : ℂ).re)) at hr
  linarith

theorem fibrePlugSide_disjoint (hn : E.toTorus.pairing.count = 1) :
    Disjoint (E.fibrePlugSide h hlin false) (E.fibrePlugSide h hlin true) := by
  rw [disjoint_left]
  intro x hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact disjoint_left.mp (E.fibrePlugHostSide_disjoint h hn) hx hy
  · rcases hx with ⟨r, hr, rfl⟩
    rcases hy with ⟨q, hq, he⟩
    have hp := (E.fibrePlug_product_sign_compatible h hlin hn q r he false).mp hr
    change 0 < -1 * (-(((q.2 ^ (E.boundedSplitCharts h hlin).e₀ : Circle) : ℂ).re)) at hp
    change 0 < 1 * (-(((q.2 ^ (E.boundedSplitCharts h hlin).e₀ : Circle) : ℂ).re)) at hq
    linarith
  · rcases hx with ⟨q, hq, rfl⟩
    rcases hy with ⟨r, hr, he⟩
    have hp := (E.fibrePlug_product_sign_compatible h hlin hn q r he.symm true).mp hr
    change 0 < 1 * (-(((q.2 ^ (E.boundedSplitCharts h hlin).e₀ : Circle) : ℂ).re)) at hp
    change 0 < -1 * (-(((q.2 ^ (E.boundedSplitCharts h hlin).e₀ : Circle) : ℂ).re)) at hq
    linarith
  · exact disjoint_left.mp (E.fibrePlugSolidSide_disjoint h hlin hn) hx hy

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

end

section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

def fibrePlugJunctionHeight : ℝ := Real.sqrt 3 / 2

theorem fibrePlugJunctionHeight_bounds :
    1 / 2 < fibrePlugJunctionHeight ∧ fibrePlugJunctionHeight < 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hn := Real.sqrt_nonneg (3 : ℝ)
  unfold fibrePlugJunctionHeight
  constructor <;> nlinarith

theorem fibrePlugJunctionHeight_sq : fibrePlugJunctionHeight ^ 2 = 3 / 4 := by
  unfold fibrePlugJunctionHeight
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem fibrePlugJunctionHeight_seam : MoveSplitCappedProfile.seamHeight fibrePlugJunctionHeight = 0 := by
  have he : MoveSplitCappedProfile.latRadius fibrePlugJunctionHeight = 1 / 2 := by
    unfold MoveSplitCappedProfile.latRadius
    rw [fibrePlugJunctionHeight_sq]
    norm_num
  rw [MoveSplitCappedProfile.seamHeight, he]
  norm_num

theorem fibrePlugJunctionHeight_band (l : ℕ) :
    MoveSplitCappedProfile.bandHeight l fibrePlugJunctionHeight = MoveSplitCappedProfile.hostRadius l 0 ∧
      MoveSplitCappedProfile.bandHeight l (-fibrePlugJunctionHeight) = -MoveSplitCappedProfile.hostRadius l 0 := by
  have hn : MoveSplitCappedProfile.seamHeight (-fibrePlugJunctionHeight) = 0 := by
    simpa [MoveSplitCappedProfile.seamHeight, MoveSplitCappedProfile.latRadius] using fibrePlugJunctionHeight_seam
  constructor
  · rw [bandHeight_of_ge l fibrePlugJunctionHeight_bounds.1.le,
      fibrePlugJunctionHeight_seam]
  · rw [bandHeight_of_le l (by linarith [fibrePlugJunctionHeight_bounds.1]), hn]

theorem fibrePlug_bandHeight_covers (l : ℕ) {Y : ℝ}
    (hY : |Y| ≤ MoveSplitCappedProfile.hostRadius l 0) :
    ∃ x ∈ Icc (-fibrePlugJunctionHeight) fibrePlugJunctionHeight, MoveSplitCappedProfile.bandHeight l x = Y := by
  have hb := fibrePlugJunctionHeight_bounds
  have hc : ContinuousOn (MoveSplitCappedProfile.bandHeight l) (Icc (-fibrePlugJunctionHeight)
      fibrePlugJunctionHeight) := by
    intro x hx
    have hx1 : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (hasDerivAt_bandHeight l hx1).continuousAt.continuousWithinAt
  have hm := intermediate_value_Icc (by linarith :
    -fibrePlugJunctionHeight ≤ fibrePlugJunctionHeight) hc
  rw [fibrePlugJunctionHeight_band l |>.1, fibrePlugJunctionHeight_band l |>.2] at hm
  obtain ⟨x, hx, he⟩ := hm (abs_le.mp hY)
  exact ⟨x, hx, he⟩

theorem fibrePlug_circle_zero_phase {e : ℤ} (he : e = 1 ∨ e = -1) (ν : Circle)
    (hν : (((ν ^ e : Circle) : ℂ).re) = 0) : ∃ s : Bool, MoveSplitCappedCharts.tubeFibre e s 0 = ν := by
  have hr : (ν : ℂ).re = 0 := (AddCircle.pow_re_of_eq_one_or_neg_one e he ν).symm.trans hν
  have hn := Circle.normSq_coe ν
  rw [Complex.normSq_apply, hr] at hn
  have hi : (ν : ℂ).im = 1 ∨ (ν : ℂ).im = -1 :=
    mul_self_eq_one_iff.mp (by nlinarith [hn])
  rcases he with rfl | rfl <;> rcases hi with hi | hi
  · refine ⟨true, ?_⟩
    apply Circle.ext
    apply Complex.ext <;> simp [MoveSplitCappedCharts.tubeFibre, MoveSplitCappedProfile.hostTheta, Circle.coe_exp, hr, hi]
  · refine ⟨false, ?_⟩
    apply Circle.ext
    apply Complex.ext <;> simp [MoveSplitCappedCharts.tubeFibre, MoveSplitCappedProfile.hostTheta, Circle.coe_exp, hr, hi]
  · refine ⟨false, ?_⟩
    apply Circle.ext
    apply Complex.ext <;> simp [MoveSplitCappedCharts.tubeFibre, MoveSplitCappedProfile.hostTheta, Circle.coe_exp, hr, hi]
  · refine ⟨true, ?_⟩
    apply Circle.ext
    apply Complex.ext <;> simp [MoveSplitCappedCharts.tubeFibre, MoveSplitCappedProfile.hostTheta, Circle.coe_exp, hr, hi]

theorem fibrePlug_band_zero_covers (e₀ e₁ d : ℤ) (he₁ : e₁ = 1 ∨ e₁ = -1)
    (l : Fin 3) (z : ℂ) (hz : z ∈ planarModel 3) (ν : Circle)
    (hzero : stripLevel l (hostInv l z) = 0) :
    ∃ p : SphereTwo, 0 ≤ MoveSplitCappedProfile.seamHeight (MoveSplitCappedCharts.heightOf p) ∧ MoveSplitCappedModel.bandModel e₀ e₁ d l (p, 0) = (z, ν) := by
  let w := hostInv l z
  have hn : |w.im| ≤ MoveSplitCappedProfile.hostRadius l.val 0 :=
    (Complex.abs_im_le_norm w).trans (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.norm_hostInv_le l hz)
  obtain ⟨x, hx, hY⟩ := fibrePlug_bandHeight_covers l.val hn
  have hb := fibrePlugJunctionHeight_bounds
  have hx1 : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let θ := (ν * (MoveSplitCappedModel.bandPhase e₀ d x 0)⁻¹) ^ e₁
  let p := MoveSplitCappedCharts.bandPoint (x, θ)
  have hp : MoveSplitCappedCharts.heightOf p = x := MoveSplitCappedCharts.heightOf_bandPoint hx1
  have hu : unitOf (MoveSplitCappedCharts.planeOf p) = θ := by
    rw [MoveSplitCappedCharts.planeOf_bandPoint hx1]
    exact unitOf_smul (latRadius_pos hx1) θ
  refine ⟨p, ?_, ?_⟩
  · have hsq : x ^ 2 ≤ 3 / 4 := by
      have hxa : |x| ≤ fibrePlugJunctionHeight := abs_le.mpr hx
      nlinarith [sq_abs x, fibrePlugJunctionHeight_sq, abs_nonneg x]
    have hr := latRadius_sq hx1.le
    have hr0 := latRadius_pos hx1
    rw [hp, MoveSplitCappedProfile.seamHeight]
    nlinarith
  · unfold MoveSplitCappedModel.bandModel MoveSplitCappedModel.bandBase
    rw [hp, hu, DifferentialGeometry.Analysis.circle_zpow_involution_of_sign he₁, inv_mul_cancel_right]
    apply Prod.ext
    swap
    · rfl
    have hscale : MoveSplitCappedProfile.angleScale 0 = 1 := by norm_num [MoveSplitCappedProfile.angleScale]
    rw [hscale, div_one, hY]
    rw [← hzero, strip_stripLevel, hostChart_hostInv]

theorem fibrePlug_cap_zero_covers {e : ℤ} (he : e = 1 ∨ e = -1)
    (z : ℂ) (hz : ‖z‖ ≤ 3) (ν : Circle) (hzero : (((ν ^ e : Circle) : ℂ).re) = 0) :
    ∃ p : SphereTwo, MoveSplitCappedProfile.seamHeight (MoveSplitCappedCharts.heightOf p) ≤ 0 ∧
      MoveSplitCappedModel.capModel e (SplitCharts.side (p, 0)) (p, 0) = (z, ν) := by
  obtain ⟨s, hs⟩ := fibrePlug_circle_zero_phase he ν hzero
  let w : ℂ := (1 / 6 : ℝ) • z
  have hn : ‖w‖ = ‖z‖ / 6 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
    ring
  have hw : ‖w‖ < 1 := by rw [hn]; linarith
  let p := MoveSplitCappedCharts.capPoint s w
  have hp : MoveSplitCappedCharts.planeOf p = w := MoveSplitCappedCharts.planeOf_capPoint s hw
  have hside : SplitCharts.side (p, 0) = s := by
    apply SplitCharts.side_eq_of_sgnR
    rw [MoveSplitCappedCharts.heightOf_capPoint s hw, ← mul_assoc, MoveSplitCappedCharts.sgnR_mul_self, one_mul]
    apply Real.sqrt_pos.mpr
    nlinarith [norm_nonneg w]
  refine ⟨p, ?_, ?_⟩
  · rw [MoveSplitCappedProfile.seamHeight, latRadius_heightOf, hp, hn]
    linarith
  · rw [MoveSplitCappedModel.capModel, hp, hside, hs]
    apply Prod.ext
    swap
    · rfl
    change (6 : ℝ) • ((1 / 6 : ℝ) • z) = z
    rw [smul_smul]
    norm_num

theorem fibrePlug_band_junction (e₀ e₁ d : ℤ) (he₀ : e₀ = 1 ∨ e₀ = -1)
    (l : Fin 3) (p : SphereTwo) (hp : MoveSplitCappedProfile.seamHeight (MoveSplitCappedCharts.heightOf p) = 0) :
    MoveSplitCappedModel.bandModel e₀ e₁ d l (p, 0) =
      (planarCircleMap 3 l (MoveSplitCappedCharts.tubeFibre e₀ (SplitCharts.side (p, 0)) 0 ^ e₀),
        unitOf (MoveSplitCappedCharts.planeOf p) ^ e₁ * MoveSplitCappedCharts.tubeFibre e₀ (SplitCharts.side (p, 0)) 0 ^ d) := by
  have hx := heightOf_ne_zero_of_seamHeight_lt (p := p) (by linarith)
  have hxp : MoveSplitCappedCharts.heightOf p ≠ 0 := by intro he; rw [he, abs_zero] at hx; linarith
  have hR : MoveSplitCappedProfile.angleScale 0 ≤ MoveSplitCappedProfile.hostRadius l.val 0 := by
    norm_num [MoveSplitCappedProfile.angleScale, MoveSplitCappedProfile.hostRadius]
    split_ifs <;> norm_num
  have hcircle (θ : Circle) :
      planarCollarFormula 3 l ((θ : ℂ), 0) = planarCircleMap 3 l θ := by
    simp [planarCollarFormula, planarCircleMap, planarTwist, Complex.real_smul]
  unfold MoveSplitCappedModel.bandModel MoveSplitCappedModel.bandBase
  rcases lt_or_gt_of_ne hxp with hn | hn
  · have hs : SplitCharts.side (p, 0) = false := by
      simp [SplitCharts.side, not_lt.mpr hn.le]
    have hhalf : MoveSplitCappedCharts.heightOf p ≤ -1 / 2 := by rw [abs_of_neg hn] at hx; linarith
    rw [hs, bandHeight_of_le l.val hhalf, hp, neg_div, strip_bot l hR,
      tubeFibre_zpow he₀, MoveSplitCappedModel.bandPhase, smoothSign_of_le hhalf]
    apply Prod.ext
    · have hc := hostChart_collar l (Circle.exp (-MoveSplitCappedProfile.hostTheta 0))
        (by norm_num : (-2 : ℝ) < 0)
      have hf := hc.trans (hcircle (Circle.exp (-MoveSplitCappedProfile.hostTheta 0)))
      simpa only [Circle.coe_exp, Bool.false_eq_true, ite_false, neg_one_mul] using hf
    · rw [tubeFibre_zpow_d]
      simp
  · have hs : SplitCharts.side (p, 0) = true := by simp [SplitCharts.side, hn]
    have hhalf : 1 / 2 ≤ MoveSplitCappedCharts.heightOf p := by rw [abs_of_pos hn] at hx; linarith
    rw [hs, bandHeight_of_ge l.val hhalf, hp, strip_top l hR,
      tubeFibre_zpow he₀, MoveSplitCappedModel.bandPhase, smoothSign_of_ge hhalf]
    apply Prod.ext
    · have hc := hostChart_collar l (Circle.exp (MoveSplitCappedProfile.hostTheta 0))
        (by norm_num : (-2 : ℝ) < 0)
      have hf := hc.trans (hcircle (Circle.exp (MoveSplitCappedProfile.hostTheta 0)))
      simpa only [Circle.coe_exp, ite_true, one_mul] using hf
    · rw [tubeFibre_zpow_d]
      simp

theorem fibrePlug_tube_junction {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (C : SplitCharts M)
    (p : SphereTwo) (hp : MoveSplitCappedProfile.seamHeight (MoveSplitCappedCharts.heightOf p) = 0) :
    C.tubeMap (p, 0) = C.seam
      ((unitOf (MoveSplitCappedCharts.planeOf p), MoveSplitCappedCharts.tubeFibre C.e₀ (SplitCharts.side (p, 0)) 0), 0) := by
  simp only [SplitCharts.tubeMap, MoveSplitCappedModel.seamModel, hp, lt_self_iff_false, ite_false]

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

variable {W : CompactCarrier.{u}} (E : ElementaryPresentation W)
variable {j : Fin E.toTorus.pairing.count} {b : Bool}
variable (h : E.IsSplitSeam j b) (hlin : E.IsLinearSeam j)

def fibrePlugHostZero : Set W.Carrier :=
  (fun q : pantsPlanarBase.{u}.surface.Carrier × Circle =>
    E.toTorus.cutMap ((E.splitData h).ΘH q).val) ''
      {q | Seifert.stripLevel (E.fibrePlugFilledHostPort h)
        (Seifert.hostInv (E.fibrePlugFilledHostPort h) q.1.val.down) = 0}

def fibrePlugSolidZero : Set W.Carrier :=
  (fun q : (discPlanarBase.{u} 1).surface.Carrier × Circle =>
    E.toTorus.cutMap ((E.splitData h).ΘV q).val) ''
      {q | (((q.2 ^ (E.boundedSplitCharts h hlin).e₀ : Circle) : ℂ).re) = 0}

theorem fibrePlug_solid_zero_seam (τ : Torus) :
    E.toTorus.seam j (E.seamCoord j b (τ, 0)) =
      E.toTorus.cutMap ((E.splitData h).ΘV
        ((discPlanarBase.{u} 1).collar 0 (τ.1, halfZero), τ.2)).val := by
  have hpV : E.standardPort (E.seamPiece j b) h.1 0 =
      ⟨E.seamSide j b, E.sidePiece_seamSide j b⟩ := by
    let : Subsingleton (E.toTorus.OwnedSide (E.seamPiece j b)) :=
      Fintype.card_le_one_iff_subsingleton.mp (E.card_ownedSide_seamPiece h).le
    exact Subsingleton.elim _ _
  have hV := (E.splitData h).hV 0 (τ, halfZero)
    (zero_mem_halfCollarSource τ) (E.splitData h).hδ
  rw [← hV, hpV, E.toTorus.pieceCollar_apply _ _ (zero_mem_halfCollarSource τ)]
  rw [seamCoord_apply, neg_zero]
  exact (E.cutMap_sideCollar_eq_seam j b τ 0 le_rfl zero_lt_one).symm

theorem fibrePlug_middle_cap_closed (p : SphereTwo)
    (hp : MoveSplitCappedProfile.seamHeight (MoveSplitCappedCharts.heightOf p) ≤ 0) :
    E.boundedSplitTubeMap h hlin (p, 0) =
      E.toTorus.pieceChart (E.seamPiece j b) (discPlanarBase 1)
        (E.splitData h).ΘV clampDisc
          (MoveSplitCappedModel.capModel (E.boundedSplitCharts h hlin).e₀
            (Seifert.SplitCharts.side (p, 0)) (p, 0)) := by
  rcases lt_or_eq_of_le hp with hneg | hz
  · exact (E.fibrePlug_middle_cap h hlin p hneg).1
  · let τ : Torus := (unitOf (MoveSplitCappedCharts.planeOf p),
      MoveSplitCappedCharts.tubeFibre (E.boundedSplitCharts h hlin).e₀
        (Seifert.SplitCharts.side (p, 0)) 0)
    have ht := GraphManifold.Decomposition.fibrePlug_tube_junction (E.boundedSplitCharts h hlin) p hz
    have hτ : |(τ, (0 : ℝ)).2| < 1 := by norm_num
    have hv := E.boundedSplitCharts_seam_val h hlin (τ, 0) hτ
    have he : E.boundedSplitTubeMap h hlin (p, 0) =
        E.toTorus.cutMap ((E.splitData h).ΘV
          ((discPlanarBase.{u} 1).collar 0 (τ.1, halfZero), τ.2)).val :=
      (congrArg (boundedSplitInteriorVal W) ht).trans
        (hv.trans (E.fibrePlug_solid_zero_seam h τ))
    rw [he]
    change E.toTorus.cutMap ((E.splitData h).ΘV
      ((discPlanarBase.{u} 1).collar 0 (τ.1, halfZero), τ.2)).val =
        E.toTorus.cutMap ((E.splitData h).ΘV
          (clampDisc ((6 : ℝ) • MoveSplitCappedCharts.planeOf p), τ.2)).val
    congr 3
    apply Prod.ext
    · have hd := discCollar_eq.{u} (θ := unitOf (MoveSplitCappedCharts.planeOf p)) le_rfl zero_lt_one
      change (discPlanarBase.{u} 1).collar 0 (unitOf (MoveSplitCappedCharts.planeOf p), halfZero) = _
      change (discPlanarBase.{u} 1).collar 0 (unitOf (MoveSplitCappedCharts.planeOf p), halfZero) =
        clampDisc ((3 - 3 * (0 : ℝ) / 2 : ℝ) • (unitOf (MoveSplitCappedCharts.planeOf p) : ℂ)) at hd
      apply hd.trans
      apply congrArg clampDisc
      have hn : ‖MoveSplitCappedCharts.planeOf p‖ = 1 / 2 := by
        rw [MoveSplitCappedProfile.seamHeight, Seifert.latRadius_heightOf] at hz
        linarith
      rw [show (3 - 3 * (0 : ℝ) / 2 : ℝ) = 3 by norm_num]
      calc
        (3 : ℝ) • (unitOf (MoveSplitCappedCharts.planeOf p) : ℂ) =
            (6 : ℝ) • (‖MoveSplitCappedCharts.planeOf p‖ •
              (unitOf (MoveSplitCappedCharts.planeOf p) : ℂ)) := by rw [hn, smul_smul]; norm_num
        _ = (6 : ℝ) • MoveSplitCappedCharts.planeOf p :=
          congrArg (fun w : ℂ => (6 : ℝ) • w) (norm_smul_unitOf _)
    · rfl

theorem fibrePlug_band_cross_junction (p : SphereTwo)
    (hp : MoveSplitCappedProfile.seamHeight (MoveSplitCappedCharts.heightOf p) = 0) :
    MoveSplitCappedModel.bandModel (E.boundedSplitCharts h hlin).e₀
      (E.boundedSplitCharts h hlin).e₁ (E.boundedSplitCharts h hlin).d
      (E.boundedSplitCharts h hlin).host (p, 0) =
        (planarCircleMap 3 (E.fibrePlugFilledHostPort h)
          (E.crossMap j b (unitOf (MoveSplitCappedCharts.planeOf p),
            MoveSplitCappedCharts.tubeFibre (E.boundedSplitCharts h hlin).e₀
              (Seifert.SplitCharts.side (p, 0)) 0)).1,
          (E.crossMap j b (unitOf (MoveSplitCappedCharts.planeOf p),
            MoveSplitCappedCharts.tubeFibre (E.boundedSplitCharts h hlin).e₀
              (Seifert.SplitCharts.side (p, 0)) 0)).2) := by
  have h0 := h.2.2
  rw [fillingDistance_eq_crossUnit, DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.delta_smul_meridianSlope, Int.natAbs_eq_zero] at h0
  rw [GraphManifold.Decomposition.fibrePlug_band_junction _ _ _ (E.boundedSplitCharts h hlin).he₀ _ _ hp,
    hlin.crossMap_apply]
  simp only [linearTorusMap, h0, zpow_zero, one_mul]
  rfl

theorem fibrePlug_middle_band_closed (p : SphereTwo)
    (hp : 0 ≤ MoveSplitCappedProfile.seamHeight (MoveSplitCappedCharts.heightOf p)) :
    E.boundedSplitTubeMap h hlin (p, 0) =
      E.toTorus.pieceChart (E.hostPiece j b) pantsPlanarBase
        (E.splitData h).ΘH clampPants
          (MoveSplitCappedModel.bandModel (E.boundedSplitCharts h hlin).e₀
            (E.boundedSplitCharts h hlin).e₁ (E.boundedSplitCharts h hlin).d
            (E.boundedSplitCharts h hlin).host (p, 0)) := by
  rcases eq_or_lt_of_le hp with hz | hpos
  · let τ : Torus := (unitOf (MoveSplitCappedCharts.planeOf p),
      MoveSplitCappedCharts.tubeFibre (E.boundedSplitCharts h hlin).e₀
        (Seifert.SplitCharts.side (p, 0)) 0)
    have ht := GraphManifold.Decomposition.fibrePlug_tube_junction (E.boundedSplitCharts h hlin) p hz.symm
    have hτ : |(τ, (0 : ℝ)).2| < 1 := by norm_num
    have hv := E.boundedSplitCharts_seam_val h hlin (τ, 0) hτ
    have hm := E.fibrePlug_band_cross_junction h hlin p hz.symm
    have hcl (θ : Circle) :
        clampPants.{u} (planarCircleMap 3 (E.fibrePlugFilledHostPort h) θ) =
          pantsPlanarBase.collar (E.fibrePlugFilledHostPort h) (θ, halfZero) := by
      apply Subtype.ext
      apply ULift.ext
      have hc := clampPants_val.{u}
        (planarCircleMap_mem_planarModel le_rfl (E.fibrePlugFilledHostPort h) θ)
      exact (congrArg ULift.down hc).trans
        (planarCollar_zero_val.{u} (Or.inr rfl) _ _).symm
    have he := (congrArg (boundedSplitInteriorVal W) ht).trans
      (hv.trans ((E.fibrePlug_solid_zero_seam h τ).trans
        (E.fibrePlug_product_boundary_pair h τ)))
    rw [hm]
    change E.boundedSplitTubeMap h hlin (p, 0) =
      E.toTorus.cutMap ((E.splitData h).ΘH
        (clampPants (planarCircleMap 3 (E.fibrePlugFilledHostPort h)
          (E.crossMap j b τ).1), (E.crossMap j b τ).2)).val
    rw [hcl]
    exact he
  · exact (E.fibrePlug_middle_band h hlin p hpos).1

theorem fibrePlug_middle_zero_image :
    range (fun z : SphereTwo => E.boundedSplitTubeMap h hlin (z, 0)) =
      E.fibrePlugHostZero h ∪ E.fibrePlugSolidZero h hlin := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    by_cases hp : MoveSplitCappedProfile.seamHeight (MoveSplitCappedCharts.heightOf p) ≤ 0
    · right
      let q := MoveSplitCappedModel.capModel (E.boundedSplitCharts h hlin).e₀
        (Seifert.SplitCharts.side (p, 0)) (p, 0)
      refine ⟨(clampDisc q.1, q.2), ?_, (E.fibrePlug_middle_cap_closed h hlin p hp).symm⟩
      change (((MoveSplitCappedCharts.tubeFibre (E.boundedSplitCharts h hlin).e₀
        (Seifert.SplitCharts.side (p, 0)) 0 ^
          (E.boundedSplitCharts h hlin).e₀ : Circle) : ℂ).re) = 0
      rw [AddCircle.pow_re_of_eq_one_or_neg_one _ (E.boundedSplitCharts h hlin).he₀]
      exact GraphManifold.Decomposition.fibrePlug_cap_fibre_zero _ (E.boundedSplitCharts h hlin).he₀ _
    · left
      have hp' : 0 < MoveSplitCappedProfile.seamHeight (MoveSplitCappedCharts.heightOf p) := lt_of_not_ge hp
      let q := MoveSplitCappedModel.bandModel (E.boundedSplitCharts h hlin).e₀
        (E.boundedSplitCharts h hlin).e₁ (E.boundedSplitCharts h hlin).d
        (E.boundedSplitCharts h hlin).host (p, 0)
      have hq : q.1 ∈ planarModel 3 := Seifert.pantsInterior_subset
        (Seifert.hostChart_strip_mem (E.boundedSplitCharts h hlin).host
          (Seifert.abs_heightOf_lt_of_seamHeight_pos hp') hp'
            (by norm_num : |(0 : ℝ)| < 3)).1
      refine ⟨(clampPants q.1, q.2), ?_, (E.fibrePlug_middle_band h hlin p hp').1.symm⟩
      change Seifert.stripLevel (E.fibrePlugFilledHostPort h)
        (Seifert.hostInv (E.fibrePlugFilledHostPort h) (clampPants q.1).val.down) = 0
      rw [clampPants_val hq]
      exact (E.fibrePlug_middle_band h hlin p hp').2
  · rintro (hx | hx)
    · obtain ⟨q, hq, rfl⟩ := hx
      have hbase : q.1.val.down ∈ planarModel 3 :=
        (mem_planarSet_iff (Or.inr rfl) _).mp q.1.property
      obtain ⟨p, hp, he⟩ := GraphManifold.Decomposition.fibrePlug_band_zero_covers
        (E.boundedSplitCharts h hlin).e₀ (E.boundedSplitCharts h hlin).e₁
        (E.boundedSplitCharts h hlin).d (E.boundedSplitCharts h hlin).he₁
        (E.fibrePlugFilledHostPort h) q.1.val.down hbase q.2 hq
      refine ⟨p, ?_⟩
      change E.boundedSplitTubeMap h hlin (p, 0) =
        E.toTorus.cutMap ((E.splitData h).ΘH q).val
      change MoveSplitCappedModel.bandModel (E.boundedSplitCharts h hlin).e₀
        (E.boundedSplitCharts h hlin).e₁ (E.boundedSplitCharts h hlin).d
        (E.boundedSplitCharts h hlin).host (p, 0) = (q.1.val.down, q.2) at he
      rw [E.fibrePlug_middle_band_closed h hlin p hp, he]
      change E.toTorus.cutMap ((E.splitData h).ΘH
        (clampPants q.1.val.down, q.2)).val = E.toTorus.cutMap ((E.splitData h).ΘH q).val
      have hcl : clampPants.{u} q.1.val.down = q.1 := by
        apply Subtype.ext
        exact clampPants_val hbase
      rw [hcl]
    · obtain ⟨q, hq, rfl⟩ := hx
      have hbase : ‖q.1.val.down‖ ≤ 3 := (mem_discSet_iff _).mp q.1.property
      obtain ⟨p, hp, he⟩ := GraphManifold.Decomposition.fibrePlug_cap_zero_covers
        (E.boundedSplitCharts h hlin).he₀ q.1.val.down hbase q.2 hq
      refine ⟨p, ?_⟩
      change E.boundedSplitTubeMap h hlin (p, 0) =
        E.toTorus.cutMap ((E.splitData h).ΘV q).val
      rw [E.fibrePlug_middle_cap_closed h hlin p hp, he]
      change E.toTorus.cutMap ((E.splitData h).ΘV
        (clampDisc q.1.val.down, q.2)).val = E.toTorus.cutMap ((E.splitData h).ΘV q).val
      have hcl : clampDisc.{u} q.1.val.down = q.1 := by
        apply Subtype.ext
        exact clampDisc_val hbase
      rw [hcl]

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

end

section

open Set Function Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem fibrePlug_tube_phase_sign {e : ℤ} (he : e = 1 ∨ e = -1)
    (side t : Bool) (s : ℝ) (hs : 0 < MoveSplitCappedCharts.sgnR t * s) :
    0 < MoveSplitCappedCharts.sgnR t * (-(((MoveSplitCappedCharts.tubeFibre e side s ^ e : Circle) : ℂ).re)) := by
  rw [tubeFibre_zpow he]
  cases side <;> simp only [Bool.false_eq_true, ite_false, ite_true, neg_one_mul, one_mul,
    Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  all_goals rw [cos_hostTheta, neg_div, neg_neg, ← mul_div_assoc]
  all_goals have hm : MoveSplitCappedCharts.sgnR t * (MoveSplitCappedProfile.tubeSlope * s) = MoveSplitCappedProfile.tubeSlope * (MoveSplitCappedCharts.sgnR t * s) := by ring
  all_goals rw [hm]
  all_goals exact div_pos (mul_pos (by norm_num [MoveSplitCappedProfile.tubeSlope]) hs) (angleScale_pos s)

theorem fibrePlug_tube_junction_general {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (C : SplitCharts M)
    (p : SphereTwo) (s : ℝ) (hp : MoveSplitCappedProfile.seamHeight (MoveSplitCappedCharts.heightOf p) = 0) :
    C.tubeMap (p, s) = C.seam
      ((unitOf (MoveSplitCappedCharts.planeOf p), MoveSplitCappedCharts.tubeFibre C.e₀ (SplitCharts.side (p, s)) s), 0) := by
  simp only [SplitCharts.tubeMap, MoveSplitCappedModel.seamModel, hp, lt_self_iff_false, ite_false]

theorem fibrePlug_tube_cap {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (C : SplitCharts M)
    (p : SphereTwo) (s : ℝ) (hp : MoveSplitCappedProfile.seamHeight (MoveSplitCappedCharts.heightOf p) < 0) :
    C.tubeMap (p, s) = C.solid (MoveSplitCappedModel.capModel C.e₀ (SplitCharts.side (p, s)) (p, s)) := by
  simp only [SplitCharts.tubeMap, hp, ite_true]

theorem fibrePlug_tube_band {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (C : SplitCharts M)
    (p : SphereTwo) (s : ℝ) (hp : 0 < MoveSplitCappedProfile.seamHeight (MoveSplitCappedCharts.heightOf p)) :
    C.tubeMap (p, s) = C.hostMap (MoveSplitCappedModel.bandModel C.e₀ C.e₁ C.d C.host (p, s)) := by
  simp only [SplitCharts.tubeMap, not_lt_of_ge hp.le, hp, ite_false, ite_true]

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

variable {W : CompactCarrier.{u}} (E : ElementaryPresentation W)
variable {j : Fin E.toTorus.pairing.count} {b : Bool}
variable (h : E.IsSplitSeam j b) (hlin : E.IsLinearSeam j)
variable (hn : E.toTorus.pairing.count = 1)

include hn in
theorem fibrePlug_host_side_iff (q : pantsPlanarBase.{u}.surface.Carrier × Circle) (t : Bool) :
    E.toTorus.cutMap ((E.splitData h).ΘH q).val ∈ E.fibrePlugSide h hlin t ↔
      0 < MoveSplitCappedCharts.sgnR t * Seifert.stripLevel (E.fibrePlugFilledHostPort h)
        (Seifert.hostInv (E.fibrePlugFilledHostPort h) q.1.val.down) := by
  constructor
  · rintro (hx | hx)
    · obtain ⟨r, hr, he⟩ := hx
      have hi := E.fibrePlug_host_cutMap_injective h hn
        ((E.splitData h).ΘH r).property ((E.splitData h).ΘH q).property he
      have hq := (E.splitData h).ΘH.injective (Subtype.ext hi)
      rwa [hq] at hr
    · obtain ⟨r, hr, he⟩ := hx
      exact (E.fibrePlug_product_sign_compatible h hlin hn r q he t).mpr hr
  · intro hq
    exact Or.inl ⟨q, hq, rfl⟩

include hn in
theorem fibrePlug_solid_side_iff (q : (discPlanarBase.{u} 1).surface.Carrier × Circle)
    (t : Bool) :
    E.toTorus.cutMap ((E.splitData h).ΘV q).val ∈ E.fibrePlugSide h hlin t ↔
      0 < MoveSplitCappedCharts.sgnR t * (-(((q.2 ^ (E.boundedSplitCharts h hlin).e₀ : Circle) : ℂ).re)) := by
  constructor
  · rintro (hx | hx)
    · obtain ⟨r, hr, he⟩ := hx
      exact (E.fibrePlug_product_sign_compatible h hlin hn q r he.symm t).mp hr
    · obtain ⟨r, hr, he⟩ := hx
      have hi := E.fibrePlug_solid_cutMap_injective h hn
        ((E.splitData h).ΘV r).property ((E.splitData h).ΘV q).property he
      have hq := (E.splitData h).ΘV.injective (Subtype.ext hi)
      rwa [hq] at hr
  · intro hq
    exact Or.inr ⟨q, hq, rfl⟩

def fibrePlugCutSide (t : Bool) : Set E.toTorus.cutCarrier.Carrier :=
  (fun q : pantsPlanarBase.{u}.surface.Carrier × Circle => ((E.splitData h).ΘH q).val) ''
    {q | 0 < MoveSplitCappedCharts.sgnR t * Seifert.stripLevel (E.fibrePlugFilledHostPort h)
      (Seifert.hostInv (E.fibrePlugFilledHostPort h) q.1.val.down)} ∪
  (fun q : (discPlanarBase.{u} 1).surface.Carrier × Circle => ((E.splitData h).ΘV q).val) ''
    {q | 0 < MoveSplitCappedCharts.sgnR t * (-(((q.2 ^ (E.boundedSplitCharts h hlin).e₀ : Circle) : ℂ).re))}

theorem fibrePlugCutSide_isOpen (t : Bool) : IsOpen (E.fibrePlugCutSide h hlin t) := by
  apply IsOpen.union
  · have hc : Continuous (fun q : pantsPlanarBase.{u}.surface.Carrier × Circle =>
        q.1.val.down) := continuous_uliftDown.comp (continuous_subtype_val.comp continuous_fst)
    have hi : Continuous (fun q : pantsPlanarBase.{u}.surface.Carrier × Circle =>
        Seifert.hostInv (E.fibrePlugFilledHostPort h) q.1.val.down) := by
      by_cases hl : (E.fibrePlugFilledHostPort h).val = 0
      · simpa only [Seifert.hostInv, hl, ite_true] using hc
      · simp only [Seifert.hostInv, hl, ite_false]
        refine (hc.sub continuous_const).inv₀ ?_
        intro q
        have hr := ((mem_planarSet_iff (Or.inr rfl) _).mp q.1.property).2
          (E.fibrePlugFilledHostPort h) hl
        exact norm_ne_zero_iff.mp (by linarith :
          ‖q.1.val.down - (planarCenter 3 (E.fibrePlugFilledHostPort h) : ℂ)‖ ≠ 0)
    have hs : IsOpen {q : pantsPlanarBase.{u}.surface.Carrier × Circle |
        0 < MoveSplitCappedCharts.sgnR t * Seifert.stripLevel (E.fibrePlugFilledHostPort h)
          (Seifert.hostInv (E.fibrePlugFilledHostPort h) q.1.val.down)} :=
      isOpen_lt continuous_const (continuous_const.mul
        ((Seifert.contDiff_stripLevel (E.fibrePlugFilledHostPort h)).continuous.comp hi))
    have hm := (E.toTorus.components.piece (E.hostPiece j b)).isOpen.isOpenMap_subtype_val _
      ((E.splitData h).ΘH.toHomeomorph.isOpenMap _ hs)
    simpa only [image_image, Function.comp_def, Diffeomorph.coe_toHomeomorph] using hm
  · have hc : Continuous (fun q : (discPlanarBase.{u} 1).surface.Carrier × Circle =>
        (q.2 : ℂ).re) := by fun_prop
    have hs : IsOpen {q : (discPlanarBase.{u} 1).surface.Carrier × Circle |
        0 < MoveSplitCappedCharts.sgnR t * (-(q.2 : ℂ).re)} :=
      isOpen_lt continuous_const (continuous_const.mul hc.neg)
    have he : {q : (discPlanarBase.{u} 1).surface.Carrier × Circle |
        0 < MoveSplitCappedCharts.sgnR t * (-(((q.2 ^ (E.boundedSplitCharts h hlin).e₀ : Circle) : ℂ).re))} =
          {q | 0 < MoveSplitCappedCharts.sgnR t * (-(q.2 : ℂ).re)} := by
      ext q
      change (0 < MoveSplitCappedCharts.sgnR t *
        (-(((q.2 ^ (E.boundedSplitCharts h hlin).e₀ : Circle) : ℂ).re))) ↔ _
      rw [AddCircle.pow_re_of_eq_one_or_neg_one _ (E.boundedSplitCharts h hlin).he₀]
      rfl
    rw [he]
    have hm := (E.toTorus.components.piece (E.seamPiece j b)).isOpen.isOpenMap_subtype_val _
      ((E.splitData h).ΘV.toHomeomorph.isOpenMap _ hs)
    simpa only [image_image, Function.comp_def, Diffeomorph.coe_toHomeomorph] using hm

include hn in
theorem fibrePlug_side_preimage (hc : E.toTorus.components.count = 2) (t : Bool) :
    E.toTorus.cutMap ⁻¹' E.fibrePlugSide h hlin t = E.fibrePlugCutSide h hlin t := by
  ext x
  constructor
  · intro hx
    rcases E.fibrePlug_cut_cover h hc x with hv | hh
    · let q := (E.splitData h).ΘV.symm ⟨x, hv⟩
      have he : ((E.splitData h).ΘV q).val = x :=
        congrArg Subtype.val ((E.splitData h).ΘV.apply_symm_apply ⟨x, hv⟩)
      right
      refine ⟨q, ?_, he⟩
      apply (E.fibrePlug_solid_side_iff h hlin hn q t).mp
      rwa [he]
    · let q := (E.splitData h).ΘH.symm ⟨x, hh⟩
      have he : ((E.splitData h).ΘH q).val = x :=
        congrArg Subtype.val ((E.splitData h).ΘH.apply_symm_apply ⟨x, hh⟩)
      left
      refine ⟨q, ?_, he⟩
      apply (E.fibrePlug_host_side_iff h hlin hn q t).mp
      rwa [he]
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact (E.fibrePlug_host_side_iff h hlin hn q t).mpr hq
    · exact (E.fibrePlug_solid_side_iff h hlin hn q t).mpr hq

include hn in
theorem fibrePlugSide_isOpen (hc : E.toTorus.components.count = 2) (t : Bool) :
    IsOpen (E.fibrePlugSide h hlin t) := by
  have hq : IsQuotientMap E.toTorus.cutMap :=
    E.toTorus.reconstruction.isQuotientMap.comp isQuotientMap_quotient_mk'
  apply hq.isCoinducing.isOpen_preimage.mp
  rw [E.fibrePlug_side_preimage h hlin hn hc t]
  exact E.fibrePlugCutSide_isOpen h hlin t

include hn in
theorem fibrePlug_zero_side_disjoint (t : Bool) :
    Disjoint (E.fibrePlugHostZero h ∪ E.fibrePlugSolidZero h hlin)
      (E.fibrePlugSide h hlin t) := by
  rw [disjoint_left]
  intro x hx hy
  rcases hx with hx | hx
  · obtain ⟨q, hq, rfl⟩ := hx
    have hp := (E.fibrePlug_host_side_iff h hlin hn q t).mp hy
    change Seifert.stripLevel (E.fibrePlugFilledHostPort h)
      (Seifert.hostInv (E.fibrePlugFilledHostPort h) q.1.val.down) = 0 at hq
    rw [hq, mul_zero] at hp
    exact lt_irrefl 0 hp
  · obtain ⟨q, hq, rfl⟩ := hx
    have hp := (E.fibrePlug_solid_side_iff h hlin hn q t).mp hy
    change (((q.2 ^ (E.boundedSplitCharts h hlin).e₀ : Circle) : ℂ).re) = 0 at hq
    rw [hq, neg_zero, mul_zero] at hp
    exact lt_irrefl 0 hp

include hn in
theorem fibrePlug_sphere_complement (hc : E.toTorus.components.count = 2) :
    (range (fun z : SphereTwo => E.boundedSplitTubeMap h hlin (z, 0)))ᶜ =
      E.fibrePlugSide h hlin false ∪ E.fibrePlugSide h hlin true := by
  rw [E.fibrePlug_middle_zero_image h hlin]
  ext x
  constructor
  · intro hx
    rcases E.fibrePlug_product_cover h hc x with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [← hq]
      have hz : (((q.2 ^ (E.boundedSplitCharts h hlin).e₀ : Circle) : ℂ).re) ≠ 0 := by
        intro hz
        exact hx (Or.inr ⟨q, hz, hq⟩)
      rcases lt_or_gt_of_ne hz with hm | hp
      · right
        apply (E.fibrePlug_solid_side_iff h hlin hn q true).mpr
        change 0 < 1 * (-(((q.2 ^ (E.boundedSplitCharts h hlin).e₀ : Circle) : ℂ).re))
        linarith
      · left
        apply (E.fibrePlug_solid_side_iff h hlin hn q false).mpr
        change 0 < -1 * (-(((q.2 ^ (E.boundedSplitCharts h hlin).e₀ : Circle) : ℂ).re))
        linarith
    · rw [← hq]
      have hz : Seifert.stripLevel (E.fibrePlugFilledHostPort h)
          (Seifert.hostInv (E.fibrePlugFilledHostPort h) q.1.val.down) ≠ 0 := by
        intro hz
        exact hx (Or.inl ⟨q, hz, hq⟩)
      rcases lt_or_gt_of_ne hz with hm | hp
      · left
        apply (E.fibrePlug_host_side_iff h hlin hn q false).mpr
        change 0 < -1 * Seifert.stripLevel (E.fibrePlugFilledHostPort h)
          (Seifert.hostInv (E.fibrePlugFilledHostPort h) q.1.val.down)
        linarith
      · right
        apply (E.fibrePlug_host_side_iff h hlin hn q true).mpr
        change 0 < 1 * Seifert.stripLevel (E.fibrePlugFilledHostPort h)
          (Seifert.hostInv (E.fibrePlugFilledHostPort h) q.1.val.down)
        linarith
  · rintro (hx | hx) hy
    · exact disjoint_left.mp (E.fibrePlug_zero_side_disjoint h hlin hn false) hy hx
    · exact disjoint_left.mp (E.fibrePlug_zero_side_disjoint h hlin hn true) hy hx

theorem fibrePlug_cap_tube_closed (p : SphereTwo) (s : ℝ)
    (hp : MoveSplitCappedProfile.seamHeight (MoveSplitCappedCharts.heightOf p) ≤ 0) :
    E.boundedSplitTubeMap h hlin (p, s) =
      E.toTorus.pieceChart (E.seamPiece j b) (discPlanarBase 1)
        (E.splitData h).ΘV clampDisc
          (MoveSplitCappedModel.capModel (E.boundedSplitCharts h hlin).e₀
            (Seifert.SplitCharts.side (p, s)) (p, s)) := by
  rcases lt_or_eq_of_le hp with hneg | hz
  · have hn : ‖(MoveSplitCappedModel.capModel (E.boundedSplitCharts h hlin).e₀
        (Seifert.SplitCharts.side (p, s)) (p, s)).1‖ < 3 := by
      change ‖(6 : ℝ) • MoveSplitCappedCharts.planeOf p‖ < 3
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
      have hp' := (Seifert.seamHeight_neg_iff p).mp hneg
      linarith
    have ht := GraphManifold.Decomposition.fibrePlug_tube_cap (E.boundedSplitCharts h hlin) p s hneg
    exact (congrArg (boundedSplitInteriorVal W) ht).trans
      (E.boundedSplitCharts_solid_val h hlin _ hn)
  · let τ : Torus := (unitOf (MoveSplitCappedCharts.planeOf p),
      MoveSplitCappedCharts.tubeFibre (E.boundedSplitCharts h hlin).e₀
        (Seifert.SplitCharts.side (p, s)) s)
    have ht := GraphManifold.Decomposition.fibrePlug_tube_junction_general
      (E.boundedSplitCharts h hlin) p s hz
    have hτ : |(τ, (0 : ℝ)).2| < 1 := by norm_num
    have hv := E.boundedSplitCharts_seam_val h hlin (τ, 0) hτ
    have he : E.boundedSplitTubeMap h hlin (p, s) =
        E.toTorus.cutMap ((E.splitData h).ΘV
          ((discPlanarBase.{u} 1).collar 0 (τ.1, halfZero), τ.2)).val :=
      (congrArg (boundedSplitInteriorVal W) ht).trans
        (hv.trans (E.fibrePlug_solid_zero_seam h τ))
    rw [he]
    change E.toTorus.cutMap ((E.splitData h).ΘV
      ((discPlanarBase.{u} 1).collar 0 (τ.1, halfZero), τ.2)).val =
        E.toTorus.cutMap ((E.splitData h).ΘV
          (clampDisc ((6 : ℝ) • MoveSplitCappedCharts.planeOf p), τ.2)).val
    congr 3
    apply Prod.ext
    · have hd := discCollar_eq.{u} (θ := unitOf (MoveSplitCappedCharts.planeOf p)) le_rfl zero_lt_one
      change (discPlanarBase.{u} 1).collar 0 (unitOf (MoveSplitCappedCharts.planeOf p), halfZero) =
        clampDisc ((3 - 3 * (0 : ℝ) / 2 : ℝ) • (unitOf (MoveSplitCappedCharts.planeOf p) : ℂ)) at hd
      apply hd.trans
      apply congrArg clampDisc
      have hn : ‖MoveSplitCappedCharts.planeOf p‖ = 1 / 2 := by
        rw [MoveSplitCappedProfile.seamHeight, Seifert.latRadius_heightOf] at hz
        linarith
      rw [show (3 - 3 * (0 : ℝ) / 2 : ℝ) = 3 by norm_num]
      calc
        (3 : ℝ) • (unitOf (MoveSplitCappedCharts.planeOf p) : ℂ) =
            (6 : ℝ) • (‖MoveSplitCappedCharts.planeOf p‖ •
              (unitOf (MoveSplitCappedCharts.planeOf p) : ℂ)) := by rw [hn, smul_smul]; norm_num
        _ = (6 : ℝ) • MoveSplitCappedCharts.planeOf p :=
          congrArg (fun w : ℂ => (6 : ℝ) • w) (norm_smul_unitOf _)
    · rfl

theorem fibrePlug_tube_side (t : Bool) (p : SphereTwo) (s : ℝ)
    (hs : |s| < 3) (ht : 0 < MoveSplitCappedCharts.sgnR t * s) :
    E.boundedSplitTubeMap h hlin (p, s) ∈ E.fibrePlugSide h hlin t := by
  by_cases hp : MoveSplitCappedProfile.seamHeight (MoveSplitCappedCharts.heightOf p) ≤ 0
  · right
    let q := MoveSplitCappedModel.capModel (E.boundedSplitCharts h hlin).e₀
      (Seifert.SplitCharts.side (p, s)) (p, s)
    refine ⟨(clampDisc q.1, q.2), ?_, (E.fibrePlug_cap_tube_closed h hlin p s hp).symm⟩
    exact GraphManifold.Decomposition.fibrePlug_tube_phase_sign (E.boundedSplitCharts h hlin).he₀ _ t s ht
  · left
    have hp' : 0 < MoveSplitCappedProfile.seamHeight (MoveSplitCappedCharts.heightOf p) := lt_of_not_ge hp
    let q := MoveSplitCappedModel.bandModel (E.boundedSplitCharts h hlin).e₀
      (E.boundedSplitCharts h hlin).e₁ (E.boundedSplitCharts h hlin).d
      (E.boundedSplitCharts h hlin).host (p, s)
    have hq : q.1 ∈ MoveSplitCappedProfile.pantsInterior :=
      (Seifert.hostChart_strip_mem (E.boundedSplitCharts h hlin).host
        (Seifert.abs_heightOf_lt_of_seamHeight_pos hp') hp' hs).1
    have he : E.boundedSplitTubeMap h hlin (p, s) =
        E.toTorus.pieceChart (E.hostPiece j b) pantsPlanarBase
          (E.splitData h).ΘH clampPants q := by
      have ht := GraphManifold.Decomposition.fibrePlug_tube_band (E.boundedSplitCharts h hlin) p s hp'
      exact (congrArg (boundedSplitInteriorVal W) ht).trans
        (E.boundedSplitCharts_host_val h hlin q hq)
    refine ⟨(clampPants q.1, q.2), ?_, he.symm⟩
    change 0 < MoveSplitCappedCharts.sgnR t * Seifert.stripLevel (E.fibrePlugFilledHostPort h)
      (Seifert.hostInv (E.fibrePlugFilledHostPort h) (clampPants q.1).val.down)
    rw [clampPants_val (Seifert.pantsInterior_subset hq)]
    change 0 < MoveSplitCappedCharts.sgnR t * Seifert.stripLevel (E.fibrePlugFilledHostPort h)
      (Seifert.hostInv (E.fibrePlugFilledHostPort h)
        (MoveSplitCappedModel.bandBase (E.fibrePlugFilledHostPort h) (MoveSplitCappedCharts.heightOf p, s)))
    rw [GraphManifold.Decomposition.fibrePlug_band_level]
    exact ht

def fibrePlugSphereComponentsEquiv (hc : E.toTorus.components.count = 2) :
    ConnectedComponents ↥((range (fun z : SphereTwo =>
      E.boundedSplitTubeMap h hlin (z, 0)))ᶜ) ≃ Bool :=
  twoOpenSidesComponentsEquiv (E.fibrePlugSide h hlin)
    (range (fun z : SphereTwo => E.boundedSplitTubeMap h hlin (z, 0)))
    (E.fibrePlugSide_connected h hlin) (E.fibrePlugSide_disjoint h hlin hn)
    (E.fibrePlugSide_isOpen h hlin hn hc) (E.fibrePlug_sphere_complement h hlin hn hc)

include hn in
theorem fibrePlugSphereComponentsEquiv_mk_eq_iff (hc : E.toTorus.components.count = 2)
    (x : ↥((range (fun z : SphereTwo => E.boundedSplitTubeMap h hlin (z, 0)))ᶜ)) (t : Bool) :
    E.fibrePlugSphereComponentsEquiv h hlin hn hc (ConnectedComponents.mk x) = t ↔
      x.val ∈ E.fibrePlugSide h hlin t :=
  twoOpenSidesComponentsEquiv_mk_eq_iff (E.fibrePlugSide h hlin)
    (range (fun z : SphereTwo => E.boundedSplitTubeMap h hlin (z, 0)))
    (E.fibrePlugSide_connected h hlin) (E.fibrePlugSide_disjoint h hlin hn)
    (E.fibrePlugSide_isOpen h hlin hn hc) (E.fibrePlug_sphere_complement h hlin hn hc) x t

include hn in
theorem fibrePlug_sphere_connectedComponentIn (hc : E.toTorus.components.count = 2)
    (t : Bool) (x : W.Carrier) (hx : x ∈ E.fibrePlugSide h hlin t) :
    connectedComponentIn (range (fun z : SphereTwo =>
      E.boundedSplitTubeMap h hlin (z, 0)))ᶜ x = E.fibrePlugSide h hlin t :=
  twoOpenSides_connectedComponentIn (E.fibrePlugSide h hlin)
    (range (fun z : SphereTwo => E.boundedSplitTubeMap h hlin (z, 0)))
    (E.fibrePlugSide_connected h hlin) (E.fibrePlugSide_disjoint h hlin hn)
    (E.fibrePlugSide_isOpen h hlin hn hc) (E.fibrePlug_sphere_complement h hlin hn hc) t x hx

include hn in
theorem fibrePlug_sphere_components_card (hc : E.toTorus.components.count = 2) :
    Nat.card (ConnectedComponents ↥((range (fun z : SphereTwo =>
      E.boundedSplitTubeMap h hlin (z, 0)))ᶜ)) = 2 :=
  twoOpenSides_components_card (E.fibrePlugSide h hlin)
    (range (fun z : SphereTwo => E.boundedSplitTubeMap h hlin (z, 0)))
    (E.fibrePlugSide_connected h hlin) (E.fibrePlugSide_disjoint h hlin hn)
    (E.fibrePlugSide_isOpen h hlin hn hc) (E.fibrePlug_sphere_complement h hlin hn hc)

include hn in
theorem fibrePlug_external_connectedComponent (hc : E.toTorus.components.count = 2)
    (t : Bool) (τ : Torus) :
    connectedComponentIn (range (fun z : SphereTwo =>
      E.boundedSplitTubeMap h hlin (z, 0)))ᶜ
        (E.toTorus.external.collar (E.fibrePlugSideExternalEquiv h hc hn t) (τ, halfZero)) =
          E.fibrePlugSide h hlin t :=
  E.fibrePlug_sphere_connectedComponentIn h hlin hn hc t _
    (E.fibrePlug_external_mem_side h hc hn hlin t τ)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_separating_fibrePlug :
    ∃ (W : CompactCarrier.{u}) (E : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation W)
      (j : Fin E.toTorus.pairing.count), W.kind = .withBoundary ∧
      E.toTorus.externalCount = 2 ∧
      ∃ (hc : E.toTorus.components.count = 2) (hn : E.toTorus.pairing.count = 1)
        (h : E.IsSplitSeam j true) (hlin : E.IsLinearSeam j),
      ∃ d : PartialDiffeomorph sphereSignedCollarModel W.model
        (ClosureSphere.{u} × ℝ) W.Carrier ∞,
        d.source = sphereSignedCollarSource ∧ d.target ⊆ W.interior ∧
        (∀ z s, d (z, s) = E.boundedSplitTubeMap h hlin (z.down, s)) ∧
        ∃ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ 1 ∧
          (∀ r, Disjoint d.target
            (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.shrinkHalfCollar hρ (E.toTorus.external.collar r)).target) ∧
          Nat.card (ConnectedComponents ↥((range (fun z : ClosureSphere.{u} => d (z, 0)))ᶜ)) = 2 ∧
          ∀ t τ, connectedComponentIn (range (fun z : ClosureSphere.{u} => d (z, 0)))ᶜ
            (E.toTorus.external.collar (E.fibrePlugSideExternalEquiv h hc hn t) (τ, halfZero)) =
              E.fibrePlugSide h hlin t := by
  obtain ⟨W, E, j, hW, hc, hn, he, h, hlin⟩ := exists_fibrePlug.{u}
  obtain ⟨d, hd, hdi, hformula, ρ, hρ, hρ1, hav⟩ :=
    E.exists_boundedSplitSignedTube j true h hlin
  have hz : range (fun z : ClosureSphere.{u} => d (z, 0)) =
      range (fun z : SphereTwo => E.boundedSplitTubeMap h hlin (z, 0)) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z.down, (hformula z 0).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨ULift.up z, hformula (ULift.up z) 0⟩
  refine ⟨W, E, j, hW, he, hc, hn, h, hlin, d, hd, hdi, hformula,
    ρ, hρ, hρ1, hav, ?_, ?_⟩
  · rw [hz]
    exact E.fibrePlug_sphere_components_card h hlin hn hc
  · intro t τ
    rw [hz]
    exact E.fibrePlug_external_connectedComponent h hlin hn hc t τ

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

end

section

open Set Function Topology TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.MixedBoundaryCertificate
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

variable {W : CompactCarrier.{u}} (E : ElementaryPresentation W)
  {j : Fin E.toTorus.pairing.count} {b : Bool} (h : E.IsSplitSeam j b)
  (hlin : E.IsLinearSeam j) (hc : E.toTorus.components.count = 2)
  (hn : E.toTorus.pairing.count = 1)
  (d : PartialDiffeomorph sphereSignedCollarModel W.model
    (ClosureSphere.{u} × ℝ) W.Carrier ∞) (hs : d.source = sphereSignedCollarSource)
  (heq : ∀ z s, d (z, s) = E.boundedSplitTubeMap h hlin (z.down, s))

def fibrePlugCutSides (a : Bool) : Set W.Carrier := E.fibrePlugSide h hlin (!a)

include heq in
private theorem fibrePlugCut_zero_image : sphereCutAmbientZero (boundedPlugCutCollars d) =
    range (fun z : SphereTwo => E.boundedSplitTubeMap h hlin (z, 0)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, z, hz⟩ := mem_iUnion.mp hx
    refine ⟨z.down, ?_⟩
    exact (heq z 0).symm.trans hz
  · rintro ⟨z, rfl⟩
    exact mem_iUnion.mpr ⟨0, ULift.up z, heq (ULift.up z) 0⟩

include hn hc heq in
theorem fibrePlugCut_cover : (sphereCutAmbientZero (boundedPlugCutCollars d))ᶜ =
    fibrePlugCutSides E h hlin false ∪ fibrePlugCutSides E h hlin true := by
  rw [E.fibrePlugCut_zero_image h hlin d heq,
    E.fibrePlug_sphere_complement h hlin hn hc]
  exact union_comm _ _

include heq in
theorem fibrePlugCut_germ :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ ∀ a z s, 0 < s → s < η →
      boundedPlugCutCollars d 0 (z, sphereCutSign a s) ∈ fibrePlugCutSides E h hlin a := by
  refine ⟨1 / 4, by norm_num, le_rfl, ?_⟩
  intro a z s hs0 hs1
  change d (z, sphereCutSign a s) ∈ E.fibrePlugSide h hlin (!a)
  rw [heq]
  apply E.fibrePlug_tube_side h hlin (!a) z.down (sphereCutSign a s)
  · cases a <;> simp only [sphereCutSign, Bool.false_eq_true, ite_false, ite_true, abs_neg]
    all_goals rw [abs_of_pos hs0]; linarith
  · cases a <;> simp [sphereCutSign, MoveSplitCappedCharts.sgnR, hs0]

def fibrePlugCutComponents : (boundedPlugCutCarrier d hs).Components :=
  sphereCutComponents (boundedPlugCutCollars d) (boundedPlugCutCollars_source d hs)
    (Subsingleton.pairwise) (fibrePlugCutSides E h hlin)
    (fun a => E.fibrePlugSide_connected h hlin (!a))
    (fun a => E.fibrePlugSide_isOpen h hlin hn hc (!a))
    (E.fibrePlugSide_disjoint h hlin hn).symm
    (E.fibrePlugCut_cover h hlin hc hn d heq) (E.fibrePlugCut_germ h hlin d heq)

theorem fibrePlugCutComponents_count :
    (E.fibrePlugCutComponents h hlin hc hn d hs heq).count = 2 := rfl

set_option backward.isDefEq.respectTransparency false in
theorem fibrePlugCutComponents_piece (i : Fin 2) :
    ((E.fibrePlugCutComponents h hlin hc hn d hs heq).piece i :
      Set (boundedPlugCutCarrier d hs).Carrier) =
        sphereCutFold (boundedPlugCutCollars d) ⁻¹'
          E.fibrePlugSide h hlin (!sphereCutBoundarySide i) ∪
            range (sphereCutZero (boundedPlugCutCollars d) 0 (sphereCutBoundarySide i)) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem fibrePlugCutComponents_zero_mem (i : Fin 2) (a : Bool) (z : ClosureSphere.{u}) :
    sphereCutZero (boundedPlugCutCollars d) 0 a z ∈
      (E.fibrePlugCutComponents h hlin hc hn d hs heq).piece i ↔ a = sphereCutBoundarySide i :=
  sphereCutComponents_zero_mem (boundedPlugCutCollars d) (boundedPlugCutCollars_source d hs)
    (Subsingleton.pairwise) (fibrePlugCutSides E h hlin)
    (fun a => E.fibrePlugSide_connected h hlin (!a))
    (fun a => E.fibrePlugSide_isOpen h hlin hn hc (!a))
    (E.fibrePlugSide_disjoint h hlin hn).symm
    (E.fibrePlugCut_cover h hlin hc hn d heq) (E.fibrePlugCut_germ h hlin d heq) i a z

set_option backward.isDefEq.respectTransparency false in
theorem fibrePlugCutComponents_fullSphere_owned (i : Fin 2) :
    (sphereCutFullCollar (boundedPlugCutCollars d) (boundedPlugCutCollars_source d hs)
      (Subsingleton.pairwise) 0 (sphereCutBoundarySide i)).target ⊆
        (E.fibrePlugCutComponents h hlin hc hn d hs heq).piece i :=
  sphereCutComponents_fullCollar_owned (boundedPlugCutCollars d)
    (boundedPlugCutCollars_source d hs) (Subsingleton.pairwise)
    (fibrePlugCutSides E h hlin) (fun a => E.fibrePlugSide_connected h hlin (!a))
    (fun a => E.fibrePlugSide_isOpen h hlin hn hc (!a))
    (E.fibrePlugSide_disjoint h hlin hn).symm
    (E.fibrePlugCut_cover h hlin hc hn d heq) (E.fibrePlugCut_germ h hlin d heq) i

def fibrePlugCutSideEquiv : Fin 2 ≃ Bool where
  toFun i := !sphereCutBoundarySide i
  invFun t := if t then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv t := by cases t <;> rfl

def fibrePlugCutPortEquiv : Fin 2 ≃ Fin E.toTorus.externalCount :=
  fibrePlugCutSideEquiv.trans (E.fibrePlugSideExternalEquiv h hc hn)

theorem fibrePlugCutPortEquiv_apply (i : Fin 2) :
    E.fibrePlugCutPortEquiv h hc hn i =
      E.fibrePlugSideExternalEquiv h hc hn (!sphereCutBoundarySide i) := rfl

variable {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
  (hI : d.target ⊆ W.interior)
  (hav : ∀ r, Disjoint ((E.toTorus.external.shrink hρ hρ1).collar r).target d.target)

abbrev fibrePlugCutBoundary : MixedBoundaryCertificate (boundedPlugCutCarrier d hs) :=
  boundedPlugCutBoundary d hs hI (E.toTorus.external.shrink hρ hρ1)
    (E.toTorus.external_exhausted.trans
      (E.toTorus.external.shrink_image hρ hρ1).symm) hav

set_option backward.isDefEq.respectTransparency false in
theorem fibrePlugCutComponents_fullTorus_owned (i : Fin 2) :
    ((E.fibrePlugCutBoundary d hs hρ hρ1 hI hav).tori.collar
      (E.fibrePlugCutPortEquiv h hc hn i)).target ⊆
        (E.fibrePlugCutComponents h hlin hc hn d hs heq).piece i := by
  apply sphereCutComponents_retained_full_owned (boundedPlugCutCollars d)
    (boundedPlugCutCollars_source d hs) (Subsingleton.pairwise)
    (fibrePlugCutSides E h hlin) (fun a => E.fibrePlugSide_connected h hlin (!a))
    (fun a => E.fibrePlugSide_isOpen h hlin hn hc (!a))
    (E.fibrePlugSide_disjoint h hlin hn).symm
    (E.fibrePlugCut_cover h hlin hc hn d heq) (E.fibrePlugCut_germ h hlin d heq)
    (E.toTorus.external.shrink hρ hρ1) (fun r => Function.const (Fin 1) (hav r))
    (E.fibrePlugCutPortEquiv h hc hn i) i
  intro t
  rw [Geometrization.GraphPresentation.BoundaryTori.shrink_torusMap]
  exact E.fibrePlug_external_mem_side h hc hn hlin (!sphereCutBoundarySide i) t

set_option backward.isDefEq.respectTransparency false in
theorem fibrePlugCutComponents_torus_owned (i : Fin 2) (t : Torus) :
    (E.fibrePlugCutBoundary d hs hρ hρ1 hI hav).tori.torusMap
      (E.fibrePlugCutPortEquiv h hc hn i) t ∈
        (E.fibrePlugCutComponents h hlin hc hn d hs heq).piece i :=
  E.fibrePlugCutComponents_fullTorus_owned h hlin hc hn d hs heq hρ hρ1 hI hav i
    (((E.fibrePlugCutBoundary d hs hρ hρ1 hI hav).tori.collar _).map_source
      (((E.fibrePlugCutBoundary d hs hρ hρ1 hI hav).tori.source_eq _).symm.subset
        (zero_mem_halfCollarSource t)))

set_option backward.isDefEq.respectTransparency false in
theorem fibrePlugCutComponents_torus_mem_iff (r : Fin E.toTorus.externalCount) (i : Fin 2)
    (t : Torus) :
    (E.fibrePlugCutBoundary d hs hρ hρ1 hI hav).tori.torusMap r t ∈
      (E.fibrePlugCutComponents h hlin hc hn d hs heq).piece i ↔
        r = E.fibrePlugCutPortEquiv h hc hn i := by
  let P := E.fibrePlugCutPortEquiv h hc hn
  let D := E.fibrePlugCutComponents h hlin hc hn d hs heq
  constructor
  · intro hmem
    have hk := E.fibrePlugCutComponents_torus_owned h hlin hc hn d hs heq
      hρ hρ1 hI hav (P.symm r) t
    rw [P.apply_symm_apply] at hk
    have he : P.symm r = i := by
      by_contra hne
      exact disjoint_left.mp (D.disjoint hne) hk hmem
    exact (P.apply_symm_apply r).symm.trans (congrArg P he)
  · rintro rfl
    exact E.fibrePlugCutComponents_torus_owned h hlin hc hn d hs heq hρ hρ1 hI hav i t

set_option backward.isDefEq.respectTransparency false in
theorem fibrePlugCutComponents_torus_range_iff (r : Fin E.toTorus.externalCount) (i : Fin 2) :
    range ((E.fibrePlugCutBoundary d hs hρ hρ1 hI hav).tori.torusMap r) ⊆
      (E.fibrePlugCutComponents h hlin hc hn d hs heq).piece i ↔
        r = E.fibrePlugCutPortEquiv h hc hn i := by
  constructor
  · intro hmem
    exact (E.fibrePlugCutComponents_torus_mem_iff h hlin hc hn d hs heq hρ hρ1 hI hav
      r i (1, 1)).mp (hmem (mem_range_self (1, 1)))
  · intro hr
    rintro x ⟨t, rfl⟩
    exact (E.fibrePlugCutComponents_torus_mem_iff h hlin hc hn d hs heq hρ hρ1 hI hav
      r i t).mpr hr

set_option backward.isDefEq.respectTransparency false in
theorem fibrePlugCutComponents_one_port (i : Fin 2) :
    Nat.card {r : Fin E.toTorus.externalCount |
      range ((E.fibrePlugCutBoundary d hs hρ hρ1 hI hav).tori.torusMap r) ⊆
        (E.fibrePlugCutComponents h hlin hc hn d hs heq).piece i} = 1 := by
  classical
  have he : {r : Fin E.toTorus.externalCount |
      range ((E.fibrePlugCutBoundary d hs hρ hρ1 hI hav).tori.torusMap r) ⊆
        (E.fibrePlugCutComponents h hlin hc hn d hs heq).piece i} =
      {r | r = E.fibrePlugCutPortEquiv h hc hn i} := by
    ext r
    exact E.fibrePlugCutComponents_torus_range_iff h hlin hc hn d hs heq hρ hρ1 hI hav r i
  rw [he]
  let : Unique {r : Fin E.toTorus.externalCount | r = E.fibrePlugCutPortEquiv h hc hn i} :=
    { default := ⟨E.fibrePlugCutPortEquiv h hc hn i, rfl⟩
      uniq r := Subtype.ext r.property }
  exact Nat.card_unique

def fibrePlugCapComponents :
    (E.fibrePlugCutBoundary d hs hρ hρ1 hI hav).sphereCapCarrier.Components :=
  (E.fibrePlugCutBoundary d hs hρ hρ1 hI hav).sphereCapComponents
    (E.fibrePlugCutComponents h hlin hc hn d hs heq)

theorem fibrePlugCapComponents_count :
    (E.fibrePlugCapComponents h hlin hc hn d hs heq hρ hρ1 hI hav).count = 2 := rfl

set_option backward.isDefEq.respectTransparency false in
theorem fibrePlugCapComponents_core_mem (i : Fin 2) (x : (boundedPlugCutCarrier d hs).Carrier) :
    (E.fibrePlugCutBoundary d hs hρ hρ1 hI hav).sphereCapCore x ∈
      (E.fibrePlugCapComponents h hlin hc hn d hs heq hρ hρ1 hI hav).piece i ↔
        x ∈ (E.fibrePlugCutComponents h hlin hc hn d hs heq).piece i :=
  (E.fibrePlugCutBoundary d hs hρ hρ1 hI hav).sphereCapComponents_core_mem
    (E.fibrePlugCutComponents h hlin hc hn d hs heq) i x

set_option backward.isDefEq.respectTransparency false in
theorem fibrePlugCutBoundary_sphere_owner (i : Fin 2) :
    (E.fibrePlugCutBoundary d hs hρ hρ1 hI hav).sphereCapComponentOwner
      (E.fibrePlugCutComponents h hlin hc hn d hs heq) i = i := by
  let B := E.fibrePlugCutBoundary d hs hρ hρ1 hI hav
  let D := E.fibrePlugCutComponents h hlin hc hn d hs heq
  let z : ClosureSphere.{u} := Classical.choice inferInstance
  have ho := B.sphereCapComponentOwner_mem D i z
  have hi : B.sphereMap i z ∈ D.piece i :=
    E.fibrePlugCutComponents_fullSphere_owned h hlin hc hn d hs heq i
      ((B.sphere i).map_source ((B.sphere_source i).symm.subset (by
        change (0 : ℝ) < 1
        norm_num)))
  by_contra hne
  exact disjoint_left.mp (D.disjoint hne) ho hi

set_option backward.isDefEq.respectTransparency false in
theorem fibrePlugCapComponents_cap_owned (i : Fin 2) (x : ClosedCell 3) :
    (E.fibrePlugCutBoundary d hs hρ hρ1 hI hav).sphereCapReparameterizedCap i x ∈
      (E.fibrePlugCapComponents h hlin hc hn d hs heq hρ hρ1 hI hav).piece i := by
  let B := E.fibrePlugCutBoundary d hs hρ hρ1 hI hav
  have hm := B.sphereCapComponents_cap_mem (E.fibrePlugCutComponents h hlin hc hn d hs heq) i x
  rwa [E.fibrePlugCutBoundary_sphere_owner h hlin hc hn d hs heq hρ hρ1 hI hav] at hm

set_option backward.isDefEq.respectTransparency false in
theorem fibrePlugCapComponents_fullTorus_owned (i : Fin 2) :
    ((E.fibrePlugCutBoundary d hs hρ hρ1 hI hav).sphereCapRetained.collar
      (E.fibrePlugCutPortEquiv h hc hn i)).target ⊆
        (E.fibrePlugCapComponents h hlin hc hn d hs heq hρ hρ1 hI hav).piece i := by
  let B := E.fibrePlugCutBoundary d hs hρ hρ1 hI hav
  let e := B.sphereCapRetained.collar (E.fibrePlugCutPortEquiv h hc hn i)
  intro x hx
  let p := e.symm x
  have hp : p ∈ halfCollarSource :=
    (B.sphereCapRetained.source_eq _).subset (e.map_target hx)
  have he : x = B.sphereCapCore (B.tori.collar (E.fibrePlugCutPortEquiv h hc hn i) p) := by
    rw [← e.right_inv hx]
    exact B.sphereCapRetained_collar _ hp
  rw [he]
  apply (E.fibrePlugCapComponents_core_mem h hlin hc hn d hs heq hρ hρ1 hI hav i
    (B.tori.collar (E.fibrePlugCutPortEquiv h hc hn i) p)).mpr
  exact E.fibrePlugCutComponents_fullTorus_owned h hlin hc hn d hs heq hρ hρ1 hI hav i
    ((B.tori.collar _).map_source ((B.tori.source_eq _).symm.subset hp))

set_option backward.isDefEq.respectTransparency false in
theorem fibrePlugCapComponents_torus_mem_iff (r : Fin E.toTorus.externalCount) (i : Fin 2)
    (t : Torus) :
    (E.fibrePlugCutBoundary d hs hρ hρ1 hI hav).sphereCapRetained.torusMap r t ∈
      (E.fibrePlugCapComponents h hlin hc hn d hs heq hρ hρ1 hI hav).piece i ↔
        r = E.fibrePlugCutPortEquiv h hc hn i := by
  let B := E.fibrePlugCutBoundary d hs hρ hρ1 hI hav
  change B.sphereCapRetained.collar r (t, halfZero) ∈ _ ↔ _
  rw [B.sphereCapRetained_collar r (zero_mem_halfCollarSource t),
    E.fibrePlugCapComponents_core_mem h hlin hc hn d hs heq hρ hρ1 hI hav]
  exact E.fibrePlugCutComponents_torus_mem_iff h hlin hc hn d hs heq hρ hρ1 hI hav r i t

theorem fibrePlugCutSideEquiv_symm (t : Bool) :
    fibrePlugCutSideEquiv.symm t = if t then 0 else 1 := rfl

theorem fibrePlugCutSideEquiv_sign (t : Bool) :
    sphereCutBoundarySide (fibrePlugCutSideEquiv.symm t) = !t := by
  cases t <;> rfl

theorem fibrePlugCutPortEquiv_side (t : Bool) :
    E.fibrePlugCutPortEquiv h hc hn (fibrePlugCutSideEquiv.symm t) =
      E.fibrePlugSideExternalEquiv h hc hn t :=
  congrArg (E.fibrePlugSideExternalEquiv h hc hn) (fibrePlugCutSideEquiv.apply_symm_apply t)

set_option backward.isDefEq.respectTransparency false in
theorem fibrePlugCutComponents_external_side (t : Bool) (τ : Torus) :
    (E.fibrePlugCutBoundary d hs hρ hρ1 hI hav).tori.torusMap
      (E.fibrePlugSideExternalEquiv h hc hn t) τ ∈
        (E.fibrePlugCutComponents h hlin hc hn d hs heq).piece
          (fibrePlugCutSideEquiv.symm t) := by
  rw [← E.fibrePlugCutPortEquiv_side h hc hn t]
  exact E.fibrePlugCutComponents_torus_owned h hlin hc hn d hs heq hρ hρ1 hI hav _ τ

set_option backward.isDefEq.respectTransparency false in
theorem fibrePlugCapComponents_external_side (t : Bool) (τ : Torus) :
    (E.fibrePlugCutBoundary d hs hρ hρ1 hI hav).sphereCapRetained.torusMap
      (E.fibrePlugSideExternalEquiv h hc hn t) τ ∈
        (E.fibrePlugCapComponents h hlin hc hn d hs heq hρ hρ1 hI hav).piece
          (fibrePlugCutSideEquiv.symm t) :=
  (E.fibrePlugCapComponents_torus_mem_iff h hlin hc hn d hs heq hρ hρ1 hI hav
    (E.fibrePlugSideExternalEquiv h hc hn t) (fibrePlugCutSideEquiv.symm t) τ).mpr
      (E.fibrePlugCutPortEquiv_side h hc hn t).symm

set_option backward.isDefEq.respectTransparency false in
theorem fibrePlugCapComponents_one_port (i : Fin 2) :
    Nat.card {r : Fin E.toTorus.externalCount |
      range ((E.fibrePlugCutBoundary d hs hρ hρ1 hI hav).sphereCapRetained.torusMap r) ⊆
        (E.fibrePlugCapComponents h hlin hc hn d hs heq hρ hρ1 hI hav).piece i} = 1 := by
  classical
  have hm (r : Fin E.toTorus.externalCount) :
      range ((E.fibrePlugCutBoundary d hs hρ hρ1 hI hav).sphereCapRetained.torusMap r) ⊆
        (E.fibrePlugCapComponents h hlin hc hn d hs heq hρ hρ1 hI hav).piece i ↔
          r = E.fibrePlugCutPortEquiv h hc hn i := by
    constructor
    · intro hx
      exact (E.fibrePlugCapComponents_torus_mem_iff h hlin hc hn d hs heq hρ hρ1 hI hav
        r i (1, 1)).mp (hx (mem_range_self (1, 1)))
    · intro hr
      rintro x ⟨t, rfl⟩
      exact (E.fibrePlugCapComponents_torus_mem_iff h hlin hc hn d hs heq hρ hρ1 hI hav
        r i t).mpr hr
  have he : {r : Fin E.toTorus.externalCount |
      range ((E.fibrePlugCutBoundary d hs hρ hρ1 hI hav).sphereCapRetained.torusMap r) ⊆
        (E.fibrePlugCapComponents h hlin hc hn d hs heq hρ hρ1 hI hav).piece i} =
      {r | r = E.fibrePlugCutPortEquiv h hc hn i} := by
    ext r
    exact hm r
  rw [he]
  let : Unique {r : Fin E.toTorus.externalCount | r = E.fibrePlugCutPortEquiv h hc hn i} :=
    { default := ⟨E.fibrePlugCutPortEquiv h hc hn i, rfl⟩
      uniq r := Subtype.ext r.property }
  exact Nat.card_unique

set_option backward.isDefEq.respectTransparency false in
theorem fibrePlugCutComponents_offZero_mem (i : Fin 2)
    (x : (boundedPlugCutCarrier d hs).Carrier)
    (hx : x ∈ sphereCutOffZero (boundedPlugCutCollars d)) :
    x ∈ (E.fibrePlugCutComponents h hlin hc hn d hs heq).piece i ↔
      sphereCutFold (boundedPlugCutCollars d) x ∈
        E.fibrePlugSide h hlin (!sphereCutBoundarySide i) :=
  sphereCutSideSet_offZero (boundedPlugCutCollars d) (fibrePlugCutSides E h hlin)
    (sphereCutBoundarySide i) x hx

include h hc hn in
theorem fibrePlugCutPorts_count : E.toTorus.externalCount = 2 := by
  have he := Fintype.card_congr (E.fibrePlugCutPortEquiv h hc hn)
  simpa only [Fintype.card_fin] using he.symm

set_option backward.isDefEq.respectTransparency false in
theorem fibrePlugCapComponents_ball_owned (i : Fin 2) (x : ClosedCell 3) :
    (E.fibrePlugCutBoundary d hs hρ hρ1 hI hav).sphereCapBall i x ∈
      (E.fibrePlugCapComponents h hlin hc hn d hs heq hρ hρ1 hI hav).piece i := by
  let B := E.fibrePlugCutBoundary d hs hρ hρ1 hI hav
  change B.sphereCapBall i x ∈ B.sphereCapComponentSet
    (E.fibrePlugCutComponents h hlin hc hn d hs heq) i
  apply (B.sphereCapComponentSet_ball_mem (E.fibrePlugCutComponents h hlin hc hn d hs heq)
    i i x).mpr
  exact E.fibrePlugCutBoundary_sphere_owner h hlin hc hn d hs heq hρ hρ1 hI hav i

set_option backward.isDefEq.respectTransparency false in
theorem fibrePlugCapComponents_wholeCap_owned (i : Fin 2) (x : ClosedCell 3) :
    (E.fibrePlugCutBoundary d hs hρ hρ1 hI hav).boundedPlugWholeCap i x ∈
      (E.fibrePlugCapComponents h hlin hc hn d hs heq hρ hρ1 hI hav).piece i := by
  rw [MixedBoundaryCertificate.boundedPlugWholeCap_eq]
  exact E.fibrePlugCapComponents_ball_owned h hlin hc hn d hs heq hρ hρ1 hI hav i _

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

end
