module

public import DifferentialGeometry.Topology.Manifold.MFDeriv.Surjectivity
public import DifferentialGeometry.Geometry.Metric.Rank.PlanarObstruction
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusFaceLabels

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance localFaceCasesCarrierChartedSpace : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance localFaceCases_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

local instance decEqLab : DecidableEq Lab := Classical.decEq _

theorem continuous_phiL (f : Lab) : Continuous (phiL f) :=
  (contMDiff_phiL f).continuous

def negOpen (f g : Lab) : TopologicalSpace.Opens SolidTorusRows.rows.circle.Base :=
  ⟨{c' | phiL f c' < 0 ∧ phiL g c' < 0},
    (isOpen_lt (continuous_phiL f) continuous_const).inter
      (isOpen_lt (continuous_phiL g) continuous_const)⟩

theorem mem_cbase_L {c : SolidTorusRows.rows.circle.Base} :
    c ∈ SolidTorusRows.rows.circle.cbase ↔
      phiL labCusp c ≤ 0 ∧ phiL labVert c ≤ 0 ∧ phiL labBall c ≤ 0 :=
  mem_cbase

theorem frontier_active (c : SolidTorusRows.rows.circle.Base) (hc : c ∈ frontier SolidTorusRows.rows.circle.cbase) :
    c ∈ SolidTorusRows.rows.circle.cbase ∧ (phiL labCusp c = 0 ∨ phiL labVert c = 0 ∨
      phiL labBall c = 0) := by
  have hm : c ∈ SolidTorusRows.rows.circle.cbase := SolidTorusRows.rows.circle.cbase_compact.isClosed.frontier_subset hc
  refine ⟨hm, ?_⟩
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨h1, h2, h3⟩ := mem_cbase_L.1 hm
  have hs1 := lt_of_le_of_ne h1 hcon.1
  have hs2 := lt_of_le_of_ne h2 hcon.2.1
  have hs3 := lt_of_le_of_ne h3 hcon.2.2
  have ho : IsOpen {c' : SolidTorusRows.rows.circle.Base | phiL labCusp c' < 0 ∧
      phiL labVert c' < 0 ∧ phiL labBall c' < 0} :=
    (isOpen_lt (continuous_phiL _) continuous_const).inter
      ((isOpen_lt (continuous_phiL _) continuous_const).inter
        (isOpen_lt (continuous_phiL _) continuous_const))
  have hsub : {c' : SolidTorusRows.rows.circle.Base | phiL labCusp c' < 0 ∧
      phiL labVert c' < 0 ∧ phiL labBall c' < 0} ⊆ SolidTorusRows.rows.circle.cbase := by
    intro c' hc'
    exact mem_cbase_L.2 ⟨hc'.1.le, hc'.2.1.le, hc'.2.2.le⟩
  exact hc.2 (interior_maximal hsub ho ⟨hs1, hs2, hs3⟩)

private theorem zeroSet_phiL (f : Lab) (U : TopologicalSpace.Opens SolidTorusRows.rows.circle.Base) :
    {c' : SolidTorusRows.rows.circle.Base | c' ∈ U ∧ c' ∈ SolidTorusRows.rows.circle.cbase ∧ phiL f c' = 0} =
      {c' : SolidTorusRows.rows.circle.Base | c' ∈ U ∧ c' ∈ SolidTorusRows.rows.circle.cbase ∧
        SolidTorusRows.rows.circle.fibre c' ⊆ circleFaceSet SolidTorusRows.rows.slimPieces SolidTorusRows.rows.edge f} := by
  ext c'
  constructor
  · rintro ⟨hU, hcb', h0⟩
    exact ⟨hU, hcb', (fibre_subset_circleFaceSet_iff_phiL_eq_zero hcb').2 h0⟩
  · rintro ⟨hU, hcb', hs⟩
    exact ⟨hU, hcb', (fibre_subset_circleFaceSet_iff_phiL_eq_zero hcb').1 hs⟩

theorem localFaces_single (c : SolidTorusRows.rows.circle.Base) (f : Lab)
    (U : TopologicalSpace.Opens SolidTorusRows.rows.circle.Base) (hcU : c ∈ U) (hz : phiL f c = 0)
    (hreg : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (phiL f) c ≠ 0)
    (hcb : ∀ c' ∈ U, (c' ∈ SolidTorusRows.rows.circle.cbase ↔ phiL f c' ≤ 0)) :
    ∃ U : TopologicalSpace.Opens SolidTorusRows.rows.circle.Base, c ∈ U ∧
      ∃ (L : Finset Lab) (φ : Lab → SolidTorusRows.rows.circle.Base → ℝ),
        1 ≤ L.card ∧ L.card ≤ 2 ∧
        (∀ f ∈ L, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (φ f) U ∧ φ f c = 0 ∧
          {c' | c' ∈ U ∧ c' ∈ SolidTorusRows.rows.circle.cbase ∧ φ f c' = 0} =
            {c' | c' ∈ U ∧ c' ∈ SolidTorusRows.rows.circle.cbase ∧
              SolidTorusRows.rows.circle.fibre c' ⊆ circleFaceSet SolidTorusRows.rows.slimPieces SolidTorusRows.rows.edge f}) ∧
        (Surjective fun w : TangentSpace (𝓡 2) c =>
          fun f : L => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ f) c w) ∧
        SolidTorusRows.rows.circle.cbase ∩ (U : Set SolidTorusRows.rows.circle.Base) =
          {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0} := by
  refine ⟨U, hcU, {f}, phiL, by simp, by simp, ?_, ?_, ?_⟩
  · intro g hg
    have hgf : g = f := Finset.mem_singleton.mp hg
    rw [hgf]
    exact ⟨(contMDiff_phiL f).contMDiffOn, hz, zeroSet_phiL f U⟩
  · intro v
    obtain ⟨w, hw⟩ := Manifold.MFDeriv.surjective_of_ne_zero hreg (v ⟨f, Finset.mem_singleton_self f⟩)
    refine ⟨w, funext fun k => ?_⟩
    have hk : k = ⟨f, Finset.mem_singleton_self f⟩ := Subtype.ext (Finset.mem_singleton.mp k.2)
    rw [hk]
    exact hw
  · ext c'
    constructor
    · rintro ⟨hc', hU⟩
      refine ⟨hU, fun g hg => ?_⟩
      rw [Finset.mem_singleton.mp hg]
      exact (hcb c' hU).1 hc'
    · rintro ⟨hU, hle⟩
      exact ⟨(hcb c' hU).2 (hle f (Finset.mem_singleton_self f)), hU⟩

theorem labVert_ne_labBall : labVert ≠ labBall := fun h => by
  cases h

theorem localFaces_corner (c : SolidTorusRows.rows.circle.Base) (hV : phiVert c = 0)
    (hB : phiBall c = 0) (hA : phiCusp c < 0) :
    ∃ U : TopologicalSpace.Opens SolidTorusRows.rows.circle.Base, c ∈ U ∧
      ∃ (L : Finset Lab) (φ : Lab → SolidTorusRows.rows.circle.Base → ℝ),
        L = {labVert, labBall} ∧ 1 ≤ L.card ∧ L.card ≤ 2 ∧
        (∀ f ∈ L, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (φ f) U ∧ φ f c = 0 ∧
          {c' | c' ∈ U ∧ c' ∈ SolidTorusRows.rows.circle.cbase ∧ φ f c' = 0} =
            {c' | c' ∈ U ∧ c' ∈ SolidTorusRows.rows.circle.cbase ∧
              SolidTorusRows.rows.circle.fibre c' ⊆ circleFaceSet SolidTorusRows.rows.slimPieces SolidTorusRows.rows.edge f}) ∧
        (Surjective fun w : TangentSpace (𝓡 2) c =>
          fun f : L => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ f) c w) ∧
        SolidTorusRows.rows.circle.cbase ∩ (U : Set SolidTorusRows.rows.circle.Base) =
          {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0} := by
  let U : TopologicalSpace.Opens SolidTorusRows.rows.circle.Base :=
    ⟨{c' | phiL labCusp c' < 0},
      isOpen_lt (continuous_phiL _) continuous_const⟩
  have hcard : ({labVert, labBall} : Finset Lab).card = 2 :=
    Finset.card_pair labVert_ne_labBall
  have hv0 : vOf c 0 = 4 / 5 := by
    have h : reL (vOf c) = 4 / 5 := by
      have hB' := hB
      simp only [phiBall, gBall] at hB'
      exact sub_eq_zero.mp hB'
    rwa [reL_apply] at h
  have hv1 : vOf c 1 ≠ 0 := by
    intro h0
    have h2 : ‖vOf c‖ ^ 2 - 15 / 16 = 0 := by
      simpa only [phiVert, gVert] using hV
    rw [← real_inner_self_eq_norm_sq, DifferentialGeometry.Geometry.Metric.Rank.inner_fin_two, hv0, h0] at h2
    norm_num at h2
  refine ⟨U, hA, {labVert, labBall}, phiL, rfl,
    by rw [hcard]; decide, hcard.le, ?_, ?_, ?_⟩
  · intro g hg
    refine ⟨(contMDiff_phiL g).contMDiffOn, ?_, zeroSet_phiL g U⟩
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact hV
    · rw [Finset.mem_singleton.mp hg]
      exact hB
  · intro v
    let kV : ({labVert, labBall} : Finset Lab) :=
      ⟨labVert, Finset.mem_insert_self _ _⟩
    let kB : ({labVert, labBall} : Finset Lab) :=
      ⟨labBall, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    let a : ℝ := v kV
    let b : ℝ := v kB
    let w : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![b, (a / 2 - vOf c 0 * b) / vOf c 1]
    have hw0 : w 0 = b := rfl
    have hw1 : w 1 = (a / 2 - vOf c 0 * b) / vOf c 1 := rfl
    have hdV : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (phiL labVert) c w =
        2 * (vOf c 0 * w 0 + vOf c 1 * w 1) :=
      (DFunLike.congr_fun (mfderiv_phiVert c) w).trans
        (DifferentialGeometry.Geometry.Metric.Rank.two_nsmul_innerSL_apply_fin_two _ _)
    have hdB : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (phiL labBall) c w = w 0 :=
      (DFunLike.congr_fun (mfderiv_phiBall c) w).trans (reL_apply w)
    refine ⟨w, funext fun k => ?_⟩
    rcases Finset.mem_insert.mp k.2 with hk | hk
    · have hkk : k = kV := Subtype.ext hk
      rw [hkk]
      have e : 2 * (vOf c 0 * w 0 + vOf c 1 * w 1) = a := by
        rw [hw0, hw1]
        rw [mul_comm (vOf c 1), div_mul_cancel₀ _ hv1]
        ring
      exact hdV.trans e
    · have hkk : k = kB := Subtype.ext (Finset.mem_singleton.mp hk)
      rw [hkk]
      exact hdB.trans hw0
  · ext c'
    constructor
    · rintro ⟨hc', hU⟩
      obtain ⟨-, h2, h3⟩ := mem_cbase_L.1 hc'
      refine ⟨hU, fun g hg => ?_⟩
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact h2
      · rw [Finset.mem_singleton.mp hg]
        exact h3
    · rintro ⟨hU, hle⟩
      refine ⟨mem_cbase_L.2 ⟨le_of_lt hU, hle _ (Finset.mem_insert_self _ _),
        hle _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩, hU⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
