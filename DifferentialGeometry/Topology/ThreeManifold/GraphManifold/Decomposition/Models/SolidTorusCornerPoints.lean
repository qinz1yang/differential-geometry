module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusFaceLabels

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance cornerPointsCarrierCharts : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance cornerPoints_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

def qPlus : ℂ := ⟨4 / 5, √119 / 20⟩

def qMinus : ℂ := ⟨4 / 5, -(√119 / 20)⟩

theorem zRim_sq {τ : ℝ} (hτ : τ = 0 ∨ τ = 1) :
    zRim τ ^ 2 = (rimRadius + kap) / (rimRadius - kap) := by
  have h : (1 - 2 * τ) ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
  rw [zRim, mul_pow, h, one_mul]
  exact cR_sq kap_lt_rr

theorem re_qRim {τ : ℝ} (hτ : τ = 0 ∨ τ = 1) : (qRim τ).re = 4 / 5 := by
  rw [qRim, qOf_re, zRim_sq hτ]
  have h1 : 0 < rimRadius - kap := sub_pos.2 kap_lt_rr
  have hk : kap = 4 / 5 := rfl
  have h2 : 0 < rimRadius + kap := by rw [hk]; linarith [rr_pos]
  field_simp
  rw [hk]
  ring

theorem norm_sq_qRim (τ : ℝ) : ‖qRim τ‖ ^ 2 = 15 / 16 := by
  rw [norm_qRim, show rimRadius ^ 2 = 15 / 16 from Real.sq_sqrt (by norm_num)]

theorem im_sq_qRim {τ : ℝ} (hτ : τ = 0 ∨ τ = 1) : (qRim τ).im ^ 2 = 119 / 400 := by
  have h := norm_sq_qRim τ
  rw [Complex.sq_norm, Complex.normSq_apply, re_qRim hτ] at h
  nlinarith

theorem sqrt_119_div_twenty_sq : (√119 / 20) ^ 2 = (119 / 400 : ℝ) := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem im_qRim_zero : (qRim 0).im = √119 / 20 := by
  have hc := cR_pos kap_lt_rr
  have hpos : 0 < (qRim 0).im := by
    rw [qRim, qOf_im, zRim]
    have this : 0 < (1 - 2 * (0 : ℝ)) * edgeRadialScale rimRadius := by simpa using hc
    exact div_pos (mul_pos (mul_pos two_pos rr_pos) this) (by positivity)
  have h := im_sq_qRim (Or.inl rfl : (0 : ℝ) = 0 ∨ (0 : ℝ) = 1)
  have hs : 0 ≤ √119 / 20 := by positivity
  nlinarith [sqrt_119_div_twenty_sq]

theorem im_qRim_one : (qRim 1).im = -(√119 / 20) := by
  have hc := cR_pos kap_lt_rr
  have hneg : (qRim 1).im < 0 := by
    rw [qRim, qOf_im, zRim]
    have : (1 - 2 * (1 : ℝ)) * edgeRadialScale rimRadius < 0 := by nlinarith
    have h2 : 0 < rimRadius := rr_pos
    have h3 : 0 < ((1 - 2 * (1 : ℝ)) * edgeRadialScale rimRadius) ^ 2 + 1 := by positivity
    rw [div_neg_iff]
    right
    exact ⟨by nlinarith, h3⟩
  have h := im_sq_qRim (Or.inr rfl : (1 : ℝ) = 0 ∨ (1 : ℝ) = 1)
  have hs : 0 ≤ √119 / 20 := by positivity
  nlinarith [sqrt_119_div_twenty_sq]

theorem qRim_zero : qRim 0 = qPlus :=
  Complex.ext (re_qRim (Or.inl rfl)) im_qRim_zero

theorem qRim_one : qRim 1 = qMinus :=
  Complex.ext (re_qRim (Or.inr rfl)) im_qRim_one

theorem qPlus_ne_qMinus : qPlus ≠ qMinus := by
  intro h
  have h1 : √119 / 20 = -(√119 / 20) := congrArg Complex.im h
  have h2 : 0 < √119 := Real.sqrt_pos.2 (by norm_num)
  linarith

theorem corner_labels (e : SolidTorusRows.rows.edge.EdgeEnd) :
    phiL labBall (rimBase e.1) = 0 ∧ phiL labVert (rimBase e.1) = 0 ∧
      phiL labCusp (rimBase e.1) < 0 ∧
      SolidTorusRows.rows.circle.fibre (rimBase e.1) ⊆
        circleFaceSet SolidTorusRows.rows.slimPieces SolidTorusRows.rows.edge (.horizontal (faces.horizontal e)) ∧
      SolidTorusRows.rows.circle.fibre (rimBase e.1) ⊆
        circleFaceSet SolidTorusRows.rows.slimPieces SolidTorusRows.rows.edge (.vertical e.component) ∧
      SolidTorusRows.rows.edge.rim e.1 = SolidTorusRows.rows.circle.fibre (rimBase e.1) := by
  have hτ := edgeEnd_val e
  have hq := qOfBase_rimBase e.1
  have hn := norm_q_sq (rimBase e.1)
  have hr := re_q (rimBase e.1)
  have hB : phiBall (rimBase e.1) = 0 := by
    simp only [phiBall, gBall]
    rw [← hr, hq, re_qRim hτ]
    norm_num
  have hV : phiVert (rimBase e.1) = 0 := by
    simp only [phiVert, gVert]
    rw [← hn, hq, norm_sq_qRim]
    norm_num
  have hA : phiCusp (rimBase e.1) < 0 := by
    simp only [phiCusp, gCusp]
    rw [← hn, hq, norm_sq_qRim]
    norm_num
  have hcb : rimBase e.1 ∈ SolidTorusRows.rows.circle.cbase :=
    mem_cbase.2 ⟨hA.le, hV.le, hB.le⟩
  refine ⟨hB, hV, hA, ?_, ?_, rim_fibre e.1⟩
  · have h := (fibre_subset_circleFaceSet_iff_phiL_eq_zero (f := labBall) hcb).2 hB
    exact h
  · have hc : e.component = SolidTorusEdgeBundle.cbaseComp := SolidTorusEdgeBundle.actualComponent_eq _
    rw [hc]
    exact (fibre_subset_circleFaceSet_iff_phiL_eq_zero (f := labVert) hcb).2 hV

theorem corner_incidences : ∃ e₀ e₁ : SolidTorusRows.rows.edge.EdgeEnd, e₀ ≠ e₁ ∧
    faces.horizontal e₀ = faces.horizontal e₁ ∧
    SolidTorusEdgeBase.qOfBase (rimBase e₀.1).1 = qPlus ∧ SolidTorusEdgeBase.qOfBase (rimBase e₁.1).1 = qMinus ∧
    rimBase e₀.1 ≠ rimBase e₁.1 ∧
    Disjoint (SolidTorusRows.rows.edge.rim e₀.1) (SolidTorusRows.rows.edge.rim e₁.1) ∧
    (SolidTorusRows.rows.edge.rim e₀.1).Nonempty ∧ (SolidTorusRows.rows.edge.rim e₁.1).Nonempty := by
  refine ⟨endAt 0 (Or.inl rfl), endAt 1 (Or.inr rfl), ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun e : SolidTorusRows.rows.edge.EdgeEnd => coordE e.1) h
    simp [endAt, coordE] at h1
  · rw [qOfBase_rimBase]
    exact qRim_zero
  · rw [qOfBase_rimBase]
    exact qRim_one
  · intro h
    have h1 := congrArg (fun b : SolidTorusRows.rows.circle.Base => SolidTorusEdgeBase.qOfBase b.1) h
    change SolidTorusEdgeBase.qOfBase (rimBase (endAt 0 (Or.inl rfl)).1).1 =
      SolidTorusEdgeBase.qOfBase (rimBase (endAt 1 (Or.inr rfl)).1).1 at h1
    rw [qOfBase_rimBase, qOfBase_rimBase] at h1
    have h2 : qRim (coordE (endAt 0 (Or.inl rfl)).1) =
        qRim (coordE (endAt 1 (Or.inr rfl)).1) := h1
    have e0 : coordE (endAt 0 (Or.inl rfl)).1 = 0 := by simp [endAt, coordE]
    have e1 : coordE (endAt 1 (Or.inr rfl)).1 = 1 := by simp [endAt, coordE]
    rw [e0, e1, qRim_zero, qRim_one] at h2
    exact qPlus_ne_qMinus h2
  · rw [Set.disjoint_left]
    intro y hy0 hy1
    have h0 := SolidTorusEdgeBundle.rim_eq ballZeroDomainsL (endAt 0 (Or.inl rfl)).1
    have h1 := SolidTorusEdgeBundle.rim_eq ballZeroDomainsL (endAt 1 (Or.inr rfl)).1
    have a0 := (Set.ext_iff.1 h0 y).1 hy0
    have a1 := (Set.ext_iff.1 h1 y).1 hy1
    obtain ⟨hp, ht0, -⟩ := a0
    obtain ⟨hp', ht1, -⟩ := a1
    have e0 : coordE (endAt 0 (Or.inl rfl)).1 = 0 := by simp [endAt, coordE]
    have e1 : coordE (endAt 1 (Or.inr rfl)).1 = 1 := by simp [endAt, coordE]
    have c0 : tOf (sphereSecond y.val) = 0 := ht0.trans e0
    have c1 : tOf (sphereSecond y.val) = 1 := ht1.trans e1
    rw [c0] at c1
    norm_num at c1
  · obtain ⟨-, -, -, -, -, h⟩ := corner_labels (endAt 0 (Or.inl rfl))
    rw [h]
    exact fibre_nonempty _
  · obtain ⟨-, -, -, -, -, h⟩ := corner_labels (endAt 1 (Or.inr rfl))
    rw [h]
    exact fibre_nonempty _

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
