import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCircleBase
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereEdgeBase
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1NecksSlices

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Manifold Manifold
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

local instance sphereCircleFacesDim : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

theorem stereo_neg_combination (u P : E3) {a : ℝ} (ha : 0 < a) :
    ((-(4 / a)) ^ 2 * a + 4)⁻¹ • (4 : ℝ) • (-(4 / a)) • u +
        ((-(4 / a)) ^ 2 * a + 4)⁻¹ • ((-(4 / a)) ^ 2 * a - 4) • P =
      -((a + 4)⁻¹ • (4 : ℝ) • u + (a + 4)⁻¹ • (a - 4) • P) := by
  have ha' : a ≠ 0 := ha.ne'
  have h4 : a + 4 ≠ 0 := by positivity
  have h1 : ((-(4 / a)) ^ 2 * a + 4)⁻¹ * 4 * (-(4 / a)) = -((a + 4)⁻¹ * 4) := by
    field_simp
    ring
  have h2 : ((-(4 / a)) ^ 2 * a + 4)⁻¹ * ((-(4 / a)) ^ 2 * a - 4) = -((a + 4)⁻¹ * (a - 4)) := by
    field_simp
    ring
  rw [smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, h2, h1, neg_add, neg_smul, neg_smul]

theorem stereoChart_symm_neg (p : sphere (0 : E3) 1) {w : E2} (hw : w ≠ 0) :
    -((Handle.stereoChart p).symm w : E3) =
      ((Handle.stereoChart p).symm (-(4 / ‖w‖ ^ 2) • w) : E3) := by
  rw [Handle.stereoChart_symm_apply, Handle.stereoChart_symm_apply,
    stereographic'_symm_apply (E := E3) (n := 2) p w,
    stereographic'_symm_apply (E := E3) (n := 2) p (-(4 / ‖w‖ ^ 2) • w)]
  dsimp only
  set U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (ne_zero_of_mem_unit_sphere p)).repr
  have hnorm : ‖((U.symm w : (ℝ ∙ (p : E3))ᗮ) : E3)‖ = ‖w‖ := by
    rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map]
  rw [map_smul, Submodule.coe_smul, norm_smul, hnorm, Real.norm_eq_abs, mul_pow, sq_abs]
  have ha : 0 < ‖w‖ ^ 2 := by positivity
  rw [stereo_neg_combination _ _ ha]

def circleAntipode (s : Circle) : Circle :=
  unitOf (-(s : ℂ))

theorem coe_circleAntipode (s : Circle) : (circleAntipode s : ℂ) = -(s : ℂ) := by
  rw [circleAntipode, coe_unitOf (neg_ne_zero.2 (Circle.coe_ne_zero s)), norm_neg,
    Circle.norm_coe, inv_one, one_smul]

theorem planeOfCircle_antipode (s : Circle) :
    planeOfCircle (circleAntipode s) = -planeOfCircle s := by
  rw [planeOfCircle, planeOfCircle, coe_circleAntipode, map_neg]

theorem circleAntipode_antipode (s : Circle) :
    circleAntipode (circleAntipode s) = s :=
  Circle.ext (by rw [coe_circleAntipode, coe_circleAntipode, neg_neg])

theorem sphereCircleChart_neg {ψ : ℝ} (hψ : 0 < ψ) (r : ℝ) (s : Circle) :
    cycleBallAmbient false
        (r • -((Handle.stereoChart northPole).symm (ψ • planeOfCircle s) : E3)) =
      sphereCircleChart (sphereCircleEquiv.symm (4 / ψ, r), circleAntipode s) := by
  have hw : ψ • planeOfCircle s ≠ 0 := by
    intro h
    have hn := norm_smul_planeOfCircle hψ s
    rw [h, norm_zero] at hn
    exact hψ.ne' hn.symm
  rw [sphereCircleChart_equiv_symm, stereoChart_symm_neg northPole hw,
    norm_smul_planeOfCircle hψ, planeOfCircle_antipode]
  have he : -(4 / ψ ^ 2) • ψ • planeOfCircle s = (4 / ψ) • -planeOfCircle s := by
    rw [smul_smul, smul_neg, ← neg_smul]
    congr 2
    field_simp
  rw [he]

theorem planeOfCircle_unitOf (w : E2) :
    ‖w‖ • planeOfCircle (unitOf (Complex.orthonormalBasisOneI.repr.symm w)) = w := by
  have h := congrArg Complex.orthonormalBasisOneI.repr
    (norm_smul_unitOf (Complex.orthonormalBasisOneI.repr.symm w))
  simpa only [planeOfCircle, map_smul, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.apply_symm_apply] using h

theorem cycleHandleChart_false_eq_circle (w : E2) (t : ℝ) :
    cycleHandleChart false (w, t) = sphereCircleChart
      (sphereCircleEquiv.symm (‖w‖, cycleHandleRadius t),
        unitOf (Complex.orthonormalBasisOneI.repr.symm w)) := by
  rw [cycleHandleChart_eq, sphereCircleChart_equiv_symm, planeOfCircle_unitOf]
  rfl

theorem cycleHandleChart_true_eq_circle {w : E2} (hw : w ≠ 0) (t : ℝ) :
    cycleHandleChart true (w, t) = sphereCircleChart
      (sphereCircleEquiv.symm (4 / ‖w‖, cycleHandleRadius (1 - t)),
        circleAntipode (unitOf (Complex.orthonormalBasisOneI.repr.symm w))) := by
  rw [← sphereCircleChart_neg (norm_pos_iff.2 hw), planeOfCircle_unitOf,
    cycleHandleChart_eq]
  rfl

theorem cycleHandleRadius_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cycleHandleRadius t ∈ Icc (1 : ℝ) 4 := by
  have h0 : cycleHandleRadius 0 = 1 := by
    rw [cycleHandleRadius_inner (by norm_num)]
    norm_num
  have h1 : cycleHandleRadius 1 = 4 := by
    rw [cycleHandleRadius_outer (by norm_num)]
    norm_num
  have hm := cycleHandleRadius_strictMono.monotoneOn
  constructor
  · rw [← h0]
    exact hm ⟨le_rfl, zero_le_one⟩ ht ht.1
  · rw [← h1]
    exact hm ht ⟨zero_le_one, le_rfl⟩ ht.2

def sphereCirclePsiFaceSet : Set E2 :=
  sphereCircleEquiv ⁻¹' (({1, 4} : Set ℝ) ×ˢ Icc 1 4)

theorem sphereCirclePsiFaceSet_subset : sphereCirclePsiFaceSet ⊆ sphereCircleCbaseSet := by
  intro c hc
  refine ⟨?_, hc.2⟩
  rcases hc.1 with h | h <;> rw [h] <;> constructor <;> norm_num

theorem edgeCbase_side_iff (b : Bool) {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) :
    t + edgeShift b ∈ edgeCbaseReal ↔ t ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp only [edgeShift, edgeCbaseReal, Bool.false_eq_true, ite_false, ite_true,
    add_zero, mem_union, mem_Icc] <;> constructor
  · rintro (h | h)
    · exact h
    · exact absurd h.1 (by linarith [ht.2])
  · exact Or.inl
  · rintro (h | h)
    · exact absurd h.2 (by linarith [ht.1])
    · constructor <;> linarith [h.1, h.2]
  · intro h
    exact Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩

theorem sphereEdgeBundle_vertical_eq :
    sphereEdgeBundle.vertical = sphereCircleChart '' (sphereCirclePsiFaceSet ×ˢ univ) := by
  change Subtype.val '' {x : edgeSource | edgeLineEquiv.symm (edgeProjE x.val) ∈ edgeCbaseReal ∧
    edgeHeightR x.val = 1} = _
  rw [image_val_edgeSource (fun s => edgeLineEquiv.symm s ∈ edgeCbaseReal) (· = 1)]
  ext x
  constructor
  · intro hx
    obtain ⟨b, p, ⟨hbox, hQ, hR⟩, rfl⟩ := mem_iUnion.1 hx
    change edgeLineEquiv.symm (edgeLineEquiv (p.2 + edgeShift b)) ∈ edgeCbaseReal at hQ
    rw [ContinuousLinearEquiv.symm_apply_apply, edgeCbase_side_iff b hbox.2] at hQ
    have hn : ‖p.1‖ = 1 := by
      have h0 := norm_nonneg p.1
      change ‖p.1‖ ^ 2 = 1 at hR
      nlinarith
    have hp1 : p.1 ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; norm_num)
    rcases p with ⟨w, t⟩
    change ‖w‖ = 1 at hn
    change w ≠ 0 at hp1
    change t ∈ Icc (0 : ℝ) 1 at hQ
    cases b
    · refine ⟨(sphereCircleEquiv.symm (‖w‖, cycleHandleRadius t),
        unitOf (Complex.orthonormalBasisOneI.repr.symm w)), ⟨?_, mem_univ _⟩,
          (cycleHandleChart_false_eq_circle w t).symm⟩
      change sphereCircleEquiv (sphereCircleEquiv.symm (‖w‖, cycleHandleRadius t)) ∈
        ({1, 4} : Set ℝ) ×ˢ Icc 1 4
      rw [ContinuousLinearEquiv.apply_symm_apply, hn]
      exact ⟨Or.inl rfl, cycleHandleRadius_mem_Icc hQ⟩
    · refine ⟨(sphereCircleEquiv.symm (4 / ‖w‖, cycleHandleRadius (1 - t)),
        circleAntipode (unitOf (Complex.orthonormalBasisOneI.repr.symm w))),
          ⟨?_, mem_univ _⟩, (cycleHandleChart_true_eq_circle hp1 t).symm⟩
      change sphereCircleEquiv (sphereCircleEquiv.symm (4 / ‖w‖, cycleHandleRadius (1 - t))) ∈
        ({1, 4} : Set ℝ) ×ˢ Icc 1 4
      rw [ContinuousLinearEquiv.apply_symm_apply, hn]
      refine ⟨Or.inr (by norm_num), cycleHandleRadius_mem_Icc ?_⟩
      constructor <;> linarith [hQ.1, hQ.2]
  · rintro ⟨⟨c, s⟩, ⟨hc, -⟩, rfl⟩
    obtain ⟨hψ, hr⟩ := hc
    change (sphereCircleEquiv c).1 ∈ ({1, 4} : Set ℝ) at hψ
    change (sphereCircleEquiv c).2 ∈ Icc (1 : ℝ) 4 at hr
    obtain ⟨⟨t, ht⟩, htr, -⟩ := cycleHandleRadius_inverse hr
    have hc' : c = sphereCircleEquiv.symm ((sphereCircleEquiv c).1, (sphereCircleEquiv c).2) :=
      (sphereCircleEquiv.symm_apply_apply c).symm
    rw [hc']
    rcases hψ with h | h
    · refine mem_iUnion.2 ⟨false, (planeOfCircle s, t), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, DifferentialGeometry.Topology.ThreeManifold.GraphManifold.norm_planeOfCircle_eq_one]
        norm_num
      · constructor <;> linarith [ht.1, ht.2]
      · change edgeLineEquiv.symm (edgeLineEquiv (t + edgeShift false)) ∈ edgeCbaseReal
        rw [ContinuousLinearEquiv.symm_apply_apply,
          edgeCbase_side_iff false ⟨by linarith [ht.1], by linarith [ht.2]⟩]
        exact ht
      · change ‖planeOfCircle s‖ ^ 2 = 1
        rw [DifferentialGeometry.Topology.ThreeManifold.GraphManifold.norm_planeOfCircle_eq_one, one_pow]
      · rw [h, ← htr, sphereCircleChart_equiv_symm, cycleHandleChart_eq, one_smul]
        rfl
    · refine mem_iUnion.2 ⟨true, (planeOfCircle (circleAntipode s), 1 - t),
        ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, DifferentialGeometry.Topology.ThreeManifold.GraphManifold.norm_planeOfCircle_eq_one]
        norm_num
      · constructor <;> linarith [ht.1, ht.2]
      · change edgeLineEquiv.symm (edgeLineEquiv (1 - t + edgeShift true)) ∈ edgeCbaseReal
        rw [ContinuousLinearEquiv.symm_apply_apply,
          edgeCbase_side_iff true ⟨by linarith [ht.2], by linarith [ht.1]⟩]
        constructor <;> linarith [ht.1, ht.2]
      · change ‖planeOfCircle (circleAntipode s)‖ ^ 2 = 1
        rw [DifferentialGeometry.Topology.ThreeManifold.GraphManifold.norm_planeOfCircle_eq_one, one_pow]
      · have hs := sphereCircleChart_neg (ψ := 1) one_pos (sphereCircleEquiv c).2
          (circleAntipode s)
        rw [one_smul, circleAntipode_antipode, div_one] at hs
        rw [h, hs.symm, cycleHandleChart_eq, ← htr]
        simp only [↓reduceIte, sub_sub_cancel]

theorem sphereEdgeBundle_vertical_subset_region :
    sphereEdgeBundle.vertical ⊆ sphereCircleBundle.region := by
  rw [sphereEdgeBundle_vertical_eq, sphereCircleBundle_region]
  exact image_mono (prod_mono sphereCirclePsiFaceSet_subset subset_rfl)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
