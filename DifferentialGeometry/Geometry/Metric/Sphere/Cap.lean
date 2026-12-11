module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import DifferentialGeometry.Topology.Attachment.Basic
public import DifferentialGeometry.Topology.Handle.Manifold

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function Manifold DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric

abbrev SphereN (n : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

abbrev sphereCap (n : ℕ) (κ : ℝ) : Type :=
  {x : SphereN n // κ ≤ (x : EuclideanSpace ℝ (Fin (n + 1))) 0}

def southPole (n : ℕ) : SphereN n :=
  ⟨-EuclideanSpace.single (0 : Fin (n + 1)) 1, by simp⟩

noncomputable def capCoordEquiv (n : ℕ) :
    (ℝ ∙ (southPole n : EuclideanSpace ℝ (Fin (n + 1))))ᗮ ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n) :=
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  (OrthonormalBasis.fromOrthogonalSpanSingleton n
    (ne_zero_of_mem_unit_sphere (southPole n))).repr

noncomputable def capRadius (κ : ℝ) : ℝ :=
  2 * Real.sqrt ((1 - κ) / (1 + κ))

lemma capRadius_pos {κ : ℝ} (hκ : |κ| < 1) : 0 < capRadius κ := by
  have h1 : 0 < 1 + κ := by linarith [neg_lt_of_abs_lt hκ]
  have h2 : 0 < 1 - κ := by linarith [lt_of_abs_lt hκ]
  dsimp [capRadius]
  positivity

lemma capRadius_sq {κ : ℝ} (hκ : |κ| < 1) : (capRadius κ) ^ 2 = 4 * (1 - κ) / (1 + κ) := by
  have h1 : 0 < 1 + κ := by linarith [neg_lt_of_abs_lt hκ]
  have h2 : 0 < 1 - κ := by linarith [lt_of_abs_lt hκ]
  dsimp [capRadius]
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

lemma capRadius_sq_mul {κ : ℝ} (hκ : |κ| < 1) :
    (capRadius κ) ^ 2 * (1 + κ) = 4 * (1 - κ) := by
  have h1 : 0 < 1 + κ := by linarith [neg_lt_of_abs_lt hκ]
  rw [capRadius_sq hκ]
  field_simp [h1.ne']

lemma coord_capInv {n : ℕ} (w : (ℝ ∙ (southPole n : EuclideanSpace ℝ (Fin (n + 1))))ᗮ) :
    ((stereoInvFun (norm_eq_of_mem_sphere (southPole n)) w : SphereN n) : EuclideanSpace ℝ (Fin (n + 1))) 0 =
      (4 - ‖w‖ ^ 2) / (4 + ‖w‖ ^ 2) := by
  have hw : inner (𝕜 := ℝ) (southPole n : EuclideanSpace ℝ (Fin (n + 1)))
      (w : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
    simpa [southPole] using
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2 :
        inner (𝕜 := ℝ) (-(EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)))
          (w : EuclideanSpace ℝ (Fin (n + 1))) = 0)
  have hsingle : inner (𝕜 := ℝ) (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))
      (w : EuclideanSpace ℝ (Fin (n + 1))) = (w : EuclideanSpace ℝ (Fin (n + 1))) 0 := by
    simp [EuclideanSpace.inner_single_left]
  have hw0 : (w : EuclideanSpace ℝ (Fin (n + 1))) 0 = 0 := by
    have hneg : inner (𝕜 := ℝ) (-(EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)))
        (w : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
      simpa [southPole] using hw
    rw [inner_neg_left, hsingle] at hneg
    linarith
  have hsouth : inner (𝕜 := ℝ) (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))
      (southPole n : EuclideanSpace ℝ (Fin (n + 1))) = -1 := by
    simp [southPole]
  have hsouth0 : (southPole n : EuclideanSpace ℝ (Fin (n + 1))) 0 = -1 := by
    simp [southPole]
  have hcoord : ((stereoInvFun (norm_eq_of_mem_sphere (southPole n)) w : SphereN n) :
      EuclideanSpace ℝ (Fin (n + 1))) 0 = (4 - ‖w‖ ^ 2) / (4 + ‖w‖ ^ 2) := by
    rw [stereoInvFun_apply]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.smul_apply, Pi.add_apply,
      hw0, hsouth0, smul_eq_mul]
    have hden : (‖w‖ ^ 2 + 4 : ℝ) ≠ 0 := by positivity
    field_simp [hden]
    ring
  simpa [EuclideanSpace.inner_single_left] using hcoord

noncomputable def capMap {n : ℕ} (κ : ℝ) (y : ClosedCell n) : SphereN n :=
  stereoInvFun (norm_eq_of_mem_sphere (southPole n))
    ((capCoordEquiv n).symm (capRadius κ • y.val))

lemma capMap_coord {n : ℕ} {κ : ℝ} (hκ : |κ| < 1) (y : ClosedCell n) :
    ((capMap κ y : SphereN n) : EuclideanSpace ℝ (Fin (n + 1))) 0 =
      (4 - (capRadius κ * ‖y.val‖) ^ 2) / (4 + (capRadius κ * ‖y.val‖) ^ 2) := by
  rw [capMap, coord_capInv]
  have hnorm : ‖(capCoordEquiv n).symm (capRadius κ • y.val)‖ =
      capRadius κ * ‖y.val‖ := by
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs,
      abs_of_pos (capRadius_pos hκ)]
  rw [hnorm]

lemma capMap_mem {n : ℕ} {κ : ℝ} (hκ : |κ| < 1) (y : ClosedCell n) :
    κ ≤ ((capMap κ y : SphereN n) : EuclideanSpace ℝ (Fin (n + 1))) 0 := by
  have h1 : 0 < 1 + κ := by linarith [neg_lt_of_abs_lt hκ]
  have h2 : 0 < 1 - κ := by linarith [lt_of_abs_lt hκ]
  have hR : 0 < capRadius κ := capRadius_pos hκ
  have hy : ‖y.val‖ ≤ 1 := by simpa using y.property
  have hyn : 0 ≤ ‖y.val‖ := norm_nonneg _
  have hs : capRadius κ * ‖y.val‖ ≤ capRadius κ := by
    nlinarith [mul_le_mul_of_nonneg_left hy (le_of_lt hR)]
  have hs0 : 0 ≤ capRadius κ * ‖y.val‖ := mul_nonneg (le_of_lt hR) hyn
  have hs2 : (capRadius κ * ‖y.val‖) ^ 2 ≤ (capRadius κ) ^ 2 :=
    sq_le_sq' (by linarith) hs
  have hs2' : (capRadius κ * ‖y.val‖) ^ 2 * (1 + κ) ≤ 4 * (1 - κ) := by
    calc
      (capRadius κ * ‖y.val‖) ^ 2 * (1 + κ) ≤ (capRadius κ) ^ 2 * (1 + κ) :=
        mul_le_mul_of_nonneg_right hs2 (le_of_lt h1)
      _ = 4 * (1 - κ) := capRadius_sq_mul hκ
  rw [capMap_coord (hκ := hκ)]
  have hden : 0 < 4 + (capRadius κ * ‖y.val‖) ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  nlinarith

lemma norm_le_capRadius {κ s : ℝ} (hκ : |κ| < 1) (hs0 : 0 ≤ s)
    (h : κ ≤ (4 - s ^ 2) / (4 + s ^ 2)) : s ≤ capRadius κ := by
  have h1 : 0 < 1 + κ := by linarith [neg_lt_of_abs_lt hκ]
  have hden : 0 < 4 + s ^ 2 := by positivity
  have hineq : κ * (4 + s ^ 2) ≤ 4 - s ^ 2 := (le_div_iff₀ hden).mp h
  have hs2 : s ^ 2 * (1 + κ) ≤ 4 * (1 - κ) := by nlinarith
  have hs2' : s ^ 2 ≤ 4 * (1 - κ) / (1 + κ) := (le_div_iff₀ h1).mpr hs2
  have hR2 : s ^ 2 ≤ (capRadius κ) ^ 2 := by
    rw [capRadius_sq hκ]
    exact hs2'
  exact (sq_le_sq₀ hs0 (le_of_lt (capRadius_pos hκ))).mp hR2

lemma capMap_injective {n : ℕ} {κ : ℝ} (hκ : |κ| < 1) :
    Injective (capMap (n := n) κ) := by
  intro y z h
  have hy : (capCoordEquiv n).symm (capRadius κ • y.val) =
      stereoToFun (v := (southPole n : EuclideanSpace ℝ (Fin (n + 1))))
        ((capMap κ y : SphereN n) : EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [capMap]
    exact (stereo_right_inv (norm_eq_of_mem_sphere (southPole n))
      ((capCoordEquiv n).symm (capRadius κ • y.val))).symm
  have hz : (capCoordEquiv n).symm (capRadius κ • z.val) =
      stereoToFun (v := (southPole n : EuclideanSpace ℝ (Fin (n + 1))))
        ((capMap κ z : SphereN n) : EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [capMap]
    exact (stereo_right_inv (norm_eq_of_mem_sphere (southPole n))
      ((capCoordEquiv n).symm (capRadius κ • z.val))).symm
  have h' : (capCoordEquiv n).symm (capRadius κ • y.val) =
      (capCoordEquiv n).symm (capRadius κ • z.val) := by
    calc
      (capCoordEquiv n).symm (capRadius κ • y.val) =
          stereoToFun (v := (southPole n : EuclideanSpace ℝ (Fin (n + 1))))
            ((capMap κ y : SphereN n) : EuclideanSpace ℝ (Fin (n + 1))) := hy
      _ = stereoToFun (v := (southPole n : EuclideanSpace ℝ (Fin (n + 1))))
            ((capMap κ z : SphereN n) : EuclideanSpace ℝ (Fin (n + 1))) := by rw [h]
      _ = (capCoordEquiv n).symm (capRadius κ • z.val) := hz.symm
  have hscale : capRadius κ • y.val = capRadius κ • z.val :=
    (capCoordEquiv n).symm.injective h'
  have hR : capRadius κ ≠ 0 := (capRadius_pos hκ).ne'
  exact Subtype.ext (smul_right_injective (EuclideanSpace ℝ (Fin n)) hR hscale)

lemma capMap_surjective {n : ℕ} {κ : ℝ} (hκ : |κ| < 1) (x : SphereN n)
    (hx : κ ≤ (x : EuclideanSpace ℝ (Fin (n + 1))) 0) :
    ∃ y : ClosedCell n, capMap κ y = x := by
  have hlow : -1 < κ := neg_lt_of_abs_lt hκ
  have hxne : (x : EuclideanSpace ℝ (Fin (n + 1))) ≠ (southPole n : EuclideanSpace ℝ (Fin (n + 1))) := by
    intro h
    have h0 : (x : EuclideanSpace ℝ (Fin (n + 1))) 0 = -1 := by
      rw [h]
      simp [southPole]
    linarith
  let w : (ℝ ∙ (southPole n : EuclideanSpace ℝ (Fin (n + 1))))ᗮ :=
    stereoToFun (v := (southPole n : EuclideanSpace ℝ (Fin (n + 1))))
      (x : EuclideanSpace ℝ (Fin (n + 1)))
  have hleft : stereoInvFun (norm_eq_of_mem_sphere (southPole n)) w = x :=
    stereo_left_inv (norm_eq_of_mem_sphere (southPole n)) hxne
  have hcoord := coord_capInv (n := n) w
  rw [hleft] at hcoord
  let v : EuclideanSpace ℝ (Fin n) := (capCoordEquiv n) w
  have hvnorm : ‖w‖ = ‖v‖ := (LinearIsometryEquiv.norm_map (capCoordEquiv n) w).symm
  have hxcoord : (x : EuclideanSpace ℝ (Fin (n + 1))) 0 =
      (4 - ‖v‖ ^ 2) / (4 + ‖v‖ ^ 2) := by
    dsimp [v]
    rw [← hvnorm]
    exact hcoord
  have hvle : ‖v‖ ≤ capRadius κ := norm_le_capRadius hκ (norm_nonneg v) (by
    rw [← hxcoord]
    exact hx)
  have hR : 0 < capRadius κ := capRadius_pos hκ
  have hy : ‖(capRadius κ)⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div]
    exact (div_le_one hR).mpr hvle
  let y : ClosedCell n := ⟨(capRadius κ)⁻¹ • v, hy⟩
  refine ⟨y, ?_⟩
  have hyv : capRadius κ • y.val = v := by
    dsimp [y]
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  rw [capMap, hyv]
  change stereoInvFun (norm_eq_of_mem_sphere (southPole n)) ((capCoordEquiv n).symm ((capCoordEquiv n) w)) = x
  rw [LinearIsometryEquiv.symm_apply_apply, hleft]

lemma range_capMap {n : ℕ} {κ : ℝ} (hκ : |κ| < 1) :
    Set.range (capMap (n := n) κ) = {x : SphereN n | κ ≤ (x : EuclideanSpace ℝ (Fin (n + 1))) 0} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact capMap_mem hκ y
  · intro hx
    exact capMap_surjective hκ x hx



lemma continuous_capMap {n : ℕ} (κ : ℝ) : Continuous (capMap (n := n) κ) := by
  unfold capMap
  exact (continuous_stereoInvFun (norm_eq_of_mem_sphere (southPole n))).comp
    ((capCoordEquiv n).symm.continuous.comp (by fun_prop))

lemma isClosedMap_capMap {n : ℕ} (κ : ℝ) :
    IsClosedMap (capMap (n := n) κ) := by
  intro s hs
  exact (hs.isCompact.image (continuous_capMap (n := n) κ)).isClosed

lemma isEmbedding_capMap {n : ℕ} {κ : ℝ} (hκ : |κ| < 1) :
    Topology.IsEmbedding (capMap (n := n) κ) :=
  (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_capMap (n := n) κ) (capMap_injective hκ) (isClosedMap_capMap κ)).toIsEmbedding

noncomputable def capHomeomorph {n : ℕ} {κ : ℝ} (hκ : |κ| < 1) :
    ClosedCell n ≃ₜ sphereCap n κ := by
  let s : Set (SphereN n) := {x | κ ≤ (x : EuclideanSpace ℝ (Fin (n + 1))) 0}
  have hs : s ⊆ Set.range (capMap (n := n) κ) := by
    intro x hx
    rw [range_capMap hκ]
    exact hx
  have hpre : (Set.univ : Set (ClosedCell n)) = (capMap (n := n) κ) ⁻¹' s := by
    ext y
    simp [s, capMap_mem hκ y]
  let e0 : ClosedCell n ≃ₜ (Set.univ : Set (ClosedCell n)) :=
    (Homeomorph.Set.univ (ClosedCell n)).symm
  let e1 : (Set.univ : Set (ClosedCell n)) ≃ₜ ((capMap (n := n) κ) ⁻¹' s) :=
    Homeomorph.setCongr hpre
  exact (e0.trans e1).trans ((isEmbedding_capMap hκ).homeomorphOfSubsetRange hs)


@[instance_reducible]
noncomputable def closedCellChartedSpace {n : ℕ} [NeZero n] :
    ChartedSpace (EuclideanHalfSpace n) (ClosedCell n) := by
  cases n with
  | zero => exact False.elim ((NeZero.ne (0 : ℕ)) rfl)
  | succ m => exact DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc m

attribute [instance] closedCellChartedSpace

theorem closedCellIsManifold {n : ℕ} [NeZero n] :
    letI := closedCellChartedSpace (n := n)
    IsManifold (𝓡∂ n) ∞ (ClosedCell n) := by
  cases n with
  | zero => exact False.elim ((NeZero.ne (0 : ℕ)) rfl)
  | succ m => exact DifferentialGeometry.Topology.Handle.closedCellIsManifold m

attribute [instance] closedCellIsManifold

noncomputable abbrev sphereCapChartedSpace {n : ℕ} [NeZero n] (κ : ℝ) (hκ : |κ| < 1) :
    ChartedSpace (EuclideanHalfSpace n) (sphereCap n κ) := by
  cases n with
  | zero => exact False.elim ((NeZero.ne (0 : ℕ)) rfl)
  | succ m =>
      letI : ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
        closedCellChartedSpace (n := m + 1)
      exact DifferentialGeometry.Topology.Handle.chartedSpaceOfHomeomorph
        (capHomeomorph (n := m + 1) hκ).symm

theorem sphereCapIsManifold {n : ℕ} [NeZero n] (κ : ℝ) (hκ : |κ| < 1) :
    letI := sphereCapChartedSpace (n := n) κ hκ
    IsManifold (𝓡∂ n) ∞ (sphereCap n κ) := by
  cases n with
  | zero => exact False.elim ((NeZero.ne (0 : ℕ)) rfl)
  | succ m =>
      exact DifferentialGeometry.Topology.Handle.isManifoldOfHomeomorph
        (n := ∞) (𝓡∂ (m + 1)) (capHomeomorph (n := m + 1) hκ).symm

noncomputable def capDiffeomorph {n : ℕ} [NeZero n] (κ : ℝ) (hκ : |κ| < 1) :
    letI := closedCellChartedSpace (n := n)
    letI := sphereCapChartedSpace (n := n) κ hκ
    letI := closedCellIsManifold (n := n)
    letI := sphereCapIsManifold (n := n) κ hκ
    sphereCap n κ ≃ₘ⟮𝓡∂ n, 𝓡∂ n⟯ ClosedCell n := by
  cases n with
  | zero => exact False.elim ((NeZero.ne (0 : ℕ)) rfl)
  | succ m =>
      letI : ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
        closedCellChartedSpace (n := m + 1)
      letI : IsManifold (𝓡∂ (m + 1)) ∞ (ClosedCell (m + 1)) :=
        closedCellIsManifold (n := m + 1)
      letI : ChartedSpace (EuclideanHalfSpace (m + 1)) (sphereCap (m + 1) κ) :=
        sphereCapChartedSpace (n := m + 1) κ hκ
      letI : IsManifold (𝓡∂ (m + 1)) ∞ (sphereCap (m + 1) κ) :=
        sphereCapIsManifold (n := m + 1) κ hκ
      let h := (capHomeomorph (n := m + 1) hκ).symm
      refine {
        toEquiv := h.toEquiv
        contMDiff_toFun := ?_
        contMDiff_invFun := ?_
      }
      · exact DifferentialGeometry.Topology.Handle.contMDiff_homeomorph_of_chartedSpaceOfHomeomorph
          h (𝓡∂ (m + 1)) ∞
      · simpa using
          DifferentialGeometry.Topology.Handle.contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph
            h (𝓡∂ (m + 1)) ∞

theorem sphereCap_diffeomorph_closedCell (n : ℕ) [NeZero n] (κ : ℝ) (hκ : |κ| < 1) :
    letI := closedCellChartedSpace (n := n)
    letI := sphereCapChartedSpace (n := n) κ hκ
    letI := closedCellIsManifold (n := n)
    letI := sphereCapIsManifold (n := n) κ hκ
    Nonempty (sphereCap n κ ≃ₘ⟮𝓡∂ n, 𝓡∂ n⟯ ClosedCell n) :=
  ⟨capDiffeomorph κ hκ⟩

end DifferentialGeometry.Geometry.Metric
