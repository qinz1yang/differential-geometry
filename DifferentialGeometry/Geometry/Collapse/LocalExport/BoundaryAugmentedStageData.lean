module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedModelTable
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortStageClouds
public import DifferentialGeometry.Geometry.Collapse.Fibration.SlimCloud
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageTargets
public import DifferentialGeometry.Geometry.Metric.Approximation.GraphCoverage
public import DifferentialGeometry.Geometry.Metric.BlockMap

@[expose] public section

set_option autoImplicit false

noncomputable section

section MoveBoundaryAugmentedCloudKernel

open Set Function Metric Filter
open scoped ContDiff Topology

open DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Metric.Approximation

namespace DifferentialGeometry.Geometry.Collapse

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

section Kernel

variable {M E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
  [NormedSpace ℝ H] [CompleteSpace H]

theorem cloud_test_of_graph_coverage (F : M → H) (η : M → E) (D : Set M) (Φ : E → H)
    (P : H →L[ℝ] E) (hP : ∀ z, ‖P z‖ ≤ ‖z‖) (hgraph : ∀ u, P (Φ u) = u) (T : Set H) {x : H}
    (hx : x ∈ T) {c r Γ sg C e : ℝ} (hc : 0 < c) (hΓ : 0 < Γ) (hΓ1 : Γ < 1) (hsg : 0 < sg)
    (hsgΓ : sg < Γ / 200) (hC : 0 < C) (hsgC : sg < Γ ^ 3 / (100 * C)) (he0 : 0 ≤ e)
    (heΓ : e < Γ * sg / 100) (hrlo : 3 * sg / 4 ≤ r / c) (hrhi : r / c ≤ 5 * sg / 4)
    (hreg : ∀ u ∈ closedBall (P (c⁻¹ • x)) (r / c / Γ), ContDiffAt ℝ 2 Φ u)
    (hsecond : ∀ u ∈ closedBall (P (c⁻¹ • x)) (r / c / Γ), ‖iteratedFDeriv ℝ 2 Φ u‖ ≤ C)
    (hlocal : ∀ y ∈ (fun z => c⁻¹ • z) '' T ∩ closedBall (c⁻¹ • x) (r / c / Γ),
      ∃ q ∈ D, c⁻¹ • F q = y ∧ P y = η q)
    (happrox : ∀ q ∈ D, dist (c⁻¹ • F q) (Φ (η q)) ≤ e)
    (hcover : ∀ u ∈ closedBall (P (c⁻¹ • x)) (r / c / Γ), ∃ q ∈ D, η q = u ∧ F q ∈ T) :
    hausdorffEDist (T ∩ ball x (r / Γ))
      ((AffineSubspace.mk' x (fderiv ℝ Φ (P (c⁻¹ • x))).range : Set H) ∩ ball x (r / Γ)) ≤
        ENNReal.ofReal (Γ * r) := by
  obtain ⟨hRh0, -, ht0, ht1, htR0, -, hbud, hbudt, hslack⟩ :=
    Calculus.scaled_parameter_bounds hΓ hΓ1 hsg hsgΓ hC hsgC heΓ hrlo hrhi
  have hxh : c⁻¹ • x ∈ (fun z => c⁻¹ • z) '' T := ⟨x, hx, rfl⟩
  have hsub : (1 - Γ ^ 2 / 2) * (r / c / Γ) ≤ r / c / Γ := by
    exact mul_le_of_le_one_left hRh0.le
      (sub_le_self _ (div_nonneg (sq_nonneg Γ) zero_le_two))
  have hcov : ∀ R', 0 < R' → R' ≤ r / c / Γ →
      hausdorffDist ((fun z => c⁻¹ • z) '' T ∩ closedBall (c⁻¹ • x) R')
        ((fun v => c⁻¹ • x + fderiv ℝ Φ (P (c⁻¹ • x)) v) '' (univ : Set E) ∩
          closedBall (c⁻¹ • x) R') ≤ 3 * (2 * e + C * R' ^ 2 / 2) := by
    intro R' hR' hR'le
    have hball : closedBall (P (c⁻¹ • x)) R' ⊆ closedBall (P (c⁻¹ • x)) (r / c / Γ) :=
      _root_.Metric.closedBall_subset_closedBall hR'le
    refine hausdorffDist_coordinate_graph_coverage_le (fun q => c⁻¹ • F q) η D Φ P hP hgraph
      ((fun z => c⁻¹ • z) '' T) (c⁻¹ • x) hxh hR' hC.le he0 (fun u hu => hreg u (hball hu))
      (fun u hu => hsecond u (hball hu)) (fun y hy => ?_) happrox (fun u hu => ?_)
    · exact hlocal y ⟨hy.1, _root_.Metric.closedBall_subset_closedBall (x := c⁻¹ • x) hR'le hy.2⟩
    · obtain ⟨q, hq, hηq, hT⟩ := hcover u (hball hu)
      exact ⟨q, hq, hηq, ⟨F q, hT, rfl⟩⟩
  have hR : c * (r / c / Γ) = r / Γ := by field_simp
  have hd : c * (Γ * (r / c)) = Γ * r := by field_simp
  exact hausdorffEDist_ball_le_of_scaled_coverage T ((fun z => c⁻¹ • z) '' T) x hx hc rfl
    (fderiv ℝ Φ (P (c⁻¹ • x))) hRh0 ht0 ht1
    (lt_of_le_of_lt (hcov _ hRh0 le_rfl) (by linarith))
    (lt_of_le_of_lt (hcov _ htR0 hsub) (by linarith)) (by linarith) hR hd

end Kernel

section Augmented

theorem norm_comp_augIntProj_le {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Pc : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) →L[ℝ] E)
    (hPc : ∀ z, ‖Pc z‖ ≤ ‖z‖) (z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) :
    ‖Pc.comp augIntProjCLM z‖ ≤ ‖z‖ :=
  (hPc _).trans (norm_augIntProj_le z)

theorem comp_augIntProj_augmentedModel {ι κ E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Pc : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) →L[ℝ] E)
    {Ψ : E → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)} (hgraph : ∀ u, Pc (Ψ u) = u) (J : Set κ)
    (Φb : κ → E → ℝ × ℝ) (u : E) :
    (Pc.comp augIntProjCLM) (augmentedModel Ψ J Φb u) = u :=
  hgraph u

theorem augmentedModel_eq_two {ι κ E : Type*} [Finite κ] [DecidableEq κ]
    (Ψ : E → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) {J : Set κ} (Φb : κ → E → ℝ × ℝ) {b₀ : κ}
    (hJ : J ⊆ {b₀}) :
    augmentedModel Ψ J Φb = (fun u => augIntInclCLM (κ := κ) (Ψ u)) +
      fun u => augSlotCLM (ι := ι) b₀ (augmentedBlocks J Φb b₀ u) := by
  have := Fintype.ofFinite κ
  funext u
  rw [augmentedModel_eq_sum, Pi.add_apply,
    Finset.sum_eq_single b₀ (fun b _ hb => ?_) (fun h0 => absurd (Finset.mem_univ b₀) h0)]
  have hbJ : b ∉ J := fun h => hb (hJ h)
  rw [augmentedBlocks_of_notMem Φb hbJ, Pi.zero_apply, map_zero]

theorem norm_augSlotCLM_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (b : κ) :
    ‖augSlotCLM (ι := ι) b‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun B => norm_augSlotCLM_apply_le b B

theorem norm_augIntInclCLM_le {ι κ : Type*} [Fintype ι] [Fintype κ] :
    ‖augIntInclCLM (ι := ι) (κ := κ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by rw [norm_augIntIncl, one_mul]

theorem norm_iteratedFDeriv_two_augmentedModel_le {ι κ E : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : E → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)} {J : Set κ} {Φb : κ → E → ℝ × ℝ} {b₀ : κ}
    (hJ : J ⊆ {b₀}) {u : E} (hΨ : ContDiffAt ℝ 2 Ψ u)
    (hb : ContDiffAt ℝ 2 (augmentedBlocks J Φb b₀) u) :
    ‖iteratedFDeriv ℝ 2 (augmentedModel Ψ J Φb) u‖ ≤
      ‖iteratedFDeriv ℝ 2 Ψ u‖ + 2 * ‖iteratedFDeriv ℝ 2 (augmentedBlocks J Φb b₀) u‖ := by
  classical
  rw [augmentedModel_eq_two Ψ Φb hJ]
  have h1 : ContDiffAt ℝ 2 (fun u => augIntInclCLM (κ := κ) (Ψ u)) u :=
    (augIntInclCLM (ι := ι) (κ := κ)).contDiff.contDiffAt.comp u hΨ
  have h2 : ContDiffAt ℝ 2 (fun u => augSlotCLM (ι := ι) b₀
      (augmentedBlocks J Φb b₀ u)) u :=
    (augSlotCLM (ι := ι) b₀).contDiff.contDiffAt.comp u hb
  rw [iteratedFDeriv_add_apply h1 h2]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine ((augIntInclCLM (ι := ι) (κ := κ)).norm_iteratedFDeriv_comp_left hΨ le_rfl).trans ?_
    calc ‖augIntInclCLM (ι := ι) (κ := κ)‖ * ‖iteratedFDeriv ℝ 2 Ψ u‖ ≤
          1 * ‖iteratedFDeriv ℝ 2 Ψ u‖ :=
        mul_le_mul_of_nonneg_right norm_augIntInclCLM_le (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ 2 Ψ u‖ := one_mul _
  · exact ((augSlotCLM (ι := ι) b₀).norm_iteratedFDeriv_comp_left hb le_rfl).trans
      (mul_le_mul_of_nonneg_right (norm_augSlotCLM_le b₀) (norm_nonneg _))

theorem norm_sub_augmentedModel_le {ι κ E : Type*} [Fintype ι] [Fintype κ]
    (y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²))
    (Ψ : E → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) {J : Set κ} (Φb : κ → E → ℝ × ℝ) {b₀ : κ}
    (hJ : J ⊆ {b₀}) (u : E) (hzero : ∀ b, b ≠ b₀ → y (Sum.inr b) = 0) {e₁ e₂ : ℝ}
    (hint : ‖augIntProjCLM y - Ψ u‖ ≤ e₁)
    (hslot : ‖y (Sum.inr b₀) - planeBlockEmbed (augmentedBlocks J Φb b₀ u)‖ ≤ e₂) :
    ‖y - augmentedModel Ψ J Φb u‖ ≤ e₁ + e₂ := by
  classical
  refine (norm_le_proj_add_slot _ b₀ fun b hb => ?_).trans (add_le_add ?_ ?_)
  · rw [PiLp.sub_apply, hzero b hb, augmentedModel_apply_inr,
      augmentedBlocks_of_notMem Φb (fun h => hb (hJ h)), Pi.zero_apply, map_zero, sub_zero]
  · rw [map_sub, augIntProj_augmentedModel]
    exact hint
  · rw [PiLp.sub_apply, augmentedModel_apply_inr]
    exact hslot

theorem augmented_cloud_test {M ι κ E : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E] (F : M → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²))
    (η : M → E) (D : Set M) (Ψ : E → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) {J : Set κ}
    (Φb : κ → E → ℝ × ℝ) {b₀ : κ} (hJ : J ⊆ {b₀}) (Pc : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) →L[ℝ] E)
    (hPc : ∀ z, ‖Pc z‖ ≤ ‖z‖) (hgraph : ∀ u, Pc (Ψ u) = u)
    (T : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²))) {x : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)}
    (hx : x ∈ T) {c r Γ sg Cint Cb eint eb : ℝ} (hc : 0 < c) (hΓ : 0 < Γ) (hΓ1 : Γ < 1)
    (hsg : 0 < sg) (hsgΓ : sg < Γ / 200) (hCint : 0 < Cint) (hCb : 0 ≤ Cb)
    (hsgC : sg < Γ ^ 3 / (100 * (Cint + 2 * Cb))) (he0 : 0 ≤ eint + eb)
    (heΓ : eint + eb < Γ * sg / 100) (hrlo : 3 * sg / 4 ≤ r / c) (hrhi : r / c ≤ 5 * sg / 4)
    (hΨreg : ∀ u ∈ closedBall (Pc (augIntProjCLM (c⁻¹ • x))) (r / c / Γ),
      ContDiffAt ℝ 2 Ψ u)
    (hbreg : ∀ u ∈ closedBall (Pc (augIntProjCLM (c⁻¹ • x))) (r / c / Γ),
      ContDiffAt ℝ 2 (augmentedBlocks J Φb b₀) u)
    (hΨ2 : ∀ u ∈ closedBall (Pc (augIntProjCLM (c⁻¹ • x))) (r / c / Γ),
      ‖iteratedFDeriv ℝ 2 Ψ u‖ ≤ Cint)
    (hb2 : ∀ u ∈ closedBall (Pc (augIntProjCLM (c⁻¹ • x))) (r / c / Γ),
      ‖iteratedFDeriv ℝ 2 (augmentedBlocks J Φb b₀) u‖ ≤ Cb)
    (hlocal : ∀ y ∈ (fun z => c⁻¹ • z) '' T ∩ closedBall (c⁻¹ • x) (r / c / Γ),
      ∃ q ∈ D, c⁻¹ • F q = y ∧ Pc (augIntProjCLM y) = η q)
    (hzero : ∀ q ∈ D, ∀ b, b ≠ b₀ → F q (Sum.inr b) = 0)
    (hint : ∀ q ∈ D, ‖augIntProjCLM (c⁻¹ • F q) - Ψ (η q)‖ ≤ eint)
    (hslot : ∀ q ∈ D, ‖(c⁻¹ • F q) (Sum.inr b₀) -
      planeBlockEmbed (augmentedBlocks J Φb b₀ (η q))‖ ≤ eb)
    (hcover : ∀ u ∈ closedBall (Pc (augIntProjCLM (c⁻¹ • x))) (r / c / Γ),
      ∃ q ∈ D, η q = u ∧ F q ∈ T) :
    hausdorffEDist (T ∩ ball x (r / Γ))
      ((AffineSubspace.mk' x (fderiv ℝ (augmentedModel Ψ J Φb)
          (Pc (augIntProjCLM (c⁻¹ • x)))).range :
          Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²))) ∩ ball x (r / Γ)) ≤
        ENNReal.ofReal (Γ * r) := by
  classical
  have hC : 0 < Cint + 2 * Cb :=
    lt_of_lt_of_le hCint (le_add_of_nonneg_right (mul_nonneg zero_le_two hCb))
  have hreg : ∀ u ∈ closedBall (Pc (augIntProjCLM (c⁻¹ • x))) (r / c / Γ),
      ContDiffAt ℝ 2 (augmentedModel Ψ J Φb) u := by
    intro u hu
    exact Eq.mpr (congrArg (fun Φ : E → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²) =>
      ContDiffAt ℝ 2 Φ u) (augmentedModel_eq_two Ψ Φb hJ))
      (((augIntInclCLM (ι := ι) (κ := κ)).contDiff.contDiffAt.comp u (hΨreg u hu)).add
        ((augSlotCLM (ι := ι) b₀).contDiff.contDiffAt.comp u (hbreg u hu)))
  have hsecond : ∀ u ∈ closedBall (Pc (augIntProjCLM (c⁻¹ • x))) (r / c / Γ),
      ‖iteratedFDeriv ℝ 2 (augmentedModel Ψ J Φb) u‖ ≤ Cint + 2 * Cb := by
    intro u hu
    exact (norm_iteratedFDeriv_two_augmentedModel_le
      (ι := ι) (κ := κ) (E := E) (Ψ := Ψ) (J := J) (Φb := Φb) (b₀ := b₀) (u := u)
      hJ (hΨreg u hu) (hbreg u hu)).trans
      (add_le_add (hΨ2 u hu) (mul_le_mul_of_nonneg_left (hb2 u hu) zero_le_two))
  have happrox : ∀ q ∈ D, dist (c⁻¹ • F q) (augmentedModel Ψ J Φb (η q)) ≤ eint + eb := by
    intro q hq
    have hz : ∀ b, b ≠ b₀ → (c⁻¹ • F q) (Sum.inr b) = 0 := by
      intro b hb
      rw [PiLp.smul_apply, hzero q hq b hb, smul_zero]
    exact (dist_eq_norm _ _).trans_le
      (norm_sub_augmentedModel_le (c⁻¹ • F q) Ψ Φb hJ (η q) hz (hint q hq) (hslot q hq))
  exact cloud_test_of_graph_coverage (M := M) (E := E)
    (H := DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) F η D (augmentedModel Ψ J Φb)
    (Pc.comp augIntProjCLM) (norm_comp_augIntProj_le Pc hPc)
    (comp_augIntProj_augmentedModel Pc hgraph J Φb) T hx
    (c := c) (r := r) (Γ := Γ) (sg := sg) (C := Cint + 2 * Cb) (e := eint + eb)
    hc hΓ hΓ1 hsg hsgΓ hC hsgC he0 heΓ hrlo hrhi hreg hsecond hlocal happrox hcover

theorem norm_planeBlockEmbed_sub_le (B B' : ℝ × ℝ) :
    ‖planeBlockEmbed B - planeBlockEmbed B'‖ ≤ 2 * ‖B - B'‖ := by
  rw [← map_sub]
  exact norm_planeBlockEmbed_le _

theorem bm_slot_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : ℝ}
    (hP : ∀ t, ‖fderiv ℝ boundaryBlock t‖ ≤ P) (cb : ℝ) {R : ℝ} (hR : 0 < R) (Ar : E →L[ℝ] ℝ)
    (z₀ z : E) {t ϑ : ℝ} (hval : |(t - cb) / R - Ar (z - z₀)| < ϑ) :
    ‖planeBlockEmbed (R⁻¹ • boundaryBlock t) -
        planeBlockEmbed (boundaryModel cb R Ar z₀ z)‖ ≤ 2 * (P * ϑ) :=
  (norm_planeBlockEmbed_sub_le _ _).trans (mul_le_mul_of_nonneg_left
    (boundaryModel_value_error hP cb hR Ar z₀ z hval) zero_le_two)

theorem bm_iteratedFDeriv_two_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ℝ} (hP2 : ∀ t, ‖fderiv ℝ (fderiv ℝ boundaryBlock) t‖ ≤ P) (cb : ℝ) {R : ℝ} (hR : 0 < R)
    {Ar : E →L[ℝ] ℝ} (hA : ‖Ar‖ ≤ 1) (z₀ u : E) :
    ‖iteratedFDeriv ℝ 2 (boundaryModel cb R Ar z₀) u‖ ≤ R * P := by
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  exact norm_fderiv_fderiv_boundaryModel_le hP2 cb hR hA z₀ u

theorem augmented_bm_cloud_test {M ι κ E : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E] {P : ℝ} (hP : ∀ t, ‖fderiv ℝ boundaryBlock t‖ ≤ P)
    (hP2 : ∀ t, ‖fderiv ℝ (fderiv ℝ boundaryBlock) t‖ ≤ P)
    (F : M → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) (η : M → E) (D : Set M)
    (Ψ : E → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) (cb : κ → ℝ) {R : ℝ} (hR : 0 < R) (Ar : κ → E →L[ℝ] ℝ)
    (z₀ : E) {b₀ : κ} (hA : ‖Ar b₀‖ ≤ 1) (Pc : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) →L[ℝ] E)
    (hPc : ∀ z, ‖Pc z‖ ≤ ‖z‖) (hgraph : ∀ u, Pc (Ψ u) = u)
    (T : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²))) {x : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)}
    (hx : x ∈ T) {r Γ sg Cint eint ϑ : ℝ} (hΓ : 0 < Γ) (hΓ1 : Γ < 1) (hsg : 0 < sg)
    (hsgΓ : sg < Γ / 200) (hCint : 0 < Cint) (hsgC : sg < Γ ^ 3 / (100 * (Cint + 2 * (R * P))))
    (heint : 0 ≤ eint) (hϑ : 0 ≤ ϑ) (heΓ : eint + 2 * (P * ϑ) < Γ * sg / 100)
    (hrlo : 3 * sg / 4 ≤ r / R) (hrhi : r / R ≤ 5 * sg / 4)
    (hΨreg : ∀ u ∈ closedBall (Pc (augIntProjCLM (R⁻¹ • x))) (r / R / Γ),
      ContDiffAt ℝ 2 Ψ u)
    (hΨ2 : ∀ u ∈ closedBall (Pc (augIntProjCLM (R⁻¹ • x))) (r / R / Γ),
      ‖iteratedFDeriv ℝ 2 Ψ u‖ ≤ Cint)
    (hlocal : ∀ y ∈ (fun z => R⁻¹ • z) '' T ∩ closedBall (R⁻¹ • x) (r / R / Γ),
      ∃ q ∈ D, R⁻¹ • F q = y ∧ Pc (augIntProjCLM y) = η q)
    (hzero : ∀ q ∈ D, ∀ b, b ≠ b₀ → F q (Sum.inr b) = 0)
    (hint : ∀ q ∈ D, ‖augIntProjCLM (R⁻¹ • F q) - Ψ (η q)‖ ≤ eint)
    (t : M → ℝ) (hslotF : ∀ q ∈ D, F q (Sum.inr b₀) = planeBlockEmbed (boundaryBlock (t q)))
    (hval : ∀ q ∈ D, |(t q - cb b₀) / R - Ar b₀ (η q - z₀)| < ϑ)
    (hcover : ∀ u ∈ closedBall (Pc (augIntProjCLM (R⁻¹ • x))) (r / R / Γ),
      ∃ q ∈ D, η q = u ∧ F q ∈ T) :
    hausdorffEDist (T ∩ ball x (r / Γ))
      ((AffineSubspace.mk' x (fderiv ℝ (augmentedModel Ψ {b₀} (bmBlocks cb R Ar z₀))
          (Pc (augIntProjCLM (R⁻¹ • x)))).range :
          Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²))) ∩ ball x (r / Γ)) ≤
        ENNReal.ofReal (Γ * r) := by
  classical
  have hmem : b₀ ∈ ({b₀} : Set κ) := rfl
  have hblk : augmentedBlocks {b₀} (bmBlocks cb R Ar z₀) b₀ =
      boundaryModel (cb b₀) R (Ar b₀) z₀ :=
    augmentedBlocks_of_mem _ hmem
  have hP0 : 0 ≤ P := nonneg_of_boundaryBlock_bound hP
  have hRP : 0 ≤ R * P := mul_nonneg hR.le hP0
  refine augmented_cloud_test F η D Ψ (bmBlocks cb R Ar z₀) subset_rfl Pc hPc hgraph T
    hx hR hΓ hΓ1 hsg hsgΓ hCint hRP hsgC
    (add_nonneg heint (mul_nonneg zero_le_two (mul_nonneg hP0 hϑ)))
    heΓ hrlo hrhi hΨreg (fun u _ => ?_) hΨ2 (fun u _ => ?_) hlocal hzero hint (fun q hq => ?_) hcover
  · rw [hblk]
    exact (contDiff_boundaryModel _ _ _ _).contDiffAt.of_le (by norm_num)
  · rw [hblk]
    exact bm_iteratedFDeriv_two_le hP2 _ hR hA z₀ u
  · rw [hblk, PiLp.smul_apply, hslotF q hq, ← map_smul]
    exact bm_slot_error hP (cb b₀) hR (Ar b₀) z₀ (η q) (hval q hq)

end Augmented

end DifferentialGeometry.Geometry.Collapse

end MoveBoundaryAugmentedCloudKernel

section MoveBoundaryPortStageTargets

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology InnerProductSpace
open DifferentialGeometry.Geometry.Metric.Approximation

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Generic

variable {κ : Type*} [DecidableEq κ] {V : κ → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]

variable [Fintype κ] [∀ i, FiniteDimensional ℝ (V i)]

end Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}
  {Lmax τ γ vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

variable (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁)

open Classical in
def stageTarget (st : Fin 3) : Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)) :=
  (DifferentialGeometry.Geometry.Metric.blockRestrict (stageTags L Z st)).range

open Classical in
theorem stage_target_star_projection (st : Fin 3) :
    (stageTarget L Z st).starProjection = DifferentialGeometry.Geometry.Metric.blockRestrict (stageTags L Z st) :=
  DifferentialGeometry.Geometry.Metric.blockRestrict_eq_starProjection _

open Classical in
theorem stage_target_star_projection_global_map (st : Fin 3) (p : X) :
    (stageTarget L Z st).starProjection (globalBlockMap L Z p) =
      projectedGlobalMap L Z (stageTags L Z st) p := by
  exact congrArg
    (fun f : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²) →L[ℝ]
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²) => f (globalBlockMap L Z p))
    (stage_target_star_projection L Z st)

variable {L Z} in
open Classical in
theorem mem_global_stage_target_iff {st : Fin 3} {v : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)} :
    v ∈ stageTarget L Z st ↔ DifferentialGeometry.Geometry.Metric.blockRestrict (stageTags L Z st) v = v :=
  DifferentialGeometry.Geometry.Metric.mem_range_blockRestrict_iff

end DifferentialGeometry.Geometry.Collapse

end MoveBoundaryPortStageTargets
