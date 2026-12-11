module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ContDiffOn
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Function Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Calculus

private theorem mem_thickening_sphere_of_abs_norm_sub_one_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {z : E} {δ : ℝ} (hz0 : z ≠ 0) (hz : |‖z‖ - 1| < δ) :
    z ∈ thickening δ (sphere (0 : E) 1) := by
  rw [mem_thickening_iff]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  refine ⟨‖z‖⁻¹ • z, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · rw [dist_eq_norm, show z - ‖z‖⁻¹ • z = (1 - ‖z‖⁻¹) • z by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs]
    have h : |1 - ‖z‖⁻¹| * ‖z‖ = |‖z‖ - 1| := by
      rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, sub_mul, one_mul, inv_mul_cancel₀ hn.ne']
    rw [h]
    exact hz

private theorem fderiv_apply_eq_zero_of_eqOn_unitSphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : E → ℝ} {c : ℝ}
    (hGc : ∀ y : E, ‖y‖ = 1 → G y = c) {x : E} (hx : ‖x‖ = 1) (hG : DifferentiableAt ℝ G x)
    {v : E} (hv : ⟪x, v⟫ = 0) : fderiv ℝ G x v = 0 := by
  by_cases hv0 : v = 0
  · rw [hv0, map_zero]
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  set w : E := ‖v‖⁻¹ • v with hwdef
  have hw1 : ‖w‖ = 1 := by
    rw [hwdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
  have hxw : ⟪x, w⟫ = 0 := by rw [hwdef, inner_smul_right, hv, mul_zero]
  let γ : ℝ → E := fun t => Real.cos t • x + Real.sin t • w
  have hγ1 : ∀ t, ‖γ t‖ = 1 := by
    intro t
    have : ‖γ t‖ ^ 2 = 1 := by
      change ‖Real.cos t • x + Real.sin t • w‖ ^ 2 = 1
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hxw, hx, hw1,
        Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_zero, mul_one, add_zero]
      rw [sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    have h0 : 0 ≤ ‖γ t‖ := norm_nonneg _
    nlinarith
  have hγ0 : γ 0 = x := by simp [γ]
  have hγd : HasDerivAt γ w 0 := by
    have h := ((Real.hasDerivAt_cos 0).smul_const x).add ((Real.hasDerivAt_sin 0).smul_const w)
    simp only [Real.sin_zero, neg_zero, zero_smul, Real.cos_zero, one_smul, zero_add] at h
    exact h
  have hcomp : HasDerivAt (G ∘ γ) (fderiv ℝ G x w) 0 := by
    have hG' : HasFDerivAt G (fderiv ℝ G x) (γ 0) := by rw [hγ0]; exact hG.hasFDerivAt
    exact hG'.comp_hasDerivAt 0 hγd
  have hconst : G ∘ γ = fun _ => c := by
    funext t
    exact hGc _ (hγ1 t)
  rw [hconst] at hcomp
  have hw0 : fderiv ℝ G x w = 0 := (hasDerivAt_const (0 : ℝ) c).unique hcomp |>.symm
  have hvw : v = ‖v‖ • w := by rw [hwdef, smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
  rw [hvw, map_smul, hw0, smul_zero]

private theorem fderiv_apply_self_ne_zero_of_eqOn_unitSphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : E → ℝ} {c : ℝ}
    (hGc : ∀ y : E, ‖y‖ = 1 → G y = c) {x : E} (hx : ‖x‖ = 1) (hG : DifferentiableAt ℝ G x)
    (hne : fderiv ℝ G x ≠ 0) : fderiv ℝ G x x ≠ 0 := by
  intro h0
  apply hne
  ext y
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have horth : ⟪x, y - ⟪x, y⟫ • x⟫ = 0 := by
    rw [inner_sub_right, inner_smul_right, hxx, mul_one, sub_self]
  have hdec : y = ⟪x, y⟫ • x + (y - ⟪x, y⟫ • x) := by abel
  rw [hdec, map_add, map_smul, h0, smul_zero, zero_add,
    fderiv_apply_eq_zero_of_eqOn_unitSphere hGc hx hG horth, zero_apply]

private theorem fderiv_norm_inv_apply_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : E} (hx : ‖x‖ = 1) :
    fderiv ℝ (fun z : E => ‖z‖⁻¹) x x = -1 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hN : DifferentiableAt ℝ (fun z : E => ‖z‖⁻¹) x :=
    ((contDiffAt_norm ℝ hx0 (n := 1)).inv (norm_ne_zero_iff.mpr hx0)).differentiableAt
      (by norm_num)
  have hcurve : HasDerivAt (fun t : ℝ => (1 + t) • x) x 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const x
    simp only [one_smul] at h
    exact h
  have hcomp : HasDerivAt ((fun z : E => ‖z‖⁻¹) ∘ fun t : ℝ => (1 + t) • x)
      (fderiv ℝ (fun z : E => ‖z‖⁻¹) x x) 0 := by
    have hN' : HasFDerivAt (fun z : E => ‖z‖⁻¹) (fderiv ℝ (fun z : E => ‖z‖⁻¹) x)
        ((fun t : ℝ => (1 + t) • x) 0) := by
      simp only [add_zero, one_smul]
      exact hN.hasFDerivAt
    exact hN'.comp_hasDerivAt 0 hcurve
  have hinv : HasDerivAt (fun t : ℝ => (1 + t)⁻¹) (-1) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_add 1).inv (by norm_num)
    simp only [id, add_zero, one_pow, div_one] at h
    exact h
  have hev : ((fun z : E => ‖z‖⁻¹) ∘ fun t : ℝ => (1 + t) • x) =ᶠ[𝓝 0]
      fun t : ℝ => (1 + t)⁻¹ := by
    have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + t := by
      have : (0 : ℝ) < 1 + 0 := by norm_num
      exact (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds this)
    filter_upwards [hpos] with t ht
    simp only [comp_apply, norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  exact (hinv.congr_of_eventuallyEq hev).unique hcomp |>.symm

private def polarMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → ℝ) (c κ : ℝ) (z : E) : E :=
  (1 + κ⁻¹ * (G z - c)) • (‖z‖⁻¹ • z)

private theorem polarMap_of_norm_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} {c κ : ℝ} {z : E} (hz : ‖z‖ = 1) (hGz : G z = c) :
    polarMap G c κ z = z := by
  simp [polarMap, hz, hGz]

private theorem norm_polarMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} {c κ : ℝ} {z : E} (hz : z ≠ 0)
    (h0 : 0 ≤ 1 + κ⁻¹ * (G z - c)) : ‖polarMap G c κ z‖ = 1 + κ⁻¹ * (G z - c) := by
  rw [polarMap, norm_smul, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), mul_one, Real.norm_eq_abs, abs_of_nonneg h0]

private theorem contDiffOn_polarMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : E → ℝ} (hG : ContDiff ℝ ∞ G) (c κ : ℝ) :
    ContDiffOn ℝ ∞ (polarMap G c κ) {z | z ≠ 0} := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  exact (contDiffAt_const.add (contDiffAt_const.mul (hG.contDiffAt.sub contDiffAt_const))).smul
    (((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id)

private theorem bijective_fderiv_polarMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : E → ℝ} {c κ : ℝ}
    (hGc : ∀ y : E, ‖y‖ = 1 → G y = c) {x : E} (hx : ‖x‖ = 1) (hG : DifferentiableAt ℝ G x)
    (hne : fderiv ℝ G x ≠ 0) (hκ : κ ≠ 0) :
    Bijective (fderiv ℝ (polarMap G c κ) x) := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  set N' := fderiv ℝ (fun z : E => ‖z‖⁻¹) x with hN'def
  have hN : HasFDerivAt (fun z : E => ‖z‖⁻¹) N' x :=
    (((contDiffAt_norm ℝ hx0 (n := 1)).inv (norm_ne_zero_iff.mpr hx0)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hn : HasFDerivAt (fun z : E => ‖z‖⁻¹ • z)
      (‖x‖⁻¹ • ContinuousLinearMap.id ℝ E + N'.smulRight x) x :=
    hN.fun_smul (hasFDerivAt_id x)
  have hk : HasFDerivAt (fun z => 1 + κ⁻¹ * (G z - c)) (κ⁻¹ • fderiv ℝ G x) x :=
    ((hG.hasFDerivAt.sub_const c).const_mul κ⁻¹).const_add 1
  have hh := hk.fun_smul hn
  have hL : ∀ y : E, fderiv ℝ (polarMap G c κ) x y =
      y + (N' y + κ⁻¹ * fderiv ℝ G x y) • x := by
    intro y
    rw [show polarMap G c κ = fun z => (1 + κ⁻¹ * (G z - c)) • (‖z‖⁻¹ • z) from rfl,
      hh.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, hGc x hx, sub_self,
      mul_zero, add_zero, one_smul, hx, inv_one, smul_eq_mul]
    rw [add_smul, add_assoc]
  have hLx : fderiv ℝ (polarMap G c κ) x x = (κ⁻¹ * fderiv ℝ G x x) • x := by
    rw [hL, hN'def, fderiv_norm_inv_apply_self hx]
    rw [show x + (-1 + κ⁻¹ * fderiv ℝ G x x) • x = (κ⁻¹ * fderiv ℝ G x x) • x + (x - x) by
      rw [add_smul, neg_one_smul]; abel, sub_self, add_zero]
  have hax : κ⁻¹ * fderiv ℝ G x x ≠ 0 :=
    mul_ne_zero (inv_ne_zero hκ) (fderiv_apply_self_ne_zero_of_eqOn_unitSphere hGc hx hG hne)
  have hinj : Injective (fderiv ℝ (polarMap G c κ) x) := by
    refine (injective_iff_map_eq_zero (fderiv ℝ (polarMap G c κ) x)).mpr ?_
    intro y hy
    set t : ℝ := -(N' y + κ⁻¹ * fderiv ℝ G x y) with htdef
    have hyt : y = t • x := by
      rw [hL] at hy
      rw [htdef, neg_smul, eq_neg_iff_add_eq_zero]
      exact hy
    rw [hyt, map_smul, hLx, smul_smul] at hy
    have ht0 : t * (κ⁻¹ * fderiv ℝ G x x) = 0 := by
      by_contra hne'
      exact hx0 ((smul_eq_zero.mp hy).resolve_left hne')
    have ht : t = 0 := (mul_eq_zero.mp ht0).resolve_right hax
    rw [hyt, ht, zero_smul]
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (polarMap G c κ) x).toLinearMap)).mp hinj⟩

private theorem contDiffOn_polarMap_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : E → ℝ} {W : Set E} (hW : IsOpen W)
    (hG : ContDiffOn ℝ ∞ G W) (c κ : ℝ) :
    ContDiffOn ℝ ∞ (polarMap G c κ) (W ∩ {z | z ≠ 0}) := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  exact (contDiffAt_const.add (contDiffAt_const.mul
    ((hG.contDiffAt (hW.mem_nhds hz.1)).sub contDiffAt_const))).smul
    (((contDiffAt_norm ℝ hz.2).inv (norm_ne_zero_iff.mpr hz.2)).smul contDiffAt_id)

theorem exists_polar_normal_form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {G : E → ℝ} {W : Set E} (hW : IsOpen W)
    (hSW : sphere (0 : E) 1 ⊆ W) (hG : ContDiffOn ℝ ∞ G W) {c : ℝ}
    (hGc : ∀ y : E, ‖y‖ = 1 → G y = c) (hle : ∀ y ∈ W, ‖y‖ ≤ 1 → G y ≤ c)
    (hreg : ∀ y : E, ‖y‖ = 1 → fderiv ℝ G y ≠ 0) {κ : ℝ} (hκ : 0 < κ) :
    ∃ F : PartialDiffeomorph (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) E E ∞,
      sphere (0 : E) 1 ⊆ F.source ∧ EqOn F id (sphere (0 : E) 1) ∧
      (∀ w ∈ F.source, F w ∈ W ∧ G (F w) = c + κ * (‖w‖ - 1)) ∧
      MapsTo F ((ball (0 : E) 1)ᶜ ∩ F.source) (ball (0 : E) 1)ᶜ := by
  let h := polarMap G c κ
  have hW0 : IsOpen (W ∩ {z : E | z ≠ 0}) := hW.inter isOpen_ne
  have hhd : ContDiffOn ℝ ∞ h (W ∩ {z : E | z ≠ 0}) :=
    contDiffOn_polarMap_of_contDiffOn hW hG c κ
  have hhs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ h (W ∩ {z : E | z ≠ 0}) := hhd.contMDiffOn
  have hGd : ∀ x ∈ W, DifferentiableAt ℝ G x := fun x hx =>
    (hG.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ h (sphere (0 : E) 1) := by
    intro x
    have hx : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    have hx0 : (x : E) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx
      exact zero_ne_one hx
    have hxW : (x : E) ∈ W := hSW x.2
    have hbij := bijective_fderiv_polarMap hGc hx (hGd x hxW) (hreg x hx) hκ.ne'
    let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ h x)
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
    have hd : DifferentiableAt ℝ h x :=
      (hhd.contDiffAt (hW0.mem_nhds ⟨hxW, hx0⟩)).differentiableAt (by simp)
    exact DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
      h hhs hW0 x ⟨hxW, hx0⟩ A
      hd.hasFDerivAt.hasMFDerivAt
  have hhS : ∀ x : E, ‖x‖ = 1 → h x = x :=
    fun x hx => polarMap_of_norm_eq_one hx (hGc x hx)
  have hinjS : InjOn h (sphere (0 : E) 1) := by
    intro x hx y hy hxy
    rwa [hhS x (mem_sphere_zero_iff_norm.mp hx), hhS y (mem_sphere_zero_iff_norm.mp hy)] at hxy
  obtain ⟨φ, hφs, hφh⟩ :=
    DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
      hloc (isCompact_sphere _ _) (NormedSpace.sphere_nonempty.mpr zero_le_one) hinjS
  have hO₁ : IsOpen (W ∩ G ⁻¹' ball c (κ / 2)) :=
    hG.continuousOn.isOpen_inter_preimage hW isOpen_ball
  have hSO₁ : sphere (0 : E) 1 ⊆ W ∩ G ⁻¹' ball c (κ / 2) := by
    intro x hx
    refine ⟨hSW hx, ?_⟩
    change dist (G x) c < κ / 2
    rw [hGc x (mem_sphere_zero_iff_norm.mp hx), dist_self]
    linarith
  obtain ⟨δ₁', hδ₁', hthick₁⟩ :=
    (isCompact_sphere (0 : E) 1).exists_thickening_subset_open hO₁ hSO₁
  set δ₁ := min δ₁' (1 / 2) with hδ₁def
  have hδ₁ : 0 < δ₁ := lt_min hδ₁' (by norm_num)
  let Ann : Set E := {z | |‖z‖ - 1| < δ₁}
  have hAnn : IsOpen Ann :=
    isOpen_lt ((continuous_norm.sub continuous_const).abs) continuous_const
  have hAnnp : ∀ z ∈ Ann, z ≠ 0 ∧ z ∈ W ∧ |G z - c| < κ / 2 := by
    intro z hz
    have hz' : |‖z‖ - 1| < δ₁ := hz
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hz'
      norm_num at hz'
      linarith [min_le_right δ₁' (1 / 2)]
    have hmem := hthick₁ (mem_thickening_sphere_of_abs_norm_sub_one_lt hz0
      (hz'.trans_le (min_le_left _ _)))
    refine ⟨hz0, hmem.1, ?_⟩
    have h2 : dist (G z) c < κ / 2 := hmem.2
    rwa [Real.dist_eq] at h2
  have hSAnn : sphere (0 : E) 1 ⊆ Ann := by
    intro x hx
    change |‖x‖ - 1| < δ₁
    rw [mem_sphere_zero_iff_norm.mp hx, sub_self, abs_zero]
    exact hδ₁
  have hpos : ∀ z ∈ Ann, 0 ≤ 1 + κ⁻¹ * (G z - c) := by
    intro z hz
    have h1 := (abs_lt.mp (hAnnp z hz).2.2).1
    have h2 : -(κ / 2) * κ⁻¹ ≤ (G z - c) * κ⁻¹ :=
      mul_le_mul_of_nonneg_right h1.le (inv_pos.mpr hκ).le
    have h3 : -(κ / 2) * κ⁻¹ = -(1 / 2) := by field_simp
    rw [h3] at h2
    linarith [mul_comm (G z - c) κ⁻¹]
  let φA := DifferentialGeometry.Topology.PartialDiffeomorph.restrict φ Ann hAnn
  have hφAapp : ∀ z, φA z = h z := fun z => congrFun hφh z
  let F := φA.symm
  have hSsrc : ∀ x ∈ sphere (0 : E) 1, x ∈ φA.source :=
    fun x hx => ⟨hφs hx, hSAnn hx⟩
  have hSF : sphere (0 : E) 1 ⊆ F.source := by
    intro x hx
    have h1 := φA.toPartialEquiv.map_source (hSsrc x hx)
    change φA x ∈ φA.target at h1
    rw [hφAapp, hhS x (mem_sphere_zero_iff_norm.mp hx)] at h1
    exact h1
  have hFfix : EqOn F id (sphere (0 : E) 1) := by
    intro x hx
    have h1 := φA.toPartialEquiv.left_inv (hSsrc x hx)
    change φA.symm (φA x) = x at h1
    rw [hφAapp, hhS x (mem_sphere_zero_iff_norm.mp hx)] at h1
    exact h1
  have hFspec : ∀ w ∈ F.source, F w ∈ φ.source ∧ F w ∈ Ann ∧ h (F w) = w := by
    intro w hw
    have h1 := φA.toPartialEquiv.map_target hw
    have h2 := φA.toPartialEquiv.right_inv hw
    change φA (F w) = w at h2
    rw [hφAapp] at h2
    exact ⟨h1.1, h1.2, h2⟩
  have hnorm : ∀ w ∈ F.source, ‖w‖ = 1 + κ⁻¹ * (G (F w) - c) := by
    intro w hw
    obtain ⟨-, hzA, hhz⟩ := hFspec w hw
    have h1 := norm_polarMap (κ := κ) (hAnnp _ hzA).1 (hpos _ hzA)
    change ‖h (F w)‖ = _ at h1
    rw [hhz] at h1
    exact h1
  refine ⟨F, hSF, hFfix, ?_, ?_⟩
  · intro w hw
    refine ⟨(hAnnp _ (hFspec w hw).2.1).2.1, ?_⟩
    rw [hnorm w hw]
    field_simp
    ring
  · rintro w ⟨hw1, hws⟩
    obtain ⟨hzφ, hzA, -⟩ := hFspec w hws
    intro hzb
    have hz1 : ‖F w‖ < 1 := mem_ball_zero_iff.mp hzb
    have : 1 ≤ ‖w‖ := by
      by_contra hcon
      exact hw1 (mem_ball_zero_iff.mpr (lt_of_not_ge hcon))
    obtain ⟨hz0, hzW, -⟩ := hAnnp _ hzA
    have hGz : G (F w) ≤ c := hle _ hzW hz1.le
    have := hnorm w hws
    have hGz' : G (F w) = c := by
      have hk : 0 < κ⁻¹ := inv_pos.mpr hκ
      have h1 : 0 ≤ κ⁻¹ * (G (F w) - c) := by linarith
      have h2 : 0 ≤ G (F w) - c :=
        nonneg_of_mul_nonneg_right (by linarith [mul_comm κ⁻¹ (G (F w) - c)]) hk
      linarith
    set n := ‖F w‖⁻¹ • F w with hndef
    have hn1 : ‖n‖ = 1 := by
      rw [hndef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
    have hhz' : h (F w) = n := by
      change polarMap G c κ (F w) = n
      rw [polarMap, hGz', sub_self, mul_zero, add_zero, one_smul]
    have hnφ : n ∈ φ.source := hφs (mem_sphere_zero_iff_norm.mpr hn1)
    have heq : F w = n := by
      apply φ.toPartialEquiv.injOn hzφ hnφ
      rw [hφh, hhz', hhS n hn1]
    have : ‖F w‖ = 1 := by rw [heq, hn1]
    linarith

end DifferentialGeometry.Analysis.Calculus
