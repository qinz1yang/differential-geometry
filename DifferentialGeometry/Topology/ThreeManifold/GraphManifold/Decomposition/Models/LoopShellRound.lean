module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopComplement
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopShell
public import DifferentialGeometry.Analysis.Calculus.Derivative.Radial
public import DifferentialGeometry.Topology.Manifold.LinearChartMaps
public import DifferentialGeometry.Analysis.Calculus.Cutoff.SmoothTransition

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def shellCoreRadius : ℝ := Real.sqrt (7 / 4)

private theorem shellCoreRadius_pos : 0 < shellCoreRadius := by
  apply Real.sqrt_pos.mpr
  norm_num

private theorem shellCoreRadius_sq : shellCoreRadius ^ 2 = 7 / 4 :=
  Real.sq_sqrt (by norm_num)

private theorem shellCoreRadius_gt : 21 / 16 < shellCoreRadius := by
  nlinarith [shellCoreRadius_pos, shellCoreRadius_sq]

def shellOuterFactor (r : ℝ) : ℝ :=
  (1 - Real.smoothTransition (16 * (r - 5 / 4))) +
    Real.smoothTransition (16 * (r - 5 / 4)) * (shellCoreRadius - r)

private theorem shellOuterFactor_eq_profile (r : ℝ) :
    shellOuterFactor r =
      (1 - Real.smoothTransition ((r - 5 / 4) / (21 / 16 - 5 / 4))) +
        Real.smoothTransition ((r - 5 / 4) / (21 / 16 - 5 / 4)) *
          (shellCoreRadius - r) := by
  rw [shellOuterFactor]
  have harg : (r - 5 / 4) / (21 / 16 - 5 / 4) = 16 * (r - 5 / 4) := by
    field_simp
    ring
  rw [harg]

private theorem shellOuterFactor_small {r : ℝ} (hr : r ≤ 5 / 4) : shellOuterFactor r = 1 := by
  rw [shellOuterFactor_eq_profile]
  exact (Real.smoothTransition.affineProfile (a := 5 / 4) (b := 21 / 16)
    (c := shellCoreRadius) (by norm_num) shellCoreRadius_gt.le).2.1 r hr

private theorem shellOuterFactor_large {r : ℝ} (hr : 21 / 16 ≤ r) :
    shellOuterFactor r = shellCoreRadius - r := by
  rw [shellOuterFactor_eq_profile]
  exact (Real.smoothTransition.affineProfile (a := 5 / 4) (b := 21 / 16)
    (c := shellCoreRadius) (by norm_num) shellCoreRadius_gt.le).2.2.1 r hr

private theorem shellOuterFactor_pos {r : ℝ} (hr : r < shellCoreRadius) :
    0 < shellOuterFactor r := by
  rw [shellOuterFactor_eq_profile]
  exact (Real.smoothTransition.affineProfile (a := 5 / 4) (b := 21 / 16)
    (c := shellCoreRadius) (by norm_num) shellCoreRadius_gt.le).2.2.2.1 r hr

private theorem shellOuterFactor_zero : shellOuterFactor shellCoreRadius = 0 := by
  rw [shellOuterFactor_large shellCoreRadius_gt.le, sub_self]

private theorem shellOuterFactor_zero_iff {r : ℝ} :
    shellOuterFactor r = 0 ↔ r = shellCoreRadius := by
  rw [shellOuterFactor_eq_profile]
  exact (Real.smoothTransition.affineProfile (a := 5 / 4) (b := 21 / 16)
    (c := shellCoreRadius) (by norm_num) shellCoreRadius_gt.le).2.2.2.2 r

private theorem shellOuterFactor_nonneg {r : ℝ} (hr : r ≤ shellCoreRadius) :
    0 ≤ shellOuterFactor r := by
  rcases lt_or_eq_of_le hr with hl | he
  · exact (shellOuterFactor_pos hl).le
  · rw [he, shellOuterFactor_zero]

private theorem shellScalar_nonpos_iff {r : ℝ} :
    16 * (1 - r) * shellOuterFactor r ≤ 0 ↔ 1 ≤ r ∧ r ≤ shellCoreRadius := by
  constructor
  · intro h
    have h1 : 1 ≤ r := by
      by_contra hn
      have hr : r < 1 := not_le.mp hn
      have hf : 0 < shellOuterFactor r := shellOuterFactor_pos (by
        linarith [shellCoreRadius_gt])
      have hp : 0 < 16 * (1 - r) * shellOuterFactor r := mul_pos (by linarith) hf
      linarith
    have h2 : r ≤ shellCoreRadius := by
      by_contra hn
      have hr : shellCoreRadius < r := not_le.mp hn
      have hf : shellOuterFactor r < 0 := by
        rw [shellOuterFactor_large (by linarith [shellCoreRadius_gt])]
        linarith
      have hp : 0 < 16 * (1 - r) * shellOuterFactor r :=
        mul_pos_of_neg_of_neg (by linarith [shellCoreRadius_gt]) hf
      linarith
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (shellOuterFactor_nonneg h2)

def loopModelRadius (z : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 - loopInnerRounding z / 16

private theorem loopModelRadius_eq_sqrt (z : EuclideanSpace ℝ (Fin 2)) :
    loopModelRadius z = Real.sqrt (2 * (1 - ‖z‖ ^ 2)) := by
  rw [loopModelRadius, loopInnerRounding]
  ring

private theorem modelRadius_nonneg (z : EuclideanSpace ℝ (Fin 2)) : 0 ≤ loopModelRadius z := by
  rw [loopModelRadius_eq_sqrt]
  exact Real.sqrt_nonneg _

private theorem loopModelRadius_sq {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ < 1) :
    loopModelRadius z ^ 2 = 2 * (1 - ‖z‖ ^ 2) := by
  rw [loopModelRadius_eq_sqrt, Real.sq_sqrt]
  nlinarith [norm_nonneg z]

private theorem innerRounding_eq_radius (z : EuclideanSpace ℝ (Fin 2)) :
    loopInnerRounding z = 16 * (1 - loopModelRadius z) := by
  rw [loopModelRadius]
  ring

private theorem loopModelRadius_smooth : ContDiffOn ℝ ∞ loopModelRadius {z | ‖z‖ < 1} :=
  contDiffOn_const.sub (loopInnerRounding_smooth.div_const 16)

def loopShellRounding (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  loopInnerRounding z * shellOuterFactor (loopModelRadius z)

private theorem loopShellRounding_inner (z : EuclideanSpace ℝ (Fin 2))
    (hr : loopModelRadius z ≤ 5 / 4) :
    loopShellRounding z = 16 * (1 - loopModelRadius z) := by
  rw [loopShellRounding, shellOuterFactor_small hr, mul_one]
  exact innerRounding_eq_radius z

private theorem loopShellRounding_outer (z : EuclideanSpace ℝ (Fin 2))
    (hr : 21 / 16 ≤ loopModelRadius z) :
    loopShellRounding z = 16 * (1 - loopModelRadius z) *
      (Real.sqrt (7 / 4) - loopModelRadius z) := by
  rw [loopShellRounding, shellOuterFactor_large hr, innerRounding_eq_radius]
  rfl

private theorem loopShellRounding_smooth :
    ContDiffOn ℝ ∞ loopShellRounding {z | ‖z‖ < 1} := by
  have hshell : ContDiff ℝ ∞ shellOuterFactor := by
    rw [show shellOuterFactor = fun r =>
        (1 - Real.smoothTransition ((r - 5 / 4) / (21 / 16 - 5 / 4))) +
          Real.smoothTransition ((r - 5 / 4) / (21 / 16 - 5 / 4)) *
            (shellCoreRadius - r) from funext shellOuterFactor_eq_profile]
    exact (Real.smoothTransition.affineProfile (a := 5 / 4) (b := 21 / 16)
      (c := shellCoreRadius) (by norm_num) shellCoreRadius_gt.le).1
  exact loopInnerRounding_smooth.mul (hshell.comp_contDiffOn loopModelRadius_smooth)

private theorem loopShellRounding_corner (b : Bool) (v : ℝ × ℝ) (hv : v ∈ rimBox 2) :
    loopShellRounding (loopCornerChart b v) = -standardRimRounding v := by
  have hr : loopModelRadius (loopCornerChart b v) < 9 / 8 := by
    rw [loopModelRadius, loopInnerRounding_corner b v hv]
    have hs := (standardRimRounding_le_min v).trans (min_le_left v.1 v.2)
    linarith [(abs_lt.mp hv.1).2]
  rw [loopShellRounding, shellOuterFactor_small (by linarith [hr]), mul_one]
  exact loopInnerRounding_corner b v hv

theorem loopShellRounding_source {z : EuclideanSpace ℝ (Fin 2)}
    (hz : loopShellRounding z ≤ 0) : ‖z‖ < 1 := by
  by_contra hn
  have hh : 1 ≤ ‖z‖ := not_lt.mp hn
  have ha : 2 * (1 - ‖z‖ ^ 2) ≤ 0 := by nlinarith
  have hr : loopModelRadius z = 0 := by
    rw [loopModelRadius_eq_sqrt]
    exact Real.sqrt_eq_zero'.mpr ha
  rw [loopShellRounding, innerRounding_eq_radius, hr,
    shellOuterFactor_small (by norm_num : (0 : ℝ) ≤ 5 / 4)] at hz
  norm_num at hz

theorem loopShellRounding_sublevel : {z | loopShellRounding z ≤ 0} = loopShellBase := by
  ext z
  constructor
  · intro hz
    change loopShellRounding z ≤ 0 at hz
    have hsrc := loopShellRounding_source hz
    have hs := loopModelRadius_sq hsrc
    have hn := modelRadius_nonneg z
    rw [loopShellRounding, innerRounding_eq_radius, shellScalar_nonpos_iff] at hz
    have hm := mul_nonneg (sub_nonneg.mpr hz.2)
      (add_nonneg shellCoreRadius_pos.le hn)
    change 1 / 8 ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1 / 2
    constructor <;> nlinarith [shellCoreRadius_sq, hz.1]
  · intro hz
    have hsrc := loopShellBase_source hz
    have hs := loopModelRadius_sq hsrc
    have hn := modelRadius_nonneg z
    change 1 / 8 ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1 / 2 at hz
    change loopShellRounding z ≤ 0
    rw [loopShellRounding, innerRounding_eq_radius, shellScalar_nonpos_iff]
    constructor <;> nlinarith [shellCoreRadius_sq, shellCoreRadius_pos, hz.1, hz.2]

theorem loopShellRounding_zero_iff {z : EuclideanSpace ℝ (Fin 2)} :
    loopShellRounding z = 0 ↔ ‖z‖ ^ 2 = 1 / 2 ∨ ‖z‖ ^ 2 = 1 / 8 := by
  constructor
  · intro hz
    have hsrc := loopShellRounding_source hz.le
    have hs := loopModelRadius_sq hsrc
    rw [loopShellRounding, mul_eq_zero] at hz
    rcases hz with hi | ho
    · exact Or.inl ((loopInnerRounding_zero_iff hsrc).mp hi)
    · have hr := shellOuterFactor_zero_iff.mp ho
      rw [hr, shellCoreRadius_sq] at hs
      exact Or.inr (by linarith)
  · intro hz
    rcases hz with hi | ho
    · have hsrc : ‖z‖ < 1 := by nlinarith [norm_nonneg z]
      rw [loopShellRounding, (loopInnerRounding_zero_iff hsrc).mpr hi, zero_mul]
    · have hr : loopModelRadius z = shellCoreRadius := by
        rw [loopModelRadius_eq_sqrt, ho]
        congr 1
        norm_num [shellCoreRadius]
      rw [loopShellRounding, hr, shellOuterFactor_zero, mul_zero]

private theorem loopShellRounding_compact : IsCompact {z | loopShellRounding z ≤ 0} := by
  rw [loopShellRounding_sublevel]
  have hc : IsClosed loopShellBase :=
    (isClosed_le continuous_const (continuous_norm.pow 2)).inter
      (isClosed_le (continuous_norm.pow 2) continuous_const)
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).of_isClosed_subset hc
    (fun z hz => mem_closedBall_zero_iff.mpr (loopShellBase_source hz).le)

private theorem radialNorm_deriv (z : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s : ℝ => ‖s • z‖ ^ 2) (2 * ‖z‖ ^ 2) 1 := by
  have h : HasDerivAt (fun s : ℝ => s ^ 2 * ‖z‖ ^ 2) (2 * ‖z‖ ^ 2) 1 :=
    ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖z‖ ^ 2)).congr_deriv (by norm_num)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards with s
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem radialRadius_deriv {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ < 1) :
    HasDerivAt (fun s : ℝ => loopModelRadius (s • z))
      (-2 * ‖z‖ ^ 2 / loopModelRadius z) 1 := by
  have hp : 0 < 2 * (1 - ‖z‖ ^ 2) := by nlinarith [norm_nonneg z]
  have ha : HasDerivAt (fun s : ℝ => 2 * (1 - ‖s • z‖ ^ 2)) (-4 * ‖z‖ ^ 2) 1 :=
    (((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (radialNorm_deriv z)).const_mul 2).congr_deriv
      (by ring)
  have hd := ha.sqrt (by simpa only [one_smul] using hp.ne')
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with s
    rw [loopModelRadius_eq_sqrt]
  · simp only [one_smul]
    rw [loopModelRadius_eq_sqrt]
    ring

private theorem loopShellRounding_regular {z : EuclideanSpace ℝ (Fin 2)}
    (hz : loopShellRounding z = 0) : fderiv ℝ loopShellRounding z ≠ 0 := by
  have hsrc := loopShellRounding_source hz.le
  have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 2) | ‖w‖ < 1} :=
    isOpen_lt continuous_norm continuous_const
  have hdiff : DifferentiableAt ℝ loopShellRounding z :=
    (loopShellRounding_smooth.contDiffAt (hopen.mem_nhds hsrc)).differentiableAt (by simp)
  have hRadius := radialRadius_deriv hsrc
  rcases loopShellRounding_zero_iff.mp hz with hi | ho
  · have hr : loopModelRadius z = 1 := by
      rw [loopModelRadius_eq_sqrt]
      have ha : (2 : ℝ) * (1 - ‖z‖ ^ 2) = 1 := by rw [hi]; norm_num
      rw [ha, Real.sqrt_one]
    have hd : HasDerivAt (fun s : ℝ => loopModelRadius (s • z)) (-1) 1 :=
      hRadius.congr_deriv (by rw [hi, hr]; norm_num)
    have hpoly : HasDerivAt (fun s : ℝ => 16 * (1 - loopModelRadius (s • z))) 16 1 :=
      (((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub hd).const_mul 16).congr_deriv (by norm_num)
    have hnear : ∀ᶠ s in 𝓝 (1 : ℝ), loopModelRadius (s • z) < 5 / 4 :=
      hd.continuousAt.eventually (Iio_mem_nhds (by
        change loopModelRadius ((1 : ℝ) • z) < 5 / 4
        rw [one_smul, hr]
        norm_num))
    have hphi : HasDerivAt (fun s : ℝ => loopShellRounding (s • z)) 16 1 :=
      hpoly.congr_of_eventuallyEq (by
        filter_upwards [hnear] with s hs
        exact loopShellRounding_inner (s • z) hs.le)
    exact DifferentialGeometry.fderiv_ne_zero_of_hasDerivAt_smul hdiff hphi (by norm_num)
  · have hsq := loopModelRadius_sq hsrc
    rw [ho] at hsq
    have hn : 0 ≤ loopModelRadius z := by
      rw [loopModelRadius_eq_sqrt]
      exact Real.sqrt_nonneg _
    have hgt : 21 / 16 < loopModelRadius z := by nlinarith
    have hpos : 0 < loopModelRadius z := by linarith
    have hr : loopModelRadius z = Real.sqrt (7 / 4) := by
      rw [loopModelRadius_eq_sqrt, ho]
      congr 1
      norm_num
    have hpoly : HasDerivAt
        (fun s : ℝ => 16 * (1 - loopModelRadius (s • z)) *
          (Real.sqrt (7 / 4) - loopModelRadius (s • z)))
        (16 * (1 - loopModelRadius z) * (2 * ‖z‖ ^ 2 / loopModelRadius z)) 1 :=
      ((((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub hRadius).const_mul 16).mul
        ((hasDerivAt_const (1 : ℝ) (Real.sqrt (7 / 4))).sub hRadius)).congr_deriv (by
          simp only [Pi.sub_apply, one_smul, ← hr]
          ring)
    have hnear : ∀ᶠ s in 𝓝 (1 : ℝ), 21 / 16 < loopModelRadius (s • z) :=
      hRadius.continuousAt.eventually (Ioi_mem_nhds (by
        change 21 / 16 < loopModelRadius ((1 : ℝ) • z)
        rwa [one_smul]))
    have hphi : HasDerivAt (fun s : ℝ => loopShellRounding (s • z))
        (16 * (1 - loopModelRadius z) * (2 * ‖z‖ ^ 2 / loopModelRadius z)) 1 :=
      hpoly.congr_of_eventuallyEq (by
        filter_upwards [hnear] with s hs
        exact loopShellRounding_outer (s • z) hs.le)
    have hdne : 16 * (1 - loopModelRadius z) *
        (2 * ‖z‖ ^ 2 / loopModelRadius z) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by linarith))
        (ne_of_gt (div_pos (by rw [ho]; norm_num) hpos))
    exact DifferentialGeometry.fderiv_ne_zero_of_hasDerivAt_smul hdiff hphi hdne

def loopCircleBase : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{z | ‖z‖ < 1}, isOpen_lt continuous_norm continuous_const⟩

def loopCircleDomain : TopologicalSpace.Opens SphereCarrier.{0} :=
  ⟨{p | sphereFirst p ≠ 0}, isOpen_ne.preimage contMDiff_sphereFirst.continuous⟩

theorem loopCircleBase_nonempty : Nonempty loopCircleBase :=
  ⟨⟨0, by change ‖(0 : EuclideanSpace ℝ (Fin 2))‖ < 1; norm_num⟩⟩

def bundleForward (p : loopCircleDomain) : loopCircleBase × Circle :=
  (⟨(loopCircleCoordinates.symm p.val).1, loopCircleCoordinates.symm.map_source p.2⟩,
    (loopCircleCoordinates.symm p.val).2)

def bundleInverse (p : loopCircleBase × Circle) : loopCircleDomain :=
  ⟨loopCircleCoordinates (p.1.val, p.2), loopCircleCoordinates.map_source p.1.2⟩

theorem bundleForward_smooth :
    ContMDiff (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ bundleForward := by
  have hh : ContMDiff (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞
      (fun p : loopCircleDomain => loopCircleCoordinates.symm p.val) := by
    intro p
    exact (loopCircleCoordinates.symm.contMDiffOn_toFun.contMDiffAt
      (loopCircleCoordinates.open_target.mem_nhds p.2)).comp p
      contMDiff_subtype_val.contMDiffAt
  have hf : ContMDiff (𝓡 3) (𝓡 2) ∞ (fun p : loopCircleDomain => (bundleForward p).1) :=
    (ContMDiff.subtypeVal_comp_iff loopCircleBase _).mp (contMDiff_fst.comp hh)
  exact hf.prodMk (contMDiff_snd.comp hh)

theorem bundleInverse_smooth :
    ContMDiff ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ bundleInverse := by
  have hi : ContMDiff ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) ∞
      (fun p : loopCircleBase × Circle => (p.1.val, p.2)) :=
    (contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd
  have hh : ContMDiff ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞
      (fun p : loopCircleBase × Circle => loopCircleCoordinates (p.1.val, p.2)) := by
    intro p
    have hp : (p.1.val, p.2) ∈ loopCircleCoordinates.source := p.1.2
    have hat : ContMDiffAt ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞
        (fun q : EuclideanSpace ℝ (Fin 2) × Circle => loopCircleCoordinates q)
        (p.1.val, p.2) :=
      loopCircleCoordinates.contMDiffOn_toFun.contMDiffAt
        (loopCircleCoordinates.open_source.mem_nhds hp)
    exact hat.comp p (hi p)
  exact (ContMDiff.subtypeVal_comp_iff loopCircleDomain _).mp hh

def loopCircleBundle : loopCircleDomain
    ≃ₘ⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ (loopCircleBase × Circle) where
  toFun := bundleForward
  invFun := bundleInverse
  left_inv := by
    intro p
    apply Subtype.ext
    exact loopCircleCoordinates.right_inv p.2
  right_inv := by
    intro p
    have hp : (p.1.val, p.2) ∈ loopCircleCoordinates.source := p.1.2
    have hh : loopCircleCoordinates.symm (loopCircleCoordinates (p.1.val, p.2)) =
        (p.1.val, p.2) := loopCircleCoordinates.left_inv hp
    apply Prod.ext
    · apply Subtype.ext
      change (loopCircleCoordinates.symm (loopCircleCoordinates (p.1.val, p.2))).1 = p.1.val
      exact congrArg Prod.fst hh
    · change (loopCircleCoordinates.symm (loopCircleCoordinates (p.1.val, p.2))).2 = p.2
      exact congrArg Prod.snd hh
  contMDiff_toFun := bundleForward_smooth
  contMDiff_invFun := bundleInverse_smooth

def loopCircleProjection : C(loopCircleDomain, loopCircleBase) :=
  ⟨fun p => (loopCircleBundle p).1, continuous_fst.comp loopCircleBundle.continuous⟩

theorem loopCircleProjection_smooth : ContMDiff (𝓡 3) (𝓡 2) ∞ loopCircleProjection :=
  contMDiff_fst.comp loopCircleBundle.contMDiff

theorem loopCircleProjection_submersion (p : loopCircleDomain) :
    Surjective (mfderiv (𝓡 3) (𝓡 2) loopCircleProjection p) := by
  obtain ⟨e, he⟩ := loopCircleBundle.isInvertible_mfderiv (x := p) (by simp)
  have hb : Bijective (mfderiv (𝓡 3) ((𝓡 2).prod (𝓡 1)) loopCircleBundle p) := by
    rw [← he, ContinuousLinearEquiv.coe_coe]
    exact e.bijective
  change Surjective (mfderiv (𝓡 3) (𝓡 2) (Prod.fst ∘ loopCircleBundle) p)
  rw [mfderiv_comp p mdifferentiableAt_fst (loopCircleBundle.mdifferentiable (by simp) p),
    mfderiv_fst]
  change Surjective fun w =>
    (mfderiv (𝓡 3) ((𝓡 2).prod (𝓡 1)) loopCircleBundle p w).1
  intro v
  obtain ⟨w, hw⟩ := hb.surjective (v, 0)
  exact ⟨w, congrArg Prod.fst hw⟩

theorem loopCircleProjection_fibre (z : loopCircleBase) :
    Subtype.val '' (loopCircleProjection ⁻¹' {z}) =
      loopCircleCoordinates '' ({z.val} ×ˢ Set.univ) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hz : (loopCircleBundle q).1 = z := hq
    refine ⟨(z.val, (loopCircleBundle q).2), ⟨rfl, trivial⟩, ?_⟩
    have he : loopCircleBundle.symm (z, (loopCircleBundle q).2) = q := by
      rw [← hz]
      exact loopCircleBundle.symm_apply_apply q
    exact congrArg Subtype.val he
  · rintro ⟨⟨w, θ⟩, hw, rfl⟩
    have he : w = z.val := hw.1
    subst w
    refine ⟨loopCircleBundle.symm (z, θ), ?_, rfl⟩
    change (loopCircleBundle (loopCircleBundle.symm (z, θ))).1 = z
    exact congrArg Prod.fst (loopCircleBundle.apply_symm_apply (z, θ))

def baseInclusion : PartialDiffeomorph (𝓡 2) (𝓡 2)
    loopCircleBase (EuclideanSpace ℝ (Fin 2)) ∞ :=
  DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
    loopCircleBase loopCircleBase_nonempty

private theorem baseInclusion_target : baseInclusion.target = loopCircleBase :=
  TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target
    loopCircleBase loopCircleBase_nonempty

def loopBaseCorner (b : Bool) : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2)
    (ℝ × ℝ) loopCircleBase ∞ :=
  (loopCornerChart b).trans baseInclusion.symm

theorem loopBaseCorner_source (b : Bool) : (loopBaseCorner b).source = rimBox 2 := by
  rw [loopBaseCorner, PartialDiffeomorph.trans_source, loopCornerChart_source,
    PartialDiffeomorph.symm_source, baseInclusion_target]
  ext v
  constructor
  · exact fun hv => hv.1
  · intro hv
    exact ⟨hv, loopCornerChart_unitDisc b ((loopCornerChart b).map_source hv)⟩

theorem loopBaseCorner_val (b : Bool) (v : ℝ × ℝ) (hv : v ∈ rimBox 2) :
    (loopBaseCorner b v).val = loopCornerChart b v := by
  rw [loopBaseCorner, PartialDiffeomorph.trans_apply]
  apply baseInclusion.right_inv
  rw [baseInclusion_target]
  exact loopCornerChart_unitDisc b ((loopCornerChart b).map_source hv)

theorem loopBaseCorner_disjoint :
    Disjoint (loopBaseCorner false).target (loopBaseCorner true).target := by
  apply Set.disjoint_left.mpr
  intro z hf ht
  exact Set.disjoint_left.mp loopCornerChart_disjoint hf.2 ht.2

theorem loopCircleProjection_val (p : loopCircleDomain) :
    (loopCircleProjection p).val = modelPlaneComplex.symm (sphereSecond p.val) := by
  change (loopCircleCoordinates.symm p.val).1 = _
  rw [loopCircleCoordinates_inverse]

private theorem baseInclusion_source : baseInclusion.source = Set.univ :=
  TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source
    loopCircleBase loopCircleBase_nonempty

def loopCircleBaseRounding (z : loopCircleBase) : ℝ := loopShellRounding z.val

theorem loopCircleBaseRounding_smooth :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ loopCircleBaseRounding := by
  intro z
  have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 2) | ‖w‖ < 1} :=
    isOpen_lt continuous_norm continuous_const
  exact (loopShellRounding_smooth.contMDiffOn.contMDiffAt
    (hopen.mem_nhds z.2)).comp z contMDiff_subtype_val.contMDiffAt

theorem loopCircleBaseRounding_regular (z : loopCircleBase)
    (hz : loopCircleBaseRounding z = 0) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) loopCircleBaseRounding z ≠ 0 := by
  have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 2) | ‖w‖ < 1} :=
    isOpen_lt continuous_norm continuous_const
  have hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) loopShellRounding z.val :=
    (loopShellRounding_smooth.contMDiffOn.contMDiffAt (hopen.mem_nhds z.2)).mdifferentiableAt (by simp)
  have hdf : fderiv ℝ loopShellRounding z.val ≠ 0 := loopShellRounding_regular hz
  have hfne : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) loopShellRounding z.val ≠ 0 := by
    rwa [mfderiv_eq_fderiv]
  have hcomp := DifferentialGeometry.Topology.Manifold.mfderiv_comp_subtype_val
    loopCircleBase (f := loopShellRounding) (g := loopCircleBaseRounding)
    (fun _ => rfl) z hf
  rwa [hcomp]

theorem loopCircleBaseRounding_compact :
    IsCompact {z : loopCircleBase | loopCircleBaseRounding z ≤ 0} := by
  apply _root_.Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : Subtype.val '' {z : loopCircleBase | loopCircleBaseRounding z ≤ 0} =
      {z : EuclideanSpace ℝ (Fin 2) | loopShellRounding z ≤ 0} := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hz
      exact ⟨⟨z, loopShellRounding_source hz⟩, hz, rfl⟩
  rw [he]
  exact loopShellRounding_compact

theorem loopCircleBaseRounding_corner (b : Bool) (v : ℝ × ℝ) (hv : v ∈ rimBox 2) :
    loopCircleBaseRounding (loopBaseCorner b v) = -standardRimRounding v := by
  rw [loopCircleBaseRounding, loopBaseCorner_val b v hv]
  exact loopShellRounding_corner b v hv

def loopCircleTrivialization :
    (TopologicalSpace.Opens.comap loopCircleProjection
      (⊤ : TopologicalSpace.Opens loopCircleBase))
      ≃ₘ⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ ((⊤ : TopologicalSpace.Opens loopCircleBase) × Circle) :=
  (openDiffeomorphOfForall
    (TopologicalSpace.Opens.comap loopCircleProjection
      (⊤ : TopologicalSpace.Opens loopCircleBase))
    (fun p => Set.mem_univ (loopCircleProjection p))).trans
    (loopCircleBundle.trans
      ((openDiffeomorphOfForall (⊤ : TopologicalSpace.Opens loopCircleBase)
        (fun p => Set.mem_univ p)).symm.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞)))

theorem loopCircleTrivialization_proj
    (p : TopologicalSpace.Opens.comap loopCircleProjection
      (⊤ : TopologicalSpace.Opens loopCircleBase)) :
    ((loopCircleTrivialization p).1).val = loopCircleProjection p.val := rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
