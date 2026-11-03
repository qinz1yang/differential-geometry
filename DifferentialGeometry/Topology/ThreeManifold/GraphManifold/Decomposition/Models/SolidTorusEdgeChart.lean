module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBallChart

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

def kap : ℝ := 4 / 5

def edgeRadialScale (r : ℝ) : ℝ := √((r + kap) / (r - kap))

def zOf (q : ℂ) : ℝ := q.im / (‖q‖ - q.re)

def tOf (q : ℂ) : ℝ := (1 - zOf q / edgeRadialScale ‖q‖) / 2

def qOf (r Z : ℝ) : ℂ := ⟨r * (Z ^ 2 - 1) / (Z ^ 2 + 1), 2 * r * Z / (Z ^ 2 + 1)⟩

theorem qOf_re (r Z : ℝ) : (qOf r Z).re = r * (Z ^ 2 - 1) / (Z ^ 2 + 1) := rfl

theorem qOf_im (r Z : ℝ) : (qOf r Z).im = 2 * r * Z / (Z ^ 2 + 1) := rfl

theorem norm_sq_qOf (r Z : ℝ) : ‖qOf r Z‖ ^ 2 = r ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, qOf_re, qOf_im]
  have h : Z ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem norm_qOf {r : ℝ} (hr : 0 ≤ r) (Z : ℝ) : ‖qOf r Z‖ = r := by
  have h := norm_sq_qOf r Z
  have h0 := norm_nonneg (qOf r Z)
  nlinarith [sq_nonneg (‖qOf r Z‖ - r), sq_nonneg (‖qOf r Z‖ + r)]

theorem zOf_qOf {r : ℝ} (hr : 0 < r) (Z : ℝ) : zOf (qOf r Z) = Z := by
  rw [zOf, norm_qOf hr.le, qOf_re, qOf_im]
  have h : Z ^ 2 + 1 ≠ 0 := by positivity
  have h2 : r - r * (Z ^ 2 - 1) / (Z ^ 2 + 1) = 2 * r / (Z ^ 2 + 1) := by
    field_simp
    ring
  rw [h2]
  field_simp

theorem qOf_zOf {q : ℂ} (hq : q.re < ‖q‖) : qOf ‖q‖ (zOf q) = q := by
  have hd : ‖q‖ - q.re ≠ 0 := (sub_pos.mpr hq).ne'
  have hr : ‖q‖ ≠ 0 := by
    intro hn
    have hq0 : q = 0 := norm_eq_zero.mp hn
    simp [hq0] at hq
  have hsq : ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hZ : zOf q ^ 2 + 1 = 2 * ‖q‖ / (‖q‖ - q.re) := by
    rw [zOf]
    field_simp [hd]
    linear_combination -hsq
  have hZ2 : zOf q ^ 2 - 1 = 2 * q.re / (‖q‖ - q.re) := by
    rw [zOf]
    field_simp [hd]
    linear_combination -hsq
  apply Complex.ext
  · rw [qOf_re, hZ, hZ2]
    field_simp [hd, hr]
  · rw [qOf_im, hZ, zOf]
    field_simp [hd, hr]

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusBall

def rho2 (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x 0 ^ 2 + x 1 ^ 2

def rOf (x : EuclideanSpace ℝ (Fin 3)) : ℝ := √(1 - rho2 x / 16)

def zFwd (x : EuclideanSpace ℝ (Fin 3)) : ℝ := (1 - 2 * x 2) * edgeRadialScale (rOf x)

def edgeFirst (x : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨x 0 / 4, x 1 / 4⟩

def edgeSecond (x : EuclideanSpace ℝ (Fin 3)) : ℂ := qOf (rOf x) (zFwd x)

theorem kap_lt_rOf {x : EuclideanSpace ℝ (Fin 3)} (hx : rho2 x < 4) :
    kap < rOf x := by
  rw [rOf, kap]
  apply Real.lt_sqrt_of_sq_lt
  nlinarith

theorem rOf_pos {x : EuclideanSpace ℝ (Fin 3)} (hx : rho2 x < 4) : 0 < rOf x :=
  lt_trans (by norm_num [kap]) (kap_lt_rOf hx)

theorem rOf_sq {x : EuclideanSpace ℝ (Fin 3)} (hx : rho2 x < 4) :
    rOf x ^ 2 = 1 - rho2 x / 16 := by
  rw [rOf]
  exact Real.sq_sqrt (by nlinarith)

theorem cR_sq {r : ℝ} (hr : kap < r) : edgeRadialScale r ^ 2 = (r + kap) / (r - kap) := by
  rw [edgeRadialScale]
  apply Real.sq_sqrt
  have h1 : 0 < r - kap := sub_pos.mpr hr
  have h2 : 0 < r + kap := by
    have : 0 < kap := by norm_num [kap]
    linarith
  positivity

theorem cR_pos {r : ℝ} (hr : kap < r) : 0 < edgeRadialScale r := by
  rw [edgeRadialScale]
  apply Real.sqrt_pos.mpr
  have h1 : 0 < r - kap := sub_pos.mpr hr
  have h2 : 0 < r + kap := by
    have : 0 < kap := by norm_num [kap]
    linarith
  positivity

theorem edge_norm {x : EuclideanSpace ℝ (Fin 3)} (hx : rho2 x < 4) :
    ‖edgeFirst x‖ ^ 2 + ‖edgeSecond x‖ ^ 2 = 1 := by
  have h1 : ‖edgeFirst x‖ ^ 2 = rho2 x / 16 := by
    rw [Complex.sq_norm, Complex.normSq_apply, rho2]
    simp only [edgeFirst]
    ring
  have h2 : ‖edgeSecond x‖ ^ 2 = 1 - rho2 x / 16 := by
    rw [edgeSecond, norm_qOf (rOf_pos hx).le, rOf_sq hx]
  rw [h1, h2]
  ring

def edgeMap (x : EuclideanSpace ℝ (Fin 3)) : SphereCarrier.{0} :=
  if h : rho2 x < 4 then sphereOfPair (edgeFirst x) (edgeSecond x) (edge_norm h)
  else graphDefault

theorem edgeMap_of_lt {x : EuclideanSpace ℝ (Fin 3)} (h : rho2 x < 4) :
    edgeMap x = sphereOfPair (edgeFirst x) (edgeSecond x) (edge_norm h) := by
  unfold edgeMap
  split_ifs with h'
  · rfl
  · exact absurd h h'

theorem sphereFirst_edgeMap {x : EuclideanSpace ℝ (Fin 3)} (h : rho2 x < 4) :
    sphereFirst (edgeMap x) = edgeFirst x := by
  rw [edgeMap_of_lt h, sphereFirst_sphereOfPair]

theorem sphereSecond_edgeMap {x : EuclideanSpace ℝ (Fin 3)} (h : rho2 x < 4) :
    sphereSecond (edgeMap x) = edgeSecond x := by
  rw [edgeMap_of_lt h, sphereSecond_sphereOfPair]

def edgeInv (p : SphereCarrier.{0}) : EuclideanSpace ℝ (Fin 3) :=
  ofCoords (4 * (sphereFirst p).re) (4 * (sphereFirst p).im) (tOf (sphereSecond p))

def edgeTarget : Set SphereCarrier.{0} :=
  {p | ‖sphereFirst p‖ ^ 2 < 1 / 4 ∧ (sphereSecond p).re < ‖sphereSecond p‖}

theorem rho2_edgeInv (p : SphereCarrier.{0}) :
    rho2 (edgeInv p) = 16 * ‖sphereFirst p‖ ^ 2 := by
  rw [rho2, Complex.sq_norm, Complex.normSq_apply]
  simp only [edgeInv, ofCoords_zero, ofCoords_one]
  ring

theorem kap_lt_norm_second {p : SphereCarrier.{0}} (hp : p ∈ edgeTarget) :
    kap < ‖sphereSecond p‖ := by
  have h := norm_sphereFirst_sq_add p
  have h0 := norm_nonneg (sphereSecond p)
  rw [kap]
  nlinarith [hp.1]

theorem norm_second_pos {p : SphereCarrier.{0}} (hp : p ∈ edgeTarget) :
    0 < ‖sphereSecond p‖ :=
  lt_trans (by norm_num [kap]) (kap_lt_norm_second hp)

theorem edgeMap_mem_target {x : EuclideanSpace ℝ (Fin 3)} (hx : rho2 x < 4) :
    edgeMap x ∈ edgeTarget := by
  have hr := rOf_pos hx
  refine ⟨?_, ?_⟩
  · rw [sphereFirst_edgeMap hx]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [edgeFirst]
    rw [rho2] at hx
    nlinarith
  · rw [sphereSecond_edgeMap hx, edgeSecond, norm_qOf hr.le, qOf_re]
    have h : (0 : ℝ) < zFwd x ^ 2 + 1 := by positivity
    rw [div_lt_iff₀ h]
    nlinarith [sq_nonneg (zFwd x)]

theorem tOf_edgeSecond {x : EuclideanSpace ℝ (Fin 3)} (hx : rho2 x < 4) :
    tOf (edgeSecond x) = x 2 := by
  have hr := rOf_pos hx
  have hc := cR_pos (kap_lt_rOf hx)
  rw [tOf, edgeSecond, zOf_qOf hr, norm_qOf hr.le, zFwd]
  field_simp
  ring

theorem edgeInv_edgeMap {x : EuclideanSpace ℝ (Fin 3)} (hx : rho2 x < 4) :
    edgeInv (edgeMap x) = x := by
  have h0 : edgeInv (edgeMap x) 0 = x 0 := by
    simp only [edgeInv, ofCoords_zero, sphereFirst_edgeMap hx, edgeFirst]
    ring
  have h1 : edgeInv (edgeMap x) 1 = x 1 := by
    simp only [edgeInv, ofCoords_one, sphereFirst_edgeMap hx, edgeFirst]
    ring
  have h2 : edgeInv (edgeMap x) 2 = x 2 := by
    simp only [edgeInv, ofCoords_two, sphereSecond_edgeMap hx]
    exact tOf_edgeSecond hx
  ext i
  fin_cases i
  exacts [h0, h1, h2]

theorem rho2_lt_of_target {p : SphereCarrier.{0}} (hp : p ∈ edgeTarget) :
    rho2 (edgeInv p) < 4 := by
  rw [rho2_edgeInv]
  linarith [hp.1]

theorem edgeMap_edgeInv {p : SphereCarrier.{0}} (hp : p ∈ edgeTarget) :
    edgeMap (edgeInv p) = p := by
  have hlt := rho2_lt_of_target hp
  have hn := norm_sphereFirst_sq_add p
  have hrq := kap_lt_norm_second hp
  have hrOf : rOf (edgeInv p) = ‖sphereSecond p‖ := by
    rw [rOf, rho2_edgeInv]
    have : 1 - 16 * ‖sphereFirst p‖ ^ 2 / 16 = ‖sphereSecond p‖ ^ 2 := by linarith
    rw [this]
    exact Real.sqrt_sq (norm_nonneg _)
  have hc := cR_pos hrq
  have hzf : zFwd (edgeInv p) = zOf (sphereSecond p) := by
    rw [zFwd, hrOf]
    simp only [edgeInv, ofCoords_two, tOf]
    field_simp
    ring
  apply sphere_ext
  · rw [sphereFirst_edgeMap hlt]
    apply Complex.ext <;> simp [edgeFirst, edgeInv]
  · rw [sphereSecond_edgeMap hlt, edgeSecond, hrOf, hzf]
    exact qOf_zOf hp.2

theorem contDiff_coord (i : Fin 3) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => x i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff

theorem contDiff_rho2 : ContDiff ℝ ∞ rho2 := by
  unfold rho2
  exact ((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)

theorem contDiffAt_rOf {x : EuclideanSpace ℝ (Fin 3)} (hx : rho2 x < 4) :
    ContDiffAt ℝ ∞ rOf x := by
  have hpos : 0 < 1 - rho2 x / 16 := by linarith
  have hin : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => 1 - rho2 x / 16) x :=
    (contDiff_const.sub (contDiff_rho2.div_const 16)).contDiffAt
  exact (Real.contDiffAt_sqrt hpos.ne').comp x hin

theorem contDiffAt_cR {r : ℝ} (hr : kap < r) : ContDiffAt ℝ ∞ edgeRadialScale r := by
  have h1 : 0 < r - kap := sub_pos.mpr hr
  have h2 : 0 < r + kap := by
    have : 0 < kap := by norm_num [kap]
    linarith
  have hin : ContDiffAt ℝ ∞ (fun r : ℝ => (r + kap) / (r - kap)) r :=
    ((contDiff_id.add contDiff_const).contDiffAt).div
      ((contDiff_id.sub contDiff_const).contDiffAt) h1.ne'
  exact (Real.contDiffAt_sqrt (div_pos h2 h1).ne').comp r hin

theorem contDiffAt_zFwd {x : EuclideanSpace ℝ (Fin 3)} (hx : rho2 x < 4) :
    ContDiffAt ℝ ∞ zFwd x := by
  unfold zFwd
  exact (contDiff_const.sub (contDiff_const.mul (contDiff_coord 2))).contDiffAt.mul
    ((contDiffAt_cR (kap_lt_rOf hx)).comp x (contDiffAt_rOf hx))

theorem contDiffAt_qOf {f g : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => qOf (f y) (g y)) x := by
  have h : (fun y => qOf (f y) (g y)) = fun y =>
      (f y * (g y ^ 2 - 1) / (g y ^ 2 + 1) : ℝ) • (1 : ℂ) +
        (2 * f y * g y / (g y ^ 2 + 1) : ℝ) • Complex.I := by
    funext y
    apply Complex.ext <;> simp only [qOf, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul] <;>
      ring
  rw [h]
  have hd : ContDiffAt ℝ ∞ (fun y => g y ^ 2 + 1) x := (hg.pow 2).add contDiffAt_const
  have hne : g x ^ 2 + 1 ≠ 0 := by positivity
  exact (((hf.mul ((hg.pow 2).sub contDiffAt_const)).div hd hne).smul contDiffAt_const).add
    ((((contDiffAt_const.mul hf).mul hg).div hd hne).smul contDiffAt_const)

theorem contDiffAt_edgeSecond {x : EuclideanSpace ℝ (Fin 3)} (hx : rho2 x < 4) :
    ContDiffAt ℝ ∞ edgeSecond x :=
  contDiffAt_qOf (contDiffAt_rOf hx) (contDiffAt_zFwd hx)

theorem contDiff_edgeFirst : ContDiff ℝ ∞ edgeFirst := by
  have h : edgeFirst = fun x => ((x 0 / 4 : ℝ)) • (1 : ℂ) + ((x 1 / 4 : ℝ)) • Complex.I := by
    funext x
    apply Complex.ext <;> simp [edgeFirst]
  rw [h]
  exact (((contDiff_coord 0).div_const 4).smul contDiff_const).add
    (((contDiff_coord 1).div_const 4).smul contDiff_const)

theorem contDiffAt_tOf {q : ℂ} (hq : kap < ‖q‖) (hre : q.re < ‖q‖) :
    ContDiffAt ℝ ∞ tOf q := by
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, norm_zero] at hq
    norm_num [kap] at hq
  have hn : ContDiffAt ℝ ∞ (fun q : ℂ => ‖q‖) q := contDiffAt_norm ℝ hq0
  have hz : ContDiffAt ℝ ∞ zOf q := by
    unfold zOf
    exact (Complex.imCLM.contDiff.contDiffAt).div
      (hn.sub Complex.reCLM.contDiff.contDiffAt) (sub_pos.mpr hre).ne'
  have hc : ContDiffAt ℝ ∞ (fun q : ℂ => edgeRadialScale ‖q‖) q := (contDiffAt_cR hq).comp q hn
  unfold tOf
  exact (contDiffAt_const.sub (hz.div hc (cR_pos hq).ne')).div_const 2

theorem isOpen_edgeTarget : IsOpen edgeTarget := by
  have h1 : IsOpen {p : SphereCarrier.{0} | ‖sphereFirst p‖ ^ 2 < 1 / 4} :=
    isOpen_lt ((continuous_norm.comp contMDiff_sphereFirst.continuous).pow 2) continuous_const
  have h2 : IsOpen {p : SphereCarrier.{0} | (sphereSecond p).re < ‖sphereSecond p‖} :=
    isOpen_lt (Complex.continuous_re.comp contMDiff_sphereSecond.continuous)
      (continuous_norm.comp contMDiff_sphereSecond.continuous)
  exact h1.inter h2

theorem isOpen_edgeSource : IsOpen {x : EuclideanSpace ℝ (Fin 3) | rho2 x < 4} :=
  isOpen_lt contDiff_rho2.continuous continuous_const

theorem contMDiffOn_edgeMap :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ edgeMap {x : EuclideanSpace ℝ (Fin 3) | rho2 x < 4} := by
  refine contMDiffOn_of_sphereFirst_sphereSecond isOpen_edgeSource ?_ ?_
  · refine (contDiff_edgeFirst.contMDiff.contMDiffOn).congr ?_
    intro x hx
    exact sphereFirst_edgeMap hx
  · have hS : ContDiffOn ℝ ∞ edgeSecond
        {x : EuclideanSpace ℝ (Fin 3) | rho2 x < 4} :=
      fun x hx => (contDiffAt_edgeSecond hx).contDiffWithinAt
    refine hS.contMDiffOn.congr ?_
    intro x hx
    exact sphereSecond_edgeMap hx

theorem contMDiffOn_edgeInv :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ edgeInv edgeTarget := by
  have hre : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun p : SphereCarrier.{0} => 4 * (sphereFirst p).re) :=
    contMDiff_const.mul (Complex.reCLM.contDiff.contMDiff.comp contMDiff_sphereFirst)
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun p : SphereCarrier.{0} => 4 * (sphereFirst p).im) :=
    contMDiff_const.mul (Complex.imCLM.contDiff.contMDiff.comp contMDiff_sphereFirst)
  have ht : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun p : SphereCarrier.{0} => tOf (sphereSecond p))
      edgeTarget := by
    have hQ : ContDiffOn ℝ ∞ tOf {q : ℂ | kap < ‖q‖ ∧ q.re < ‖q‖} :=
      fun q hq => (contDiffAt_tOf hq.1 hq.2).contDiffWithinAt
    exact hQ.contMDiffOn.comp contMDiff_sphereSecond.contMDiffOn
      (fun p hp => ⟨kap_lt_norm_second hp, hp.2⟩)
  exact contDiff_ofCoords.contMDiff.comp_contMDiffOn
    (hre.contMDiffOn.prodMk_space (him.contMDiffOn.prodMk_space ht))

def edgeChart :
    PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) SphereCarrier.{0} ∞ where
  toFun := edgeMap
  invFun := edgeInv
  source := {x | rho2 x < 4}
  target := edgeTarget
  map_source' := fun _ hx => edgeMap_mem_target hx
  map_target' := fun _ hp => rho2_lt_of_target hp
  left_inv' := fun _ hx => edgeInv_edgeMap hx
  right_inv' := fun _ hp => edgeMap_edgeInv hp
  open_source := isOpen_edgeSource
  open_target := isOpen_edgeTarget
  contMDiffOn_toFun := contMDiffOn_edgeMap
  contMDiffOn_invFun := contMDiffOn_edgeInv

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus
