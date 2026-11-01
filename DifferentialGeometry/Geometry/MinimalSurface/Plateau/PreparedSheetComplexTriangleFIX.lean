import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic
import DifferentialGeometry.Topology.PiecewiseLinear.ConvexCone

set_option autoImplicit false
noncomputable section

open Set Filter Metric
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped Topology ContDiff NNReal

namespace DifferentialGeometry.Geometry

def triGauge (z : ℂ) : ℝ := max (max (-z.re) (-z.im)) (z.re + z.im)

theorem triGauge_zero : triGauge 0 = 0 := by simp [triGauge]

theorem triGauge_smul {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    triGauge (t • z) = t * triGauge z := by
  simp only [triGauge, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  rw [mul_max_of_nonneg _ _ ht, mul_max_of_nonneg _ _ ht]
  congr 2 <;> ring

theorem triGauge_ge_re (z : ℂ) : -z.re ≤ triGauge z :=
  le_trans (le_max_left _ _) (le_max_left _ _)

theorem triGauge_ge_im (z : ℂ) : -z.im ≤ triGauge z :=
  le_trans (le_max_right _ _) (le_max_left _ _)

theorem triGauge_ge_sum (z : ℂ) : z.re + z.im ≤ triGauge z := le_max_right _ _

theorem triGauge_nonneg (z : ℂ) : 0 ≤ triGauge z := by
  linarith [triGauge_ge_re z, triGauge_ge_im z, triGauge_ge_sum z]

theorem triGauge_pos {z : ℂ} (hz : z ≠ 0) : 0 < triGauge z := by
  refine lt_of_le_of_ne (triGauge_nonneg z) fun h => hz ?_
  have h1 := triGauge_ge_re z
  have h2 := triGauge_ge_im z
  have h3 := triGauge_ge_sum z
  exact Complex.ext (by simp; linarith) (by simp; linarith)

theorem continuous_triGauge : Continuous triGauge := by
  unfold triGauge; fun_prop

theorem abs_triGauge_sub_le (z w : ℂ) : |triGauge z - triGauge w| ≤ 2 * ‖z - w‖ := by
  have hre : |z.re - w.re| ≤ ‖z - w‖ := by
    simpa using Complex.abs_re_le_norm (z - w)
  have him : |z.im - w.im| ≤ ‖z - w‖ := by
    simpa using Complex.abs_im_le_norm (z - w)
  have hn := norm_nonneg (z - w)
  unfold triGauge
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ((abs_max_sub_max_le_max _ _ _ _).trans
    (max_le ?_ ?_)) ?_)
  · rw [show -z.re - -w.re = -(z.re - w.re) by ring, abs_neg]; linarith
  · rw [show -z.im - -w.im = -(z.im - w.im) by ring, abs_neg]; linarith
  · rw [show z.re + z.im - (w.re + w.im) = (z.re - w.re) + (z.im - w.im) by ring]
    exact (abs_add_le _ _).trans (by linarith)

theorem triGauge_le (z : ℂ) : triGauge z ≤ 2 * ‖z‖ := by
  have := abs_triGauge_sub_le z 0
  rw [triGauge_zero, sub_zero, sub_zero] at this
  exact (le_abs_self _).trans this

def radialGrid (z : ℂ) : ℂ := (triGauge z / ‖z‖) • z

theorem radialGrid_zero : radialGrid 0 = 0 := by simp [radialGrid]

theorem norm_radialGrid (z : ℂ) : ‖radialGrid z‖ = triGauge z := by
  by_cases hz : z = 0
  · subst hz; simp [radialGrid_zero, triGauge_zero]
  · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [radialGrid, norm_smul, Real.norm_of_nonneg (div_nonneg (triGauge_nonneg z) hn.le)]
    field_simp

theorem radialGrid_injective : Function.Injective radialGrid := by
  intro z w hzw
  have hgn : triGauge z = triGauge w := by
    rw [← norm_radialGrid, ← norm_radialGrid, hzw]
  by_cases hz : z = 0
  · subst hz
    by_contra hw
    have := triGauge_pos (Ne.symm hw)
    rw [triGauge_zero] at hgn
    linarith
  have hw : w ≠ 0 := by
    rintro rfl
    have := triGauge_pos hz
    rw [triGauge_zero] at hgn
    linarith
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hr : 0 < triGauge z := triGauge_pos hz
  set r := triGauge z with hrdef
  have h : (r / ‖z‖) • z = (r / ‖w‖) • w := by
    have h0 := hzw
    rw [radialGrid, radialGrid, ← hgn] at h0
    exact h0
  have hc : w = (‖w‖ / ‖z‖) • z := by
    calc w = (‖w‖ / r) • ((r / ‖w‖) • w) := by
          rw [smul_smul, show ‖w‖ / r * (r / ‖w‖) = 1 by field_simp, one_smul]
      _ = (‖w‖ / r) • ((r / ‖z‖) • z) := by rw [h]
      _ = (‖w‖ / ‖z‖) • z := by
          rw [smul_smul, show ‖w‖ / r * (r / ‖z‖) = ‖w‖ / ‖z‖ by field_simp]
  have hgw : triGauge w = ‖w‖ / ‖z‖ * r := by
    conv_lhs => rw [hc]
    exact triGauge_smul (div_nonneg hwn.le hzn.le) z
  have hone : ‖w‖ / ‖z‖ = 1 := by
    have : r = ‖w‖ / ‖z‖ * r := hgn.trans hgw
    have h2 : (‖w‖ / ‖z‖ - 1) * r = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exact absurd h3 hr.ne'
  rw [hone, one_smul] at hc
  exact hc.symm

theorem radialGrid_mapsTo :
    MapsTo radialGrid {z | triGauge z ≤ 1} (closedBall (0 : ℂ) 1) := by
  intro z hz
  rw [mem_closedBall, dist_zero_right, norm_radialGrid]
  exact hz

theorem radialGrid_surjOn :
    SurjOn radialGrid {z | triGauge z ≤ 1} (closedBall (0 : ℂ) 1) := by
  intro u hu
  rw [mem_closedBall, dist_zero_right] at hu
  by_cases h0 : u = 0
  · subst h0
    exact ⟨0, by simp [triGauge_zero], radialGrid_zero⟩
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr h0
  have hgu : 0 < triGauge u := triGauge_pos h0
  have hgz : triGauge ((‖u‖ / triGauge u) • u) = ‖u‖ := by
    rw [triGauge_smul (div_nonneg hun.le hgu.le)]
    field_simp
  refine ⟨(‖u‖ / triGauge u) • u, by rw [mem_ofPred_eq, hgz]; exact hu, ?_⟩
  rw [radialGrid, hgz, norm_smul, Real.norm_of_nonneg (div_nonneg hun.le hgu.le), smul_smul]
  rw [show ‖u‖ / (‖u‖ / triGauge u * ‖u‖) * (‖u‖ / triGauge u) = 1 by field_simp,
    one_smul]

theorem norm_radialGrid_sub_le_aux {z w : ℂ} (h : ‖w‖ ≤ ‖z‖) :
    ‖radialGrid z - radialGrid w‖ ≤ 6 * ‖z - w‖ := by
  have hn := norm_nonneg (z - w)
  by_cases hz : z = 0
  · have : w = 0 := by
      rw [hz, norm_zero] at h
      exact norm_le_zero_iff.mp h
    rw [hz, this]; simp
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  by_cases hw : w = 0
  · rw [hw, radialGrid_zero, sub_zero, norm_radialGrid, sub_zero]
    have := triGauge_le z
    linarith
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set gz := triGauge z
  set gw := triGauge w
  have hdec : radialGrid z - radialGrid w =
      (gz / ‖z‖) • (z - w) + (gz / ‖z‖ - gw / ‖w‖) • w := by
    simp only [radialGrid, smul_sub, sub_smul]
    abel
  have hgz : gz ≤ 2 * ‖z‖ := triGauge_le z
  have hgw : gw ≤ 2 * ‖w‖ := triGauge_le w
  have hgz0 : 0 ≤ gz := triGauge_nonneg z
  have hgw0 : 0 ≤ gw := triGauge_nonneg w
  have hdiff : |gz - gw| ≤ 2 * ‖z - w‖ := abs_triGauge_sub_le z w
  have hnorm : |‖w‖ - ‖z‖| ≤ ‖z - w‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le z w
  have h1 : ‖(gz / ‖z‖) • (z - w)‖ ≤ 2 * ‖z - w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hgz0 hzn.le)]
    have : gz / ‖z‖ ≤ 2 := by rw [div_le_iff₀ hzn]; linarith
    exact mul_le_mul_of_nonneg_right this hn
  have h2 : ‖(gz / ‖z‖ - gw / ‖w‖) • w‖ ≤ 4 * ‖z - w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hkey : (gz / ‖z‖ - gw / ‖w‖) * ‖w‖ = (gz * ‖w‖ - gw * ‖z‖) / ‖z‖ := by
      field_simp
    rw [show |gz / ‖z‖ - gw / ‖w‖| * ‖w‖ = |(gz / ‖z‖ - gw / ‖w‖) * ‖w‖| by
      rw [abs_mul, abs_of_pos hwn], hkey, abs_div, abs_of_pos hzn, div_le_iff₀ hzn]
    have hsplit : gz * ‖w‖ - gw * ‖z‖ = (gz - gw) * ‖w‖ + gw * (‖w‖ - ‖z‖) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hwn.le, abs_of_nonneg hgw0]
    have e1 : |gz - gw| * ‖w‖ ≤ 2 * ‖z - w‖ * ‖z‖ :=
      mul_le_mul hdiff h (norm_nonneg w) (by positivity)
    have e2 : gw * |‖w‖ - ‖z‖| ≤ 2 * ‖w‖ * ‖z - w‖ :=
      mul_le_mul hgw hnorm (abs_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h hn]
  rw [hdec]
  exact (norm_add_le _ _).trans (by linarith)

theorem norm_radialGrid_sub_le (z w : ℂ) :
    ‖radialGrid z - radialGrid w‖ ≤ 6 * ‖z - w‖ := by
  rcases le_total ‖w‖ ‖z‖ with h | h
  · exact norm_radialGrid_sub_le_aux h
  · rw [norm_sub_rev, norm_sub_rev z w]
    exact norm_radialGrid_sub_le_aux h

theorem radialGrid_lipschitz : LipschitzWith 6 radialGrid :=
  LipschitzWith.of_dist_le_mul fun z w => by
    rw [dist_eq_norm, dist_eq_norm]
    exact_mod_cast norm_radialGrid_sub_le z w

def sectorMap (ℓ : ℂ →L[ℝ] ℝ) (z : ℂ) : ℂ := (ℓ z / ‖z‖) • z

def sectorInv (ℓ : ℂ →L[ℝ] ℝ) (w : ℂ) : ℂ := (‖w‖ / ℓ w) • w

theorem contDiffAt_sectorMap (ℓ : ℂ →L[ℝ] ℝ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (sectorMap ℓ) z := by
  unfold sectorMap
  exact ((ℓ.contDiff.contDiffAt).div (contDiffAt_norm ℝ hz) (norm_ne_zero_iff.mpr hz)).smul
    contDiffAt_id

theorem contDiffOn_sectorMap (ℓ : ℂ →L[ℝ] ℝ) :
    ContDiffOn ℝ ∞ (sectorMap ℓ) {z : ℂ | z ≠ 0} :=
  fun _ hz => (contDiffAt_sectorMap ℓ hz).contDiffWithinAt

theorem contDiffAt_sectorInv (ℓ : ℂ →L[ℝ] ℝ) {w : ℂ} (hw : w ≠ 0) (hℓ : ℓ w ≠ 0) :
    ContDiffAt ℝ ∞ (sectorInv ℓ) w := by
  unfold sectorInv
  exact ((contDiffAt_norm ℝ hw).div ℓ.contDiff.contDiffAt hℓ).smul contDiffAt_id

theorem sectorInv_sectorMap (ℓ : ℂ →L[ℝ] ℝ) {z : ℂ} (hz : 0 < ℓ z) :
    sectorInv ℓ (sectorMap ℓ z) = z := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hℓψ : ℓ (sectorMap ℓ z) = ℓ z / ‖z‖ * ℓ z := by
    rw [sectorMap, map_smul, smul_eq_mul]
  have hnψ : ‖sectorMap ℓ z‖ = ℓ z := by
    rw [sectorMap, norm_smul, Real.norm_of_nonneg (div_nonneg hz.le hzn.le)]
    field_simp
  unfold sectorInv
  rw [hnψ, hℓψ, sectorMap, smul_smul]
  rw [show ℓ z / (ℓ z / ‖z‖ * ℓ z) * (ℓ z / ‖z‖) = 1 by field_simp, one_smul]

theorem injective_fderiv_sectorMap (ℓ : ℂ →L[ℝ] ℝ) {z : ℂ} (hz : 0 < ℓ z) :
    Function.Injective (fderiv ℝ (sectorMap ℓ) z) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hψ := contDiffAt_sectorMap ℓ hz0
  have hℓψ : 0 < ℓ (sectorMap ℓ z) := by
    have : ℓ (sectorMap ℓ z) = ℓ z / ‖z‖ * ℓ z := by
      rw [sectorMap, map_smul, smul_eq_mul]
    rw [this]; positivity
  have hψ0 : sectorMap ℓ z ≠ 0 := by intro h; rw [h] at hℓψ; simp at hℓψ
  have hχ := contDiffAt_sectorInv ℓ hψ0 hℓψ.ne'
  have hev : (sectorInv ℓ ∘ sectorMap ℓ) =ᶠ[𝓝 z] id := by
    have hopen : IsOpen {z' : ℂ | 0 < ℓ z'} := isOpen_lt continuous_const ℓ.continuous
    filter_upwards [hopen.mem_nhds hz] with z' hz'
    exact sectorInv_sectorMap ℓ hz'
  have hcomp := fderiv_comp z (hχ.differentiableAt (by simp)) (hψ.differentiableAt (by simp))
  rw [hev.fderiv_eq, fderiv_id] at hcomp
  intro v₁ v₂ h
  have e1 : (ContinuousLinearMap.id ℝ ℂ) v₁ =
      (fderiv ℝ (sectorInv ℓ) (sectorMap ℓ z)) (fderiv ℝ (sectorMap ℓ) z v₁) := by
    rw [hcomp]; rfl
  have e2 : (ContinuousLinearMap.id ℝ ℂ) v₂ =
      (fderiv ℝ (sectorInv ℓ) (sectorMap ℓ z)) (fderiv ℝ (sectorMap ℓ) z v₂) := by
    rw [hcomp]; rfl
  rw [← h] at e2
  exact e1.trans e2.symm

theorem mem_frontier_sublevel {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → ℝ} (hF : Continuous F) (hhom : ∀ (t : ℝ) (x : X), 0 ≤ t → F (t • x) = t * F x)
    {x : X} (hx : F x = 1) : x ∈ frontier {y : X | F y ≤ 1} := by
  have hclosed : IsClosed {y : X | F y ≤ 1} := isClosed_le hF continuous_const
  refine ⟨subset_closure (show x ∈ {y : X | F y ≤ 1} from hx.le), fun hint => ?_⟩
  have hnhds : {y : X | F y ≤ 1} ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hint
  have hcont : ContinuousAt (fun t : ℝ => t • x) 1 :=
    (continuous_id.smul continuous_const).continuousAt
  have hpre : {t : ℝ | t • x ∈ {y : X | F y ≤ 1}} ∈ 𝓝 (1 : ℝ) :=
    hcont.preimage_mem_nhds (by simpa using hnhds)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have hmem : (1 + ε / 2) ∈ ball (1 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have h2 : F ((1 + ε / 2) • x) ≤ 1 := hball hmem
  rw [hhom _ _ (by linarith), hx] at h2
  linarith

theorem affineIndependent_triple {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {a b c : E} (h : AffineIndependent ℝ ![a, b, c]) :
    AffineIndependent ℝ ((↑) : ({a, b, c} : Finset E) → E) := by
  have hinj : Function.Injective ![a, b, c] := h.injective
  let e : Fin 3 ≃ ({a, b, c} : Finset E) := Equiv.ofBijective
    (fun i => ⟨![a, b, c] i, by fin_cases i <;> simp⟩)
    ⟨fun i j hij => hinj (congrArg Subtype.val hij), fun x => by
      obtain ⟨x, hx⟩ := x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
  have : ((↑) : ({a, b, c} : Finset E) → E) ∘ e = ![a, b, c] := by
    ext i; fin_cases i <;> rfl
  rw [← this] at h
  exact (affineIndependent_equiv e).mp h

def tri : ℂ := ⟨-1, -1⟩
def triangleVertexTwo : ℂ := ⟨2, -1⟩
def triangleVertexThree : ℂ := ⟨-1, 2⟩

def triVerts : Finset ℂ := {tri, triangleVertexTwo, triangleVertexThree}

theorem triVerts_indep : AffineIndependent ℝ ((↑) : triVerts → ℂ) := by
  refine affineIndependent_triple ?_
  rw [affineIndependent_iff_of_fintype]
  intro w hw hv
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hv
  simp only [Fin.sum_univ_three] at hw hv
  have h1 := congrArg Complex.re hv
  have h2 := congrArg Complex.im hv
  simp [tri, triangleVertexTwo, triangleVertexThree] at h1 h2
  intro i
  fin_cases i <;> simp <;> linarith

theorem triVerts_card : triVerts.card = 3 := by
  have h12 : tri ≠ triangleVertexTwo := by
    intro h; have := congrArg Complex.re h; norm_num [tri, triangleVertexTwo] at this
  have h13 : tri ≠ triangleVertexThree := by
    intro h; have := congrArg Complex.im h; norm_num [tri, triangleVertexThree] at this
  have h23 : triangleVertexTwo ≠ triangleVertexThree := by
    intro h; have := congrArg Complex.re h; norm_num [triangleVertexTwo, triangleVertexThree] at this
  exact Finset.card_eq_three.mpr ⟨_, _, _, h12, h13, h23, rfl⟩

theorem triGauge_tri : triGauge tri = 1 := by norm_num [triGauge, tri]
theorem triGauge_triangleVertexTwo : triGauge triangleVertexTwo = 1 := by norm_num [triGauge, triangleVertexTwo]
theorem triGauge_triangleVertexThree : triGauge triangleVertexThree = 1 := by norm_num [triGauge, triangleVertexThree]

theorem convex_triSet : Convex ℝ {z : ℂ | triGauge z ≤ 1} := by
  intro x hx y hy a b ha hb hab
  rw [mem_ofPred_eq] at hx hy ⊢
  unfold triGauge at hx hy ⊢
  simp only [max_le_iff] at hx hy ⊢
  obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hx
  obtain ⟨⟨hy1, hy2⟩, hy3⟩ := hy
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
    nlinarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb,
      mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb,
      mul_le_mul_of_nonneg_left hx3 ha, mul_le_mul_of_nonneg_left hy3 hb]

theorem convexHull_triVerts :
    convexHull ℝ (triVerts : Set ℂ) = {z | triGauge z ≤ 1} := by
  apply Subset.antisymm
  · apply convexHull_min _ convex_triSet
    intro v hv
    simp only [triVerts, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hv
    rw [mem_ofPred_eq]
    rcases hv with rfl | rfl | rfl
    exacts [triGauge_tri.le, triGauge_triangleVertexTwo.le, triGauge_triangleVertexThree.le]
  · intro z hz
    rw [mem_ofPred_eq] at hz
    have h1 : -z.re ≤ 1 := (triGauge_ge_re z).trans hz
    have h2 : -z.im ≤ 1 := (triGauge_ge_im z).trans hz
    have h3 : z.re + z.im ≤ 1 := (triGauge_ge_sum z).trans hz
    have h12 : tri ≠ triangleVertexTwo := by
      intro h; have := congrArg Complex.re h; norm_num [tri, triangleVertexTwo] at this
    have h13 : tri ≠ triangleVertexThree := by
      intro h; have := congrArg Complex.im h; norm_num [tri, triangleVertexThree] at this
    have h23 : triangleVertexTwo ≠ triangleVertexThree := by
      intro h; have := congrArg Complex.re h; norm_num [triangleVertexTwo, triangleVertexThree] at this
    let w : ℂ → ℝ := fun v => if v = tri then (1 - z.re - z.im) / 3 else
      if v = triangleVertexTwo then (1 + z.re) / 3 else (1 + z.im) / 3
    have w1 : w tri = (1 - z.re - z.im) / 3 := by simp [w]
    have w2 : w triangleVertexTwo = (1 + z.re) / 3 := by simp [w, h12.symm]
    have w3 : w triangleVertexThree = (1 + z.im) / 3 := by simp [w, h13.symm, h23.symm]
    rw [mem_convexHull_iff_exists_weights]
    refine ⟨w, ?_, ?_, ?_⟩
    · intro v _
      simp only [w]
      split_ifs <;> linarith
    · rw [triVerts, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton, w1, w2, w3]
      ring
    · rw [triVerts, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton, w1, w2, w3]
      refine Complex.ext ?_ ?_
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, tri, triangleVertexTwo, triangleVertexThree]
        ring
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, tri, triangleVertexTwo, triangleVertexThree]
        ring

def triBoundary : Geometry.SimplicialComplex ℝ ℂ :=
  simplexBoundary triVerts triVerts_indep

theorem frontier_triSet :
    frontier (convexHull ℝ (triVerts : Set ℂ)) = triBoundary.space :=
  frontier_convexHull_eq_simplexBoundary triVerts_indep
    (by rw [triVerts_card, Complex.finrank_real_complex])

theorem zero_mem_interior_triSet :
    (0 : ℂ) ∈ interior (convexHull ℝ (triVerts : Set ℂ)) := by
  rw [convexHull_triVerts]
  refine mem_interior.mpr ⟨ball 0 (1 / 2), fun z hz => ?_, isOpen_ball, mem_ball_self (by norm_num)⟩
  rw [mem_ball, dist_zero_right] at hz
  rw [mem_ofPred_eq]
  have := triGauge_le z
  linarith

theorem isConeBase_tri : IsConeBase (0 : ℂ) triBoundary :=
  isConeBase_of_space_subset_frontier_convex (convex_convexHull ℝ _)
    (triVerts.finite_toSet.isCompact_convexHull ℝ).isClosed zero_mem_interior_triSet _
    frontier_triSet.ge

def triComplex : Geometry.SimplicialComplex ℝ ℂ := coneComplex isConeBase_tri

theorem triComplex_space : triComplex.space = {z : ℂ | triGauge z ≤ 1} := by
  rw [← convexHull_triVerts]
  exact coneComplex_space_eq_of_convex (convex_convexHull ℝ _)
    (triVerts.finite_toSet.isCompact_convexHull ℝ)
    (interior_subset zero_mem_interior_triSet) isConeBase_tri frontier_triSet.symm

theorem triComplex_faces_finite : triComplex.faces.Finite :=
  coneComplex_faces_finite _ (simplexBoundary_faces_finite _ _)

theorem triComplex_face_card_three {s : Finset ℂ} (hs : s ∈ triComplex.faces)
    (hc : s.card = 3) : ∃ σ ∈ triBoundary.faces, s = insert 0 σ := by
  rcases (mem_coneComplex_faces_iff isConeBase_tri).mp hs with h | h | ⟨σ, hσ, hs⟩
  · exfalso
    have hlt : s.card < triVerts.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h.1, h.2.2⟩)
    rw [triVerts_card] at hlt
    omega
  · rw [h] at hc; simp at hc
  · exact ⟨σ, hσ, hs⟩

theorem triGauge_convex {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℂ) :
    triGauge (a • x + b • y) ≤ a * triGauge x + b * triGauge y := by
  have hx1 := triGauge_ge_re x
  have hx2 := triGauge_ge_im x
  have hx3 := triGauge_ge_sum x
  have hy1 := triGauge_ge_re y
  have hy2 := triGauge_ge_im y
  have hy3 := triGauge_ge_sum y
  unfold triGauge
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  unfold triGauge at hx1 hx2 hx3 hy1 hy2 hy3
  refine max_le (max_le ?_ ?_) ?_ <;>
    nlinarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb,
      mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb,
      mul_le_mul_of_nonneg_left hx3 ha, mul_le_mul_of_nonneg_left hy3 hb]

theorem triGauge_eq_on_hull {s : Finset ℂ} {ℓ : ℂ →L[ℝ] ℝ}
    (hle : ∀ z, ℓ z ≤ triGauge z) (hv : ∀ v ∈ s, triGauge v = ℓ v) :
    ∀ z ∈ convexHull ℝ (s : Set ℂ), triGauge z = ℓ z := by
  have hsub : convexHull ℝ (s : Set ℂ) ⊆ {z | triGauge z ≤ ℓ z} := by
    refine convexHull_min (fun v hv' => ?_) ?_
    · rw [mem_ofPred_eq]; exact (hv v hv').le
    · intro x hx y hy a b ha hb hab
      rw [mem_ofPred_eq] at hx hy ⊢
      refine (triGauge_convex ha hb x y).trans ?_
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  intro z hz
  exact le_antisymm (hsub hz) (hle z)

theorem triFace_sector {σ : Finset ℂ} (hσ : σ ∈ triBoundary.faces) :
    ∃ ℓ : ℂ →L[ℝ] ℝ, (∀ z, ℓ z ≤ triGauge z) ∧
      ∀ v ∈ insert (0 : ℂ) σ, triGauge v = ℓ v := by
  obtain ⟨hsub, -, hneq⟩ := hσ
  obtain ⟨m, hmΔ, hmσ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneq⟩)
  have hσv : ∀ v ∈ σ, v ≠ m ∧ (v = tri ∨ v = triangleVertexTwo ∨ v = triangleVertexThree) := by
    intro v hv
    refine ⟨fun h => hmσ (h ▸ hv), ?_⟩
    simpa [triVerts] using hsub hv
  have hm : m = tri ∨ m = triangleVertexTwo ∨ m = triangleVertexThree := by simpa [triVerts] using hmΔ
  rcases hm with rfl | rfl | rfl
  · refine ⟨Complex.reCLM + Complex.imCLM, fun z => ?_, ?_⟩
    · simpa using triGauge_ge_sum z
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · simp [triGauge_zero]
      · obtain ⟨hne, hcases⟩ := hσv v hv
        rcases hcases with rfl | rfl | rfl
        · exact absurd rfl hne
        · rw [triGauge_triangleVertexTwo]; norm_num [triangleVertexTwo]
        · rw [triGauge_triangleVertexThree]; norm_num [triangleVertexThree]
  · refine ⟨-Complex.reCLM, fun z => ?_, ?_⟩
    · simpa using triGauge_ge_re z
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · simp [triGauge_zero]
      · obtain ⟨hne, hcases⟩ := hσv v hv
        rcases hcases with rfl | rfl | rfl
        · rw [triGauge_tri]; norm_num [tri]
        · exact absurd rfl hne
        · rw [triGauge_triangleVertexThree]; norm_num [triangleVertexThree]
  · refine ⟨-Complex.imCLM, fun z => ?_, ?_⟩
    · simpa using triGauge_ge_im z
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · simp [triGauge_zero]
      · obtain ⟨hne, hcases⟩ := hσv v hv
        rcases hcases with rfl | rfl | rfl
        · rw [triGauge_tri]; norm_num [tri]
        · rw [triGauge_triangleVertexTwo]; norm_num [triangleVertexTwo]
        · exact absurd rfl hne

theorem triComplex_dim_le : ∀ s ∈ triComplex.faces, s.card ≤ 3 := by
  intro s hs
  have h := (triComplex.indep hs).card_le_finrank_succ
  have h2 := (Submodule.finrank_le (vectorSpan ℝ (range ((↑) : s → ℂ)))).trans_eq
    Complex.finrank_real_complex
  rw [Fintype.card_coe] at h
  omega

theorem radialGrid_bijOn :
    BijOn radialGrid triComplex.space (closedBall (0 : ℂ) 1) := by
  rw [triComplex_space]
  exact ⟨radialGrid_mapsTo, radialGrid_injective.injOn, radialGrid_surjOn⟩

theorem radialGrid_continuous : Continuous radialGrid :=
  radialGrid_lipschitz.continuous

theorem frontier_triSet_eq :
    frontier {z : ℂ | triGauge z ≤ 1} = {z : ℂ | triGauge z = 1} :=
  Subset.antisymm (frontier_le_subset_eq continuous_triGauge continuous_const) fun _ hz =>
    mem_frontier_sublevel continuous_triGauge (fun _ z ht => triGauge_smul ht z) hz

theorem radialGrid_bdry :
    ∀ {z : ℂ}, z ∈ triComplex.space →
      (‖radialGrid z‖ = 1 ↔ z ∈ frontier triComplex.space) := by
  intro z _
  rw [triComplex_space, frontier_triSet_eq, norm_radialGrid, mem_ofPred_eq]

theorem radialGrid_lip : ∃ L : NNReal, LipschitzOnWith L radialGrid triComplex.space :=
  ⟨6, radialGrid_lipschitz.lipschitzOnWith⟩

theorem uniqueDiffOn_hull_face {s : Finset ℂ} (hs : s ∈ triComplex.faces)
    (hc : s.card = 3) : UniqueDiffOn ℝ (convexHull ℝ (s : Set ℂ)) := by
  refine uniqueDiffOn_convex (convex_convexHull ℝ _) ?_
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
  have h := (triComplex.indep hs).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by rw [Fintype.card_coe, hc, Complex.finrank_real_complex])
  simpa using h

theorem radialGrid_eqOn_sector {s : Finset ℂ} {ℓ : ℂ →L[ℝ] ℝ}
    (hle : ∀ z, ℓ z ≤ triGauge z) (hv : ∀ v ∈ s, triGauge v = ℓ v) :
    EqOn radialGrid (sectorMap ℓ) (convexHull ℝ (s : Set ℂ)) := fun z hz => by
  rw [radialGrid, sectorMap, triGauge_eq_on_hull hle hv z hz]

theorem face_sector_data {s : Finset ℂ} (hs : s ∈ triComplex.faces) (hc : s.card = 3) :
    (0 : ℂ) ∈ s ∧ ∃ ℓ : ℂ →L[ℝ] ℝ, (∀ z, ℓ z ≤ triGauge z) ∧
      ∀ v ∈ s, triGauge v = ℓ v := by
  obtain ⟨σ, hσ, rfl⟩ := triComplex_face_card_three hs hc
  exact ⟨Finset.mem_insert_self _ _, triFace_sector hσ⟩

theorem radialGrid_smooth : ∀ s ∈ triComplex.faces, s.card = 3 →
    ContDiffOn ℝ ∞ radialGrid (convexHull ℝ (s : Set ℂ) \ (s : Set ℂ)) := by
  intro s hs hc
  obtain ⟨h0, ℓ, hle, hv⟩ := face_sector_data hs hc
  refine ((contDiffOn_sectorMap ℓ).mono ?_).congr ?_
  · rintro z ⟨-, hzs⟩ rfl
    exact hzs h0
  · intro z hz
    exact radialGrid_eqOn_sector hle hv hz.1

theorem radialGrid_rank : ∀ s ∈ triComplex.faces, s.card = 3 →
    ∀ z ∈ convexHull ℝ (s : Set ℂ) \ (s : Set ℂ),
      Function.Injective (fderivWithin ℝ radialGrid (convexHull ℝ (s : Set ℂ)) z) := by
  intro s hs hc z hz
  obtain ⟨h0, ℓ, hle, hv⟩ := face_sector_data hs hc
  have hz0 : z ≠ 0 := fun h => hz.2 (h ▸ h0)
  have hℓz : 0 < ℓ z := (triGauge_eq_on_hull hle hv z hz.1) ▸ triGauge_pos hz0
  have heq := radialGrid_eqOn_sector hle hv
  rw [fderivWithin_congr heq (heq hz.1),
    DifferentiableAt.fderivWithin ((contDiffAt_sectorMap ℓ hz0).differentiableAt (by simp))
      (uniqueDiffOn_hull_face hs hc z hz.1)]
  exact injective_fderiv_sectorMap ℓ hℓz

end DifferentialGeometry.Geometry
