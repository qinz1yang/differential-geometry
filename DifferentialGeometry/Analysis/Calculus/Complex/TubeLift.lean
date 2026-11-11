module

public import DifferentialGeometry.Geometry.Thurston.Models.ConeModelSolidTorus
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryLift
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Complex Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Topology ComplexConjugate ContDiff Manifold

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace ClosedTriangle

open TwoConeFold

def planeOfL : ModelCoordinates →L[ℝ] ℂ :=
  Complex.ofRealCLM ∘L (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
    (Complex.ofRealCLM ∘L (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))).smulRight I

theorem planeOfL_apply (v : ModelCoordinates) : planeOfL v = planeOf v := by
  simp [planeOfL, planeOf, ContinuousLinearMap.smulRight_apply]

theorem hasFDerivAt_planeOf (p : ModelCoordinates) : HasFDerivAt planeOf planeOfL p := by
  have : (planeOf : ModelCoordinates → ℂ) = planeOfL := funext fun v => (planeOfL_apply v).symm
  rw [this]
  exact planeOfL.hasFDerivAt

theorem planeOf_eq_zero {v : ModelCoordinates} (h : planeOf v = 0) : v 0 = 0 ∧ v 1 = 0 := by
  constructor
  · simpa using congrArg Complex.re h
  · simpa using congrArg Complex.im h

theorem hasFDerivAt_div_two {ℓ : ℝ} (p : ModelCoordinates) :
    HasFDerivAt (fun x : ModelCoordinates => x 2 / ℓ)
      (ℓ⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) p := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := p)).const_smul ℓ⁻¹
  convert h using 1
  funext x
  simp [div_eq_inv_mul]

end ClosedTriangle

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Analysis

open DifferentialGeometry.Topology.ThreeManifold.Seifert
open DifferentialGeometry.Topology.ThreeManifold.Seifert.ClosedTriangle
open DifferentialGeometry.Topology.ThreeManifold.Seifert.TwoConeFold

theorem isLocalDiffeomorphAt_flatTubeLift {μ : ℂ} (hμ : μ ≠ 0) (v : ℂ) (a : ℤ) {P : ℕ}
    (hP : P ≠ 0) {ℓ : ℝ} (hℓ : ℓ ≠ 0) {β : ℂ → ℝ} {O : Set ℂ} (hO : IsOpen O)
    (hβ : ContDiffOn ℝ ∞ β O) {p : ModelCoordinates} (hp : planeOf p ∈ O) :
    IsLocalDiffeomorphAt (𝓡 3) PlaneCircleModel ∞
      (fun x => (μ * (planeOf x - v) * (eC (a * (x 2 / ℓ + β (planeOf x))) : ℂ),
        eC (P * (x 2 / ℓ + β (planeOf x))))) p := by
  set U : Set ModelCoordinates := planeOf ⁻¹' O with hUdef
  have hU : IsOpen U := hO.preimage ScrewGroup.contDiff_planeOf.continuous
  have hmaps : MapsTo planeOf U O := fun x hx => hx
  have hproj : ContDiff ℝ ∞ (fun x : ModelCoordinates => x 2 / ℓ) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).div_const ℓ
  have ht : ContDiffOn ℝ ∞ (fun x : ModelCoordinates => x 2 / ℓ + β (planeOf x)) U :=
    hproj.contDiffOn.add (hβ.comp ScrewGroup.contDiff_planeOf.contDiffOn hmaps)
  have hω : ContDiff ℝ ∞ (fun x => μ * (planeOf x - v)) :=
    contDiff_const.mul (ScrewGroup.contDiff_planeOf.sub contDiff_const)
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle => (w : ℂ)) := contMDiff_circle_coe
  have hGs : ContMDiffOn (𝓡 3) PlaneCircleModel ∞
      (fun x => (μ * (planeOf x - v) * (eC (a * (x 2 / ℓ + β (planeOf x))) : ℂ),
        eC (P * (x 2 / ℓ + β (planeOf x))))) U := by
    refine ContMDiffOn.prodMk ?_ ?_
    · have h2 : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞
          (fun x => (eC (a * (x 2 / ℓ + β (planeOf x))) : ℂ)) U :=
        hcoe.comp_contMDiffOn (contMDiff_eC.comp_contMDiffOn
          (contDiffOn_const.mul ht).contMDiffOn)
      exact chartContMDiffComplexMul.comp_contMDiffOn (hω.contMDiff.contMDiffOn.prodMk_space h2)
    · exact contMDiff_eC.comp_contMDiffOn (contDiffOn_const.mul ht).contMDiffOn
  have hωf : HasFDerivAt (fun x => μ * (planeOf x - v)) (μ • planeOfL) p := by
    have := ((hasFDerivAt_planeOf p).sub_const v).const_mul μ
    convert this using 1
  have hβd : HasFDerivAt β (fderiv ℝ β (planeOf p)) (planeOf p) :=
    ((hβ.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  set Lt : ModelCoordinates →L[ℝ] ℝ :=
    ℓ⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) + fderiv ℝ β (planeOf p) ∘L planeOfL
    with hLt
  have htd : HasFDerivAt (fun x : ModelCoordinates => x 2 / ℓ + β (planeOf x)) Lt p :=
    (hasFDerivAt_div_two p).add (hβd.comp p (hasFDerivAt_planeOf p))
  obtain ⟨L₁, hL₁, hL₁v⟩ := hasFDerivAt_eC_comp (htd.const_mul (a : ℝ))
  obtain ⟨L₂, hL₂, hL₂v⟩ := hasFDerivAt_eC_comp (htd.const_mul (P : ℝ))
  have hf1 := hωf.mul hL₁
  refine isLocalDiffeomorphAt_of_plane hU hp hGs (hf1.prodMk hL₂) ?_
  rw [injective_iff_map_eq_zero]
  intro w hw
  rw [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hw
  obtain ⟨hw1, hw2⟩ := hw
  have h2 : L₂ w = 0 := hw2
  rw [hL₂v] at h2
  have htw0 : Lt w = 0 := by
    have hne : ((2 * Real.pi : ℝ) : ℂ) * I *
        (eC ((P : ℝ) * (p 2 / ℓ + β (planeOf p))) : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ I_ne_zero) (Circle.coe_ne_zero _)
      exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    have := (mul_eq_zero.mp h2).resolve_left hne
    have e : (((P : ℝ) • Lt) w) = (P : ℝ) * Lt w := rfl
    rw [e] at this
    have hPt : (P : ℝ) * Lt w = 0 := by exact_mod_cast this
    rcases mul_eq_zero.mp hPt with h | h
    · exact absurd h (by exact_mod_cast hP)
    · exact h
  have h1 : (μ * (planeOf p - v)) * L₁ w +
      (eC ((a : ℝ) * (p 2 / ℓ + β (planeOf p))) : ℂ) * (μ * planeOfL w) = 0 := by
    have := hw1
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  rw [hL₁v] at h1
  have hzw : planeOfL w = 0 := by
    have hat : ((((a : ℝ) • Lt) w : ℝ) : ℂ) = 0 := by
      have e : (((a : ℝ) • Lt) w) = (a : ℝ) * Lt w := rfl
      rw [e, htw0, mul_zero, ofReal_zero]
    rw [hat, mul_zero, mul_zero, zero_add] at h1
    have hne : (eC ((a : ℝ) * (p 2 / ℓ + β (planeOf p))) : ℂ) * μ ≠ 0 :=
      mul_ne_zero (Circle.coe_ne_zero _) hμ
    have : (eC ((a : ℝ) * (p 2 / ℓ + β (planeOf p))) : ℂ) * μ * planeOfL w = 0 := by
      rw [← h1]; ring
    exact (mul_eq_zero.mp this).resolve_left hne
  have hzw' := hzw
  rw [planeOfL_apply] at hzw'
  obtain ⟨h0, h1'⟩ := planeOf_eq_zero hzw'
  have h2' : w 2 = 0 := by
    have := htw0
    rw [hLt, add_apply, ContinuousLinearMap.comp_apply, hzw, map_zero,
      add_zero] at this
    have h3 : ℓ⁻¹ * w 2 = 0 := by simpa using this
    exact (mul_eq_zero.mp h3).resolve_left (inv_ne_zero hℓ)
  exact eq_zero_of_coords h0 h1' h2'

end DifferentialGeometry.Analysis
