module

public import DifferentialGeometry.Analysis.LinearAlgebra.Rank
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import DifferentialGeometry.Geometry.Collapse.EdgeRowSequence
public import DifferentialGeometry.Topology.Handle.Embedding
public import DifferentialGeometry.Topology.Manifold.RegularLevel.SublevelDiffeomorph
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Algebra.ConstMulAction
public import DifferentialGeometry.Geometry.Collapse.Inhabitants.EdgeCapHeight
public import DifferentialGeometry.Analysis.ODE.Flow.CutoffInterval

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Set Function Manifold Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Collapse.EdgeCapSurface
open DifferentialGeometry.Geometry.Collapse.EdgeCapProduct
open DifferentialGeometry.Geometry.Collapse.EdgeCapCarrier
open DifferentialGeometry.Geometry.Collapse.EdgeCapHeight
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.ODE
namespace DifferentialGeometry.Geometry.Collapse.EdgeCapFlow

def capFlowCutoff (Δ x : ℝ) : ℝ := edgeCoordinateProfile (x / (Δ / 2))
theorem capFlowCutoff_smooth (Δ : ℝ) : ContDiff ℝ ∞ (capFlowCutoff Δ) :=
  edgeProfiles_contDiff.1.comp (contDiff_id.div_const (Δ / 2))
theorem capFlowCutoff_compact (Δ : ℝ) (hΔ : 0 < Δ) : HasCompactSupport (capFlowCutoff Δ) := by
  have hK : HasCompactSupport edgeCoordinateProfile :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) edgeProfiles_support.1
  have hh := hK.comp_smul (inv_ne_zero (div_pos hΔ (by norm_num : (0 : ℝ) < 2)).ne')
  change HasCompactSupport (fun x : ℝ => edgeCoordinateProfile (x / (Δ / 2)))
  simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using hh

theorem capFlowCutoff_one (Δ : ℝ) (hΔ : 0 < Δ) (x : ℝ) (hx : |x| ≤ 4 * Δ) :
    capFlowCutoff Δ x = 1 := by
  apply edgeProfiles_plateaus.1
  change -(8 : ℝ) ≤ x / (Δ / 2) ∧ x / (Δ / 2) ≤ 8
  rw [← abs_le, abs_div, abs_of_pos (div_pos hΔ (by norm_num))]
  apply (div_le_iff₀ (div_pos hΔ (by norm_num))).mpr
  nlinarith

theorem capFlowCutoff_zero (Δ : ℝ) (hΔ : 0 < Δ) (x : ℝ) (hx : 5 * Δ ≤ |x|) :
    capFlowCutoff Δ x = 0 := by
  by_contra hn
  have hs : x / (Δ / 2) ∈ tsupport edgeCoordinateProfile :=
    subset_tsupport _ hn
  have hb := edgeProfiles_support.1 hs
  have ha : |x / (Δ / 2)| ≤ 9 := abs_le.mpr hb
  rw [abs_div, abs_of_pos (div_pos hΔ (by norm_num))] at ha
  have hm := (div_le_iff₀ (div_pos hΔ (by norm_num))).mp ha
  nlinarith

def capScalarField (Δ : ℝ) (x : ℝ) : TangentSpace 𝓘(ℝ, ℝ) x := capFlowCutoff Δ x

theorem capScalarField_smooth (Δ : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun x : ℝ => (⟨x, capScalarField Δ x⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
  contMDiff_vectorSpace_iff_contDiff.mpr (capFlowCutoff_smooth Δ)

theorem capScalarComplete (Δ : ℝ) (hΔ : 0 < Δ) :
    ∀ x : ℝ, ∃ γ : ℝ → ℝ, γ 0 = x ∧ IsMIntegralCurve γ (capScalarField Δ) :=
  exists_globalIntegralCurve_of_compactSupport (capScalarField Δ) (capScalarField_smooth Δ)
    (capFlowCutoff_compact Δ hΔ)

def capScalarFlow (Δ : ℝ) (hΔ : 0 < Δ) (t : ℝ) : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
  curveAtDiffeomorph (capScalarField Δ) (capScalarField_smooth Δ) (capScalarComplete Δ hΔ) t

theorem capScalarFlow_joint (Δ : ℝ) (hΔ : 0 < Δ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × ℝ => capScalarFlow Δ hΔ q.1 q.2) :=
  contMDiff_curveAt (capScalarField Δ) (capScalarField_smooth Δ) (capScalarComplete Δ hΔ)

private theorem capScalarFlow_cutoff_properties (Δ : ℝ) (hΔ : 0 < Δ) :
    (∀ x, |x| < 5 * Δ → ∀ t, |capScalarFlow Δ hΔ t x| < 5 * Δ) ∧
    (∀ x, 5 * Δ ≤ |x| → ∀ t, capScalarFlow Δ hΔ t x = x) ∧
    (∀ t, |t| < 4 * Δ → capScalarFlow Δ hΔ t 0 = t) := by
  have h := curveAt_cutoffScalarField (a := Δ) hΔ (capScalarField Δ)
    (capScalarField_smooth Δ) (capScalarComplete Δ hΔ)
    (fun x hx => capFlowCutoff_zero Δ hΔ x hx)
    (fun x hx => capFlowCutoff_one Δ hΔ x hx)
  simpa only [capScalarFlow, curveAtDiffeomorph_apply] using h

theorem capScalarFlow_zero (Δ : ℝ) (hΔ : 0 < Δ) :
    capScalarFlow Δ hΔ 0 = Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞ :=
  curveAtDiffeomorph_zero _ _ _

theorem capScalarFlow_add (Δ : ℝ) (hΔ : 0 < Δ) (s t : ℝ) :
    (capScalarFlow Δ hΔ s).trans (capScalarFlow Δ hΔ t) = capScalarFlow Δ hΔ (s + t) :=
  (curveAtDiffeomorph_add _ _ _ s t).symm

theorem capScalarFlow_fixed (Δ : ℝ) (hΔ : 0 < Δ) (x : ℝ) (hx : 5 * Δ ≤ |x|) (t : ℝ) :
    capScalarFlow Δ hΔ t x = x :=
  (capScalarFlow_cutoff_properties Δ hΔ).2.1 x hx t

theorem capScalarFlow_preserves_interval (Δ : ℝ) (hΔ : 0 < Δ) (x : ℝ)
    (hx : |x| < 5 * Δ) (t : ℝ) : |capScalarFlow Δ hΔ t x| < 5 * Δ :=
  (capScalarFlow_cutoff_properties Δ hΔ).1 x hx t

theorem capScalarFlow_translation (Δ : ℝ) (hΔ : 0 < Δ) (t : ℝ) (ht : |t| < 4 * Δ) :
    capScalarFlow Δ hΔ t 0 = t :=
  (capScalarFlow_cutoff_properties Δ hΔ).2.2 t ht

def capFlowInterval (Δ : ℝ) : TopologicalSpace.Opens ℝ :=
  ⟨{x | |x| < 5 * Δ}, isOpen_lt continuous_abs continuous_const⟩

theorem capScalarFlow_symm (Δ : ℝ) (hΔ : 0 < Δ) (t : ℝ) :
    (capScalarFlow Δ hΔ t).symm = capScalarFlow Δ hΔ (-t) :=
  curveAtDiffeomorph_symm _ _ _ t

def capIntervalFlow (Δ : ℝ) (hΔ : 0 < Δ) (t : ℝ) :
    capFlowInterval Δ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ capFlowInterval Δ where
  toFun x := ⟨capScalarFlow Δ hΔ t x, capScalarFlow_preserves_interval Δ hΔ x x.2 t⟩
  invFun x := ⟨capScalarFlow Δ hΔ (-t) x, capScalarFlow_preserves_interval Δ hΔ x x.2 (-t)⟩
  left_inv x := by
    apply Subtype.ext
    change capScalarFlow Δ hΔ (-t) (capScalarFlow Δ hΔ t x) = x
    rw [← capScalarFlow_symm]
    exact (capScalarFlow Δ hΔ t).symm_apply_apply x
  right_inv x := by
    apply Subtype.ext
    change capScalarFlow Δ hΔ t (capScalarFlow Δ hΔ (-t) x) = x
    rw [← capScalarFlow_symm]
    exact (capScalarFlow Δ hΔ t).apply_symm_apply x
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (capFlowInterval Δ) _).mp
    exact (capScalarFlow Δ hΔ t).contMDiff.comp contMDiff_subtype_val
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff (capFlowInterval Δ) _).mp
    exact (capScalarFlow Δ hΔ (-t)).contMDiff.comp contMDiff_subtype_val

theorem capIntervalFlow_joint (Δ : ℝ) (hΔ : 0 < Δ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × capFlowInterval Δ => capIntervalFlow Δ hΔ q.1 q.2) := by
  apply (ContMDiff.subtypeVal_comp_iff (capFlowInterval Δ) _).mp
  exact (capScalarFlow_joint Δ hΔ).comp
    (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd))

theorem capIntervalFlow_zero (Δ : ℝ) (hΔ : 0 < Δ) :
    capIntervalFlow Δ hΔ 0 = Diffeomorph.refl 𝓘(ℝ, ℝ) (capFlowInterval Δ) ∞ := by
  ext x
  change capScalarFlow Δ hΔ 0 x = x
  rw [capScalarFlow_zero]
  rfl

theorem capIntervalFlow_add (Δ : ℝ) (hΔ : 0 < Δ) (s t : ℝ) :
    (capIntervalFlow Δ hΔ s).trans (capIntervalFlow Δ hΔ t) = capIntervalFlow Δ hΔ (s + t) := by
  ext x
  have h := congrArg (fun D : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ => D x)
    (capScalarFlow_add Δ hΔ s t)
  exact h

open DifferentialGeometry.Geometry.Collapse.EdgeCapSurface
open DifferentialGeometry.Geometry.Collapse.EdgeCapProduct
open DifferentialGeometry.Geometry.Collapse.EdgeCapHeight

def capRadialProductFlow (Δ : ℝ) (hΔ : 0 < Δ) (t : ℝ) :
    (capFlowInterval Δ × E2) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
      (capFlowInterval Δ × E2) :=
  (capIntervalFlow Δ hΔ t).prodCongr (Diffeomorph.refl (𝓡 2) E2 ∞)

theorem capRadialProductFlow_radial (Δ : ℝ) (hΔ : 0 < Δ) (t : ℝ)
    (p : capFlowInterval Δ × E2) : (capRadialProductFlow Δ hΔ t p).2 = p.2 := rfl

theorem capRadialProductFlow_height (Δ : ℝ) (hΔ : 0 < Δ) (t : ℝ)
    (p : capFlowInterval Δ × E2) :
    capExampleF (capProductCoordinates
      (((capRadialProductFlow Δ hΔ t p).1 : ℝ), (capRadialProductFlow Δ hΔ t p).2)) =
      capExampleF (capProductCoordinates ((p.1 : ℝ), p.2)) := by
  simp only [capExampleF, Diffeomorph.symm_apply_apply, capRadialProductFlow_radial]

theorem capRadialProductFlow_joint (Δ : ℝ) (hΔ : 0 < Δ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun q : ℝ × (capFlowInterval Δ × E2) => capRadialProductFlow Δ hΔ q.1 q.2) :=
  ((capIntervalFlow_joint Δ hΔ).comp
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)

theorem capRadialProductFlow_zero (Δ : ℝ) (hΔ : 0 < Δ) :
    capRadialProductFlow Δ hΔ 0 =
      Diffeomorph.refl (𝓘(ℝ, ℝ).prod (𝓡 2)) (capFlowInterval Δ × E2) ∞ := by
  apply DFunLike.ext
  intro p
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun D => (D p.1 : ℝ)) (capIntervalFlow_zero Δ hΔ)
  · rfl

theorem capRadialProductFlow_add (Δ : ℝ) (hΔ : 0 < Δ) (s t : ℝ) :
    (capRadialProductFlow Δ hΔ s).trans (capRadialProductFlow Δ hΔ t) =
      capRadialProductFlow Δ hΔ (s + t) := by
  apply DFunLike.ext
  intro p
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun D => (D p.1 : ℝ)) (capIntervalFlow_add Δ hΔ s t)
  · rfl

end DifferentialGeometry.Geometry.Collapse.EdgeCapFlow

open DifferentialGeometry.Geometry.Collapse.EdgeCapDistance
open DifferentialGeometry.Geometry.Collapse.EdgeCapFlow
open DifferentialGeometry.Analysis
attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold
namespace DifferentialGeometry.Geometry.Collapse.EdgeCapSlab

theorem delta_pos : 0 < capExampleDelta :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 100000000) capExampleDelta_large

def radialHeight (z : E2) : ℝ := capCollarHeight capExampleEpsilon z

theorem radialHeight_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ radialHeight :=
  (capCollarHeight_smooth _).contMDiff

def productSlab : TopologicalSpace.Opens (ℝ × E2) :=
  ⟨{p | |p.1| < 5 * capExampleDelta ∧ radialHeight p.2 < 5 * capExampleDelta},
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (isOpen_lt (radialHeight_smooth.continuous.comp continuous_snd) continuous_const)⟩

def rowHeight (p : ℝ × E2) : ℝ :=
  edgeRowHeight capExampleDelta (fun q => radialHeight q.2) (fun _ => 1) p

theorem rowHeight_smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ rowHeight := by
  unfold rowHeight edgeRowHeight
  simp only [div_one]
  exact contMDiff_const.mul
    (contDiff_edgeSublevelProfile.contMDiff.comp
      ((radialHeight_smooth.comp contMDiff_snd).div_const capExampleDelta))

def slabCoord (p : productSlab) : ℝ := (p : ℝ × E2).1

def slabBoundary (p : productSlab) : ℝ := 4 * capExampleDelta - rowHeight p

theorem slabCoord_smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ slabCoord :=
  contMDiff_fst.comp contMDiff_subtype_val

theorem slabBoundary_smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ slabBoundary :=
  contMDiff_const.sub (rowHeight_smooth.comp contMDiff_subtype_val)

theorem slabCoord_regular (p : productSlab) :
    Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) slabCoord p) := by
  change Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ)
    ((fun q : ℝ × E2 => q.1) ∘ Subtype.val) p)
  rw [mfderiv_comp p mdifferentiableAt_fst
    (DifferentialGeometry.hasMFDerivAt_subtype_val productSlab p).mdifferentiableAt,
    DifferentialGeometry.mfderiv_subtype_val, mfderiv_fst]
  intro r
  exact ⟨(r, 0), rfl⟩

theorem rowHeight_boundary_radius (p : ℝ × E2)
    (hb : rowHeight p = 4 * capExampleDelta) :
    capExampleEpsilon * ‖p.2‖ = 4 * capExampleDelta := by
  have hF : radialHeight p.2 = 4 * capExampleDelta := by
    by_cases hq : radialHeight p.2 / capExampleDelta ≤ 2
    · have hh := edgeSublevelProfile_le_two hq
      unfold rowHeight edgeRowHeight at hb
      simp only [div_one] at hb
      nlinarith [delta_pos]
    · unfold rowHeight edgeRowHeight at hb
      simp only [div_one] at hb
      rw [edgeSublevelProfile_eq_self (le_of_lt (lt_of_not_ge hq))] at hb
      have hmul : capExampleDelta * (radialHeight p.2 / capExampleDelta) =
          radialHeight p.2 := by field_simp [delta_pos.ne']
      rwa [hmul] at hb
  have hle := capCollarHeight_le_radius capExampleEpsilon capExampleEpsilon_pos.le p.2
  have hn : 9 ≤ ‖p.2‖ := by
    change radialHeight p.2 ≤ capExampleEpsilon * ‖p.2‖ at hle
    have he := capExampleDelta_height_error
    rw [hF] at hle
    nlinarith [capExampleEpsilon_pos]
  unfold radialHeight capCollarHeight at hF
  rwa [capRadialProfile_linear hn] at hF

theorem rowHeight_boundary_eventually (p : ℝ × E2)
    (hb : rowHeight p = 4 * capExampleDelta) :
    rowHeight =ᶠ[𝓝 p] fun q => capExampleEpsilon * ‖q.2‖ := by
  have hr := rowHeight_boundary_radius p hb
  have hn : 9 < ‖p.2‖ := by
    have he := capExampleDelta_height_error
    nlinarith [capExampleEpsilon_pos]
  have hfar : ∀ᶠ q : ℝ × E2 in 𝓝 p, 9 < ‖q.2‖ :=
    ((continuous_norm.comp continuous_snd).continuousAt).eventually (lt_mem_nhds hn)
  have hscaled : ∀ᶠ q : ℝ × E2 in 𝓝 p,
      2 * capExampleDelta < capExampleEpsilon * ‖q.2‖ :=
    ((continuous_const.mul (continuous_norm.comp continuous_snd)).continuousAt).eventually
      (lt_mem_nhds (by
        change 2 * capExampleDelta < capExampleEpsilon * ‖p.2‖
        rw [hr]; linarith [delta_pos]))
  filter_upwards [hfar, hscaled] with q hq hq'
  change capExampleDelta * edgeSublevelProfile
    (capExampleEpsilon * capRadialProfile ‖q.2‖ / 1 / capExampleDelta) = _
  rw [capRadialProfile_linear hq.le]
  simp only [div_one]
  rw [edgeSublevelProfile_eq_self (by
    rw [le_div_iff₀ delta_pos]; linarith)]
  field_simp [delta_pos.ne']

theorem slabBoundary_regular (p : productSlab) (hb : slabBoundary p = 0) :
    Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
      (fun q : productSlab => (slabCoord q, slabBoundary q)) p) := by
  have hh : rowHeight (p : ℝ × E2) = 4 * capExampleDelta := by
    change 4 * capExampleDelta - rowHeight (p : ℝ × E2) = 0 at hb
    exact (sub_eq_zero.mp hb).symm
  have hr := rowHeight_boundary_radius (p : ℝ × E2) hh
  have hdenom : 4 * capExampleDelta ≠ 0 :=
    mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) delta_pos.ne'
  have hz : (p : ℝ × E2).2 ≠ 0 := by
    intro hz
    rw [hz, norm_zero, mul_zero] at hr
    exact hdenom hr.symm
  have hn : DifferentiableAt ℝ (norm : E2 → ℝ) (p : ℝ × E2).2 :=
    (contDiffAt_norm (n := (1 : ℕ∞ω)) ℝ hz).differentiableAt (by norm_num)
  let L : E2 →L[ℝ] ℝ := fderiv ℝ (norm : E2 → ℝ) (p : ℝ × E2).2
  have hL : L (p : ℝ × E2).2 = ‖(p : ℝ × E2).2‖ := hn.fderiv_norm_self
  have hN : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ)
      (fun q : ℝ × E2 => ‖q.2‖) (p : ℝ × E2)
      (L.comp (ContinuousLinearMap.snd ℝ ℝ E2)) :=
    hn.hasFDerivAt.hasMFDerivAt.comp (p : ℝ × E2)
      (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) (p : ℝ × E2))
  have hB := (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ).prod (𝓡 2))
    (I' := 𝓘(ℝ, ℝ)) (4 * capExampleDelta) (p : ℝ × E2)).sub
    (hN.const_smul capExampleEpsilon)
  have hfst := hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) (p : ℝ × E2)
  have hpair : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
      (fun q : ℝ × E2 => (q.1, 4 * capExampleDelta - capExampleEpsilon * ‖q.2‖))
      (p : ℝ × E2)
      ((ContinuousLinearMap.fst ℝ ℝ E2).prod
        (0 - capExampleEpsilon • L.comp (ContinuousLinearMap.snd ℝ ℝ E2))) :=
    ⟨hfst.1.prodMk hB.1, hfst.2.prodMk hB.2⟩
  have he := rowHeight_boundary_eventually (p : ℝ × E2) hh
  have hepair : (fun q : ℝ × E2 => (q.1, 4 * capExampleDelta - rowHeight q)) =ᶠ[𝓝 ↑p]
      fun q => (q.1, 4 * capExampleDelta - capExampleEpsilon * ‖q.2‖) := by
    filter_upwards [he] with q hq
    rw [hq]
  have hactual := hpair.congr_of_eventuallyEq_abuse hepair
  change Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
    (fun q : productSlab => ((q : ℝ × E2).1, 4 * capExampleDelta - rowHeight q)) p)
  rw [DifferentialGeometry.mfderiv_restrict_open
    (fun q : ℝ × E2 => (q.1, 4 * capExampleDelta - rowHeight q)) productSlab p,
    hactual.mfderiv]
  intro v
  refine ⟨(v.1, (-(v.2) / (4 * capExampleDelta)) • (p : ℝ × E2).2), ?_⟩
  apply Prod.ext
  · rfl
  · simp only [zero_sub]
    change -(capExampleEpsilon * L ((-(v.2) / (4 * capExampleDelta)) •
      (p : ℝ × E2).2)) = v.2
    rw [map_smul, smul_eq_mul, hL]
    rw [mul_left_comm, hr]
    rw [div_mul_cancel₀ _ hdenom, neg_neg]

def diskRadius : ℝ := 4 * capExampleDelta / capExampleEpsilon

theorem diskRadius_pos : 0 < diskRadius :=
  div_pos (mul_pos (by norm_num) delta_pos) capExampleEpsilon_pos

def diskScaling : E2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ E2 :=
  (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E2)
    (Units.mk0 diskRadius diskRadius_pos.ne')).toDiffeomorph

def diskEmbedding (z : ClosedCell 2) : E2 := diskScaling z

theorem diskEmbedding_smoothEmbedding :
    IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ diskEmbedding :=
  (Handle.closedCellInclusion_isSmoothEmbedding 1).diffeomorph_comp diskScaling

theorem diskEmbedding_range : range diskEmbedding = {z : E2 | ‖z‖ ≤ diskRadius} := by
  ext z
  constructor
  · rintro ⟨b, rfl⟩
    change ‖diskRadius • (b : E2)‖ ≤ diskRadius
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos diskRadius_pos]
    nlinarith [b.2, diskRadius_pos]
  · intro hz
    let b : ClosedCell 2 := ⟨diskRadius⁻¹ • z, by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr diskRadius_pos)]
      exact (inv_mul_le_iff₀ diskRadius_pos).mpr (by simpa using hz)⟩
    refine ⟨b, ?_⟩
    change diskRadius • (diskRadius⁻¹ • z) = z
    rw [smul_smul, mul_inv_cancel₀ diskRadius_pos.ne', one_smul]

theorem diskEmbedding_fibre_range : range diskEmbedding =
    {z : E2 | ((0 : ℝ), z) ∈ productSlab ∧ rowHeight (0, z) ≤ 4 * capExampleDelta} := by
  rw [diskEmbedding_range]
  ext z
  have hr : 9 * capExampleEpsilon ≤ 4 * capExampleDelta := by
    linarith [capExampleDelta_height_error, delta_pos]
  have hH : rowHeight (0, z) ≤ 4 * capExampleDelta ↔
      capExampleEpsilon * ‖z‖ ≤ 4 * capExampleDelta := by
    change edgeRowHeight capExampleDelta _ _ (0, z) ≤ _ ↔ _
    rw [edgeRowHeight_le_iff delta_pos]
    simp only [div_one]
    exact capCollarHeight_sublevel capExampleEpsilon_pos hr
  constructor
  · intro hz
    change ‖z‖ ≤ diskRadius at hz
    have hn : capExampleEpsilon * ‖z‖ ≤ 4 * capExampleDelta := by
      rw [diskRadius, le_div_iff₀ capExampleEpsilon_pos] at hz
      nlinarith
    refine ⟨?_, hH.mpr hn⟩
    change |(0 : ℝ)| < 5 * capExampleDelta ∧ radialHeight z < 5 * capExampleDelta
    refine ⟨by simp only [abs_zero]; exact mul_pos (by norm_num) delta_pos, ?_⟩
    exact (capCollarHeight_le_radius _ capExampleEpsilon_pos.le z).trans_lt
      (by linarith [delta_pos])
  · intro hz
    change ‖z‖ ≤ diskRadius
    rw [diskRadius, le_div_iff₀ capExampleEpsilon_pos]
    nlinarith [hH.mp hz.2]

def diskLift (c : ClosedCell 2) : productSlab :=
  ⟨(0, diskEmbedding c), ((diskEmbedding_fibre_range ▸ mem_range_self c)).1⟩

theorem diskLift_smooth : ContMDiff (𝓡∂ 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ diskLift := by
  apply (ContMDiff.subtypeVal_comp_iff productSlab diskLift).mp
  exact contMDiff_const.prodMk diskEmbedding_smoothEmbedding.contMDiff

theorem diskLift_surjective (p : productSlab) (hp : slabCoord p = 0)
    (hB : 0 ≤ slabBoundary p) : ∃ c : ClosedCell 2, diskLift c = p := by
  have hmem : (p : ℝ × E2).2 ∈ range diskEmbedding := by
    rw [diskEmbedding_fibre_range]
    refine ⟨?_, ?_⟩
    · have he : ((0 : ℝ), (p : ℝ × E2).2) = (p : ℝ × E2) :=
        Prod.ext hp.symm rfl
      rw [he]
      exact p.2
    · exact sub_nonneg.mp hB
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, ?_⟩
  apply Subtype.ext
  exact Prod.ext hp.symm hc

theorem fibre_disk :
    let _ := DifferentialGeometry.Manifold.RegularLevel.regularSublevelChartedSpace
      finrank_real_prod_euclideanTwo slabCoord_smooth slabBoundary_smooth
      (fun p _ _ => slabCoord_regular p) (fun p _ hb => slabBoundary_regular p hb)
    Nonempty (ClosedCell 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯
      {p : productSlab // slabCoord p = 0 ∧ 0 ≤ slabBoundary p}) := by
  refine DifferentialGeometry.Manifold.RegularLevel.nonempty_diffeomorph_regular_sublevel_of_lift
    finrank_real_prod_euclideanTwo slabCoord_smooth slabBoundary_smooth
    (fun p _ _ => slabCoord_regular p) (fun p _ hb => slabBoundary_regular p hb)
    diskEmbedding_smoothEmbedding
    (show ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun p : productSlab => (p : ℝ × E2).2) from
      contMDiff_snd.comp contMDiff_subtype_val) diskLift_smooth ?_ ?_ ?_
  · intro c
    refine ⟨rfl, ?_⟩
    apply sub_nonneg.mpr
    exact ((diskEmbedding_fibre_range ▸ mem_range_self c)).2
  · intro c
    rfl
  · exact diskLift_surjective

def ambientFlow (t : ℝ) :
    (ℝ × E2) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯ (ℝ × E2) :=
  (capScalarFlow capExampleDelta delta_pos t).prodCongr (Diffeomorph.refl (𝓡 2) E2 ∞)

theorem ambientFlow_joint :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun q : ℝ × (ℝ × E2) => ambientFlow q.1 q.2) :=
  ((capScalarFlow_joint capExampleDelta delta_pos).comp
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)

theorem ambientFlow_preserves (t : ℝ) {p : ℝ × E2} :
    p ∈ productSlab ↔ ambientFlow t p ∈ productSlab := by
  change (|p.1| < 5 * capExampleDelta ∧ radialHeight p.2 < 5 * capExampleDelta) ↔
    (|capScalarFlow capExampleDelta delta_pos t p.1| < 5 * capExampleDelta ∧
      radialHeight p.2 < 5 * capExampleDelta)
  constructor
  · intro h
    exact ⟨capScalarFlow_preserves_interval _ _ _ h.1 t, h.2⟩
  · intro h
    have hn := capScalarFlow_preserves_interval capExampleDelta delta_pos
      (capScalarFlow capExampleDelta delta_pos t p.1) h.1 (-t)
    rw [← capScalarFlow_symm] at hn
    simpa only [Diffeomorph.symm_apply_apply] using And.intro hn h.2

theorem ambientFlow_zero :
    ambientFlow 0 = Diffeomorph.refl (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × E2) ∞ := by
  apply DFunLike.ext
  intro p
  exact Prod.ext
    (congrArg (fun D => D p.1) (capScalarFlow_zero capExampleDelta delta_pos)) rfl

theorem ambientFlow_add (s t : ℝ) :
    (ambientFlow s).trans (ambientFlow t) = ambientFlow (s + t) := by
  apply DFunLike.ext
  intro p
  exact Prod.ext
    (congrArg (fun D => D p.1) (capScalarFlow_add capExampleDelta delta_pos s t)) rfl

def slabFlow (t : ℝ) :
    productSlab ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯ productSlab :=
  (ambientFlow t).restrict (fun p => ambientFlow_preserves t (p := p))

theorem slabFlow_joint :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun q : ℝ × productSlab => slabFlow q.1 q.2) :=
  Diffeomorph.contMDiff_restrict ambientFlow ambientFlow_joint
    (fun t p => ambientFlow_preserves t (p := p))

theorem slabFlow_zero :
    slabFlow 0 = Diffeomorph.refl (𝓘(ℝ, ℝ).prod (𝓡 2)) productSlab ∞ := by
  apply DFunLike.ext
  intro p
  apply Subtype.ext
  exact congrArg (fun D => D (p : ℝ × E2)) ambientFlow_zero

theorem slabFlow_add (s t : ℝ) : (slabFlow s).trans (slabFlow t) = slabFlow (s + t) := by
  apply DFunLike.ext
  intro p
  apply Subtype.ext
  exact congrArg (fun D => D (p : ℝ × E2)) (ambientFlow_add s t)

theorem slabFlow_height (t : ℝ) (p : productSlab) :
    rowHeight (slabFlow t p) = rowHeight p := rfl

theorem slabFlow_central (p : productSlab) (hp : slabCoord p = 0) (t : ℝ)
    (ht : |t| < 4 * capExampleDelta) : slabCoord (slabFlow t p) = t := by
  change capScalarFlow capExampleDelta delta_pos t (p : ℝ × E2).1 = t
  change (p : ℝ × E2).1 = 0 at hp
  rw [hp]
  exact capScalarFlow_translation _ _ _ ht

def sourceSlab : TopologicalSpace.Opens E3 :=
  ⟨capProductCoordinates.symm ⁻¹' (productSlab : Set (ℝ × E2)),
    productSlab.isOpen.preimage capProductCoordinates.symm.continuous⟩

def slabCoordinates :
    productSlab ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓡 3⟯ sourceSlab :=
  capProductCoordinates.restrict (fun p => by
    change p ∈ productSlab ↔ capProductCoordinates.symm (capProductCoordinates p) ∈ productSlab
    rw [Diffeomorph.symm_apply_apply])

def nativeSlabCoordinates :
    letI := DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph
      (M := sourceSlab) Manifold.euclideanThreeProdHomeomorph
    productSlab ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯ sourceSlab := by
  letI := DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph
    (M := sourceSlab) Manifold.euclideanThreeProdHomeomorph
  exact {
    toEquiv := slabCoordinates.toEquiv
    contMDiff_toFun := (DifferentialGeometry.Manifold.contMDiff_chartedSpaceTransHomeomorph_iff
      (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) Manifold.euclideanThreeProdHomeomorph
      Manifold.euclideanThreeProdEquiv Manifold.euclideanThreeProd_compat
      (𝓘(ℝ, ℝ).prod (𝓡 2))).mpr slabCoordinates.contMDiff
    contMDiff_invFun :=
      (DifferentialGeometry.Manifold.contMDiff_chartedSpaceTransHomeomorph_source_iff
        (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) Manifold.euclideanThreeProdHomeomorph
        Manifold.euclideanThreeProdEquiv Manifold.euclideanThreeProd_compat
        (𝓘(ℝ, ℝ).prod (𝓡 2))).mpr slabCoordinates.symm.contMDiff }

section NativeSource
local instance sourceNativeChart : ChartedSpace (ModelProd ℝ E2) sourceSlab :=
  DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph
    (M := sourceSlab) Manifold.euclideanThreeProdHomeomorph
local instance sourceNativeManifold :
    IsManifold (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ sourceSlab := Manifold.edgeSource_isManifold

def sourceCoord (x : sourceSlab) : ℝ := capThreeCoord x

def sourceBoundary (x : sourceSlab) : ℝ :=
  slabBoundary (nativeSlabCoordinates.symm x)

theorem nativeSlabCoordinates_symm_val (x : sourceSlab) :
    (nativeSlabCoordinates.symm x : ℝ × E2) = capProductCoordinates.symm x := rfl

theorem sourceBoundary_literal (x : sourceSlab) : sourceBoundary x =
    4 * capExampleDelta - edgeRowHeight capExampleDelta capExampleF (fun _ => 1) x := by
  change 4 * capExampleDelta - rowHeight (nativeSlabCoordinates.symm x) = _
  unfold rowHeight edgeRowHeight radialHeight
  rw [nativeSlabCoordinates_symm_val]
  rfl

theorem sourceCoord_smooth :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ sourceCoord :=
  slabCoord_smooth.comp nativeSlabCoordinates.symm.contMDiff

theorem sourceBoundary_smooth :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ sourceBoundary :=
  slabBoundary_smooth.comp nativeSlabCoordinates.symm.contMDiff

theorem sourceCoord_regular (x : sourceSlab) :
    Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) sourceCoord x) := by
  change Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ)
    (slabCoord ∘ nativeSlabCoordinates.symm) x)
  rw [mfderiv_comp x
    ((slabCoord_smooth _).mdifferentiableAt (by simp))
    ((nativeSlabCoordinates.symm.contMDiff _).mdifferentiableAt (by simp))]
  exact (slabCoord_regular (nativeSlabCoordinates.symm x)).comp
    (nativeSlabCoordinates.symm.mfderivToContinuousLinearEquiv (by simp) x).surjective

theorem sourceBoundary_regular (x : sourceSlab) (hb : sourceBoundary x = 0) :
    Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
      (fun q : sourceSlab => (sourceCoord q, sourceBoundary q)) x) := by
  change Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
    ((fun q : productSlab => (slabCoord q, slabBoundary q)) ∘ nativeSlabCoordinates.symm) x)
  rw [mfderiv_comp x
    (((slabCoord_smooth _).mdifferentiableAt (by simp)).prodMk_space
      ((slabBoundary_smooth _).mdifferentiableAt (by simp)))
    ((nativeSlabCoordinates.symm.contMDiff _).mdifferentiableAt (by simp))]
  exact (slabBoundary_regular (nativeSlabCoordinates.symm x) hb).comp
    (nativeSlabCoordinates.symm.mfderivToContinuousLinearEquiv (by simp) x).surjective
theorem sourceCoord_model (x : sourceSlab) :
    sourceCoord x = slabCoord (nativeSlabCoordinates.symm x) := rfl

def sourceDiskLift (c : ClosedCell 2) : sourceSlab := nativeSlabCoordinates (diskLift c)

theorem sourceDiskLift_val (c : ClosedCell 2) :
    (sourceDiskLift c : E3) = capProductCoordinates (0, diskEmbedding c) := rfl

def sourceRadialProjection (x : sourceSlab) : E2 :=
  (nativeSlabCoordinates.symm x : ℝ × E2).2

theorem sourceDiskLift_smooth :
    ContMDiff (𝓡∂ 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ sourceDiskLift :=
  nativeSlabCoordinates.contMDiff.comp diskLift_smooth

theorem sourceRadialProjection_smooth :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ sourceRadialProjection :=
  (contMDiff_snd.comp contMDiff_subtype_val).comp nativeSlabCoordinates.symm.contMDiff

theorem sourceDiskLift_coord (c : ClosedCell 2) : sourceCoord (sourceDiskLift c) = 0 := by
  rw [sourceCoord_model]
  change slabCoord (nativeSlabCoordinates.symm (nativeSlabCoordinates (diskLift c))) = 0
  rw [Diffeomorph.symm_apply_apply]
  rfl

theorem sourceDiskLift_boundary (c : ClosedCell 2) :
    0 ≤ sourceBoundary (sourceDiskLift c) := by
  change 0 ≤ slabBoundary (nativeSlabCoordinates.symm
    (nativeSlabCoordinates (diskLift c)))
  rw [Diffeomorph.symm_apply_apply]
  apply sub_nonneg.mpr
  exact ((diskEmbedding_fibre_range ▸ mem_range_self c)).2

theorem sourceDiskLift_projection (c : ClosedCell 2) :
    sourceRadialProjection (sourceDiskLift c) = diskEmbedding c := by
  unfold sourceRadialProjection sourceDiskLift
  rw [Diffeomorph.symm_apply_apply]
  rfl

theorem sourceDiskLift_surjective (x : sourceSlab) (hc : sourceCoord x = 0)
    (hB : 0 ≤ sourceBoundary x) : ∃ c : ClosedCell 2, sourceDiskLift c = x := by
  rw [sourceCoord_model] at hc
  obtain ⟨c, hce⟩ := diskLift_surjective (nativeSlabCoordinates.symm x) hc hB
  refine ⟨c, ?_⟩
  unfold sourceDiskLift
  rw [hce, Diffeomorph.apply_symm_apply]

theorem sourceFibre_disk :
    let _ := DifferentialGeometry.Manifold.RegularLevel.regularSublevelChartedSpace
      finrank_real_prod_euclideanTwo sourceCoord_smooth sourceBoundary_smooth
      (fun x _ _ => sourceCoord_regular x) (fun x _ hb => sourceBoundary_regular x hb)
    Nonempty (ClosedCell 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯
      {x : sourceSlab // sourceCoord x = 0 ∧ 0 ≤ sourceBoundary x}) := by
  exact DifferentialGeometry.Manifold.RegularLevel.nonempty_diffeomorph_regular_sublevel_of_lift
    finrank_real_prod_euclideanTwo sourceCoord_smooth sourceBoundary_smooth
    (fun x _ _ => sourceCoord_regular x) (fun x _ hb => sourceBoundary_regular x hb)
    diskEmbedding_smoothEmbedding sourceRadialProjection_smooth sourceDiskLift_smooth
    (fun c => ⟨sourceDiskLift_coord c, sourceDiskLift_boundary c⟩)
    sourceDiskLift_projection sourceDiskLift_surjective
theorem sourceFibre_boundary :
    let _ := DifferentialGeometry.Manifold.RegularLevel.regularSublevelChartedSpace
      finrank_real_prod_euclideanTwo sourceCoord_smooth sourceBoundary_smooth
      (fun x _ _ => sourceCoord_regular x) (fun x _ hb => sourceBoundary_regular x hb)
    ∀ {x : {x : sourceSlab // sourceCoord x = 0 ∧ 0 ≤ sourceBoundary x}},
      (𝓡∂ 2).IsBoundaryPoint x ↔
        edgeRowHeight capExampleDelta capExampleF (fun _ => 1) (x : sourceSlab) =
          4 * capExampleDelta := by
  let _ := DifferentialGeometry.Manifold.RegularLevel.regularSublevelChartedSpace
    finrank_real_prod_euclideanTwo sourceCoord_smooth sourceBoundary_smooth
    (fun x _ _ => sourceCoord_regular x) (fun x _ hb => sourceBoundary_regular x hb)
  intro x
  refine (DifferentialGeometry.Manifold.RegularLevel.regularSublevel_isBoundaryPoint_iff
    finrank_real_prod_euclideanTwo sourceCoord_smooth sourceBoundary_smooth
    (fun x _ _ => sourceCoord_regular x) (fun x _ hb => sourceBoundary_regular x hb)).trans ?_
  rw [sourceBoundary_literal]
  constructor <;> intro h <;> linarith
end NativeSource

section ActualDistance
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
attribute [local instance] capExampleSigma capExampleMetricSpace capExampleEDist
  capExampleDist capExampleUniform capExampleEMetric capExamplePseudo capExampleBundle
  capExampleRiemannian capExampleComplete capExampleProper capExampleDimension
attribute [local instance] DifferentialGeometry.Geometry.Collapse.EdgeCapCarrier.instIsContinuousRiemannianBundleE3TangentSpaceRealEuclideanSpaceFinOfNatNatModelWithCornersSelf

theorem sourceSlab_subset_ball :
    (sourceSlab : Set E3) ⊆ ball (capExampleAxis 0) (20 * capExampleDelta) := by
  intro x hx
  change |capThreeCoord x| < 5 * capExampleDelta ∧
    capExampleF x < 5 * capExampleDelta at hx
  exact capExample_open_slab_bound x hx.1 hx.2

theorem whole_closed_slab_subset {x : E3}
    (hc : |capThreeCoord x| ≤ 4 * capExampleDelta)
    (hH : edgeRowHeight capExampleDelta capExampleF (fun _ => 1) x ≤ 4 * capExampleDelta) :
    x ∈ sourceSlab := by
  have hF := (edgeRowHeight_le_iff delta_pos).mp hH
  simp only [div_one] at hF
  change |capThreeCoord x| < 5 * capExampleDelta ∧ capExampleF x < 5 * capExampleDelta
  constructor <;> linarith [delta_pos]
end ActualDistance

end DifferentialGeometry.Geometry.Collapse.EdgeCapSlab

open DifferentialGeometry.Geometry.Collapse.EdgeCapSlab
attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold
  sourceNativeChart sourceNativeManifold
namespace DifferentialGeometry.Geometry.Collapse.EdgeCapTrivial

def sourceFlow (t : ℝ) :
    sourceSlab ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯ sourceSlab :=
  (nativeSlabCoordinates.symm.trans (slabFlow t)).trans nativeSlabCoordinates

theorem sourceFlow_joint :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun q : ℝ × sourceSlab => sourceFlow q.1 q.2) :=
  nativeSlabCoordinates.contMDiff.comp (slabFlow_joint.comp
    (contMDiff_fst.prodMk (nativeSlabCoordinates.symm.contMDiff.comp contMDiff_snd)))

theorem sourceFlow_zero :
    sourceFlow 0 = Diffeomorph.refl (𝓘(ℝ, ℝ).prod (𝓡 2)) sourceSlab ∞ := by
  apply DFunLike.ext
  intro x
  change nativeSlabCoordinates (slabFlow 0 (nativeSlabCoordinates.symm x)) = x
  rw [slabFlow_zero]
  exact nativeSlabCoordinates.apply_symm_apply x

theorem sourceFlow_add (s t : ℝ) :
    (sourceFlow s).trans (sourceFlow t) = sourceFlow (s + t) := by
  apply DFunLike.ext
  intro x
  change nativeSlabCoordinates (slabFlow t (nativeSlabCoordinates.symm
    (nativeSlabCoordinates (slabFlow s (nativeSlabCoordinates.symm x))))) =
      nativeSlabCoordinates (slabFlow (s + t) (nativeSlabCoordinates.symm x))
  rw [Diffeomorph.symm_apply_apply]
  exact congrArg nativeSlabCoordinates
    (congrArg (fun D => D (nativeSlabCoordinates.symm x)) (slabFlow_add s t))

theorem sourceFlow_boundary (t : ℝ) (x : sourceSlab) :
    sourceBoundary (sourceFlow t x) = sourceBoundary x := by
  change slabBoundary (nativeSlabCoordinates.symm
    (nativeSlabCoordinates (slabFlow t (nativeSlabCoordinates.symm x)))) =
      slabBoundary (nativeSlabCoordinates.symm x)
  rw [Diffeomorph.symm_apply_apply]
  unfold slabBoundary
  rw [slabFlow_height]

theorem sourceFlow_height (t : ℝ) (x : sourceSlab) :
    edgeRowHeight capExampleDelta capExampleF (fun _ => 1) (sourceFlow t x : sourceSlab) =
      edgeRowHeight capExampleDelta capExampleF (fun _ => 1) x := by
  have h := sourceFlow_boundary t x
  rw [sourceBoundary_literal, sourceBoundary_literal] at h
  linarith

theorem sourceFlow_central (x : sourceSlab) (hx : sourceCoord x = 0) (t : ℝ)
    (ht : |t| < 4 * capExampleDelta) : sourceCoord (sourceFlow t x) = t := by
  rw [sourceCoord_model]
  change slabCoord (nativeSlabCoordinates.symm
    (nativeSlabCoordinates (slabFlow t (nativeSlabCoordinates.symm x)))) = t
  rw [Diffeomorph.symm_apply_apply]
  rw [sourceCoord_model] at hx
  exact slabFlow_central _ hx t ht

def capBoundary (x : sourceSlab) : ℝ :=
  4 * capExampleDelta - edgeRowHeight capExampleDelta capExampleF (fun _ => 1) x

theorem capBoundary_eq : capBoundary = sourceBoundary := by
  funext x
  exact (sourceBoundary_literal x).symm

theorem capBoundary_smooth :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ capBoundary := by
  rw [capBoundary_eq]
  exact sourceBoundary_smooth

theorem capBoundary_regular (x : sourceSlab) (hx : capBoundary x = 0) :
    Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
      (fun q : sourceSlab => (sourceCoord q, capBoundary q)) x) := by
  rw [capBoundary_eq] at hx ⊢
  exact sourceBoundary_regular x hx

def productRetraction (p : productSlab) : productSlab :=
  ⟨(0, (p : ℝ × E2).2), by
    change |(0 : ℝ)| < 5 * capExampleDelta ∧ radialHeight (p : ℝ × E2).2 < 5 * capExampleDelta
    exact ⟨by simp only [abs_zero]; exact mul_pos (by norm_num) delta_pos, p.2.2⟩⟩

theorem productRetraction_smooth :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ productRetraction := by
  apply (ContMDiff.subtypeVal_comp_iff productSlab productRetraction).mp
  exact contMDiff_const.prodMk (contMDiff_snd.comp contMDiff_subtype_val)

theorem productRetraction_recovery (p : productSlab) (hp : |slabCoord p| < 4 * capExampleDelta) :
    slabFlow (slabCoord p) (productRetraction p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · exact DifferentialGeometry.Geometry.Collapse.EdgeCapFlow.capScalarFlow_translation _ _ _ hp
  · rfl

def sourceRetraction (x : sourceSlab) : sourceSlab :=
  nativeSlabCoordinates (productRetraction (nativeSlabCoordinates.symm x))

theorem sourceRetraction_smooth :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ sourceRetraction :=
  nativeSlabCoordinates.contMDiff.comp
    (productRetraction_smooth.comp nativeSlabCoordinates.symm.contMDiff)

theorem sourceRetraction_coord (x : sourceSlab) : sourceCoord (sourceRetraction x) = 0 := by
  rw [sourceCoord_model]
  change slabCoord (nativeSlabCoordinates.symm
    (nativeSlabCoordinates (productRetraction (nativeSlabCoordinates.symm x)))) = 0
  rw [Diffeomorph.symm_apply_apply]
  rfl

theorem sourceRetraction_boundary (x : sourceSlab) :
    capBoundary (sourceRetraction x) = capBoundary x := by
  rw [capBoundary_eq]
  change slabBoundary (nativeSlabCoordinates.symm
    (nativeSlabCoordinates (productRetraction (nativeSlabCoordinates.symm x)))) =
      slabBoundary (nativeSlabCoordinates.symm x)
  rw [Diffeomorph.symm_apply_apply]
  rfl

theorem sourceRetraction_recovery (x : sourceSlab) (hx : |sourceCoord x| < 4 * capExampleDelta) :
    sourceFlow (sourceCoord x) (sourceRetraction x) = x := by
  change nativeSlabCoordinates (slabFlow (sourceCoord x) (nativeSlabCoordinates.symm
    (nativeSlabCoordinates (productRetraction (nativeSlabCoordinates.symm x))))) = x
  rw [Diffeomorph.symm_apply_apply]
  rw [sourceCoord_model] at hx ⊢
  rw [productRetraction_recovery _ hx, Diffeomorph.apply_symm_apply]

abbrev actualFibre : Type := {x : sourceSlab // sourceCoord x = 0 ∧ 0 ≤ capBoundary x}

local instance actualFibreChart : ChartedSpace (EuclideanHalfSpace 2) actualFibre :=
  DifferentialGeometry.Manifold.RegularLevel.regularSublevelChartedSpace
    DifferentialGeometry.Analysis.finrank_real_prod_euclideanTwo sourceCoord_smooth capBoundary_smooth
    (fun x _ _ => sourceCoord_regular x) (fun x _ hb => capBoundary_regular x hb)

local instance actualFibreManifold : IsManifold (𝓡∂ 2) ∞ actualFibre :=
  DifferentialGeometry.Manifold.RegularLevel.regularSublevel_isManifold
    DifferentialGeometry.Analysis.finrank_real_prod_euclideanTwo sourceCoord_smooth capBoundary_smooth
    (fun x _ _ => sourceCoord_regular x) (fun x _ hb => capBoundary_regular x hb)

theorem actualFibre_disk : Nonempty (ClosedCell 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ actualFibre) := by
  exact DifferentialGeometry.Manifold.RegularLevel.nonempty_diffeomorph_regular_sublevel_of_lift
    DifferentialGeometry.Analysis.finrank_real_prod_euclideanTwo sourceCoord_smooth capBoundary_smooth
    (fun x _ _ => sourceCoord_regular x) (fun x _ hb => capBoundary_regular x hb)
    diskEmbedding_smoothEmbedding sourceRadialProjection_smooth sourceDiskLift_smooth
    (fun c => ⟨sourceDiskLift_coord c, by
      rw [capBoundary_eq]; exact sourceDiskLift_boundary c⟩)
    sourceDiskLift_projection (fun x hc hb => sourceDiskLift_surjective x hc (by
      rw [← capBoundary_eq]; exact hb))

theorem actualFibre_boundary {x : actualFibre} :
    (𝓡∂ 2).IsBoundaryPoint x ↔ capBoundary (x : sourceSlab) = 0 :=
  DifferentialGeometry.Manifold.RegularLevel.regularSublevel_isBoundaryPoint_iff
    DifferentialGeometry.Analysis.finrank_real_prod_euclideanTwo sourceCoord_smooth capBoundary_smooth
    (fun x _ _ => sourceCoord_regular x) (fun x _ hb => capBoundary_regular x hb)

theorem actualFibre_val_smooth :
    ContMDiff (𝓡∂ 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (Subtype.val : actualFibre → sourceSlab) :=
  DifferentialGeometry.Manifold.RegularLevel.regularSublevel_contMDiff_val
    DifferentialGeometry.Analysis.finrank_real_prod_euclideanTwo sourceCoord_smooth capBoundary_smooth
    (fun x _ _ => sourceCoord_regular x) (fun x _ hb => capBoundary_regular x hb)

def timeInterval (a b : ℝ) : TopologicalSpace.Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩

def sourceFlowEval (q : ℝ × sourceSlab) : sourceSlab := sourceFlow q.1 q.2

theorem sourceFlowEval_smooth :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      sourceFlowEval := sourceFlow_joint

def trivializationParameters (a b : ℝ) (p : actualFibre × timeInterval a b) :
    ℝ × sourceSlab := ((p.2 : ℝ), (p.1 : sourceSlab))

theorem trivializationParameters_smooth (a b : ℝ) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) ∞ (trivializationParameters a b) := by
  have ht : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : actualFibre × timeInterval a b => (p.2 : ℝ)) :=
    contMDiff_subtype_val.comp contMDiff_snd
  have hx : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun p : actualFibre × timeInterval a b => (p.1 : sourceSlab)) :=
    actualFibre_val_smooth.comp contMDiff_fst
  exact ht.prodMk hx

def trivialization (a b : ℝ) : actualFibre × timeInterval a b → sourceSlab :=
  sourceFlowEval ∘ trivializationParameters a b

theorem trivialization_smooth (a b : ℝ) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (trivialization a b) :=
  sourceFlowEval_smooth.comp (trivializationParameters_smooth a b)

theorem timeInterval_bound (a b : ℝ) (ha : -(4 * capExampleDelta) < a)
    (hb : b < 4 * capExampleDelta) (t : timeInterval a b) : |(t : ℝ)| < 4 * capExampleDelta :=
  abs_lt.mpr ⟨ha.trans t.2.1, t.2.2.trans hb⟩

theorem trivialization_coord (a b : ℝ) (ha : -(4 * capExampleDelta) < a)
    (hb : b < 4 * capExampleDelta) (p : actualFibre × timeInterval a b) :
    sourceCoord (trivialization a b p) = p.2 :=
  sourceFlow_central p.1 p.1.2.1 p.2 (timeInterval_bound a b ha hb p.2)

theorem trivialization_boundary (a b : ℝ) (p : actualFibre × timeInterval a b) :
    0 ≤ capBoundary (trivialization a b p) := by
  rw [capBoundary_eq]
  change 0 ≤ sourceBoundary (sourceFlow p.2 p.1)
  rw [sourceFlow_boundary]
  rw [← capBoundary_eq]
  exact p.1.2.2

theorem trivialization_height (a b : ℝ) (p : actualFibre × timeInterval a b) :
    edgeRowHeight capExampleDelta capExampleF (fun _ => 1) (trivialization a b p : sourceSlab) =
      edgeRowHeight capExampleDelta capExampleF (fun _ => 1) (p.1 : sourceSlab) :=
  sourceFlow_height _ _

theorem trivialization_zero (a b : ℝ) (h0 : (0 : ℝ) ∈ Ioo a b) (x : actualFibre) :
    trivialization a b (x, ⟨0, h0⟩) = (x : sourceSlab) := by
  change sourceFlow 0 x = x
  rw [sourceFlow_zero]
  rfl

theorem trivialization_injective (a b : ℝ) (ha : -(4 * capExampleDelta) < a)
    (hb : b < 4 * capExampleDelta) : Injective (trivialization a b) := by
  intro p q h
  have ht : p.2 = q.2 := by
    apply Subtype.ext
    exact (trivialization_coord a b ha hb p).symm.trans
      ((congrArg sourceCoord h).trans (trivialization_coord a b ha hb q))
  have hx : (p.1 : sourceSlab) = (q.1 : sourceSlab) := by
    apply (sourceFlow (q.2 : ℝ)).injective
    change sourceFlow p.2 p.1 = sourceFlow q.2 q.1 at h
    rwa [ht] at h
  exact Prod.ext (Subtype.ext hx) ht

theorem trivialization_recovery (a b : ℝ) (ha : -(4 * capExampleDelta) < a)
    (hb : b < 4 * capExampleDelta) (y : sourceSlab) (hy : sourceCoord y ∈ Ioo a b)
    (hB : 0 ≤ capBoundary y) :
    ∃ hR : sourceCoord (sourceRetraction y) = 0 ∧ 0 ≤ capBoundary (sourceRetraction y),
      trivialization a b (⟨sourceRetraction y, hR⟩, ⟨sourceCoord y, hy⟩) = y := by
  refine ⟨⟨sourceRetraction_coord y, ?_⟩, ?_⟩
  · rw [sourceRetraction_boundary]
    exact hB
  · exact sourceRetraction_recovery y (timeInterval_bound a b ha hb ⟨sourceCoord y, hy⟩)

def rimDomain : TopologicalSpace.Opens sourceSlab := ⊤

def rimFlow (t : ℝ) :
    rimDomain ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯ rimDomain :=
  (sourceFlow t).restrict (U := rimDomain) (V := rimDomain) (fun _ => by simp [rimDomain])

theorem rimFlow_joint :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun q : ℝ × rimDomain => rimFlow q.1 q.2) :=
  Diffeomorph.contMDiff_restrict sourceFlow sourceFlow_joint (fun _ _ => by simp [rimDomain])

theorem rimFlow_zero :
    rimFlow 0 = Diffeomorph.refl (𝓘(ℝ, ℝ).prod (𝓡 2)) rimDomain ∞ := by
  apply DFunLike.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun D => D (x : sourceSlab)) sourceFlow_zero

theorem rimFlow_add (s t : ℝ) : (rimFlow s).trans (rimFlow t) = rimFlow (s + t) := by
  apply DFunLike.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun D => D (x : sourceSlab)) (sourceFlow_add s t)

theorem rimFlow_central (x : rimDomain) (hx : sourceCoord (x : sourceSlab) = 0) (t : ℝ)
    (ht : |t| < 4 * capExampleDelta) : sourceCoord (rimFlow t x : sourceSlab) = t :=
  sourceFlow_central x hx t ht

theorem rimFlow_height (x : rimDomain) (t : ℝ) :
    edgeRowHeight capExampleDelta capExampleF (fun _ => 1) (rimFlow t x : sourceSlab) =
      edgeRowHeight capExampleDelta capExampleF (fun _ => 1) (x : sourceSlab) :=
  sourceFlow_height t x

theorem exists_flow_trivialization (a b : ℝ) (ha : -(4 * capExampleDelta) < a)
    (h0 : (0 : ℝ) ∈ Ioo a b) (hb : b < 4 * capExampleDelta) :
    ∃ Θ' : actualFibre × timeInterval a b → sourceSlab,
      ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ Θ' ∧
      (∀ p, sourceCoord (Θ' p) = p.2 ∧ 0 ≤ capBoundary (Θ' p)) ∧
      (∀ x, Θ' (x, ⟨0, h0⟩) = x) ∧ Injective Θ' ∧
      (∃ r' : ℝ, 0 < r' ∧
        (∀ p, capBoundary p.1 < r' →
          edgeRowHeight capExampleDelta capExampleF (fun _ => 1) (Θ' p : sourceSlab) =
            edgeRowHeight capExampleDelta capExampleF (fun _ => 1) (p.1 : sourceSlab)) ∧
        ∃ (U : Set sourceSlab) (hU : IsOpen U),
        ∃ D : ℝ → (⟨U, hU⟩ : TopologicalSpace.Opens sourceSlab)
            ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
              (⟨U, hU⟩ : TopologicalSpace.Opens sourceSlab),
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2)))
            (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
            (fun q : ℝ × (⟨U, hU⟩ : TopologicalSpace.Opens sourceSlab) => D q.1 q.2) ∧
          D 0 = Diffeomorph.refl _ _ ∞ ∧ (∀ s t, (D s).trans (D t) = D (s + t)) ∧
          (∀ p, ∃ hp : (p.1 : sourceSlab) ∈ U,
            Θ' p = (D (p.2 : ℝ) ⟨p.1, hp⟩ : sourceSlab)) ∧
          (∀ z : (⟨U, hU⟩ : TopologicalSpace.Opens sourceSlab),
            sourceCoord (z : sourceSlab) = 0 → -r' ≤ capBoundary (z : sourceSlab) →
              ∀ t ∈ Ioo a b, sourceCoord (D t z : sourceSlab) = t) ∧
          ∀ (z : (⟨U, hU⟩ : TopologicalSpace.Opens sourceSlab)) (t : ℝ),
            |capBoundary (z : sourceSlab)| < r' →
              edgeRowHeight capExampleDelta capExampleF (fun _ => 1) (D t z : sourceSlab) =
                edgeRowHeight capExampleDelta capExampleF (fun _ => 1) (z : sourceSlab)) ∧
      ∃ O' : Set sourceSlab, IsOpen O' ∧
        (∀ y : sourceSlab, sourceCoord y ∈ Ioo a b → 0 ≤ capBoundary y → y ∈ O') ∧
        ∃ R : sourceSlab → sourceSlab,
          ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ R O' ∧
          ∀ (y : sourceSlab) (hy : sourceCoord y ∈ Ioo a b), 0 ≤ capBoundary y →
            ∃ hR : sourceCoord (R y) = 0 ∧ 0 ≤ capBoundary (R y),
              Θ' (⟨R y, hR⟩, ⟨sourceCoord y, hy⟩) = y := by
  refine ⟨trivialization a b, trivialization_smooth a b,
    fun p => ⟨trivialization_coord a b ha hb p, trivialization_boundary a b p⟩,
    trivialization_zero a b h0, trivialization_injective a b ha hb, ?_, ?_⟩
  · refine ⟨1, by norm_num, fun p _ => trivialization_height a b p,
      univ, isOpen_univ, rimFlow, rimFlow_joint, rimFlow_zero, rimFlow_add, ?_, ?_, ?_⟩
    · intro p
      exact ⟨mem_univ _, rfl⟩
    · intro z hz _ t ht
      exact rimFlow_central z hz t (timeInterval_bound a b ha hb ⟨t, ht⟩)
    · intro z t _
      exact rimFlow_height z t
  · refine ⟨univ, isOpen_univ, fun _ _ _ => mem_univ _, sourceRetraction,
      sourceRetraction_smooth.contMDiffOn, ?_⟩
    intro y hy hB
    exact trivialization_recovery a b ha hb y hy hB

end DifferentialGeometry.Geometry.Collapse.EdgeCapTrivial
