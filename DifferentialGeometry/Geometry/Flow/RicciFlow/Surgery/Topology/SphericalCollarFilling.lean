module

public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SphericalCollarFilling
public import Mathlib.Analysis.Normed.Group.Basic
public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ThreeBallChartDictionary
public import DifferentialGeometry.Topology.Ehresmann.Interval
public import DifferentialGeometry.Topology.ThreeManifold.MarkedBallRealization
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import DifferentialGeometry.Analysis.Normed.RadialExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Comparison
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Topology.Manifold.ClosedThreeBall
public import DifferentialGeometry.Topology.Attachment.CappingComponents
public import DifferentialGeometry.Topology.ThreeManifold.CutCap
public import DifferentialGeometry.Topology.ThreeManifold.CutBandFrontier

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

local instance closedCellChartedSpaceThree :
    ChartedSpace (EuclideanHalfSpace 3)
      (DifferentialGeometry.Topology.ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2
local instance closedCellIsManifoldThree :
    IsManifold (𝓡∂ 3) ∞ (DifferentialGeometry.Topology.ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

abbrev PuncturedClosedCell : Type :=
  {x : DifferentialGeometry.Topology.ClosedCell 3 // (x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ≠ 0}

def collarHeight (r : Icc (0 : ℝ) 1) : Icc (-2 : ℝ) 2 :=
  ⟨4 * (r : ℝ) - 2, by
    obtain ⟨h0, h1⟩ := r.2
    constructor <;> linarith⟩

private theorem norm_ne_zero_of_punctured (x : PuncturedClosedCell) :
    ‖(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ ≠ 0 := norm_ne_zero_iff.mpr x.2

private theorem norm_inv_smul_punctured (x : PuncturedClosedCell) :
    ‖(‖(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖)⁻¹ • (x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_of_punctured x)]

private theorem smul_inv_norm_punctured (x : PuncturedClosedCell) :
    ‖(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ • ((‖(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖)⁻¹ • (x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) =
      (x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := by
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_of_punctured x), one_smul]

def puncturedSpherePoint (x : PuncturedClosedCell) : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 :=
  ⟨(‖(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖)⁻¹ • (x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero]
    exact norm_inv_smul_punctured x⟩

def puncturedHeight (x : PuncturedClosedCell) : Icc (-2 : ℝ) 2 :=
  ⟨4 * ‖(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ - 2, by
    have h0 : 0 < ‖(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ := norm_pos_iff.mpr x.2
    have h1 : ‖(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ ≤ 1 := x.1.2
    constructor <;> linarith⟩

private def puncturedOf (v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (hv : ‖v‖ ≤ 1) (hv0 : v ≠ 0) :
    PuncturedClosedCell :=
  ⟨⟨v, hv⟩, hv0⟩

def collarPolarCoordinates (x : PuncturedClosedCell) : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Icc (0 : ℝ) 1 :=
  (puncturedSpherePoint x,
    ⟨‖(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖, Set.mem_Icc.mpr ⟨norm_nonneg _, x.1.2⟩⟩)

def collarFilling (x : PuncturedClosedCell) : DifferentialGeometry.Topology.ThreeManifold.TubeDomain :=
  (puncturedSpherePoint x, puncturedHeight x)

theorem collarFilling_fst (x : PuncturedClosedCell) :
    ((collarFilling x).1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = (‖(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖)⁻¹ • (x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :=
  rfl

theorem collarFilling_snd (x : PuncturedClosedCell) :
    ((collarFilling x).2 : ℝ) = 4 * ‖(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ - 2 := rfl

private theorem continuous_puncturedValue :
    Continuous fun x : PuncturedClosedCell => (x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :=
  continuous_subtype_val.comp continuous_subtype_val

private theorem continuous_puncturedNorm :
    Continuous fun x : PuncturedClosedCell => ‖(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ :=
  continuous_norm.comp continuous_puncturedValue

private theorem continuous_puncturedDirection :
    Continuous fun x : PuncturedClosedCell =>
      (‖(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖)⁻¹ • (x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :=
  (continuous_puncturedNorm.inv₀ (fun x => norm_ne_zero_of_punctured x)).smul
    continuous_puncturedValue

private theorem collarPolarCoordinates_eq (x : PuncturedClosedCell) :
    collarPolarCoordinates x =
      ((homeomorphUnitSphereProd DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ⟨(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), x.2⟩).1,
        (⟨((homeomorphUnitSphereProd DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ⟨(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), x.2⟩).2 : ℝ),
          ⟨((homeomorphUnitSphereProd DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ⟨(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), x.2⟩).2).2.le,
            by rw [homeomorphUnitSphereProd_apply_snd_coe]; exact x.1.2⟩⟩ :
          Icc (0 : ℝ) 1)) := by
  refine Prod.ext ?_ ?_
  · refine Subtype.ext ?_
    rw [show ((collarPolarCoordinates x).1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
      (‖(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖)⁻¹ • (x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) from rfl]
    exact (homeomorphUnitSphereProd_apply_fst_coe DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace
      ⟨(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), x.2⟩).symm
  · refine Subtype.ext ?_
    rw [show ((collarPolarCoordinates x).2 : ℝ) = ‖(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ from rfl]
    exact (homeomorphUnitSphereProd_apply_snd_coe DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace
      ⟨(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), x.2⟩).symm

theorem continuous_collarPolarCoordinates : Continuous collarPolarCoordinates := by
  let g : PuncturedClosedCell → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Icc (0 : ℝ) 1 := fun x =>
    ((homeomorphUnitSphereProd DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ⟨(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), x.2⟩).1,
      (⟨((homeomorphUnitSphereProd DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ⟨(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), x.2⟩).2 : ℝ),
        ⟨((homeomorphUnitSphereProd DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ⟨(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), x.2⟩).2).2.le,
          by rw [homeomorphUnitSphereProd_apply_snd_coe]; exact x.1.2⟩⟩ :
        Icc (0 : ℝ) 1))
  have hg : Continuous g := by
    have hcont : Continuous fun x : PuncturedClosedCell =>
        homeomorphUnitSphereProd DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ⟨(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), x.2⟩ :=
      (homeomorphUnitSphereProd DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).continuous.comp
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val)
          (fun x => x.2))
    refine Continuous.prodMk hcont.fst ?_
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.comp hcont.snd
  have hEq : collarPolarCoordinates = g := funext collarPolarCoordinates_eq
  rwa [hEq]

theorem continuous_collarFilling : Continuous collarFilling :=
  Continuous.prodMk (Continuous.subtype_mk continuous_puncturedDirection _)
    (Continuous.subtype_mk (continuous_const.mul continuous_puncturedNorm |>.sub
      continuous_const) _)

theorem injective_collarPolarCoordinates : Function.Injective collarPolarCoordinates := by
  intro x y h
  have hdir : (homeomorphUnitSphereProd DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ⟨(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), x.2⟩).1 =
      (homeomorphUnitSphereProd DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ⟨(y.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), y.2⟩).1 := by
    have h1 := congrArg (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Icc (0 : ℝ) 1 => z.1) h
    rwa [collarPolarCoordinates_eq x, collarPolarCoordinates_eq y] at h1
  have hnorm : (homeomorphUnitSphereProd DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ⟨(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), x.2⟩).2 =
      (homeomorphUnitSphereProd DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ⟨(y.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), y.2⟩).2 := by
    refine Subtype.ext ?_
    have h2 := congrArg (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Icc (0 : ℝ) 1 => (z.2 : ℝ)) h
    rwa [collarPolarCoordinates_eq x, collarPolarCoordinates_eq y] at h2
  have hxy := (homeomorphUnitSphereProd DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).injective (Prod.ext hdir hnorm)
  have hval : ((x.1 : DifferentialGeometry.Topology.ClosedCell 3) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
      ((y.1 : DifferentialGeometry.Topology.ClosedCell 3) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :=
    congrArg (fun z : {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // x ≠ 0} => (z : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) hxy
  exact Subtype.ext (Subtype.ext hval)

theorem injective_collarFilling : Function.Injective collarFilling := by
  intro x y h
  have hdir : (‖(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖)⁻¹ • (x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
      (‖(y.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖)⁻¹ • (y.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := by
    have h1 := congrArg (fun z : DifferentialGeometry.Topology.ThreeManifold.TubeDomain => (z.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) h
    simpa only [collarFilling, puncturedSpherePoint] using h1
  have hnorm : ‖(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ = ‖(y.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ := by
    have h2 := congrArg (fun z : DifferentialGeometry.Topology.ThreeManifold.TubeDomain => (z.2 : ℝ)) h
    simp only [collarFilling_snd] at h2
    linarith
  have hval : (x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = (y.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := by
    calc (x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
        = ‖(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ • ((‖(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖)⁻¹ • (x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) :=
          (smul_inv_norm_punctured x).symm
      _ = ‖(y.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ •
          ((‖(y.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖)⁻¹ • (y.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) := by
          rw [hdir, hnorm]
      _ = (y.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := smul_inv_norm_punctured y
  exact Subtype.ext (Subtype.ext hval)

theorem range_collarPolarCoordinates :
    range collarPolarCoordinates = {z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Icc (0 : ℝ) 1 | 0 < (z.2 : ℝ)} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    change 0 < ((collarPolarCoordinates x).2 : ℝ)
    rw [show ((collarPolarCoordinates x).2 : ℝ) = ‖(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ from rfl]
    exact norm_pos_iff.mpr x.2
  · intro hz
    set r : ℝ := (z.2 : ℝ) with hr
    have hrpos : 0 < r := hz
    obtain ⟨w, hw⟩ := (homeomorphUnitSphereProd DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).surjective
      (z.1, (⟨r, hrpos⟩ : Ioi (0 : ℝ)))
    have hw' : w = (homeomorphUnitSphereProd DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).symm
        (z.1, (⟨r, hrpos⟩ : Ioi (0 : ℝ))) := by
      rw [← hw, Homeomorph.symm_apply_apply]
    have hwval : (w : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = r • (z.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := by
      rw [hw', homeomorphUnitSphereProd_symm_apply_coe]
    have hwnorm : ‖(w : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ = r := by
      rw [hwval, norm_smul, Real.norm_of_nonneg hrpos.le, norm_eq_of_mem_sphere z.1, mul_one]
    have hle : ‖(w : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ ≤ 1 := by
      rw [hwnorm, hr]
      exact z.2.2.2
    refine ⟨⟨⟨(w : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), hle⟩, w.2⟩, ?_⟩
    refine Prod.ext ?_ ?_
    · refine Subtype.ext ?_
      rw [show ((collarPolarCoordinates ⟨⟨(w : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), hle⟩, w.2⟩).1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
        (‖(w : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖)⁻¹ • (w : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) from rfl]
      rw [hwnorm, hwval, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
    · refine Subtype.ext ?_
      rw [show ((collarPolarCoordinates ⟨⟨(w : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), hle⟩, w.2⟩).2 : ℝ) =
        ‖(w : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ from rfl]
      rw [hwnorm, hr]

theorem range_collarFilling :
    range collarFilling = {z : DifferentialGeometry.Topology.ThreeManifold.TubeDomain | (z.2 : ℝ) ∈ Ioc (-2 : ℝ) 2} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    have h0 : 0 < ‖(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ := norm_pos_iff.mpr x.2
    have h1 : ‖(x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ ≤ 1 := x.1.2
    change ((collarFilling x).2 : ℝ) ∈ Ioc (-2 : ℝ) 2
    rw [collarFilling_snd]
    constructor <;> linarith
  · intro hz
    obtain ⟨hzlo, hzhi⟩ := hz
    set r : ℝ := ((z.2 : ℝ) + 2) / 4 with hr
    have hrpos : 0 < r := by rw [hr]; linarith
    have hrle : r ≤ 1 := by rw [hr]; linarith
    have hnorm : ‖r • (z.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hrpos.le, norm_eq_of_mem_sphere z.1, mul_one]
    have hv0 : r • (z.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ≠ 0 := by
      rw [← norm_ne_zero_iff, hnorm]
      exact hrpos.ne'
    refine ⟨puncturedOf (r • (z.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) (by rw [hnorm]; exact hrle) hv0, ?_⟩
    refine Prod.ext ?_ ?_
    · refine Subtype.ext ?_
      rw [collarFilling_fst]
      have hcoe : ((puncturedOf (r • (z.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace))
          (by rw [hnorm]; exact hrle) hv0).1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = r • (z.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := rfl
      rw [hcoe, hnorm, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
    · refine Subtype.ext ?_
      rw [collarFilling_snd]
      have hcoe : ((puncturedOf (r • (z.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace))
          (by rw [hnorm]; exact hrle) hv0).1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = r • (z.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := rfl
      rw [hcoe, hnorm, hr]
      ring

theorem innerEnd_not_mem_range_collarFilling (u : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
    (u, (⟨-2, by norm_num⟩ : Icc (-2 : ℝ) 2)) ∉ range collarFilling := by
  rw [range_collarFilling]
  exact fun h => absurd h.1 (by norm_num)

def collarFillingModel : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Icc (0 : ℝ) 1 → DifferentialGeometry.Topology.ThreeManifold.TubeDomain :=
  ⇑((Diffeomorph.refl (𝓡 2) (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) ∞).prodCongr
    (DifferentialGeometry.Topology.Ehresmann.affineIntervalDiffeomorph (-2) 2))

theorem collarFillingModel_apply (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Icc (0 : ℝ) 1) :
    collarFillingModel z = (z.1, collarHeight z.2) := by
  rw [collarFillingModel, Diffeomorph.coe_prodCongr, Prod.map]
  refine Prod.ext rfl (Subtype.ext ?_)
  rw [collarHeight,
    show ((DifferentialGeometry.Topology.Ehresmann.affineIntervalDiffeomorph (-2) 2 z.2 :
        Set.Icc (-2 : ℝ) 2) : ℝ) = (2 - (-2)) * z.2.1 + (-2) from
      iccHomeoI_symm_apply_coe (-2) 2 _ z.2]
  ring

theorem isSmoothEmbedding_collarFillingModel :
    IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod (𝓡∂ 1)) ∞
      collarFillingModel := by
  have h := DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_diffeomorph_comp
    (I := (𝓡 2).prod (𝓡∂ 1)) (J := (𝓡 2).prod (𝓡∂ 1))
    (id : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Icc (0 : ℝ) 1 → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Icc (0 : ℝ) 1)
    (IsSmoothEmbedding.id : IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1))
      ((𝓡 2).prod (𝓡∂ 1)) ∞
        (id : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Icc (0 : ℝ) 1 → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Icc (0 : ℝ) 1))
    ((Diffeomorph.refl (𝓡 2) (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) ∞).prodCongr
      (DifferentialGeometry.Topology.Ehresmann.affineIntervalDiffeomorph (-2) 2))
  simpa [collarFillingModel, Function.comp_def] using h

def collarModelPunctured : TopologicalSpace.Opens (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Icc (0 : ℝ) 1) :=
  ⟨{z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Icc (0 : ℝ) 1 | 0 < (z.2 : ℝ)},
    isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)⟩

theorem isSmoothEmbedding_collarFillingModel_restrictOpen :
    IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod (𝓡∂ 1)) ∞
      (collarFillingModel ∘ (Subtype.val : ↥collarModelPunctured →
        DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Icc (0 : ℝ) 1)) := by
  have h := DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_diffeomorph_comp
    (I := (𝓡 2).prod (𝓡∂ 1)) (J := (𝓡 2).prod (𝓡∂ 1))
    (Subtype.val : ↥collarModelPunctured → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Icc (0 : ℝ) 1)
    (IsSmoothEmbedding.of_opens collarModelPunctured)
    ((Diffeomorph.refl (𝓡 2) (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) ∞).prodCongr
      (DifferentialGeometry.Topology.Ehresmann.affineIntervalDiffeomorph (-2) 2))
  simpa [collarFillingModel, Function.comp_def] using h

theorem range_collarFillingModel : range collarFillingModel = univ := by
  ext z
  refine ⟨fun _ => mem_univ z, fun _ => ?_⟩
  obtain ⟨h0, h1⟩ := z.2.2
  refine ⟨(z.1, ⟨((z.2 : ℝ) + 2) / 4, by constructor <;> linarith⟩), ?_⟩
  rw [collarFillingModel_apply]
  refine Prod.ext rfl (Subtype.ext ?_)
  rw [collarHeight]
  ring

theorem collarFilling_eq_collarFillingModel_comp :
    collarFilling = collarFillingModel ∘ collarPolarCoordinates := by
  funext x
  rw [Function.comp_apply, collarFillingModel_apply, collarFilling, collarPolarCoordinates,
    puncturedSpherePoint, puncturedHeight, collarHeight]

def sphereToPunctured (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) : PuncturedClosedCell :=
  ⟨DifferentialGeometry.Topology.sphereToClosedCell z, by
    intro h
    have h1 : (z : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = 0 := h
    have h2 : ‖(z : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ = 1 := norm_eq_of_mem_sphere z
    rw [h1, norm_zero] at h2
    exact one_ne_zero h2.symm⟩

theorem collarFilling_sphereToClosedCell (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
    collarFilling (sphereToPunctured z) = (z, ⟨2, by norm_num⟩) := by
  refine Prod.ext ?_ ?_
  · refine Subtype.ext ?_
    rw [collarFilling_fst]
    have hcoe : ((sphereToPunctured z).1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = (z : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := rfl
    rw [hcoe, norm_eq_of_mem_sphere z, inv_one, one_smul]
  · refine Subtype.ext ?_
    rw [collarFilling_snd]
    have hcoe : ((sphereToPunctured z).1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = (z : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := rfl
    rw [hcoe, norm_eq_of_mem_sphere z]
    norm_num

theorem range_collarFilling_sphereToClosedCell :
    range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => collarFilling (sphereToPunctured z)) =
      {z : DifferentialGeometry.Topology.ThreeManifold.TubeDomain | (z.2 : ℝ) = 2} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    change ((collarFilling (sphereToPunctured w)).2 : ℝ) = 2
    rw [collarFilling_sphereToClosedCell]
  · intro hz
    refine ⟨z.1, ?_⟩
    change collarFilling (sphereToPunctured z.1) = z
    rw [collarFilling_sphereToClosedCell]
    exact Prod.ext rfl (Subtype.ext hz.symm)

private def collarSpherePoint (u : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (hu : ‖u‖ = 1) : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 :=
  ⟨u, by rw [Metric.mem_sphere, dist_eq_norm, sub_zero]; exact hu⟩

private def rayBase : Icc (0 : ℝ) 1 := ⟨0, by constructor <;> norm_num⟩

private def rayParam (n : ℕ) : Icc (0 : ℝ) 1 :=
  ⟨1 / (n + 1), by
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    constructor
    · positivity
    · rw [div_le_one h1]
      linarith⟩

private theorem rayParam_pos (n : ℕ) : 0 < (rayParam n : ℝ) := by
  rw [show (rayParam n : ℝ) = 1 / (n + 1) from rfl]
  positivity

private theorem tendsto_rayParam : Tendsto rayParam atTop (𝓝 rayBase) := by
  rw [tendsto_subtype_rng]
  have h : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa [rayParam, rayBase] using h

private def rayPoint (u : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (hu : ‖u‖ = 1) (n : ℕ) :
    DifferentialGeometry.Topology.ClosedCell 3 :=
  ⟨(rayParam n : ℝ) • u, by
    rw [norm_smul, Real.norm_of_nonneg (rayParam n).2.1, hu, mul_one]
    exact (rayParam n).2.2⟩

private def rayPunctured (u : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (hu : ‖u‖ = 1) (n : ℕ) : PuncturedClosedCell :=
  puncturedOf ((rayParam n : ℝ) • u)
    (by
      rw [norm_smul, Real.norm_of_nonneg (rayParam n).2.1, hu, mul_one]
      exact (rayParam n).2.2)
    (by
      rw [← norm_ne_zero_iff, norm_smul, Real.norm_of_nonneg (rayParam n).2.1, hu, mul_one]
      exact (rayParam_pos n).ne')

theorem not_continuous_extension_collarFilling
    (F : DifferentialGeometry.Topology.ClosedCell 3 → DifferentialGeometry.Topology.ThreeManifold.TubeDomain) (hF : Continuous F)
    (hagree : ∀ x : PuncturedClosedCell, F x.1 = collarFilling x) : False := by
  let R : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → DifferentialGeometry.Topology.ClosedCell 3 := fun x =>
    ⟨(max 1 ‖x‖)⁻¹ • x, by
      have hmax : 0 < max 1 ‖x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hmax.le]
      calc (max 1 ‖x‖)⁻¹ * ‖x‖ ≤ (max 1 ‖x‖)⁻¹ * max 1 ‖x‖ :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.mpr hmax.le)
        _ = 1 := inv_mul_cancel₀ hmax.ne'⟩
  have hR : Continuous R := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.max continuous_norm).inv₀
      (fun x => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne')).smul continuous_id
  let F' : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → Metric.sphere (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1 := fun x => (F (R x)).1
  have hF' : Continuous F' := by
    change Continuous fun x => (F (R x)).1
    exact continuous_fst.comp (hF.comp hR)
  refine DifferentialGeometry.Analysis.not_exists_continuous_extension_normalize ⟨F', hF', ?_⟩
  intro x hx
  have hmax : 0 < max 1 ‖x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hR0 : (R x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ≠ 0 := by
    intro h
    apply hx
    have hcoe : ((R x : DifferentialGeometry.Topology.ClosedCell 3) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
        (max 1 ‖x‖)⁻¹ • x := rfl
    rw [hcoe] at h
    exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero hmax.ne')
  have hdir : F' x = (collarFilling ⟨R x, hR0⟩).1 := by
    change (F (R x)).1 = _
    rw [hagree ⟨R x, hR0⟩]
  refine hdir.trans ?_
  refine Subtype.ext ?_
  rw [collarFilling_fst]
  have hcoe : ((R x : DifferentialGeometry.Topology.ClosedCell 3) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
      (max 1 ‖x‖)⁻¹ • x := rfl
  rw [hcoe]
  have hnorm : ‖(max 1 ‖x‖)⁻¹ • x‖ = (max 1 ‖x‖)⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hmax)]
  rw [hnorm, smul_smul]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp

def ClosedCellBoundaryBijectionFree : Prop :=
  ¬ ∃ φ : DifferentialGeometry.Topology.ClosedCell 3 → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2,
      Continuous φ ∧ Function.Bijective (φ ∘ DifferentialGeometry.Topology.sphereToClosedCell)

theorem not_exists_smoothEmbedding_of_boundarySliceCorrespondence
    (h : ClosedCellBoundaryBijectionFree) :
    ¬ ∃ (e : DifferentialGeometry.Topology.ClosedCell 3 → DifferentialGeometry.Topology.ThreeManifold.TubeDomain) (b : Icc (-2 : ℝ) 2),
        IsSmoothEmbedding (𝓡∂ 3) ((𝓡 2).prod (𝓡∂ 1)) ∞ e ∧
          ∀ z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, e (DifferentialGeometry.Topology.sphereToClosedCell z) = (z, b) := by
  rintro ⟨e, b, he, hbd⟩
  exact h (DifferentialGeometry.Topology.ThreeManifold.exists_boundaryBijection_of_boundarySliceCorrespondence e he.contMDiff.continuous hbd)

theorem nonempty_markedBall_of_collarFillingEmbedding
    {M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3}
    (T : DifferentialGeometry.Topology.SphericalTubeSystem M) (a : T.Index)
    (e : DifferentialGeometry.Topology.ClosedCell 3 → DifferentialGeometry.Topology.ThreeManifold.TubeDomain)
    (he : IsSmoothEmbedding (𝓡∂ 3) ((𝓡 2).prod (𝓡∂ 1)) ∞ e) :
    Nonempty (DifferentialGeometry.Topology.MarkedBall M) :=
  ⟨DifferentialGeometry.Topology.MarkedBall.ofBallEmbedding
    (fun x => T.tube a (e x))
    (IsSmoothEmbedding.comp_of_smoothBoundary (T.smooth a) he)⟩

theorem range_collarFilling_ne_univ : range collarFilling ≠ univ := by
  intro h
  have hmem := innerEnd_not_mem_range_collarFilling
    (collarSpherePoint (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (by
      rw [PiLp.norm_single]; norm_num))
  rw [h] at hmem
  exact hmem (mem_univ _)

end DifferentialGeometry.RicciFlow.Surgery.Topology
