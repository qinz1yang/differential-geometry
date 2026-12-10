module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutCapTransitionSkeleton
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorphImmersion
public import DifferentialGeometry.Topology.Manifold.ParametrizationDerivative
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingComposition
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingOpenTarget
public import DifferentialGeometry.Topology.Manifold.SphereDirection
public import DifferentialGeometry.Analysis.Calculus.SmoothMonotoneInterpolation

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Set Function MeasureTheory Filter Manifold
open scoped Manifold ContDiff Topology Interval

open DifferentialGeometry.Topology.Manifold
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

private abbrev satCylModel := (𝓡 2).prod 𝓘(ℝ)

private abbrev satCylSpace := DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ℝ

private local instance : Fact (Module.finrank ℝ FourSpace = 3 + 1) := ⟨by simp⟩

private def satCylBase : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 :=
  ⟨EuclideanSpace.single (0 : Fin 3) 1, by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero, PiLp.norm_single]
    norm_num⟩

private def satInitCoord (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace :=
  WithLp.toLp 2 fun i : Fin 3 => (z.1 : FourSpace).ofLp i.castSucc

private def satLastCoord (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3) : ℝ := (z.1 : FourSpace).ofLp (Fin.last 3)

private def satCylPoint (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (s : ℝ) : FourSpace :=
  WithLp.toLp 2 (snocR (fun i : Fin 3 => Real.sqrt (1 - s ^ 2) * (y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).ofLp i) s)

private theorem satCylPoint_lastCoord (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (s : ℝ) :
    (satCylPoint y s).ofLp (Fin.last 3) = s := by
  rw [satCylPoint, WithLp.ofLp_toLp, snocR_last]

private theorem satCylPoint_initCoord (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (s : ℝ) :
    WithLp.toLp 2 (fun i : Fin 3 => (satCylPoint y s).ofLp i.castSucc) =
      Real.sqrt (1 - s ^ 2) • (y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := by
  rw [satCylPoint, WithLp.ofLp_toLp]
  ext i
  rw [WithLp.ofLp_toLp, snocR_castSucc, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]

private theorem satCylPoint_eq_neckPoint (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (s : ℝ) :
    satCylPoint y (s / 4) = neckPoint y s :=
  rfl

private theorem satCylPoint_mem_sphere (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) {s : ℝ} (hs : s ^ 2 ≤ 1) :
    satCylPoint y s ∈ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3 := by
  rw [Metric.mem_sphere, dist_eq_norm, sub_zero]
  have hsqrt : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by linarith)
  have hy : ‖(y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ = 1 := by
    have h := y.2
    rwa [Metric.mem_sphere, dist_eq_norm, sub_zero] at h
  have h2 : ‖satCylPoint y s‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [satCylPoint, WithLp.ofLp_toLp]
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ i : Fin 3,
        ‖snocR (fun i : Fin 3 => Real.sqrt (1 - s ^ 2) * (y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).ofLp i)
          s i.castSucc‖ ^ 2)
        = (Real.sqrt (1 - s ^ 2)) ^ 2 * ∑ i : Fin 3, ‖(y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).ofLp i‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [snocR_castSucc, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [h1, snocR_last, Real.norm_eq_abs, sq_abs,
      ← EuclideanSpace.norm_sq_eq (y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), hy, hsqrt]
    ring
  nlinarith [norm_nonneg (satCylPoint y s), h2]

private theorem satLastCoord_val (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3) :
    satLastCoord z = (z.1 : FourSpace).ofLp (Fin.last 3) := rfl

private theorem satInitCoord_val (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3) :
    satInitCoord z = WithLp.toLp 2 (fun i : Fin 3 => (z.1 : FourSpace).ofLp i.castSucc) := rfl

private theorem norm_satInitCoord_sq (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3) :
    ‖satInitCoord z‖ ^ 2 = 1 - satLastCoord z ^ 2 := by
  have h1 : ‖(z.1 : FourSpace)‖ ^ 2 = ∑ i : Fin 4, ((z.1 : FourSpace).ofLp i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hz : ∑ i : Fin 4, ((z.1 : FourSpace).ofLp i) ^ 2 = 1 := by
    have hz1 : ‖(z.1 : FourSpace)‖ = 1 := by
      have h := z.2
      rwa [Metric.mem_sphere, dist_eq_norm, sub_zero] at h
    rw [← h1, hz1]
    norm_num
  have h2 : ‖satInitCoord z‖ ^ 2 = ∑ i : Fin 3, ((z.1 : FourSpace).ofLp i.castSucc) ^ 2 := by
    rw [satInitCoord, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have h3 := Fin.sum_univ_castSucc (fun i : Fin 4 => ((z.1 : FourSpace).ofLp i) ^ 2)
  rw [h3] at hz
  rw [h2, satLastCoord_val]
  linarith

private theorem satLastCoord_sq_le_one (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3) : satLastCoord z ^ 2 ≤ 1 := by
  have h := norm_satInitCoord_sq z
  have hnn : (0 : ℝ) ≤ ‖satInitCoord z‖ ^ 2 := sq_nonneg _
  linarith

private def satBand : TopologicalSpace.Opens satCylSpace :=
  ⟨{q : satCylSpace | q.2 ∈ Ioo (-(1 : ℝ)) 1}, isOpen_Ioo.preimage continuous_snd⟩

private theorem satBand_mem_abs {q : ↥satBand} : |(q : satCylSpace).2| < 1 :=
  abs_lt.mpr (Set.mem_Ioo.mp q.property)

private def satCylMap : ↥satBand → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3 :=
  Set.codRestrict (fun q : ↥satBand => satCylPoint (q : satCylSpace).1 (q : satCylSpace).2) _
    (fun q => satCylPoint_mem_sphere (q : satCylSpace).1
      (by have h := satBand_mem_abs (q := q)
          nlinarith [abs_nonneg (q : satCylSpace).2, sq_abs (q : satCylSpace).2]))

private theorem satCylMap_lastCoord (q : ↥satBand) :
    satLastCoord (satCylMap q) = (q : satCylSpace).2 :=
  satCylPoint_lastCoord _ _

private theorem satCylMap_initCoord (q : ↥satBand) :
    satInitCoord (satCylMap q) =
      Real.sqrt (1 - (q : satCylSpace).2 ^ 2) • ((q : satCylSpace).1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := by
  rw [satInitCoord_val]
  exact satCylPoint_initCoord _ _

private theorem contMDiff_satCylSnd :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : ↥satBand => (q : satCylSpace).2) :=
  (contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ))).comp contMDiff_subtype_val

private theorem contMDiff_satCylSqrt :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : ↥satBand => Real.sqrt (1 - (q : satCylSpace).2 ^ 2)) := by
  intro q
  have hpos : 0 < 1 - (q : satCylSpace).2 ^ 2 := by
    have h := satBand_mem_abs (q := q)
    nlinarith [abs_nonneg (q : satCylSpace).2, sq_abs (q : satCylSpace).2,
      abs_lt.mp h |>.1, abs_lt.mp h |>.2, sq_nonneg (q : satCylSpace).2]
  have hsq : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞
      (fun s : ℝ => Real.sqrt (1 - s ^ 2)) ((q : satCylSpace).2) :=
    ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt hpos.ne').contMDiffAt
  have hcomp : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      ((fun s : ℝ => Real.sqrt (1 - s ^ 2)) ∘
        (fun q : ↥satBand => (q : satCylSpace).2)) q :=
    ContMDiffAt.comp q hsq (contMDiff_satCylSnd.contMDiffAt)
  exact hcomp

private theorem contMDiff_satCylFstCoord (i : Fin 3) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : ↥satBand => (((q : satCylSpace).1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).ofLp i)) :=
  ((EuclideanSpace.proj i).contMDiff).comp <|
    (contMDiff_coe_sphere (n := 2) (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)).comp <|
      (contMDiff_fst (I := 𝓡 2) (J := 𝓘(ℝ))).comp contMDiff_subtype_val

private def satCylCoordFun (q : ↥satBand) : Fin 4 → ℝ :=
  snocR (fun i : Fin 3 =>
    Real.sqrt (1 - (q : satCylSpace).2 ^ 2) * (((q : satCylSpace).1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).ofLp i))
    ((q : satCylSpace).2)

private theorem contMDiff_satCylCoordFun :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, Fin 4 → ℝ) ∞ satCylCoordFun := by
  rw [contMDiff_pi_module_iff]
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simp only [satCylCoordFun, snocR_last]
    exact contMDiff_satCylSnd
  · intro j
    simp only [satCylCoordFun, snocR_castSucc]
    exact contMDiff_satCylSqrt.mul (contMDiff_satCylFstCoord j)

private theorem contMDiff_satCylAmbient :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, FourSpace) ∞
      (fun q : ↥satBand => satCylPoint (q : satCylSpace).1 (q : satCylSpace).2) := by
  have hE : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, FourSpace) ∞
      (fun q : ↥satBand => (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 4)).symm
        (satCylCoordFun q)) :=
    ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 4)).symm :
      (Fin 4 → ℝ) →L[ℝ] FourSpace).contMDiff.comp contMDiff_satCylCoordFun
  refine hE.congr ?_
  intro q
  simp only [EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply, satCylCoordFun,
    satCylPoint, snocR]

private theorem contMDiff_satCylMap :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) Background.ThreeModel ∞ satCylMap := by
  refine (ContMDiff.codRestrict_sphere contMDiff_satCylAmbient
    (fun q => satCylPoint_mem_sphere (q : satCylSpace).1
      (by have h := satBand_mem_abs (q := q)
          nlinarith [abs_nonneg (q : satCylSpace).2, sq_abs (q : satCylSpace).2]))).congr ?_
  intro q
  exact Subtype.ext rfl

private def satBandImage : Set (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3) :=
  {z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3 | satLastCoord z ∈ Ioo (-(1 : ℝ)) 1}

private def satCylDir (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3) : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 :=
  sphereDirection satCylBase (satInitCoord z)

private def satCylInverseCore (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3) : satCylSpace :=
  (satCylDir z, satLastCoord z)

private def satCylInverse (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3) : ↥satBand :=
  if h : satLastCoord z ∈ Ioo (-(1 : ℝ)) 1 then
    ⟨satCylInverseCore z, h⟩
  else ⟨(satCylBase, 0), Set.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩⟩

private theorem one_sub_sq_pos_of_mem_domain (q : ↥satBand) :
    0 < 1 - (q : satCylSpace).2 ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp (satBand_mem_abs (q := q))
  nlinarith [sq_nonneg ((q : satCylSpace).2)]

private theorem one_sub_sq_pos_of_mem_band {z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3} (hz : z ∈ satBandImage) :
    0 < 1 - satLastCoord z ^ 2 := by
  obtain ⟨h1, h2⟩ := hz
  nlinarith [sq_nonneg (satLastCoord z)]

private theorem satInitCoord_ne_zero_of_mem_band {z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3} (hz : z ∈ satBandImage) :
    satInitCoord z ≠ 0 := by
  intro h
  have h2 := norm_satInitCoord_sq z
  rw [h, norm_zero] at h2
  have hpos := one_sub_sq_pos_of_mem_band hz
  linarith

private theorem contMDiff_satInitCoord :
    ContMDiff Background.ThreeModel 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∞ satInitCoord := by
  have hE : ContMDiff Background.ThreeModel 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∞
      (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3 => (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm
        (fun i : Fin 3 => (z.1 : FourSpace).ofLp i.castSucc)) :=
    ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm :
      (Fin 3 → ℝ) →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).contMDiff.comp <|
      contMDiff_pi_module_iff.mpr fun i =>
        ((EuclideanSpace.proj i.castSucc).contMDiff).comp
          (contMDiff_coe_sphere (n := 3) (E := FourSpace))
  refine hE.congr ?_
  intro z
  simp only [EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply, satInitCoord]

private theorem contMDiff_satLastCoord : ContMDiff Background.ThreeModel 𝓘(ℝ) ∞ satLastCoord :=
  ((EuclideanSpace.proj (Fin.last 3)).contMDiff).comp
    (contMDiff_coe_sphere (n := 3) (E := FourSpace))

private theorem contMDiffOn_satCylInverseCore :
    ContMDiffOn Background.ThreeModel ((𝓡 2).prod 𝓘(ℝ)) ∞ satCylInverseCore satBandImage := by
  have hdir : ContMDiffOn Background.ThreeModel (𝓡 2) ∞ satCylDir satBandImage :=
    (contMDiffOn_sphereDirection satCylBase).comp contMDiff_satInitCoord.contMDiffOn
      (fun z hz => satInitCoord_ne_zero_of_mem_band hz)
  exact hdir.prodMk contMDiff_satLastCoord.contMDiffOn

private theorem satCylInverseCore_apply_of_mem_band {z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3} (hz : z ∈ satBandImage) :
    satCylInverse z = ⟨satCylInverseCore z, hz⟩ := dite_eq_left hz

private theorem satCylDir_map (q : ↥satBand) :
    satCylDir (satCylMap q) = (q : satCylSpace).1 := by
  rw [satCylDir, satCylMap_initCoord]
  exact sphereDirection_pos_smul satCylBase (q : satCylSpace).1
    (Real.sqrt_pos.mpr (one_sub_sq_pos_of_mem_domain q))

private theorem satCylInverse_map (q : ↥satBand) :
    satCylInverse (satCylMap q) = q := by
  have hband : satCylMap q ∈ satBandImage := by
    change satLastCoord (satCylMap q) ∈ Ioo (-(1 : ℝ)) 1
    rw [satCylMap_lastCoord]
    exact q.property
  rw [satCylInverseCore_apply_of_mem_band hband]
  apply Subtype.ext
  exact Prod.ext (satCylDir_map q) (satCylMap_lastCoord q)

private def satCylPartialEquiv : PartialEquiv ↥satBand (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3) where
  toFun := satCylMap
  invFun := satCylInverse
  source := univ
  target := range satCylMap
  map_source' := fun x _ => mem_range_self x
  map_target' := fun _ _ => mem_univ _
  left_inv' := fun x _ => satCylInverse_map x
  right_inv' := fun z hz => by
    obtain ⟨x, rfl⟩ := hz
    rw [satCylInverse_map]

private theorem contMDiffOn_satCylInverse :
    ContMDiffOn Background.ThreeModel ((𝓡 2).prod 𝓘(ℝ)) ∞ satCylInverse (range satCylMap) := by
  have hsub : range satCylMap ⊆ satBandImage := by
    rintro z ⟨x, rfl⟩
    change satLastCoord (satCylMap x) ∈ Ioo (-(1 : ℝ)) 1
    rw [satCylMap_lastCoord]
    exact x.property
  have hval : ContMDiffOn Background.ThreeModel ((𝓡 2).prod 𝓘(ℝ)) ∞
      (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3 => (satCylInverse z : satCylSpace)) (range satCylMap) :=
    ((contMDiffOn_satCylInverseCore.mono hsub).congr fun z hz =>
      congrArg Subtype.val (satCylInverseCore_apply_of_mem_band (hsub hz)))
  intro z hz
  exact (ContMDiffWithinAt.subtypeVal_comp_iff satBand satCylInverse _ z).mp (hval z hz)

private theorem satCylMap_injective : Function.Injective satCylMap := by
  intro p q hpq
  have hlast : (p : satCylSpace).2 = (q : satCylSpace).2 := by
    rw [← satCylMap_lastCoord p, ← satCylMap_lastCoord q, hpq]
  have hinit : Real.sqrt (1 - (p : satCylSpace).2 ^ 2) • ((p : satCylSpace).1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
      Real.sqrt (1 - (q : satCylSpace).2 ^ 2) • ((q : satCylSpace).1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := by
    rw [← satCylMap_initCoord p, ← satCylMap_initCoord q, hpq]
  have hfst : ((p : satCylSpace).1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = ((q : satCylSpace).1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := by
    have hpos := Real.sqrt_pos.mpr (one_sub_sq_pos_of_mem_domain p)
    have h2 : Real.sqrt (1 - (p : satCylSpace).2 ^ 2) • ((p : satCylSpace).1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
        Real.sqrt (1 - (p : satCylSpace).2 ^ 2) • ((q : satCylSpace).1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := by
      rw [hinit, hlast]
    have h3 := congrArg (fun w : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace =>
      (Real.sqrt (1 - (p : satCylSpace).2 ^ 2))⁻¹ • w) h2
    simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hpos)] using h3
  exact Subtype.ext (Prod.ext (Subtype.ext hfst) hlast)

private theorem isSmoothEmbedding_satCylMap :
    IsSmoothEmbedding ((𝓡 2).prod 𝓘(ℝ)) Background.ThreeModel ∞ satCylMap := by
  obtain ⟨-, hinj⟩ := isEmbedding_and_injective_mfderiv_of_smooth_partialEquiv
    satCylPartialEquiv rfl contMDiff_satCylMap contMDiffOn_satCylInverse
  refine isSmoothEmbedding_of_injective_mfderiv contMDiff_satCylMap satCylMap_injective hinj ?_
  simp [Module.finrank_prod]

private noncomputable def cylinderCompression : ℝ → ℝ :=
  Classical.choose
    (DifferentialGeometry.Analysis.exists_compression_profile
      (c₁ := -(1 / 2 : ℝ)) (c₂ := (1 / 2 : ℝ)) (κ := (1 / 2 : ℝ))
      (by norm_num) (by norm_num))

private theorem cylinderCompression_spec :
    ContDiff ℝ ∞ cylinderCompression ∧
      (∀ t, 0 < deriv cylinderCompression t) ∧
      (∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), cylinderCompression t = t) ∧
      (∀ t, -1 < cylinderCompression t ∧ cylinderCompression t < 1) := by
  dsimp only [cylinderCompression]
  simpa only [show (-(1 / 2 : ℝ) - 1 / 2) = -1 by norm_num,
    show ((1 / 2 : ℝ) + 1 / 2) = 1 by norm_num] using
    (Classical.choose_spec
      (DifferentialGeometry.Analysis.exists_compression_profile
        (c₁ := -(1 / 2 : ℝ)) (c₂ := (1 / 2 : ℝ)) (κ := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)))

private def cylinderHeight (t : ℝ) : ℝ :=
  cylinderCompression (t / 4)

private theorem contDiff_cylinderCompression : ContDiff ℝ ∞ cylinderCompression :=
  cylinderCompression_spec.1

private theorem deriv_cylinderCompression_pos (t : ℝ) :
    0 < deriv cylinderCompression t :=
  cylinderCompression_spec.2.1 t

private theorem cylinderCompression_eq_self {t : ℝ}
    (ht : t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) : cylinderCompression t = t :=
  cylinderCompression_spec.2.2.1 t ht

private theorem cylinderCompression_mem_Ioo (t : ℝ) :
    cylinderCompression t ∈ Ioo (-1 : ℝ) 1 :=
  ⟨(cylinderCompression_spec.2.2.2 t).1, (cylinderCompression_spec.2.2.2 t).2⟩

private theorem contDiff_cylinderHeight : ContDiff ℝ ∞ cylinderHeight :=
  contDiff_cylinderCompression.comp (contDiff_id.div_const 4)

private theorem deriv_cylinderHeight (t : ℝ) :
    deriv cylinderHeight t = (1 / 4 : ℝ) * deriv cylinderCompression (t / 4) := by
  have hdiff : DifferentiableAt ℝ cylinderCompression (t / 4) :=
    (contDiff_cylinderCompression.differentiable (by simp)) (t / 4)
  have hdiff4 : DifferentiableAt ℝ (fun s : ℝ => s / 4) t := by fun_prop
  have hderiv4 : deriv (fun s : ℝ => s / 4) t = (1 / 4 : ℝ) := by
    simp
  change deriv (cylinderCompression ∘ fun s : ℝ => s / 4) t =
    (1 / 4 : ℝ) * deriv cylinderCompression (t / 4)
  rw [deriv_comp (x := t) hdiff hdiff4, hderiv4]
  ring

private theorem deriv_cylinderHeight_pos (t : ℝ) : 0 < deriv cylinderHeight t := by
  rw [deriv_cylinderHeight]
  exact mul_pos (by norm_num) (deriv_cylinderCompression_pos (t / 4))

private theorem cylinderHeight_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 2) :
    cylinderHeight t = t / 4 := by
  dsimp only [cylinderHeight]
  apply cylinderCompression_eq_self
  constructor <;> linarith [ht.1, ht.2]

private theorem abs_cylinderHeight_lt_one (t : ℝ) : |cylinderHeight t| < 1 := by
  have h := cylinderCompression_mem_Ioo (t / 4)
  dsimp only [cylinderHeight]
  rw [abs_lt]
  exact ⟨h.1, h.2⟩

private theorem isSmoothEmbedding_cylinderHeight :
    IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ) ∞ cylinderHeight := by
  refine DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_injective_mfderiv
    contDiff_cylinderHeight.contMDiff (strictMono_of_deriv_pos deriv_cylinderHeight_pos).injective ?_ ?_
  · intro x
    rw [mfderiv_eq_fderiv]
    change Function.Injective (fderiv ℝ cylinderHeight x : ℝ →L[ℝ] ℝ)
    intro u v huv
    have h0 : (u - v) • deriv cylinderHeight x = 0 := by
      rw [← fderiv_eq_smul_deriv, map_sub, huv, sub_self]
    have h1 : (u - v) = 0 := by
      rcases smul_eq_zero.mp h0 with h | h
      · exact h
      · exact absurd h (ne_of_gt (deriv_cylinderHeight_pos x))
    linarith
  · simp

private theorem abs_satCylPoint_param (p : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ℝ) : |cylinderHeight p.2| < 1 :=
  abs_cylinderHeight_lt_one p.2

private theorem sq_satCylPoint_param (p : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ℝ) : cylinderHeight p.2 ^ 2 ≤ 1 := by
  have h := abs_cylinderHeight_lt_one p.2
  nlinarith [abs_nonneg (cylinderHeight p.2), sq_abs (cylinderHeight p.2)]

private def satBandPoint (p : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ℝ) : ↥satBand :=
  ⟨(p.1, cylinderHeight p.2), by
    change cylinderHeight p.2 ∈ Ioo (-(1 : ℝ)) 1
    exact (abs_lt.mp (abs_cylinderHeight_lt_one p.2))⟩

private theorem isSmoothEmbedding_satBandPoint :
    IsSmoothEmbedding ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ satBandPoint := by
  refine DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen
    ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) satBand satBandPoint ?_
  have hprod : IsSmoothEmbedding ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (Prod.map (id : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) cylinderHeight) :=
    IsSmoothEmbedding.prodMap IsSmoothEmbedding.id isSmoothEmbedding_cylinderHeight
  convert hprod using 1
  funext p
  rfl

private def cylinderExtensionMap (p : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ℝ) : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3 :=
  satCylMap (satBandPoint p)

private theorem isSmoothEmbedding_cylinderExtensionMap :
    IsSmoothEmbedding ((𝓡 2).prod 𝓘(ℝ)) Background.ThreeModel ∞ cylinderExtensionMap :=
  IsSmoothEmbedding.comp (I := (𝓡 2).prod 𝓘(ℝ)) (J := (𝓡 2).prod 𝓘(ℝ))
    (J' := Background.ThreeModel) (f := satBandPoint) (g := satCylMap)
    isSmoothEmbedding_satCylMap isSmoothEmbedding_satBandPoint (by decide)

private theorem cylinderExtensionMap_apply_tube (z : TubeDomain) :
    cylinderExtensionMap (z.1, (z.2 : ℝ)) = standardNeckTubeFun z := by
  apply Subtype.ext
  change satCylPoint z.1 (cylinderHeight (z.2 : ℝ)) = neckPoint z.1 (z.2 : ℝ)
  rw [cylinderHeight_of_mem_Icc z.2.2]
  exact satCylPoint_eq_neckPoint z.1 (z.2 : ℝ)

theorem standardNeckCutCapInputs_cylinderEmbedding :
    ∃ g : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ℝ → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3,
      IsSmoothEmbedding ((𝓡 2).prod 𝓘(ℝ)) Background.ThreeModel ∞ g ∧
        ∀ z : TubeDomain, g (z.1, (z.2 : ℝ)) = standardNeckTubeFun z :=
  ⟨cylinderExtensionMap, isSmoothEmbedding_cylinderExtensionMap,
    fun z => cylinderExtensionMap_apply_tube z⟩

end DifferentialGeometry.Topology.ThreeManifold.Surgery
