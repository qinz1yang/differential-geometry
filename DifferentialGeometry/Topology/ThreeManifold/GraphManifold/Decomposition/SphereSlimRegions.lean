module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereSlimLabels
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.LensCarrierProductModel
public import DifferentialGeometry.Analysis.Real.StereographicHeight
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.LevelSet.Regular
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Manifold Manifold
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local notation "E3" => EuclideanSpace ℝ (Fin 3)

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

def sharedCollarRadius (s : ℝ) : ℝ :=
  1 / 2 + 1 / 40 * s

def sharedCollarMap (p : ClosureSphere.{0} × ℝ) : sphereW.Carrier :=
  cycleBallAmbient false (sharedCollarRadius p.2 • (p.1.down : E3))

theorem sharedCollarRadius_pos {s : ℝ} (hs : -1 < s) : 0 < sharedCollarRadius s := by
  unfold sharedCollarRadius
  linarith

theorem norm_sharedCollar {z : S2} {s : ℝ} (hs : -1 < s) :
    ‖sharedCollarRadius s • (z : E3)‖ = sharedCollarRadius s := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sharedCollarRadius_pos hs),
    norm_eq_of_mem_sphere, mul_one]

theorem sphereHeight_sharedCollarMap {p : ClosureSphere.{0} × ℝ} (hp : -1 < p.2) :
    sphereHeight (sharedCollarMap p) =
      (sharedCollarRadius p.2 ^ 2 - 4) / (sharedCollarRadius p.2 ^ 2 + 4) := by
  rw [sharedCollarMap, sphereHeight_ambient_false, norm_sharedCollar hp]

theorem isLocalDiffeomorphOn_sharedCollarMap :
    IsLocalDiffeomorphOn sphereSignedCollarModel sphereW.model ∞ sharedCollarMap
      sphereSignedCollarSource := by
  rintro ⟨p, hp⟩
  have hs : p.2 ∈ Ioo (-1 : ℝ) 1 := hp.2
  let R : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S2 × ℝ) (S2 × ℝ) ∞ :=
    (Diffeomorph.refl (𝓡 2) S2 ∞).prodCongr (pushAffine (1 / 2) (1 / 40) (by norm_num))
  have hD : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      PieceEmbedding.sphereRealDown p :=
    PieceEmbedding.sphereRealDown.isLocalDiffeomorph p
  have hR := R.isLocalDiffeomorph (PieceEmbedding.sphereRealDown p)
  have hpos : 0 < (R (PieceEmbedding.sphereRealDown p)).2 := sharedCollarRadius_pos hs.1
  have hg := isLocalDiffeomorphAt_chart_sphere_smul (n := 2) (cycleBallAmbient false)
    (R (PieceEmbedding.sphereRealDown p)) hpos (by rw [cycleBallAmbient_source]; exact mem_univ _)
  exact (hD.comp _ _ hR).comp _ _ hg

theorem injOn_sharedCollarMap : InjOn sharedCollarMap sphereSignedCollarSource := by
  rintro p hp p' hp' h
  have hs : p.2 ∈ Ioo (-1 : ℝ) 1 := hp.2
  have hs' : p'.2 ∈ Ioo (-1 : ℝ) 1 := hp'.2
  have hv := (cycleBallAmbient false).injOn (by rw [cycleBallAmbient_source]; exact mem_univ _)
    (by rw [cycleBallAmbient_source]; exact mem_univ _) h
  have hn := congrArg norm hv
  rw [norm_sharedCollar hs.1, norm_sharedCollar hs'.1] at hn
  have h22 : p.2 = p'.2 := by
    unfold sharedCollarRadius at hn
    linarith
  have hz : (p.1.down : E3) = p'.1.down := by
    rw [← hn] at hv
    exact smul_right_injective _ (sharedCollarRadius_pos hs.1).ne' hv
  exact Prod.ext (ULift.ext (Subtype.ext hz)) h22

theorem exists_sharedCollar :
    ∃ d : PartialDiffeomorph sphereSignedCollarModel sphereW.model (ClosureSphere.{0} × ℝ)
      sphereW.Carrier ∞,
      d.source = sphereSignedCollarSource ∧ d.target = sharedCollarMap '' sphereSignedCollarSource ∧
        (d : ClosureSphere.{0} × ℝ → sphereW.Carrier) = sharedCollarMap := by
  have : Nonempty (ClosureSphere.{0} × ℝ) := ⟨(slimSpherePoint, 0)⟩
  exact exists_partialDiffeomorph_of_injOn (isOpen_univ.prod isOpen_Ioo)
    isLocalDiffeomorphOn_sharedCollarMap injOn_sharedCollarMap

def sphereSharedSeam : SphereSeam sphereW where
  collar := exists_sharedCollar.choose
  source_eq := exists_sharedCollar.choose_spec.1
  target_interior _ _ := BoundarylessManifold.isInteriorPoint

theorem sphereSharedSeam_apply (p : ClosureSphere.{0} × ℝ) :
    sphereSharedSeam.collar p = sharedCollarMap p :=
  congrFun exists_sharedCollar.choose_spec.2.2 p

theorem sphereSharedSeam_target :
    sphereSharedSeam.collar.target = sharedCollarMap '' sphereSignedCollarSource :=
  exists_sharedCollar.choose_spec.2.1

theorem sphereSharedSeam_zero_slim (z : ClosureSphere.{0}) :
    sphereSharedSeam.collar (z, 0) = sphereSlimPiece.map (slimSideParam z) := by
  rw [sphereSharedSeam_apply, slimSideParam_map, sharedCollarMap, sharedCollarRadius]
  norm_num

theorem sphereSharedSeam_zero_ball (z : ClosureSphere.{0}) :
    sphereSharedSeam.collar (z, 0) = sphereInnerBall.map (ballSideParam z) := by
  rw [sphereSharedSeam_zero_slim, slimSideParam_map_eq_ballSideParam_map]

theorem range_sphereSharedSeam_zero :
    (range fun z => sphereSharedSeam.collar (z, 0)) =
      sphereSlimPieces.endSet sphereSharedFace.1 := by
  rw [← range_sideParam_map]
  simp only [sphereSharedSeam_zero_slim]

theorem range_sphereSharedSeam_zero_neighbour :
    (range fun z => sphereSharedSeam.collar (z, 0)) = neighbourSet slimSharedNeighbour := by
  rw [range_sphereSharedSeam_zero]
  exact sphereSlim_shared_eq _ _ rfl

theorem sphereSharedSeam_neg_mem (z : ClosureSphere.{0}) {s : ℝ} (hs : s ≤ 0) (hs' : -1 < s) :
    sphereSharedSeam.collar (z, s) ∈ range sphereInnerBall.map := by
  rw [range_innerBall, sphereSharedSeam_apply, mem_ofPred_eq,
    sphereHeight_sharedCollarMap (p := (z, s)) hs']
  have hr := sharedCollarRadius_pos hs'
  have hle : sharedCollarRadius s ^ 2 ≤ 1 / 4 := by
    unfold sharedCollarRadius at hr ⊢
    nlinarith
  have := (DifferentialGeometry.Analysis.Real.stereoHeight_le_iff (a := 4) (by norm_num) (sq_nonneg (sharedCollarRadius s)) (by norm_num :
    (-15 / 17 : ℝ) < 1)).2 (by norm_num; linarith)
  linarith

theorem sphereSharedSeam_pos_mem (z : ClosureSphere.{0}) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    sphereSharedSeam.collar (z, s) ∈ range sphereSlimPiece.map := by
  change _ ∈ range slimMap
  rw [range_slimMap, sphereSharedSeam_apply, mem_ofPred_eq, sharedCollarMap,
    sphereHeight_ambient_false, half_le_norm_iff_height, norm_le_one_iff_height,
    norm_sharedCollar (by linarith : (-1 : ℝ) < s)]
  unfold sharedCollarRadius
  constructor <;> linarith

def sphereSharedNear : TopologicalSpace.Opens sphereW.Carrier :=
  ⟨{x | sphereHeight x < -4 / 5}, isOpen_lt contMDiff_sphereHeight.continuous continuous_const⟩

theorem sphereSharedFace_subset_near :
    sphereSlimPieces.endSet sphereSharedFace.1 ⊆ sphereSharedNear := by
  rw [sphereSharedFace_set]
  intro x hx
  change sphereHeight x = -15 / 17 at hx
  change sphereHeight x < -4 / 5
  rw [hx]
  norm_num

theorem closure_sphereSharedNear :
    closure (sphereSharedNear : Set sphereW.Carrier) ⊆ {x | sphereHeight x ≤ -4 / 5} :=
  closure_minimal (fun x hx => show sphereHeight x ≤ -4 / 5 from le_of_lt hx)
    (isClosed_le contMDiff_sphereHeight.continuous continuous_const)

theorem sphereHeight_le_of_mem_sharedSeam {x : sphereW.Carrier}
    (hx : x ∈ sphereSharedSeam.collar.target) : sphereHeight x ≤ -6 / 7 := by
  rw [sphereSharedSeam_target] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  have hs : p.2 ∈ Ioo (-1 : ℝ) 1 := hp.2
  rw [sphereHeight_sharedCollarMap hs.1]
  have hr := sharedCollarRadius_pos hs.1
  have hle : sharedCollarRadius p.2 ^ 2 ≤ 4 / 13 := by
    unfold sharedCollarRadius at hr ⊢
    nlinarith [hs.2]
  exact (DifferentialGeometry.Analysis.Real.stereoHeight_le_iff (a := 4) (by norm_num) (sq_nonneg _) (by norm_num)).2 (by norm_num; linarith)

theorem closure_sphereSharedSeam_target :
    closure sphereSharedSeam.collar.target ⊆ (sphereSharedNear : Set sphereW.Carrier) := by
  have hcl : closure sphereSharedSeam.collar.target ⊆ {x | sphereHeight x ≤ -6 / 7} :=
    closure_minimal (fun _ hx => sphereHeight_le_of_mem_sharedSeam hx)
      (isClosed_le contMDiff_sphereHeight.continuous continuous_const)
  intro x hx
  have h := hcl hx
  change sphereHeight x ≤ -6 / 7 at h
  change sphereHeight x < -4 / 5
  linarith

theorem sphereHeight_edgePiece {x : sphereW.Carrier} (hx : x ∈ sphereEdgeBundle.edgePiece) :
    -3 / 5 ≤ sphereHeight x ∧ sphereHeight x ≤ 3 / 5 := by
  rw [sphere_edgePiece_eq] at hx
  obtain ⟨b, ⟨w, t⟩, rfl⟩ := mem_iUnion.1 hx
  have hp := handle_box w t
  rw [cycleS3Handle_map, sphereHeight_handleChart b hp]
  dsimp only
  have hs := handleRadiusParam_mem_Icc b t.2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hlo := cycleHandleRadius_strictMono.monotoneOn h0 hs hs.1
  have hhi := cycleHandleRadius_strictMono.monotoneOn hs h1' hs.2
  have e0 : cycleHandleRadius 0 = 1 := by
    rw [cycleHandleRadius_inner (by norm_num)]
    norm_num
  have e1 : cycleHandleRadius 1 = 4 := by
    rw [cycleHandleRadius_outer (by norm_num)]
    norm_num
  rw [e0] at hlo
  rw [e1] at hhi
  constructor
  · rw [DifferentialGeometry.Analysis.Real.le_stereoHeight_iff (a := 4) (by norm_num) (sq_nonneg _) (by norm_num),
      show (4 * (1 + -3 / 5) / (1 - -3 / 5) : ℝ) = 1 by norm_num]
    nlinarith
  · rw [DifferentialGeometry.Analysis.Real.stereoHeight_le_iff (a := 4) (by norm_num) (sq_nonneg _) (by norm_num),
      show (4 * (1 + 3 / 5) / (1 - 3 / 5) : ℝ) = 16 by norm_num]
    nlinarith

theorem sphereSharedNear_off_edge :
    Disjoint (closure (sphereSharedNear : Set sphereW.Carrier)) sphereEdgeBundle.edgePiece := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have h1 := closure_sphereSharedNear hx
  have h2 := (sphereHeight_edgePiece hx').1
  change sphereHeight x ≤ -4 / 5 at h1
  linarith

def sphereSharedSafeFamily (_ : SharedFace sphereSlimPieces) :
    TopologicalSpace.Opens sphereW.Carrier :=
  sphereSharedNear

theorem sphereSharedSafe_face_subset (σ : SharedFace sphereSlimPieces) :
    sphereSlimPieces.endSet σ.1 ⊆ sphereSharedSafeFamily σ := by
  rw [eq_sphereSharedFace σ]
  exact sphereSharedFace_subset_near

theorem sphereSharedSafe_closure_disjoint :
    Pairwise fun σ τ : SharedFace sphereSlimPieces =>
      Disjoint (closure (sphereSharedSafeFamily σ : Set sphereW.Carrier))
        (closure (sphereSharedSafeFamily τ : Set sphereW.Carrier)) := by
  intro σ τ h
  exact absurd ((eq_sphereSharedFace σ).trans (eq_sphereSharedFace τ).symm) h

theorem sphereSharedSafe_off_edge (σ : SharedFace sphereSlimPieces) :
    Disjoint (closure (sphereSharedSafeFamily σ : Set sphereW.Carrier))
      sphereEdgeBundle.edgePiece :=
  sphereSharedNear_off_edge

theorem continuous_ambient_false : Continuous (cycleBallAmbient false) := by
  rw [← continuousOn_univ, ← cycleBallAmbient_source]
  exact (cycleBallAmbient false).contMDiffOn_toFun.continuousOn

theorem exists_radial_path {x : sphereW.Carrier} (hx : |sphereHeight x| < 1) :
    ∃ y : E3, y ≠ 0 ∧ cycleBallAmbient false y = x ∧
      ∀ t : ℝ, 0 ≤ t → sphereHeight (cycleBallAmbient false (t • y)) =
        (t ^ 2 * ‖y‖ ^ 2 - 4) / (t ^ 2 * ‖y‖ ^ 2 + 4) := by
  obtain ⟨y, rfl, hy⟩ := exists_ambient_of_height_lt (abs_lt.1 hx).2
  refine ⟨y, ?_, rfl, fun t ht => ?_⟩
  · rintro rfl
    rw [hy] at hx
    norm_num at hx
  · rw [sphereHeight_ambient_false, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, mul_pow]

theorem mem_closure_height_above {x : sphereW.Carrier} (hx : |sphereHeight x| < 1) {c : ℝ}
    (hc : sphereHeight x < c) :
    x ∈ closure {z | sphereHeight x < sphereHeight z ∧ sphereHeight z < c} :=
  (DifferentialGeometry.Analysis.mem_closure_Ioo_of_mfderiv_ne_zero (I := sphereW.model)
    (f := sphereHeight) (x := x) (contMDiff_sphereHeight x)
    (mfderiv_sphereHeight_ne_zero hx) c).1 hc

theorem mem_closure_height_below {x : sphereW.Carrier} (hx : |sphereHeight x| < 1) {c : ℝ}
    (hc : c < sphereHeight x) :
    x ∈ closure {z | c < sphereHeight z ∧ sphereHeight z < sphereHeight x} :=
  (DifferentialGeometry.Analysis.mem_closure_Ioo_of_mfderiv_ne_zero (I := sphereW.model)
    (f := sphereHeight) (x := x) (contMDiff_sphereHeight x)
    (mfderiv_sphereHeight_ne_zero hx) c).2 hc

theorem sphere_zero_union :
    (⋃ i, range (sphereZeroDomains.piece i).map) ∪
        (⋃ b, range (sphereCuspCores.piece b).map) =
      {x | sphereHeight x ≤ -15 / 17} ∪ {x | 3 / 5 ≤ sphereHeight x} := by
  ext x
  simp only [mem_union, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro (⟨i, hi⟩ | ⟨b, -⟩)
    · rw [sphereZeroDomains.range_eq i] at hi
      change sphereZeroRatio i x ≤ 0 at hi
      fin_cases i
      · left
        change sphereHeight x + 15 / 17 ≤ 0 at hi
        linarith
      · right
        change 3 / 5 - sphereHeight x ≤ 0 at hi
        linarith
    · exact b.elim0
  · rintro (h | h)
    · refine Or.inl ⟨(0 : Fin 2), ?_⟩
      rw [sphereZeroDomains.range_eq (0 : Fin 2)]
      change sphereHeight x + 15 / 17 ≤ 0
      linarith
    · refine Or.inl ⟨(1 : Fin 2), ?_⟩
      rw [sphereZeroDomains.range_eq (1 : Fin 2)]
      change 3 / 5 - sphereHeight x ≤ 0
      linarith

private theorem mfderiv_ne_zero_iff_mvfderiv_ne_zero {f : sphereW.Carrier → ℝ}
    {x : sphereW.Carrier} :
    mfderiv sphereW.model 𝓘(ℝ, ℝ) f x ≠ 0 ↔ mvfderiv sphereW.model f x ≠ 0 := by
  have hmvf : mvfderiv sphereW.model f x =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).toContinuousLinearMap.comp
        (mfderiv sphereW.model 𝓘(ℝ, ℝ) f x) := rfl
  constructor
  · intro hmf hmv
    apply hmf
    ext v
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).injective
    have h := congrArg (fun L => L v) hmv
    rw [hmvf, ContinuousLinearMap.comp_apply, zero_apply] at h
    exact h
  · intro hmv hmf
    apply hmv
    rw [hmvf, hmf]
    exact ContinuousLinearMap.comp_zero _

private theorem mvfderiv_shift_mul_ne_zero {c d : ℝ} (hcd : c ≠ d)
    (hc : |c| < 1) (hd : |d| < 1) {x : sphereW.Carrier}
    (hx : (sphereHeight x - c) * (sphereHeight x - d) = 0) :
    mvfderiv sphereW.model
      (fun y => (sphereHeight y - c) * (sphereHeight y - d)) x ≠ 0 := by
  let F : sphereW.Carrier → ℝ := fun y => sphereHeight y - c
  let G : sphereW.Carrier → ℝ := fun y => sphereHeight y - d
  have hfac : sphereHeight x = c ∨ sphereHeight x = d := by
    rcases mul_eq_zero.mp hx with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  have hne : mvfderiv sphereW.model sphereHeight x ≠ 0 :=
    (mfderiv_ne_zero_iff_mvfderiv_ne_zero).1
      (mfderiv_sphereHeight_ne_zero (x := x) (by
        rcases hfac with h | h
        · rw [h]; exact hc
        · rw [h]; exact hd))
  have hd1 : MDifferentiableAt sphereW.model 𝓘(ℝ, ℝ) F x :=
    (contMDiff_sphereHeight.sub contMDiff_const).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt sphereW.model 𝓘(ℝ, ℝ) G x :=
    (contMDiff_sphereHeight.sub contMDiff_const).mdifferentiableAt (by simp)
  have hder1 : mvfderiv sphereW.model F x = mvfderiv sphereW.model sphereHeight x := by
    change mvfderiv sphereW.model (sphereHeight - (fun _ : sphereW.Carrier => c)) x =
      mvfderiv sphereW.model sphereHeight x
    rw [mvfderiv_sub (contMDiff_sphereHeight.mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mvfderiv_const, sub_zero]
  have hder2 : mvfderiv sphereW.model G x = mvfderiv sphereW.model sphereHeight x := by
    change mvfderiv sphereW.model (sphereHeight - (fun _ : sphereW.Carrier => d)) x =
      mvfderiv sphereW.model sphereHeight x
    rw [mvfderiv_sub (contMDiff_sphereHeight.mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mvfderiv_const, sub_zero]
  rcases hfac with hx1 | hx1
  · change mvfderiv sphereW.model (F * G) x ≠ 0
    rw [mvfderiv_mul hd1 hd2, hder1, hder2]
    rw [show F x = 0 by simp [F, hx1]]
    rw [zero_smul, zero_add]
    exact smul_ne_zero (by simp only [G, hx1]; exact sub_ne_zero.mpr hcd) hne
  · change mvfderiv sphereW.model (F * G) x ≠ 0
    rw [show F * G = G * F by funext y; simp only [Pi.mul_apply]; ring]
    rw [mvfderiv_mul hd2 hd1, hder1, hder2]
    rw [show G x = 0 by simp [G, hx1]]
    rw [zero_smul, zero_add]
    exact smul_ne_zero (by simp only [F, hx1]; exact sub_ne_zero.mpr (Ne.symm hcd)) hne

private theorem mfderiv_shift_mul_ne_zero {c d : ℝ} (hcd : c ≠ d)
    (hc : |c| < 1) (hd : |d| < 1) {x : sphereW.Carrier}
    (hx : (sphereHeight x - c) * (sphereHeight x - d) = 0) :
    mfderiv sphereW.model 𝓘(ℝ, ℝ)
      (fun y => (sphereHeight y - c) * (sphereHeight y - d)) x ≠ 0 :=
  (mfderiv_ne_zero_iff_mvfderiv_ne_zero).2
    (mvfderiv_shift_mul_ne_zero hcd hc hd hx)

theorem sphere_interior_zero :
    interior ({x : sphereW.Carrier | sphereHeight x ≤ -15 / 17} ∪ {x | 3 / 5 ≤ sphereHeight x}) =
      {x | sphereHeight x < -15 / 17} ∪ {x | 3 / 5 < sphereHeight x} := by
  let g : sphereW.Carrier → ℝ := fun x =>
    (sphereHeight x - (-15 / 17)) * (sphereHeight x - 3 / 5)
  have hg : ContMDiff sphereW.model 𝓘(ℝ, ℝ) ∞ (fun x => -g x) :=
    ((contMDiff_sphereHeight.sub contMDiff_const).mul
      (contMDiff_sphereHeight.sub contMDiff_const)).neg
  have hreg : ∀ x, -g x = 0 → mfderiv sphereW.model 𝓘(ℝ, ℝ) (fun y => -g y) x ≠ 0 := by
    intro x hx
    have hx' : g x = 0 := neg_eq_zero.mp hx
    have hne := mfderiv_shift_mul_ne_zero (c := -15 / 17) (d := 3 / 5)
      (by norm_num) (by norm_num) (by norm_num) hx'
    change mfderiv sphereW.model 𝓘(ℝ, ℝ) (-g) x ≠ 0
    rw [mfderiv_neg]
    exact neg_ne_zero.mpr hne
  have h := DifferentialGeometry.Analysis.interior_setOf_le_eq_setOf_lt (I := sphereW.model)
    (f := fun x => -g x) hg hreg
  have hleft : {y | -g y ≤ 0} =
      ({x : sphereW.Carrier | sphereHeight x ≤ -15 / 17} ∪
        {x | 3 / 5 ≤ sphereHeight x}) := by
    ext x
    change -g x ≤ 0 ↔ sphereHeight x ≤ -15 / 17 ∨ 3 / 5 ≤ sphereHeight x
    constructor
    · intro hx
      by_cases h1 : sphereHeight x ≤ -15 / 17
      · exact Or.inl h1
      · right
        by_contra h2
        push Not at h1 h2
        have hneg : (sphereHeight x + 15 / 17) * (sphereHeight x - 3 / 5) < 0 :=
          mul_neg_of_pos_of_neg (by linarith) (by linarith)
        simp only [g] at hx
        linarith
    · rintro (hx | hx)
      · have hnonneg : 0 ≤ (sphereHeight x + 15 / 17) * (sphereHeight x - 3 / 5) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        simp only [g]
        linarith
      · have hnonneg : 0 ≤ (sphereHeight x + 15 / 17) * (sphereHeight x - 3 / 5) :=
          mul_nonneg (by linarith) (by linarith)
        simp only [g]
        linarith
  have hright : {y | -g y < 0} =
      ({x : sphereW.Carrier | sphereHeight x < -15 / 17} ∪
        {x | 3 / 5 < sphereHeight x}) := by
    ext x
    change -g x < 0 ↔ sphereHeight x < -15 / 17 ∨ 3 / 5 < sphereHeight x
    constructor
    · intro hx
      by_cases h1 : sphereHeight x < -15 / 17
      · exact Or.inl h1
      · right
        by_contra h2
        push Not at h1 h2
        have hnonpos : (sphereHeight x + 15 / 17) * (sphereHeight x - 3 / 5) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        simp only [g] at hx
        ring_nf at hx
        linarith
    · rintro (hx | hx)
      · have hpos : 0 < (sphereHeight x + 15 / 17) * (sphereHeight x - 3 / 5) :=
          mul_pos_of_neg_of_neg (by linarith) (by linarith)
        simp only [g]
        ring_nf
        linarith
      · have hpos : 0 < (sphereHeight x + 15 / 17) * (sphereHeight x - 3 / 5) :=
          mul_pos (by linarith) (by linarith)
        simp only [g]
        ring_nf
        linarith
  rw [← hleft, ← hright]
  exact h

theorem sphere_zeroCuspComplement_eq_height_band :
    zeroCuspComplement sphereZeroDomains sphereCuspCores =
      {x | -15 / 17 ≤ sphereHeight x ∧ sphereHeight x ≤ 3 / 5} := by
  rw [zeroCuspComplement, sphere_zero_union, sphere_interior_zero]
  ext x
  simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_lt]

theorem sphereSlimPieces_union :
    sphereSlimPieces.union = {x | -15 / 17 ≤ sphereHeight x ∧ sphereHeight x ≤ -3 / 5} := by
  rw [SlimPieces.union, ← range_slimMap]
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨(0 : Fin 1), h⟩

theorem sphere_relInt_slim :
    Topology.relInterior (zeroCuspComplement sphereZeroDomains sphereCuspCores) sphereSlimPieces.union =
      {x | -15 / 17 ≤ sphereHeight x ∧ sphereHeight x < -3 / 5} := by
  have hc := contMDiff_sphereHeight.continuous
  rw [sphere_zeroCuspComplement_eq_height_band, sphereSlimPieces_union]
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hpS := interior_subset hp
    change -15 / 17 ≤ sphereHeight p.1 ∧ sphereHeight p.1 ≤ -3 / 5 at hpS
    refine ⟨hpS.1, ?_⟩
    rcases hpS.2.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have hx1 : |sphereHeight p.1| < 1 := by rw [h', abs_lt]; constructor <;> norm_num
      obtain ⟨U, hU, hUS⟩ := (mem_nhds_subtype _ _ _).1 (mem_interior_iff_mem_nhds.1 hp)
      obtain ⟨z, hzU, hz1, hz2⟩ := mem_closure_iff_nhds.1
        (mem_closure_height_above hx1 (c := 3 / 5) (by rw [h']; norm_num)) U hU
      have hzM : -15 / 17 ≤ sphereHeight z ∧ sphereHeight z ≤ 3 / 5 :=
        ⟨by linarith, hz2.le⟩
      have hzS := hUS (show (⟨z, hzM⟩ : {x : sphereW.Carrier // -15 / 17 ≤ sphereHeight x ∧
        sphereHeight x ≤ 3 / 5}) ∈ Subtype.val ⁻¹' U from hzU)
      change -15 / 17 ≤ sphereHeight z ∧ sphereHeight z ≤ -3 / 5 at hzS
      linarith [hzS.2]
  · rintro ⟨h1, h2⟩
    refine ⟨⟨x, h1, by linarith⟩, ?_, rfl⟩
    rw [mem_interior_iff_mem_nhds]
    refine (mem_nhds_subtype _ _ _).2 ⟨{z | sphereHeight z < -3 / 5},
      (isOpen_lt hc continuous_const).mem_nhds h2, ?_⟩
    rintro ⟨z, hz⟩ (hz' : sphereHeight z < -3 / 5)
    exact ⟨hz.1, hz'.le⟩

theorem sphere_slimExcisedRegion_eq_height_band :
    slimExcisedRegion sphereSlimPieces = {x | -3 / 5 ≤ sphereHeight x ∧ sphereHeight x ≤ 3 / 5} := by
  rw [slimExcisedRegion, sphere_relInt_slim, sphere_zeroCuspComplement_eq_height_band]
  ext x
  simp only [Set.mem_sdiff, mem_ofPred_eq, not_and, not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h3 h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by linarith, h2⟩, fun _ => h1⟩

theorem sphere_slim :
    sphereSlimPieces.union ∩ slimExcisedRegion sphereSlimPieces =
      ⋃ e : sphereSlimPieces.NewEnd, sphereSlimPieces.endSet e.1 := by
  rw [sphereSlimPieces_union, sphere_slimExcisedRegion_eq_height_band]
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨⟨-, h2⟩, h3, -⟩
    refine ⟨sphereNewEnd, ?_⟩
    rw [sphereNewEnd_set]
    exact le_antisymm h2 h3
  · rintro ⟨e, he⟩
    rw [eq_sphereNewEnd e, sphereNewEnd_set] at he
    change sphereHeight x = -3 / 5 at he
    rw [he]
    norm_num

theorem sphere_shared_removed (σ : SharedFace sphereSlimPieces) :
    sphereSlimPieces.endSet σ.1 ⊆
      Topology.relInterior (zeroCuspComplement sphereZeroDomains sphereCuspCores) sphereSlimPieces.union := by
  rw [eq_sphereSharedFace σ, sphereSharedFace_set, sphere_relInt_slim]
  intro x hx
  change sphereHeight x = -15 / 17 at hx
  change -15 / 17 ≤ sphereHeight x ∧ sphereHeight x < -3 / 5
  rw [hx]
  norm_num

theorem sphere_interior :
    interior {x : sphereW.Carrier | -3 / 5 ≤ sphereHeight x ∧ sphereHeight x ≤ 3 / 5} =
      {x | -3 / 5 < sphereHeight x ∧ sphereHeight x < 3 / 5} := by
  let g : sphereW.Carrier → ℝ := fun x =>
    (sphereHeight x - (-3 / 5)) * (sphereHeight x - 3 / 5)
  have hg : ContMDiff sphereW.model 𝓘(ℝ, ℝ) ∞ g :=
    (contMDiff_sphereHeight.sub contMDiff_const).mul
      (contMDiff_sphereHeight.sub contMDiff_const)
  have hreg : ∀ x, g x = 0 → mfderiv sphereW.model 𝓘(ℝ, ℝ) g x ≠ 0 := by
    intro x hx
    exact mfderiv_shift_mul_ne_zero (c := -3 / 5) (d := 3 / 5)
      (by norm_num) (by norm_num) (by norm_num) hx
  have h := DifferentialGeometry.Analysis.interior_setOf_le_eq_setOf_lt (I := sphereW.model)
    (f := g) hg hreg
  have hleft : {y | g y ≤ 0} =
      {x : sphereW.Carrier | -3 / 5 ≤ sphereHeight x ∧ sphereHeight x ≤ 3 / 5} := by
    ext x
    change g x ≤ 0 ↔ -3 / 5 ≤ sphereHeight x ∧ sphereHeight x ≤ 3 / 5
    constructor
    · intro hx
      constructor
      · by_contra h1
        push Not at h1
        have hpos : 0 < (sphereHeight x + 3 / 5) * (sphereHeight x - 3 / 5) :=
          mul_pos_of_neg_of_neg (by linarith) (by linarith)
        simp only [g] at hx
        linarith
      · by_contra h1
        push Not at h1
        have hpos : 0 < (sphereHeight x + 3 / 5) * (sphereHeight x - 3 / 5) :=
          mul_pos (by linarith) (by linarith)
        simp only [g] at hx
        linarith
    · rintro ⟨h1, h2⟩
      simp only [g]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hright : {y | g y < 0} =
      {x : sphereW.Carrier | -3 / 5 < sphereHeight x ∧ sphereHeight x < 3 / 5} := by
    ext x
    change g x < 0 ↔ -3 / 5 < sphereHeight x ∧ sphereHeight x < 3 / 5
    constructor
    · intro hx
      constructor
      · by_contra h1
        push Not at h1
        have hnonneg : 0 ≤ (sphereHeight x + 3 / 5) * (sphereHeight x - 3 / 5) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        simp only [g] at hx
        linarith
      · by_contra h1
        push Not at h1
        have hnonneg : 0 ≤ (sphereHeight x + 3 / 5) * (sphereHeight x - 3 / 5) :=
          mul_nonneg (by linarith) (by linarith)
        simp only [g] at hx
        linarith
    · rintro ⟨h1, h2⟩
      simp only [g]
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  rw [← hleft, ← hright]
  exact h

theorem sphere_frontier :
    frontier (slimExcisedRegion sphereSlimPieces) = sphereSlimPieces.residualBoundary := by
  have hc := contMDiff_sphereHeight.continuous
  have hcl : IsClosed {x : sphereW.Carrier | -3 / 5 ≤ sphereHeight x ∧ sphereHeight x ≤ 3 / 5} :=
    (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  rw [sphere_slimExcisedRegion_eq_height_band, sphere_residualBoundary_eq_height_levels, frontier, sphere_interior, hcl.closure_eq]
  ext x
  simp only [Set.mem_sdiff, mem_ofPred_eq, mem_union, not_and, not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rcases h1.lt_or_eq with h' | h'
    · exact Or.inr (le_antisymm h2 (h3 h'))
    · exact Or.inl h'.symm
  · rintro (h | h) <;> rw [h] <;> norm_num

theorem sphereSharedSeam_slimSide_removed (z : ClosureSphere.{0}) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s < 1) :
    sphereSharedSeam.collar (z, s) ∈
      Topology.relInterior (zeroCuspComplement sphereZeroDomains sphereCuspCores) sphereSlimPieces.union := by
  have hS := sphereSharedSeam_pos_mem z hs hs'
  change _ ∈ range slimMap at hS
  rw [range_slimMap] at hS
  have hT : sphereSharedSeam.collar (z, s) ∈ sphereSharedSeam.collar.target :=
    sphereSharedSeam.collar.map_source (by
      rw [sphereSharedSeam.source_eq]
      exact ⟨mem_univ _, by linarith, hs'⟩)
  have h67 := sphereHeight_le_of_mem_sharedSeam hT
  rw [sphere_relInt_slim]
  exact ⟨hS.1, by linarith⟩

theorem sphereSharedSeam_target_disjoint :
    Disjoint sphereSharedSeam.collar.target (slimExcisedRegion sphereSlimPieces) := by
  rw [sphere_slimExcisedRegion_eq_height_band, Set.disjoint_left]
  rintro x hx ⟨h1, -⟩
  have := sphereHeight_le_of_mem_sharedSeam hx
  linarith

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
