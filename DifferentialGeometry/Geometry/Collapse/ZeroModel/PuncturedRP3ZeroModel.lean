module

public import DifferentialGeometry.Geometry.Collapse.ZeroModel.ProjectiveBand
public import DifferentialGeometry.Topology.ProjectiveSpace.AffineChart
public import DifferentialGeometry.Topology.Manifold.BallChartOrientation
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.OppositeSum
public import DifferentialGeometry.Geometry.Collapse.ZeroModel.ZeroModelBalls
public import DifferentialGeometry.Topology.Manifold.RegularLevel.SublevelEmbedding
public import DifferentialGeometry.Topology.Embedding.Diffeomorph
public import DifferentialGeometry.Topology.ProjectiveSpace.PuncturedProjectiveSpace
public import DifferentialGeometry.Topology.VectorBundle.DiscRadiusDiffeomorph
public import DifferentialGeometry.Topology.VectorBundle.RankOneQuotient.Descend

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Function Module Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse.ZeroModel

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.VectorBundle DifferentialGeometry.Topology.VectorBundle.RankOneQuotient
open DifferentialGeometry.Manifold.RegularLevel

universe u

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S2" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

def rpMorseEquiv : E3 ≃L[ℝ] MorseModel 3 :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

attribute [local instance] EuclideanSpace.instFactEqNatFinrankFin

private def e4JoinLinearIsometryEquiv : WithLp 2 (E3 × ℝ) ≃ₗᵢ[ℝ] E4 where
  toFun p := e4Join p.fst p.snd
  invFun w := WithLp.toLp 2 (e4Head w, w 3)
  left_inv p := by
    apply (WithLp.equiv 2 (E3 × ℝ)).injective
    apply Prod.ext
    · exact e4Head_e4Join p.fst p.snd
    · exact e4Join_last p.fst p.snd
  right_inv w := e4Join_head_last w
  map_add' p q := by
    ext i
    fin_cases i <;> simp [e4Join]
  map_smul' c p := by
    ext i
    fin_cases i <;> simp [e4Join]
  norm_map' p := by
    change ‖e4Join p.fst p.snd‖ = ‖p‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_e4Join,
      WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]

private def realProjectiveToLift :
    RealProjectiveSpace (WithLp 2 (E3 × ℝ)) ≃ₘ⟮𝓡 3, 𝓡 3⟯ projectiveThreeSpaceLift.{u}.Carrier where
  toFun := Quotient.lift
    (fun w : sphere (0 : WithLp 2 (E3 × ℝ)) 1 =>
      rpUp (rpGroup.projection ⟨e4JoinLinearIsometryEquiv w, by
        rw [mem_sphere_zero_iff_norm, e4JoinLinearIsometryEquiv.norm_map,
          norm_eq_of_mem_sphere]⟩))
    (by
      intro a b hab
      have hq : realProjectiveSpaceQuotientMap a = realProjectiveSpaceQuotientMap b :=
        Quotient.sound hab
      rcases realProjectiveSpaceQuotientMap_eq_iff.mp hq with h | h
      · simp [h]
      · have hneg : (⟨e4JoinLinearIsometryEquiv a, by
            rw [mem_sphere_zero_iff_norm, e4JoinLinearIsometryEquiv.norm_map,
              norm_eq_of_mem_sphere]⟩ : sphere (0 : E4) 1) =
            -⟨e4JoinLinearIsometryEquiv b, by
              rw [mem_sphere_zero_iff_norm, e4JoinLinearIsometryEquiv.norm_map,
                norm_eq_of_mem_sphere]⟩ := by
          apply Subtype.ext
          change e4JoinLinearIsometryEquiv (a : WithLp 2 (E3 × ℝ)) =
            -e4JoinLinearIsometryEquiv (b : WithLp 2 (E3 × ℝ))
          rw [← map_neg, h]
        rw [hneg, rp_projection_neg])
  invFun y := Quotient.lift
    (fun x : sphere (0 : E4) 1 =>
      realProjectiveSpaceQuotientMap ⟨e4JoinLinearIsometryEquiv.symm x, by
        rw [mem_sphere_zero_iff_norm, e4JoinLinearIsometryEquiv.symm.norm_map,
          norm_eq_of_mem_sphere]⟩)
    (by
      intro a b hab
      have hq : rpGroup.projection a = rpGroup.projection b := Quotient.sound hab
      rcases eq_or_eq_neg_of_rp_projection_eq hq with h | h
      · simp [h]
      · apply realProjectiveSpaceQuotientMap_eq_iff.mpr
        right
        change (e4JoinLinearIsometryEquiv.symm (a : E4)) =
          -(e4JoinLinearIsometryEquiv.symm (b : E4))
        rw [← map_neg, h, coe_neg_sphere, neg_neg])
    (rpDown y)
  left_inv y := by
    induction y using Quotient.inductionOn with
    | _ w =>
      change realProjectiveSpaceQuotientMap ⟨e4JoinLinearIsometryEquiv.symm
        (e4JoinLinearIsometryEquiv (w : WithLp 2 (E3 × ℝ))), _⟩ =
        realProjectiveSpaceQuotientMap w
      simp
  right_inv y := by
    obtain ⟨x, rfl⟩ := exists_rpUp y
    change rpUp (rpGroup.projection ⟨e4JoinLinearIsometryEquiv
      (e4JoinLinearIsometryEquiv.symm (x : E4)), _⟩) = rpUp (rpGroup.projection x)
    simp
  contMDiff_toFun := by
    apply (realProjectiveSpaceQuotientMap_isLocalDiffeomorph (E := WithLp 2 (E3 × ℝ))
      (n := 3)).contMDiff_of_comp_of_surjective realProjectiveSpaceQuotientMap_surjective
    have hL : ContMDiff (𝓡 3) (𝓡 3) ∞
        (fun w : sphere (0 : WithLp 2 (E3 × ℝ)) 1 =>
          (⟨e4JoinLinearIsometryEquiv w, by
            rw [mem_sphere_zero_iff_norm, e4JoinLinearIsometryEquiv.norm_map,
              norm_eq_of_mem_sphere]⟩ : sphere (0 : E4) 1)) :=
      (e4JoinLinearIsometryEquiv.toContinuousLinearEquiv.contDiff.contMDiff.comp
        contMDiff_coe_sphere).codRestrict_sphere _
    exact contMDiff_rpUp_projection.comp hL
  contMDiff_invFun := by
    have hL : ContMDiff (𝓡 3) (𝓡 3) ∞
        (fun x : sphere (0 : E4) 1 =>
          (⟨e4JoinLinearIsometryEquiv.symm x, by
            rw [mem_sphere_zero_iff_norm, e4JoinLinearIsometryEquiv.symm.norm_map,
              norm_eq_of_mem_sphere]⟩ : sphere (0 : WithLp 2 (E3 × ℝ)) 1)) :=
      (e4JoinLinearIsometryEquiv.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
        contMDiff_coe_sphere).codRestrict_sphere _
    have hq : ContMDiff (𝓡 3) (𝓡 3) ∞
        (fun q : rpGroup.Orbit => Quotient.lift
          (fun x : sphere (0 : E4) 1 =>
            realProjectiveSpaceQuotientMap ⟨e4JoinLinearIsometryEquiv.symm x, by
              rw [mem_sphere_zero_iff_norm, e4JoinLinearIsometryEquiv.symm.norm_map,
                norm_eq_of_mem_sphere]⟩)
          (by
            intro a b hab
            have hq : rpGroup.projection a = rpGroup.projection b := Quotient.sound hab
            rcases eq_or_eq_neg_of_rp_projection_eq hq with h | h
            · simp [h]
            · apply realProjectiveSpaceQuotientMap_eq_iff.mpr
              right
              change (e4JoinLinearIsometryEquiv.symm (a : E4)) =
                -(e4JoinLinearIsometryEquiv.symm (b : E4))
              rw [← map_neg, h, coe_neg_sphere, neg_neg])
          q) :=
      rpGroup.projection_isLocalDiffeomorph.contMDiff_of_comp_of_surjective
        rpGroup.projection_surjective
        ((realProjectiveSpaceQuotientMap_isLocalDiffeomorph (E := WithLp 2 (E3 × ℝ))
          (n := 3)).contMDiff.comp hL)
    exact hq.comp contMDiff_rpDown

private theorem realProjectiveToLift_symm_ne_puncture_iff
    {y : projectiveThreeSpaceLift.{u}.Carrier} :
    realProjectiveToLift.{u}.symm y ≠
      DifferentialGeometry.Topology.ProjectiveSpace.projectivePuncture E3 ↔ bandFn y < 1 := by
  obtain ⟨x, rfl⟩ := exists_rpUp y
  rw [bandFn_rpUp]
  have hsq : ‖e4Head (x : E4)‖ ^ 2 + (x : E4) 3 ^ 2 = 1 := by
    rw [← norm_sq_eq_head_last, norm_eq_of_mem_sphere x, one_pow]
  have hlt_iff : (x : E4) 3 ^ 2 < 1 ↔ e4Head (x : E4) ≠ 0 := by
    constructor
    · intro hlt h0
      rw [h0, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
      linarith
    · intro hne
      have hpos : 0 < ‖e4Head (x : E4)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      linarith
  rw [hlt_iff]
  change realProjectiveSpaceQuotientMap ⟨e4JoinLinearIsometryEquiv.symm x, _⟩ ≠
    realProjectiveSpaceQuotientMap ⟨WithLp.toLp 2 ((0 : E3), (1 : ℝ)), _⟩ ↔ _
  rw [ne_eq, ne_eq, not_iff_not, realProjectiveSpaceQuotientMap_eq_iff]
  constructor
  · rintro (h | h)
    · have hf := congrArg (fun z : sphere (0 : WithLp 2 (E3 × ℝ)) 1 =>
        (z : WithLp 2 (E3 × ℝ)).fst) h
      exact hf
    · have hf := congrArg (fun z : WithLp 2 (E3 × ℝ) => z.fst) h
      change e4Head (x : E4) = -(0 : E3) at hf
      rw [neg_zero] at hf
      exact hf
  · intro h0
    have hx3 : (x : E4) 3 ^ 2 = 1 := by
      rw [h0, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
      exact hsq
    rcases sq_eq_one_iff.mp hx3 with h1 | h1
    · left
      apply Subtype.ext
      apply (WithLp.equiv 2 (E3 × ℝ)).injective
      exact Prod.ext h0 h1
    · right
      apply (WithLp.equiv 2 (E3 × ℝ)).injective
      apply Prod.ext
      · change e4Head (x : E4) = -(0 : E3)
        rw [h0, neg_zero]
      · change (x : E4) 3 = -(1 : ℝ)
        exact h1

private theorem realProjectiveToLift_diffeomorph_eq_projTheta
    (Φ : Quotient (DifferentialGeometry.Topology.ProjectiveSpace.diagonalAntipodalSetoid E3)
      ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯
      DifferentialGeometry.Topology.ProjectiveSpace.puncturedProjectiveSpace E3)
    (hΦ : ∀ (x : S2) (t : ℝ),
      realProjectiveSpaceToProjectivization
          (Φ (Quotient.mk _ (x, t)) : RealProjectiveSpace (WithLp 2 (E3 × ℝ))) =
        Projectivization.mk ℝ (WithLp.toLp 2 ((x : E3), t))
          (DifferentialGeometry.Topology.ProjectiveSpace.toLp_sphere_prod_real_ne_zero x t))
    (q : S2 × ℝ) :
    realProjectiveToLift.{u} (Φ (Quotient.mk _ q) : RealProjectiveSpace (WithLp 2 (E3 × ℝ))) =
      projTheta.{u} q := by
  obtain ⟨w, hw⟩ := realProjectiveSpaceQuotientMap_surjective
    (Φ (Quotient.mk _ q) : RealProjectiveSpace (WithLp 2 (E3 × ℝ)))
  have hmk : Projectivization.mk ℝ (w : WithLp 2 (E3 × ℝ)) (ne_zero_of_mem_unit_sphere w) =
      Projectivization.mk ℝ (WithLp.toLp 2 ((q.1 : E3), q.2))
        (DifferentialGeometry.Topology.ProjectiveSpace.toLp_sphere_prod_real_ne_zero q.1 q.2) := by
    have h1 := hΦ q.1 q.2
    rw [← hw] at h1
    exact h1
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp hmk
  have hnorm : |a| * √(1 + q.2 ^ 2) = 1 := by
    have h1 := congrArg norm ha
    rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere w,
      ← e4JoinLinearIsometryEquiv.norm_map] at h1
    have h2 : ‖e4JoinLinearIsometryEquiv (WithLp.toLp 2 ((q.1 : E3), q.2))‖ = √(1 + q.2 ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      change √(‖e4Join (q.1 : E3) q.2‖ ^ 2) = _
      rw [norm_sq_e4Join, ConnectedSumQuotient.norm_coe_sphere q.1, one_pow]
    rwa [h2] at h1
  have hpos : 0 < √(1 + q.2 ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have haabs : |a| = (√(1 + q.2 ^ 2))⁻¹ :=
    eq_inv_of_mul_eq_one_left hnorm
  have he4 : e4JoinLinearIsometryEquiv (w : WithLp 2 (E3 × ℝ)) = a • e4Join (q.1 : E3) q.2 := by
    rw [← ha, map_smul]
    rfl
  rw [← hw]
  change rpUp (rpGroup.projection ⟨e4JoinLinearIsometryEquiv (w : WithLp 2 (E3 × ℝ)), _⟩) =
    rpUp (rpGroup.projection (projParamSphere q))
  congr 1
  rcases abs_eq (inv_nonneg.mpr hpos.le) |>.mp haabs with rfl | rfl
  · congr 1
    apply Subtype.ext
    exact he4
  · rw [← rp_projection_neg (projParamSphere q)]
    congr 1
    apply Subtype.ext
    change e4JoinLinearIsometryEquiv (w : WithLp 2 (E3 × ℝ)) =
      -((√(1 + q.2 ^ 2))⁻¹ • e4Join (q.1 : E3) q.2)
    rw [he4, neg_smul]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : Type*} [TopologicalSpace B] [ChartedSpace E2 B] [IsManifold (𝓡 2) ∞ B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 2)]
  [IsContMDiffRiemannianBundle (𝓡 2) ∞ F V]

theorem exists_band_embedding_of_antipodal_unit_map
    (hd : Module.finrank ℝ (E2 × F) = 2 + 1)
    (ν : S2 → TotalSpace F V) (hν : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ ν)
    (hνS : ∀ x, ‖(ν x).2‖ = 1) (hνinj : Function.Injective ν)
    (hνsurj : ∀ z : TotalSpace F V, ‖z.2‖ = 1 → ∃ x, ν x = z)
    (hνneg : ∀ x, ν (-x) = ⟨(ν x).proj, -(ν x).2⟩)
    (hνloc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (fun x => (ν x).proj)) :
    letI := normClosedDiscBundleChartedSpace (IB := 𝓡 2) (V := V) hd 1 one_pos
    ∃ f : {z : TotalSpace F V // ‖z.2‖ ≤ 1} → projectiveThreeSpaceLift.{u}.Carrier,
      IsSmoothEmbedding (morseModelWithCornersHalfSpace 2) (𝓡 3) ∞ f ∧
      range f = {y | bandFn y ≤ 1 / 2} ∧
      ∀ z, bandFn (f z) = ‖z.val.2‖ ^ 2 / (1 + ‖z.val.2‖ ^ 2) := by
  classical
  let := normClosedDiscBundleChartedSpace (IB := 𝓡 2) (V := V) hd 1 one_pos
  let := normClosedDiscBundle_isManifold (IB := 𝓡 2) (V := V) hd 1 one_pos
  have hF : finrank ℝ F = 1 := by
    have h := hd
    rw [Module.finrank_prod, finrank_euclideanSpace_fin] at h
    omega
  obtain ⟨Φ, hΦ⟩ :=
    DifferentialGeometry.Topology.ProjectiveSpace.exists_diffeomorph_tautologicalLineBundle_puncturedProjectiveSpace
      (E := E3) (m := 2)
  have hproj : ∀ q,
      realProjectiveToLift.{u} (Φ (Quotient.mk _ q) : RealProjectiveSpace (WithLp 2 (E3 × ℝ))) =
        projTheta.{u} q :=
    realProjectiveToLift_diffeomorph_eq_projTheta Φ hΦ
  obtain ⟨fwd, hfwd, hfwds⟩ := exists_contMDiff_rankOneDescend hF ν hν hνS hνinj hνsurj
    (fun p => -p) hνneg hνloc projTheta.{u} contMDiff_projTheta (fun p t => projTheta_neg p t)
  let rankOneQuotient :
      Quotient (DifferentialGeometry.Topology.ProjectiveSpace.diagonalAntipodalSetoid E3) →
        TotalSpace F V :=
    Quotient.lift (rankOneParam ν) (by
      rintro p q (h | h)
      · rw [h]
      · rw [h]
        exact (rankOneParam_deck ν (fun p => -p) hνneg p.1 p.2).symm)
  have hrankOne_contMDiff :
      ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ (rankOneParam ν) :=
    (DifferentialGeometry.Geometry.Bundle.VectorBundle.contMDiff_totalSpace_smul (IB := 𝓡 2) (F := F)
      (V := V)).comp (contMDiff_snd.prodMk (hν.comp contMDiff_fst))
  have hrankOneQ_contMDiff :
      ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ rankOneQuotient :=
    (DifferentialGeometry.Topology.ProjectiveSpace.isLocalDiffeomorph_quotientMk_diagonalAntipodalSetoid
      (E := E3) (m := 2)).contMDiff_of_comp_of_surjective Quotient.mk_surjective hrankOne_contMDiff
  let U : TopologicalSpace.Opens projectiveThreeSpaceLift.{u}.Carrier :=
    ⟨{y | bandFn y < 1}, isOpen_lt continuous_bandFn continuous_const⟩
  let toPunctured : U →
      DifferentialGeometry.Topology.ProjectiveSpace.puncturedProjectiveSpace E3 :=
    fun y => ⟨realProjectiveToLift.{u}.symm y.1,
      realProjectiveToLift_symm_ne_puncture_iff.mpr y.2⟩
  have htoPunctured : ContMDiff (𝓡 3) (𝓡 3) ∞ toPunctured := by
    apply (ContMDiff.subtypeVal_comp_iff
      (DifferentialGeometry.Topology.ProjectiveSpace.puncturedProjectiveSpace E3) _).mp
    exact realProjectiveToLift.symm.contMDiff.comp contMDiff_subtype_val
  let bwdOpen : U → TotalSpace F V := fun y => rankOneQuotient (Φ.symm (toPunctured y))
  have hbwdOpen : ContMDiff (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ bwdOpen :=
    hrankOneQ_contMDiff.comp (Φ.symm.contMDiff.comp htoPunctured)
  let x₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let bwd : projectiveThreeSpaceLift.{u}.Carrier → TotalSpace F V := fun y =>
    if hy : y ∈ U then bwdOpen ⟨y, hy⟩ else ⟨(ν x₀).proj, 0⟩
  have hsurj := rankOneParam_surjective ν hF hνsurj
  let e := rpMorseEquiv
  let I' := (𝓡 3).transContinuousLinearEquiv e
  have hg : ContMDiff I' 𝓘(ℝ, ℝ) ∞ bandFn.{u} :=
    e.contMDiff_transContinuousLinearEquiv_left.mpr contMDiff_bandFn
  have hr : ∀ y, bandFn.{u} y = 1 / 2 → mfderiv I' 𝓘(ℝ, ℝ) bandFn y ≠ 0 :=
    fun y hy => mfderiv_bandFn_ne_zero e y hy
  have hf₁ := radiusSquared_smooth (IB := 𝓡 2) (V := V) hd
  have hr₁ : ∀ z : TotalSpace F V, fiberRadiusSquared z = 1 ^ 2 →
      mfderiv (bundleRadiusBoundaryModel (IB := 𝓡 2) hd) 𝓘(ℝ, ℝ)
        (fiberRadiusSquared (F := F) (V := V)) z ≠ 0 :=
    fun z hz => DifferentialGeometry.Topology.VectorBundle.radiusSquared_regular hd 1 one_pos z hz
  have hfwdOn : ContMDiffOn (bundleRadiusBoundaryModel (IB := 𝓡 2) hd) I' ∞ fwd univ :=
    ((bundleRadiusBoundaryEquiv hd).contMDiff_transContinuousLinearEquiv_left.mpr
      (e.contMDiff_transContinuousLinearEquiv_right.mpr hfwds)).contMDiffOn
  have hbwdOn : ContMDiffOn I' (bundleRadiusBoundaryModel (IB := 𝓡 2) hd) ∞ bwd
      {y | bandFn y < 1} := by
    intro y hy
    have hAt : ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ bwd y := by
      refine (contMDiffAt_subtype_iff (U := U) (x := ⟨y, hy⟩)).mp ?_
      exact (hbwdOpen ⟨y, hy⟩).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z => dite_eq_left z.2)
    exact (e.contMDiffAt_transContinuousLinearEquiv_left.mpr
      ((bundleRadiusBoundaryEquiv hd).contMDiffAt_transContinuousLinearEquiv_right.mpr
        hAt)).contMDiffWithinAt
  have hbwdfwd : ∀ z, bwd (fwd z) = z := by
    intro z
    obtain ⟨q, rfl⟩ := hsurj z
    rw [hfwd]
    have hmem : projTheta.{u} q ∈ U := bandFn_projTheta_lt_one q
    change (if hy : projTheta.{u} q ∈ U then bwdOpen ⟨projTheta.{u} q, hy⟩ else _) = _
    rw [dite_eq_left hmem]
    have hto : toPunctured ⟨projTheta.{u} q, hmem⟩ = Φ (Quotient.mk _ q) := by
      apply Subtype.ext
      change realProjectiveToLift.{u}.symm (projTheta.{u} q) = _
      rw [← hproj q, realProjectiveToLift.symm_apply_apply]
    change rankOneQuotient (Φ.symm (toPunctured ⟨projTheta.{u} q, hmem⟩)) = rankOneParam ν q
    rw [hto, Φ.symm_apply_apply]
    rfl
  have hfwdbwd : ∀ y, bandFn y ≤ 1 / 2 → fwd (bwd y) = y := by
    intro y hy
    have hmem : y ∈ U := by change bandFn y < 1; linarith
    change fwd (if hy' : y ∈ U then bwdOpen ⟨y, hy'⟩ else _) = y
    rw [dite_eq_left hmem]
    obtain ⟨q, hq⟩ := Quotient.exists_rep (Φ.symm (toPunctured ⟨y, hmem⟩))
    change fwd (rankOneQuotient (Φ.symm (toPunctured ⟨y, hmem⟩))) = y
    rw [← hq]
    change fwd (rankOneParam ν q) = y
    rw [hfwd, ← hproj q, hq, Φ.apply_symm_apply]
    exact realProjectiveToLift.apply_symm_apply y
  have hband : ∀ z, bandFn (fwd z) = ‖z.2‖ ^ 2 / (1 + ‖z.2‖ ^ 2) := by
    intro z
    obtain ⟨q, rfl⟩ := hsurj z
    rw [hfwd, bandFn_projTheta, norm_rankOneParam ν hνS, sq_abs]
  have hfwdS : ∀ z, fiberRadiusSquared z ≤ 1 ^ 2 → bandFn (fwd z) ≤ 1 / 2 := by
    intro z hz
    rw [DifferentialGeometry.Topology.VectorBundle.fiberRadiusSquared_eq_norm_sq, one_pow] at hz
    rw [hband, div_le_iff₀ (by positivity)]
    linarith
  have hbwdS : ∀ y, bandFn y ≤ 1 / 2 → fiberRadiusSquared (bwd y) ≤ 1 ^ 2 := by
    intro y hy
    have hmem : y ∈ U := by change bandFn y < 1; linarith
    change fiberRadiusSquared (if hy' : y ∈ U then bwdOpen ⟨y, hy'⟩ else _) ≤ 1 ^ 2
    rw [dite_eq_left hmem]
    obtain ⟨q, hq⟩ := Quotient.exists_rep (Φ.symm (toPunctured ⟨y, hmem⟩))
    change fiberRadiusSquared (rankOneQuotient (Φ.symm (toPunctured ⟨y, hmem⟩))) ≤ 1 ^ 2
    rw [← hq]
    change fiberRadiusSquared (rankOneParam ν q) ≤ 1 ^ 2
    have hpy : projTheta.{u} q = y := by
      rw [← hproj q, hq, Φ.apply_symm_apply]
      exact realProjectiveToLift.apply_symm_apply y
    have hqle : |q.2| ≤ 1 := bandFn_projTheta_le_half_iff.mp (hpy.symm ▸ hy)
    rw [DifferentialGeometry.Topology.VectorBundle.fiberRadiusSquared_eq_norm_sq, norm_rankOneParam ν hνS, sq_abs, one_pow,
      sq_le_one_iff_abs_le_one]
    exact hqle
  let := closedDiscBundleChartedSpace (IB := 𝓡 2) (V := V) hd 1 one_pos
  let := sublevelChartedSpace I' hg hr
  obtain ⟨Φ₀, hΦ₀⟩ := exists_sublevel_diffeomorph_of_contMDiffOn
    (bundleRadiusBoundaryModel (IB := 𝓡 2) hd) I' hf₁ hr₁ hg hr isOpen_univ
    (isOpen_lt continuous_bandFn continuous_const) (subset_univ _)
    (fun y (hy : bandFn y ≤ 1 / 2) => show bandFn y < 1 by linarith) hfwdOn hbwdOn hfwdS hbwdS
    (fun z _ => hbwdfwd z) hfwdbwd
  let := closedDiscBundle_isManifold (IB := 𝓡 2) (V := V) hd 1 one_pos
  let e₁ := normClosedDiscSublevelHomeomorph (F := F) (V := V) 1 one_pos
  let D₁ := DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph
    (I := morseModelWithCornersHalfSpace 2) (n := ∞) e₁
  let Ψ := D₁.trans Φ₀
  have hΨ : ∀ z, (Ψ z : projectiveThreeSpaceLift.{u}.Carrier) = fwd z.val := fun z => hΦ₀ (e₁ z)
  refine ⟨fun z => (Ψ z : projectiveThreeSpaceLift.{u}.Carrier), ?_, ?_, ?_⟩
  · exact (Manifold.RegularLevel.isSmoothEmbedding_sublevel_val e hg hr).comp_diffeomorph Ψ
  · ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact (Ψ z).2
    · intro hy
      refine ⟨Ψ.symm ⟨y, hy⟩, ?_⟩
      change ((Ψ (Ψ.symm ⟨y, hy⟩) : {y // bandFn y ≤ 1 / 2}) : projectiveThreeSpaceLift.{u}.Carrier) = y
      rw [Ψ.apply_symm_apply]
  · intro z
    change bandFn ((Ψ z : {y // bandFn y ≤ 1 / 2}) : projectiveThreeSpaceLift.{u}.Carrier) = _
    rw [hΨ]
    exact hband z.val

end DifferentialGeometry.Geometry.Collapse.ZeroModel

namespace DifferentialGeometry.Geometry.Collapse.ZeroModel.VectorBundle

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

universe u

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "S2" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : Type*} [TopologicalSpace B] [ChartedSpace E2 B] [IsManifold (𝓡 2) ∞ B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 2)]
  [IsContMDiffRiemannianBundle (𝓡 2) ∞ F V]

theorem exists_puncturedRP3_embedding_of_antipodal_unit_map
    (hd : Module.finrank ℝ (E2 × F) = 2 + 1)
    (ν : S2 → TotalSpace F V) (hν : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ ν)
    (hνS : ∀ x, ‖(ν x).2‖ = 1) (hνinj : Function.Injective ν)
    (hνsurj : ∀ z : TotalSpace F V, ‖z.2‖ = 1 → ∃ x, ν x = z)
    (hνneg : ∀ x, ν (-x) = ⟨(ν x).proj, -(ν x).2⟩)
    (hνloc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (fun x => (ν x).proj)) :
    letI := DifferentialGeometry.Topology.VectorBundle.normClosedDiscBundleChartedSpace (IB := 𝓡 2) (V := V) hd 1 one_pos
    ∃ (c : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold)
      (f : {z : TotalSpace F V // ‖z.2‖ ≤ 1} → projectiveThreeSpaceLift.{u}.Carrier),
      IsSmoothEmbedding (morseModelWithCornersHalfSpace 2) (𝓡 3) ∞ f ∧
      range f = {x | x ∉ c.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1} := by
  let := DifferentialGeometry.Topology.VectorBundle.normClosedDiscBundleChartedSpace (IB := 𝓡 2) (V := V) hd 1 one_pos
  obtain ⟨f, hf, hrange, -⟩ := exists_band_embedding_of_antipodal_unit_map.{u} hd ν hν hνS hνinj
    hνsurj hνneg hνloc
  obtain ⟨c, hball, -⟩ := exists_orientedBallChart_image_ball_eq.{u}
  refine ⟨c, f, hf, ?_⟩
  rw [hrange, hball]
  ext y
  exact (not_lt (a := (1 / 2 : ℝ)) (b := bandFn y)).symm

theorem exists_puncturedRP3_embedding_boundary_of_antipodal_unit_map
    (hd : Module.finrank ℝ (E2 × F) = 2 + 1)
    (ν : S2 → TotalSpace F V) (hν : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ ν)
    (hνS : ∀ x, ‖(ν x).2‖ = 1) (hνinj : Function.Injective ν)
    (hνsurj : ∀ z : TotalSpace F V, ‖z.2‖ = 1 → ∃ x, ν x = z)
    (hνneg : ∀ x, ν (-x) = ⟨(ν x).proj, -(ν x).2⟩)
    (hνloc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (fun x => (ν x).proj)) :
    letI := DifferentialGeometry.Topology.VectorBundle.normClosedDiscBundleChartedSpace (IB := 𝓡 2) (V := V) hd 1 one_pos
    ∃ (c : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold)
      (f : {z : TotalSpace F V // ‖z.2‖ ≤ 1} → projectiveThreeSpaceLift.{u}.Carrier),
      IsSmoothEmbedding (morseModelWithCornersHalfSpace 2) (𝓡 3) ∞ f ∧
      range f = {x | x ∉ c.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1} ∧
      ∀ z, f z ∈ c.chart '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ ‖z.val.2‖ = 1 := by
  let := DifferentialGeometry.Topology.VectorBundle.normClosedDiscBundleChartedSpace (IB := 𝓡 2) (V := V) hd 1 one_pos
  obtain ⟨f, hf, hrange, hval⟩ := exists_band_embedding_of_antipodal_unit_map.{u} hd ν hν hνS
    hνinj hνsurj hνneg hνloc
  obtain ⟨c, hball, hsphere⟩ := exists_orientedBallChart_image_ball_eq.{u}
  refine ⟨c, f, hf, ?_, fun z => ?_⟩
  · rw [hrange, hball]
    ext y
    exact (not_lt (a := (1 / 2 : ℝ)) (b := bandFn y)).symm
  · rw [hsphere]
    change bandFn (f z) = 1 / 2 ↔ _
    rw [hval]
    have hp : (0 : ℝ) < 1 + ‖z.val.2‖ ^ 2 := by positivity
    rw [div_eq_iff hp.ne']
    constructor
    · intro h
      have h1 : ‖z.val.2‖ ^ 2 = 1 := by linarith
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1
    · intro h
      rw [h]
      norm_num

end DifferentialGeometry.Geometry.Collapse.ZeroModel.VectorBundle
