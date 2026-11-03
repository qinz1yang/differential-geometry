module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
public import DifferentialGeometry.Topology.LocalDegree.BallBoundaryHomotopy
public import DifferentialGeometry.Topology.LocalDegree.Determinant
public import DifferentialGeometry.Topology.LocalDegree.FiniteAdditivity
public import DifferentialGeometry.Topology.PuncturedConnected

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter
open scoped Topology unitInterval

namespace DifferentialGeometry.Topology

open DifferentialGeometry.LocalDegree

private theorem isCoveringMapOn_punctured_ball_of_localDegree_coordinates
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {a : EuclideanSpace ℝ (Fin 2)} {n : ℕ} {R : ℝ}
    (hn : 0 < n) (hR : 0 < R)
    (hF : ContDiffOn ℝ 1 F (Metric.ball a R))
    (hreg : ∀ z ∈ Metric.ball a R, z ≠ a →
      (fderiv ℝ F z).IsInvertible)
    (hzero : isolatedZero F a)
    (hdeg : euclideanLocalDegree F a hzero = (n : ℤ)) :
    ∃ r δ : ℝ, 0 < r ∧ r < R ∧ 0 < δ ∧
      IsCoveringMapOn (fun z : Metric.closedBall a r => F z)
        (Metric.ball 0 δ \ {0}) ∧
      ∀ y ∈ Metric.ball 0 δ \ {0},
        ((fun z : Metric.closedBall a r => F z) ⁻¹' {y}).encard = n := by
  classical
  obtain ⟨S, hS⟩ := hzero
  let r : ℝ := min R S / 2
  have hr : 0 < r := half_pos (lt_min hR hS.pos)
  have hrR : r < R := (half_lt_self (lt_min hR hS.pos)).trans_le (min_le_left R S)
  have hrS : r ≤ S := (half_lt_self (lt_min hR hS.pos)).le.trans (min_le_right R S)
  have hSr : IsolatingRadius F a r := hS.mono hr hrS
  have hFc : ContinuousOn F (Metric.closedBall a r) := hSr.continuousOn
  have hboundary : ∀ z ∈ Metric.sphere a r, F z ≠ 0 := by
    intro z hz
    exact hSr.nonzero z (sphere_subset_closedBall hz) (by
      intro hza
      have hdist := mem_sphere.mp hz
      rw [hza, dist_self] at hdist
      exact hr.ne' hdist.symm)
  have hδexists : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Metric.sphere a r, δ ≤ ‖F z‖ := by
    apply (isCompact_sphere a r).exists_forall_le'
    · exact hFc.norm.mono sphere_subset_closedBall
    · intro z hz
      exact norm_pos_iff.mpr (hboundary z hz)
  obtain ⟨δ, hδ, hδle⟩ := hδexists
  let Sδ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 δ \ {0}
  let f : Metric.closedBall a r → EuclideanSpace ℝ (Fin 2) := fun z => F z
  have hf : Continuous f := hFc.domRestrict
  have hlocal : IsLocalHomeomorphOn f (f ⁻¹' Sδ) := by
    apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict (f ⁻¹' Sδ)).mpr
    intro z hz
    have hzS : f z ∈ Sδ := hz
    have hzball : z.val ∈ Metric.ball a r := by
      have hle := mem_closedBall.mp z.property
      by_contra hnot
      have hzs : z.val ∈ Metric.sphere a r := mem_sphere.mpr (le_antisymm hle (le_of_not_gt hnot))
      have hlt : ‖F z.val‖ < δ := by
        simpa only [Sδ, mem_ball, dist_zero_right] using hzS.1
      exact (not_lt_of_ge (hδle z.val hzs)) hlt
    have hzF0 : F z.val ≠ 0 := by
      intro h0
      exact hzS.2 (by simp only [f, h0, mem_singleton_iff])
    have hza : z.val ≠ a := by
      intro hza
      exact hzF0 (by rw [hza]; exact hSr.zero)
    have hzR : z.val ∈ Metric.ball a R := _root_.Metric.ball_subset_ball hrR.le hzball
    have hcz : ContDiffAt ℝ 1 F z.val := hF.contDiffAt (isOpen_ball.mem_nhds hzR)
    obtain ⟨A, hA⟩ := hreg z.val hzR hza
    have hd : HasFDerivAt F (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) z.val := by
      rw [hA]
      exact (hcz.differentiableAt (by norm_num)).hasFDerivAt
    let e := hcz.toOpenPartialHomeomorph F hd (by norm_num)
    have hze : z.val ∈ e.source := hcz.mem_toOpenPartialHomeomorph_source hd (by norm_num)
    let V : Set (Metric.closedBall a r) := {w | w.val ∈ Metric.ball a r ∩ e.source}
    have hV : IsOpen V := (isOpen_ball.inter e.open_source).preimage continuous_subtype_val
    let j : V → e.source := fun w => ⟨w.val.val, w.property.2⟩
    have hj : _root_.Topology.IsEmbedding j :=
      (_root_.Topology.IsEmbedding.subtypeVal.comp
        _root_.Topology.IsEmbedding.subtypeVal).codRestrict e.source (fun w => w.property.2)
    have hjrange : Set.range j = {w : e.source | w.val ∈ Metric.ball a r} := by
      ext w
      constructor
      · rintro ⟨v, rfl⟩
        exact v.property.1
      · intro hw
        refine ⟨⟨⟨w.val, ball_subset_closedBall hw⟩, hw, w.property⟩, ?_⟩
        rfl
    have hjopen : _root_.Topology.IsOpenEmbedding j := ⟨hj, by
      rw [hjrange]
      exact isOpen_ball.preimage continuous_subtype_val⟩
    refine ⟨V, hV.mem_nhds ⟨hzball, hze⟩, ?_⟩
    exact e.isOpenEmbedding_restrict.comp hjopen
  have hcover : IsCoveringMapOn f Sδ := IsCoveringMapOn.of_isLocalHomeomorphOn hf hlocal
  have hzeroSet : {x ∈ Metric.closedBall a r | F x = 0} = {a} := by
    ext x
    constructor
    · intro hx
      exact (hSr.zero_iff x hx.1).mp hx.2
    · intro hx
      rw [mem_singleton_iff] at hx
      subst x
      exact ⟨mem_closedBall_self hr.le, hSr.zero⟩
  have hfiniteZero : {x ∈ Metric.closedBall a r | F x = 0}.Finite := by
    rw [hzeroSet]
    exact Set.finite_singleton a
  have hball : euclideanBallDegree hr
      (⟨fun z => F z.val, hFc.domRestrict⟩ : C(Metric.closedBall a r, EuclideanSpace ℝ (Fin 2)))
      (fun z hz => hboundary z.val hz) = (n : ℤ) := by
    rw [euclideanBallDegree_eq_finsum_localDegrees hr hFc hfiniteZero hboundary]
    have ha : a ∈ {x ∈ Metric.closedBall a r | F x = 0} :=
      ⟨mem_closedBall_self hr.le, hSr.zero⟩
    rw [finsum_eq_single _ (⟨a, ha⟩ : {x ∈ Metric.closedBall a r | F x = 0})]
    · exact hdeg
    · intro x hx
      exfalso
      apply hx
      apply Subtype.ext
      exact (hSr.zero_iff x.val x.property.1).mp x.property.2
  let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball a R \ {a}
  let dF : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => LinearMap.det (fderiv ℝ F z).toLinearMap
  have hdet (z : EuclideanSpace ℝ (Fin 2)) (hz : z ∈ D) : dF z ≠ 0 := by
    obtain ⟨A, hA⟩ := hreg z hz.1 hz.2
    dsimp only [dF]
    rw [← hA]
    exact A.toLinearEquiv.isUnit_det'.ne_zero
  have hdetcont : ContinuousOn dF (Metric.ball a R) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hF.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have hsigncont : ContinuousOn (fun z => SignType.sign (dF z)) D := by
    intro z hz
    exact ((continuousAt_sign_of_ne_zero (hdet z hz)).comp
      (hdetcont.continuousAt (isOpen_ball.mem_nhds hz.1))).continuousWithinAt
  have hdim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Complex.orthonormalBasisOneI.repr.rank_eq]
    rw [Complex.rank_real_complex]
    norm_num
  have hconn : IsPathConnected D := Metric.isPathConnected_ball_sdiff_singleton hdim a hR
  obtain ⟨b, hb⟩ := hconn.isConnected.nonempty
  have hsign (z : EuclideanSpace ℝ (Fin 2)) (hz : z ∈ D) : SignType.sign (dF z) = SignType.sign (dF b) :=
    hconn.isConnected.isPreconnected.constant hsigncont hz hb
  have hcard : ∀ y ∈ Sδ, (f ⁻¹' {y}).encard = n := by
    intro y hy
    have hfinite : (f ⁻¹' {y}).Finite :=
      (isClosed_singleton.preimage hf).isCompact.finite
        ⟨(hcover y hy).discreteTopology_fiber⟩
    let : Fintype (f ⁻¹' {y}) := hfinite.fintype
    let K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z => F z - y
    have hKc : ContinuousOn K (Metric.closedBall a r) := hFc.sub continuousOn_const
    have hbK : ∀ z ∈ Metric.sphere a r, K z ≠ 0 := by
      intro z hz hzeroK
      have hg : F z = y := sub_eq_zero.mp hzeroK
      have hgy : ‖F z‖ = ‖y‖ := by rw [hg]
      have hynorm : ‖y‖ < δ := by simpa only [Sδ, mem_ball, dist_zero_right] using hy.1
      linarith [hδle z hz]
    let Z : Set (EuclideanSpace ℝ (Fin 2)) := {x | x ∈ Metric.closedBall a r ∧ K x = 0}
    let rootEquiv : (f ⁻¹' {y}) ≃ Z :=
      { toFun := fun x => ⟨x.val.val, x.val.property, by
          change F x.val.val - y = 0
          exact sub_eq_zero.mpr x.property⟩
        invFun := fun x => ⟨⟨x.val, x.property.1⟩, by
          change F x.val = y
          exact sub_eq_zero.mp x.property.2⟩
        left_inv := fun x => by
          apply Subtype.ext
          rfl
        right_inv := fun x => by
          apply Subtype.ext
          rfl }
    let : Finite Z := Finite.of_equiv (f ⁻¹' {y}) rootEquiv
    have hZfinite : Z.Finite := Set.finite_coe_iff.mp inferInstance
    let : Fintype Z := Fintype.ofFinite Z
    have hKdiff (x : Z) : DifferentiableAt ℝ K x.val := by
      have hxR : x.val ∈ Metric.ball a R := closedBall_subset_ball hrR x.property.1
      exact (hF.contDiffAt (isOpen_ball.mem_nhds hxR)).differentiableAt (by norm_num) |>.sub_const y
    have hKdet (x : Z) : LinearMap.det (fderiv ℝ K x.val).toLinearMap ≠ 0 := by
      have hxR : x.val ∈ Metric.ball a R := closedBall_subset_ball hrR x.property.1
      have hxF0 : F x.val ≠ 0 := by
        intro h0
        have hy0 : y = 0 := by
          have : K x.val = 0 := x.property.2
          change F x.val - y = 0 at this
          exact (sub_eq_zero.mp this).symm.trans h0
        exact hy.2 (by simp only [hy0, mem_singleton_iff])
      have hxa : x.val ≠ a := by
        intro hxa
        exact hxF0 (by rw [hxa]; exact hSr.zero)
      have hdetF : LinearMap.det (fderiv ℝ F x.val).toLinearMap ≠ 0 := by
        obtain ⟨A, hA⟩ := hreg x.val hxR hxa
        rw [← hA]
        exact A.toLinearEquiv.isUnit_det'.ne_zero
      have hKderiv : fderiv ℝ K x.val = fderiv ℝ F x.val := by
        simp only [K, fderiv_sub_const]
      rw [hKderiv]
      exact hdetF
    have hxD (x : Z) : x.val ∈ D := by
      have hxR : x.val ∈ Metric.ball a R := closedBall_subset_ball hrR x.property.1
      refine ⟨hxR, ?_⟩
      intro hxa
      have hxF0 : F x.val = 0 := by rw [hxa]; exact hSr.zero
      have hy0 : y = 0 := by
        have : K x.val = 0 := x.property.2
        change F x.val - y = 0 at this
        exact (sub_eq_zero.mp this).symm.trans hxF0
      exact hy.2 (by simp only [hy0, mem_singleton_iff])
    have hlocal (x : Z) :
        euclideanLocalDegree K x.val
          (isolatedZero_of_finite_closedBall_zeroSet hKc hZfinite hbK
            x.property.1 x.property.2) = (SignType.sign (dF b) : ℤ) := by
      rw [euclideanLocalDegree_eq_sign_det_fderiv _ (hKdiff x) (hKdet x)]
      have hKderiv : fderiv ℝ K x.val = fderiv ℝ F x.val := by
        simp only [K, fderiv_sub_const]
      rw [hKderiv]
      simpa only [dF] using congrArg (fun s : SignType => (s : ℤ)) (hsign x.val (hxD x))
    have hsumK : euclideanBallDegree hr
        (⟨fun z => K z.val, hKc.domRestrict⟩ : C(Metric.closedBall a r, EuclideanSpace ℝ (Fin 2)))
        (fun z hz => hbK z.val hz) =
        ∑ᶠ x : Z, euclideanLocalDegree K x.val
          (isolatedZero_of_finite_closedBall_zeroSet hKc hZfinite hbK
            x.property.1 x.property.2) :=
      euclideanBallDegree_eq_finsum_localDegrees hr hKc hZfinite hbK
    have hdegreeK : euclideanBallDegree hr
        (⟨fun z => K z.val, hKc.domRestrict⟩ : C(Metric.closedBall a r, EuclideanSpace ℝ (Fin 2)))
        (fun z hz => hbK z.val hz) = (n : ℤ) := by
      have hFpath : Continuous fun q : I × Metric.sphere a r => F q.2.val :=
        hFc.comp_continuous (continuous_subtype_val.comp continuous_snd)
          (fun q => sphere_subset_closedBall q.2.property)
      have hspath : Continuous fun q : I × Metric.sphere a r => (q.1 : ℝ) • y := by fun_prop
      let H : C(I × Metric.sphere a r, EuclideanSpace ℝ (Fin 2)) :=
        ⟨fun q => F q.2.val - (q.1 : ℝ) • y, hFpath.sub hspath⟩
      have hH : ∀ q, H q ≠ 0 := by
        intro q hq
        have hgn := hδle q.2.val q.2.property
        have hynorm : ‖y‖ < δ := by
          simpa only [Sδ, mem_ball, dist_zero_right] using hy.1
        have ht : ‖(q.1 : ℝ) • y‖ ≤ ‖y‖ := by
          rw [norm_smul, Real.norm_of_nonneg (unitInterval.nonneg (q.1))]
          exact mul_le_of_le_one_left (norm_nonneg y) (unitInterval.le_one q.1)
        have hle : ‖F q.2.val‖ ≤ ‖(q.1 : ℝ) • y‖ := by
          calc
            ‖F q.2.val‖ = ‖H q + (q.1 : ℝ) • y‖ := by
              simp only [H, ContinuousMap.coe_mk, sub_add_cancel]
            _ ≤ ‖H q‖ + ‖(q.1 : ℝ) • y‖ := norm_add_le _ _
            _ = ‖(q.1 : ℝ) • y‖ := by rw [hq, norm_zero, zero_add]
        linarith
      have hdegF : euclideanBallDegree hr
          (⟨fun z => F z.val, hFc.domRestrict⟩ : C(Metric.closedBall a r, EuclideanSpace ℝ (Fin 2)))
          (fun z hz => hboundary z.val hz) = euclideanBallDegree hr
          (⟨fun z => K z.val, hKc.domRestrict⟩ : C(Metric.closedBall a r, EuclideanSpace ℝ (Fin 2)))
          (fun z hz => hbK z.val hz) := by
        apply euclideanBallDegree_eq_of_boundaryHomotopy hr (fun z hz => hboundary z.val hz)
          (fun z hz => hbK z.val hz) H hH
        · intro x
          change F x.val - (0 : ℝ) • y = F x.val
          simp
        · intro x
          change F x.val - (1 : ℝ) • y = F x.val - y
          simp
      rw [← hdegF]
      exact hball
    have hsum : (n : ℤ) = (Fintype.card Z : ℤ) * (SignType.sign (dF b) : ℤ) := by
      calc
        (n : ℤ) = euclideanBallDegree hr
            (⟨fun z => K z.val, hKc.domRestrict⟩ : C(Metric.closedBall a r, EuclideanSpace ℝ (Fin 2)))
            (fun z hz => hbK z.val hz) := hdegreeK.symm
        _ = ∑ᶠ x : Z, euclideanLocalDegree K x.val
            (isolatedZero_of_finite_closedBall_zeroSet hKc hZfinite hbK
              x.property.1 x.property.2) := hsumK
        _ = ∑ x : Z, (SignType.sign (dF b) : ℤ) := by
          rw [finsum_eq_sum_of_fintype]
          exact Finset.sum_congr rfl (fun x _ => hlocal x)
        _ = (Fintype.card Z : ℤ) * (SignType.sign (dF b) : ℤ) := by simp
    have hcardZ : Fintype.card Z = n := by
      rcases (hdet b hb).lt_or_gt with hneg | hpos
      · rw [sign_neg hneg] at hsum
        norm_num at hsum
        have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
        have hcZ : (0 : ℤ) ≤ Fintype.card Z := by positivity
        omega
      · rw [sign_pos hpos] at hsum
        norm_num at hsum
        rw [Set.fintypeCard_eq_ncard]
        exact_mod_cast hsum.symm
    change ENat.card (f ⁻¹' {y}) = (n : ℕ∞)
    rw [ENat.card_congr rootEquiv, ENat.card_eq_coe_fintype_card, hcardZ]
  exact ⟨r, δ, hr, hrR, hδ, hcover, hcard⟩

end DifferentialGeometry.Topology

namespace DifferentialGeometry.LocalDegree

abbrev complexPlaneCoordinates : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

theorem isolatedZero_complexPlaneCoordinates {F : ℂ → ℂ} {a : ℂ}
    (h : isolatedZero (fun z => F z - F a) a) :
    isolatedZero (fun x : EuclideanSpace ℝ (Fin 2) =>
      complexPlaneCoordinates (F (complexPlaneCoordinates.symm x) - F a))
      (complexPlaneCoordinates a) := by
  have hdist (x : EuclideanSpace ℝ (Fin 2)) :
      dist (complexPlaneCoordinates.symm x) a = dist x (complexPlaneCoordinates a) := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : complexPlaneCoordinates.symm x - a =
        complexPlaneCoordinates.symm (x - complexPlaneCoordinates a) := by
      rw [map_sub, LinearIsometryEquiv.symm_apply_apply]
    rw [hsub, LinearIsometryEquiv.norm_map]
  obtain ⟨S, hS⟩ := h
  refine ⟨S, hS.pos, ?_, ?_⟩
  · exact complexPlaneCoordinates.continuous.comp_continuousOn
      (hS.continuousOn.comp complexPlaneCoordinates.symm.continuous.continuousOn (by
        intro x hx
        rw [mem_closedBall] at hx ⊢
        simpa only [hdist] using hx))
  · intro x hx
    have hx' : complexPlaneCoordinates.symm x ∈ Metric.closedBall a S := by
      rw [mem_closedBall] at hx ⊢
      simpa only [hdist] using hx
    constructor
    · intro hx0
      have h0 : F (complexPlaneCoordinates.symm x) - F a = 0 := by
        simpa only [complexPlaneCoordinates, LinearIsometryEquiv.map_eq_zero_iff] using hx0
      have hxa : complexPlaneCoordinates.symm x = a := (hS.zero_iff _ hx').mp h0
      calc
        x = complexPlaneCoordinates (complexPlaneCoordinates.symm x) :=
          (complexPlaneCoordinates.apply_symm_apply x).symm
        _ = complexPlaneCoordinates a := by rw [hxa]
    · intro hx0
      subst x
      simp only [complexPlaneCoordinates, LinearIsometryEquiv.symm_apply_apply,
        sub_self, map_zero]

def complexLocalDegree (F : ℂ → ℂ) (a : ℂ)
    (h : isolatedZero (fun z => F z - F a) a) : ℤ :=
  euclideanLocalDegree (fun x : EuclideanSpace ℝ (Fin 2) =>
    complexPlaneCoordinates (F (complexPlaneCoordinates.symm x) - F a))
    (complexPlaneCoordinates a) (isolatedZero_complexPlaneCoordinates h)

end DifferentialGeometry.LocalDegree

namespace DifferentialGeometry.Topology

open DifferentialGeometry.LocalDegree

theorem isCoveringMapOn_punctured_ball_of_localDegree
    {F : ℂ → ℂ} {a : ℂ} {n : ℕ} {R : ℝ}
    (hn : 0 < n) (hR : 0 < R)
    (hF : ContDiffOn ℝ 1 F (Metric.ball a R))
    (hreg : ∀ z ∈ Metric.ball a R, z ≠ a →
      (fderiv ℝ F z).IsInvertible)
    (hzero : isolatedZero (fun z => F z - F a) a)
    (hdeg : complexLocalDegree F a hzero = (n : ℤ)) :
    ∃ r δ : ℝ, 0 < r ∧ r < R ∧ 0 < δ ∧
      IsCoveringMapOn (fun z : Metric.closedBall a r => F z)
        (Metric.ball (F a) δ \ {F a}) ∧
      ∀ y ∈ Metric.ball (F a) δ \ {F a},
        ((fun z : Metric.closedBall a r => F z) ⁻¹' {y}).encard = n := by
  classical
  let e := complexPlaneCoordinates
  let a0 := e a
  let H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x => e (F (e.symm x) - F a)
  have hHdist (x : EuclideanSpace ℝ (Fin 2)) : dist (e.symm x) a = dist x a0 := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : e.symm x - a = e.symm (x - a0) := by
      rw [map_sub, LinearIsometryEquiv.symm_apply_apply]
    rw [hsub, LinearIsometryEquiv.norm_map]
  have hHmap : MapsTo (fun x : EuclideanSpace ℝ (Fin 2) => e.symm x)
      (Metric.ball a0 R) (Metric.ball a R) := by
    intro x hx
    rw [mem_ball] at hx ⊢
    simpa only [hHdist] using hx
  have hHcd : ContDiffOn ℝ 1 H (Metric.ball a0 R) := by
    have hGcd : ContDiffOn ℝ 1 (fun z : ℂ => F z - F a) (Metric.ball a R) :=
      hF.sub contDiffOn_const
    have hcomp := hGcd.comp (by fun_prop : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) => e.symm x)).contDiffOn hHmap
    exact (by fun_prop : ContDiff ℝ 1 e).comp_contDiffOn hcomp
  have hHzero : isolatedZero H a0 := isolatedZero_complexPlaneCoordinates hzero
  have hHdeg : euclideanLocalDegree H a0 hHzero = (n : ℤ) := hdeg
  have hHreg : ∀ x ∈ Metric.ball a0 R, x ≠ a0 →
      (fderiv ℝ H x).IsInvertible := by
    intro x hx hxne
    have hxR : e.symm x ∈ Metric.ball a R := hHmap hx
    have hxne' : e.symm x ≠ a := by
      intro h
      apply hxne
      calc
        x = e (e.symm x) := (e.apply_symm_apply x).symm
        _ = e a := by rw [h]
        _ = a0 := rfl
    obtain ⟨A, hA⟩ := hreg (e.symm x) hxR hxne'
    have hFd : HasFDerivAt (fun z : ℂ => F z - F a) (A : ℂ →L[ℝ] ℂ) (e.symm x) := by
      rw [hA]
      exact (hF.contDiffAt (isOpen_ball.mem_nhds hxR)).differentiableAt (by norm_num) |>.hasFDerivAt.sub_const (F a)
    have hHd : HasFDerivAt H
        (e.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((A : ℂ →L[ℝ] ℂ).comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)) x := by
      exact e.toContinuousLinearEquiv.hasFDerivAt.comp x
        (hFd.comp x e.symm.toContinuousLinearEquiv.hasFDerivAt)
    rw [hHd.fderiv]
    have hAinv : (A : ℂ →L[ℝ] ℂ).IsInvertible := by
      rw [hA]
      exact hreg (e.symm x) hxR hxne'
    have heInv : (e.toContinuousLinearEquiv.toContinuousLinearMap :
        ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).IsInvertible :=
      ⟨e.toContinuousLinearEquiv, rfl⟩
    have hesymmInv : (e.symm.toContinuousLinearEquiv.toContinuousLinearMap :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).IsInvertible :=
      ⟨e.toContinuousLinearEquiv.symm, rfl⟩
    simpa only [ContinuousLinearMap.comp_assoc] using (heInv.comp hAinv).comp hesymmInv
  obtain ⟨r, δ, hr, hrR, hδ, hcoverH, hcardH⟩ :=
    isCoveringMapOn_punctured_ball_of_localDegree_coordinates hn hR hHcd hHreg hHzero hHdeg
  let Sδ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 δ \ {0}
  let SδC : Set ℂ := Metric.ball 0 δ \ {0}
  let S' : Set ℂ := Metric.ball (F a) δ \ {F a}
  have hpre : e.toHomeomorph ⁻¹' Sδ = SδC := by
    ext x
    change e x ∈ Sδ ↔ x ∈ SδC
    simp only [Sδ, SδC, Set.mem_sdiff, mem_ball, mem_singleton_iff, dist_zero_right,
      LinearIsometryEquiv.norm_map, LinearIsometryEquiv.map_eq_zero_iff]
  let eBall : Metric.closedBall a r ≃ₜ Metric.closedBall a0 r :=
    e.toHomeomorph.subtype (fun z => by
      rw [mem_closedBall, mem_closedBall]
      have hd := hHdist (e z)
      simp only [LinearIsometryEquiv.symm_apply_apply] at hd
      change dist z a ≤ r ↔ dist (e z) a0 ≤ r
      rw [hd])
  have hGcover : IsCoveringMapOn (fun z : Metric.closedBall a r => F z - F a) SδC := by
    have h1 := hcoverH.homeomorph_comp e.symm.toHomeomorph
    change IsCoveringMapOn (fun z : Metric.closedBall a0 r => e.symm (H z))
      (e.toHomeomorph ⁻¹' Sδ) at h1
    rw [hpre] at h1
    have h2 := h1.comp_homeomorph eBall
    simp only [H] at h2
    change IsCoveringMapOn (fun z : Metric.closedBall a r =>
      e.symm (e (F (e.symm (eBall z).val) - F a))) SδC at h2
    have hfun : (fun z : Metric.closedBall a r =>
        e.symm (e (F (e.symm (eBall z).val) - F a))) =
        fun z : Metric.closedBall a r => F z.val - F a := by
      funext z
      change e.symm (e (F (e.symm (e z.val)) - F a)) = F z.val - F a
      rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
    rwa [hfun] at h2
  have hFcover : IsCoveringMapOn (fun z : Metric.closedBall a r => F z) S' := by
    have h := hGcover.homeomorph_comp (Homeomorph.addRight (F a))
    have hset : (Homeomorph.addRight (F a)).symm ⁻¹' SδC = S' := by
      ext z
      have hdist : dist (z + -F a) 0 = dist z (F a) := by
        rw [dist_eq_norm, dist_eq_norm, sub_zero]
        congr 1
      simp only [SδC, S', mem_preimage, Set.mem_sdiff, mem_ball, mem_singleton_iff,
        Homeomorph.coe_addRight, Homeomorph.addRight_symm]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨by simpa only [hdist] using h1, ?_⟩
        intro hz
        exact h2 (by rw [hz, add_neg_cancel])
      · rintro ⟨h1, h2⟩
        refine ⟨by simpa only [hdist] using h1, ?_⟩
        intro hz
        apply h2
        have hz' : z - F a = 0 := by simpa only [sub_eq_add_neg] using hz
        exact sub_eq_zero.mp hz' 
    rw [hset] at h
    convert h using 1
    ext z
    change F z.val = F z.val - F a + F a
    abel
  refine ⟨r, δ, hr, hrR, hδ, hFcover, ?_⟩
  intro y hy
  have hy0 : e (y - F a) ∈ Sδ := by
    refine ⟨?_, ?_⟩
    · simpa only [Sδ, mem_ball, dist_zero_right, e, complexPlaneCoordinates,
        LinearIsometryEquiv.norm_map, dist_eq_norm, sub_zero] using hy.1
    · intro h0
      rw [mem_singleton_iff] at h0
      have h0' : y - F a = 0 := e.injective (by simpa only [map_zero] using h0)
      exact hy.2 (sub_eq_zero.mp h0')
  have hcard0 := hcardH (e (y - F a)) hy0
  let fiberEquiv : ((fun z : Metric.closedBall a r => F z) ⁻¹' {y}) ≃
      ((fun x : Metric.closedBall a0 r => H x) ⁻¹' {e (y - F a)}) :=
    { toFun := fun z => ⟨⟨e z.val, by
          have hzball := z.val.property
          rw [mem_closedBall] at hzball ⊢
          have hd := hHdist (e z.val)
          simp only [LinearIsometryEquiv.symm_apply_apply] at hd
          rw [← hd]
          exact hzball⟩, by
          have hzF : F z.val = y := by
            simpa only [mem_preimage, mem_singleton_iff] using z.property
          change H (e z.val) = e (y - F a)
          simp only [H, LinearIsometryEquiv.symm_apply_apply]
          rw [hzF]⟩
      invFun := fun x => ⟨⟨e.symm x.val, by
          have hxball := x.val.property
          rw [mem_closedBall] at hxball ⊢
          have hd := hHdist x.val
          rw [hd]
          exact hxball⟩, by
          have hxH : H x.val = e (y - F a) := by
            simpa only [mem_preimage, mem_singleton_iff] using x.property
          change F (e.symm x.val) = y
          have hx' : e (F (e.symm x.val) - F a) = e (y - F a) := by
            simpa only [H, e] using hxH
          have hx'' : F (e.symm x.val) - F a = y - F a := e.injective hx'
          exact sub_left_inj.mp hx''⟩
      left_inv := fun z => by
        apply Subtype.ext
        apply Subtype.ext
        simp only [LinearIsometryEquiv.symm_apply_apply]
      right_inv := fun x => by
        apply Subtype.ext
        apply Subtype.ext
        simp only [LinearIsometryEquiv.apply_symm_apply] }
  change ENat.card ((fun z : Metric.closedBall a r => F z) ⁻¹' {y}) = (n : ℕ∞)
  rw [ENat.card_congr fiberEquiv]
  change ((fun x : Metric.closedBall a0 r => H x) ⁻¹' {e (y - F a)}).encard = (n : ℕ∞)
  exact hcard0

end DifferentialGeometry.Topology
