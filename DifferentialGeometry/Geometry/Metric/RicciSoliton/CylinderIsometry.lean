module

public import DifferentialGeometry.Geometry.Geodesic.Naturality.LocalIsometry.Rigidity
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
public import DifferentialGeometry.Geometry.Metric.Product.Isometry

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

abbrev RoundThreeCylinder :=
  Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real

private theorem roundThreeCylinderPotential_preserving_symm
    (Φ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        RoundThreeCylinder)
    (hpotential : ∀ x,
      roundThreeCylinderShrinkerPotential (Φ x) =
        roundThreeCylinderShrinkerPotential x)
    (x : RoundThreeCylinder) :
    roundThreeCylinderShrinkerPotential (Φ.symm x) =
      roundThreeCylinderShrinkerPotential x := by
  have h := hpotential (Φ.symm x)
  rw [Φ.apply_symm_apply] at h
  exact h.symm

private theorem roundThreeCylinderPotential_preserving_line_eq_zero
    (Φ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        RoundThreeCylinder)
    (hpotential : ∀ x,
      roundThreeCylinderShrinkerPotential (Φ x) =
        roundThreeCylinderShrinkerPotential x)
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) :
    (Φ (y, 0)).2 = 0 := by
  have hmem : Φ (y, 0) ∈ roundThreeCylinderCentralSlice := by
    rw [← roundThreeCylinderShrinkerPotential_eq_one_iff]
    rw [hpotential]
    exact (roundThreeCylinderShrinkerPotential_eq_one_iff (y, 0)).mpr rfl
  exact hmem

noncomputable def roundThreeCylinderCentralSliceDiffeomorph
    (Φ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        RoundThreeCylinder)
    (hpotential : ∀ x,
      roundThreeCylinderShrinkerPotential (Φ x) =
        roundThreeCylinderShrinkerPotential x) :
    Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1
      ≃ₘ⟮𝓡 2, 𝓡 2⟯
        Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 where
  toFun y := (Φ (y, 0)).1
  invFun y := (Φ.symm (y, 0)).1
  left_inv y := by
    have hline := roundThreeCylinderPotential_preserving_line_eq_zero
      Φ hpotential y
    have hpair : ((Φ (y, 0)).1, (0 : Real)) = Φ (y, 0) := by
      exact Prod.ext rfl hline.symm
    change (Φ.symm ((Φ (y, 0)).1, 0)).1 = y
    rw [hpair, Φ.symm_apply_apply]
  right_inv y := by
    have hline := roundThreeCylinderPotential_preserving_line_eq_zero
      Φ.symm (roundThreeCylinderPotential_preserving_symm Φ hpotential) y
    have hpair : ((Φ.symm (y, 0)).1, (0 : Real)) = Φ.symm (y, 0) := by
      exact Prod.ext rfl hline.symm
    change (Φ ((Φ.symm (y, 0)).1, 0)).1 = y
    rw [hpair, Φ.apply_symm_apply]
  contMDiff_toFun := by
    exact (contMDiff_fst.comp
      (Φ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)))
  contMDiff_invFun := by
    exact (contMDiff_fst.comp
      (Φ.symm.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)))

theorem roundThreeCylinderCentralSliceDiffeomorph_apply
    (Φ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        RoundThreeCylinder)
    (hpotential : ∀ x,
      roundThreeCylinderShrinkerPotential (Φ x) =
        roundThreeCylinderShrinkerPotential x)
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) :
    Φ (y, 0) =
      (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential y, 0) := by
  apply Prod.ext
  · rfl
  · exact roundThreeCylinderPotential_preserving_line_eq_zero Φ hpotential y

def roundThreeCylinderHorizontal
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (v : TangentSpace (𝓡 2) y) :
    TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) (y, s) :=
  show TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) (y, s) from
    (v, (0 : TangentSpace 𝓘(Real, Real) s))

@[simp] private theorem roundThreeCylinderHorizontal_fst
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (v : TangentSpace (𝓡 2) y) :
    (ContinuousLinearMap.fst Real
      (TangentSpace (𝓡 2) y) (TangentSpace 𝓘(Real, Real) s))
        (roundThreeCylinderHorizontal y s v) = v := by
  rfl

@[simp] private theorem roundThreeCylinderHorizontal_snd
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (v : TangentSpace (𝓡 2) y) :
    (ContinuousLinearMap.snd Real
      (TangentSpace (𝓡 2) y) (TangentSpace 𝓘(Real, Real) s))
        (roundThreeCylinderHorizontal y s v) = 0 := by
  rfl

private theorem mfderiv_fst_roundThreeCylinderHorizontal
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (v : TangentSpace (𝓡 2) y) :
    mfderiv ((𝓡 2).prod 𝓘(Real, Real)) (𝓡 2) Prod.fst (y, s)
        (roundThreeCylinderHorizontal y s v) =
      v := by
  rw [mfderiv_fst]
  exact roundThreeCylinderHorizontal_fst y s v

private theorem mfderiv_snd_roundThreeCylinderHorizontal
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (v : TangentSpace (𝓡 2) y) :
    mfderiv ((𝓡 2).prod 𝓘(Real, Real)) 𝓘(Real, Real) Prod.snd (y, s)
        (roundThreeCylinderHorizontal y s v) =
      0 := by
  rw [mfderiv_snd]
  exact roundThreeCylinderHorizontal_snd y s v

private theorem mfderiv_roundThreeCylinderCentralSliceInclusion
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1)
    (v : TangentSpace (𝓡 2) y) :
    mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(Real, Real))
        (fun z : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 =>
          (z, (0 : Real))) y v =
      roundThreeCylinderHorizontal y 0 v := by
  have hid : MDifferentiableAt (𝓡 2) (𝓡 2)
      (fun z : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 => z) y :=
    mdifferentiableAt_id
  have hc : MDifferentiableAt (𝓡 2) 𝓘(Real, Real)
      (fun _ : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 =>
        (0 : Real)) y :=
    mdifferentiableAt_const
  have hprod := mfderiv_prodMk (hf := hid) (hg := hc)
  rw [hprod]
  change
    (mfderiv (𝓡 2) (𝓡 2) id y v,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun _ => (0 : Real)) y v) =
        (v, (0 : TangentSpace 𝓘(Real, Real) (0 : Real)))
  rw [mfderiv_id, mfderiv_const]
  rfl

theorem mfderiv_roundThreeCylinderCentralSliceDiffeomorph_horizontal_apply
    (Φ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        RoundThreeCylinder)
    (hpotential : ∀ x,
      roundThreeCylinderShrinkerPotential (Φ x) =
        roundThreeCylinderShrinkerPotential x)
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1)
    (v : TangentSpace (𝓡 2) y) :
    mfderiv ((𝓡 2).prod 𝓘(Real, Real))
        ((𝓡 2).prod 𝓘(Real, Real)) Φ (y, 0)
          (roundThreeCylinderHorizontal y 0 v) =
      roundThreeCylinderHorizontal
        (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential y) 0
        (mfderiv (𝓡 2) (𝓡 2)
          (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential) y v) := by
  let ι : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 →
      RoundThreeCylinder := fun z => (z, 0)
  let φ := roundThreeCylinderCentralSliceDiffeomorph Φ hpotential
  have hι (z : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) :
      MDifferentiableAt (𝓡 2)
        ((𝓡 2).prod 𝓘(Real, Real)) ι z :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hφ : MDifferentiableAt (𝓡 2) (𝓡 2) φ y :=
    φ.contMDiff.mdifferentiableAt (by simp)
  have hΦ : MDifferentiableAt
      ((𝓡 2).prod 𝓘(Real, Real))
      ((𝓡 2).prod 𝓘(Real, Real)) Φ (ι y) :=
    Φ.contMDiff.mdifferentiableAt (by simp)
  have hcomp : (Φ : RoundThreeCylinder → RoundThreeCylinder) ∘ ι =
      ι ∘ (φ : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 →
        Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) := by
    funext z
    exact roundThreeCylinderCentralSliceDiffeomorph_apply Φ hpotential z
  have hleft := mfderiv_comp_apply y hΦ (hι y) v
  have hright := mfderiv_comp_apply y (hι (φ y)) hφ v
  rw [hcomp] at hleft
  rw [mfderiv_roundThreeCylinderCentralSliceInclusion] at hleft hright
  exact hleft.symm.trans hright

private theorem roundThreeCylinder_isometry_splitting
    (Φ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯
        RoundThreeCylinder)
    (hpotential : ∀ x,
      roundThreeCylinderShrinkerPotential (Φ x) =
        roundThreeCylinderShrinkerPotential x)
    (hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric Φ =
      roundThreeCylinderShrinkerMetric) :
    ∃ ψ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ,
      Φ = (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential).prodCongr ψ ∧
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric roundTwoSphereShrinkerMetric
        (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential) =
        roundTwoSphereShrinkerMetric ∧
      (ψ = Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞ ∨
        ψ = (ContinuousLinearEquiv.neg ℝ).toDiffeomorph) := by
  let : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩⟩
  let : PreconnectedSpace
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.preconnectedSpace
      (isPreconnected_sphere
        (Module.one_lt_rank_of_one_lt_finrank (by simp :
          1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
        (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hconv : StrictConvexOn ℝ Set.univ (fun s : ℝ => 1 + s ^ 2 / 4) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ hxy a b ha hb hab
    simp only [smul_eq_mul]
    change 1 + (a * x + b * y) ^ 2 / 4 <
      a * (1 + x ^ 2 / 4) + b * (1 + y ^ 2 / 4)
    have hs : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    nlinarith [mul_pos ha hb, hs]
  have hmin : ∀ s : ℝ, (fun t : ℝ => 1 + t ^ 2 / 4) 0 ≤
      (fun t : ℝ => 1 + t ^ 2 / 4) s := by
    intro s
    dsimp
    nlinarith [sq_nonneg s]
  have hmetric' : DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
      (roundTwoSphereShrinkerMetric.prod (euclideanMetric (E := ℝ))) Φ =
      roundTwoSphereShrinkerMetric.prod (euclideanMetric (E := ℝ)) := by
    simpa only [roundThreeCylinderShrinkerMetric] using hmetric
  have hfΦ : ∀ x : RoundThreeCylinder,
      (fun s : ℝ => 1 + s ^ 2 / 4) (Φ x).2 =
        (fun s : ℝ => 1 + s ^ 2 / 4) x.2 := by
    intro x
    simpa only [roundThreeCylinderShrinkerPotential_apply] using hpotential x
  obtain ⟨φ, ψ, hΦ, hφmetric, hψ⟩ :=
    DifferentialGeometry.Geometry.isometry_prod_real_eq_prodCongr_of_preserves_height
      roundTwoSphereShrinkerMetric hconv hmin Φ hmetric' hfΦ
  have hψ0 : ψ 0 = 0 := by
    rcases hψ with hψ | hψ <;> simp [hψ]
  have hφeq : φ = roundThreeCylinderCentralSliceDiffeomorph Φ hpotential := by
    apply Diffeomorph.ext
    intro y
    have hpoint : Φ (y, 0) = (φ y, 0) := by
      have h := congrArg
        (fun F : RoundThreeCylinder
          ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯
            RoundThreeCylinder => F (y, 0)) hΦ
      simpa only [Diffeomorph.coe_prodCongr, hψ0, Prod.map_apply] using h
    have := congrArg Prod.fst hpoint
    change φ y = (Φ (y, 0)).1
    exact this.symm
  refine ⟨ψ, ?_, ?_, hψ⟩
  · nth_rewrite 1 [hΦ]
    rw [hφeq]
  · simpa only [hφeq] using hφmetric

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
private theorem roundThreeCylinderShrinkerMetric_inner_horizontal_horizontal
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (v w : TangentSpace (𝓡 2) y) :
    roundThreeCylinderShrinkerMetric.inner (y, s)
        (roundThreeCylinderHorizontal y s v)
        (roundThreeCylinderHorizontal y s w) =
      roundTwoSphereShrinkerMetric.inner y v w := by
  rw [roundThreeCylinderShrinkerMetric,
    SmoothRiemannianMetric.prod_inner_mfderiv,
    mfderiv_fst_roundThreeCylinderHorizontal,
    mfderiv_fst_roundThreeCylinderHorizontal,
    mfderiv_snd_roundThreeCylinderHorizontal,
    mfderiv_snd_roundThreeCylinderHorizontal,
    DifferentialGeometry.euclideanMetric_inner]
  rw [inner_zero_left, add_zero]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
theorem roundThreeCylinderCentralSliceDiffeomorph_pullbackMetric
    (Φ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        RoundThreeCylinder)
    (hpotential : ∀ x,
      roundThreeCylinderShrinkerPotential (Φ x) =
        roundThreeCylinderShrinkerPotential x)
    (hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric Φ =
      roundThreeCylinderShrinkerMetric) :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric roundTwoSphereShrinkerMetric
        (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential) =
      roundTwoSphereShrinkerMetric := by
  obtain ⟨ψ, -, hφ, -⟩ := roundThreeCylinder_isometry_splitting Φ hpotential hmetric
  exact hφ

private def roundThreeCylinderVertical
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (a : TangentSpace 𝓘(Real, Real) s) :
    TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) (y, s) :=
  show TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) (y, s) from
    ((0 : TangentSpace (𝓡 2) y), a)

private theorem mfderiv_fst_roundThreeCylinderVertical
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (a : TangentSpace 𝓘(Real, Real) s) :
    mfderiv ((𝓡 2).prod 𝓘(Real, Real)) (𝓡 2) Prod.fst (y, s)
        (roundThreeCylinderVertical y s a) =
      0 := by
  rw [mfderiv_fst]
  rfl

private theorem mfderiv_snd_roundThreeCylinderVertical
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (a : TangentSpace 𝓘(Real, Real) s) :
    mfderiv ((𝓡 2).prod 𝓘(Real, Real)) 𝓘(Real, Real) Prod.snd (y, s)
        (roundThreeCylinderVertical y s a) =
      a := by
  rw [mfderiv_snd]
  rfl

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem roundThreeCylinderShrinkerMetric_inner_horizontal
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (z : TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) (y, s))
    (v : TangentSpace (𝓡 2) y) :
    roundThreeCylinderShrinkerMetric.inner (y, s) z
        (roundThreeCylinderHorizontal y s v) =
      roundTwoSphereShrinkerMetric.inner y
        (mfderiv ((𝓡 2).prod 𝓘(Real, Real)) (𝓡 2)
          Prod.fst (y, s) z) v := by
  rw [roundThreeCylinderShrinkerMetric,
    SmoothRiemannianMetric.prod_inner_mfderiv,
    mfderiv_fst_roundThreeCylinderHorizontal,
    mfderiv_snd_roundThreeCylinderHorizontal,
    DifferentialGeometry.euclideanMetric_inner,
    inner_zero_right, add_zero]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem roundThreeCylinderShrinkerMetric_inner_vertical_vertical
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (a b : TangentSpace 𝓘(Real, Real) s) :
    roundThreeCylinderShrinkerMetric.inner (y, s)
        (roundThreeCylinderVertical y s a)
        (roundThreeCylinderVertical y s b) =
      inner Real a b := by
  rw [roundThreeCylinderShrinkerMetric,
    SmoothRiemannianMetric.prod_inner_mfderiv,
    mfderiv_fst_roundThreeCylinderVertical,
    mfderiv_fst_roundThreeCylinderVertical,
    mfderiv_snd_roundThreeCylinderVertical,
    mfderiv_snd_roundThreeCylinderVertical,
    DifferentialGeometry.euclideanMetric_inner]
  simp only [map_zero, zero_add]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem roundThreeCylinderShrinkerMetric_inner_vertical_horizontal
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (a : TangentSpace 𝓘(Real, Real) s)
    (v : TangentSpace (𝓡 2) y) :
    roundThreeCylinderShrinkerMetric.inner (y, s)
        (roundThreeCylinderVertical y s a)
        (roundThreeCylinderHorizontal y s v) =
      0 := by
  rw [roundThreeCylinderShrinkerMetric_inner_horizontal,
    mfderiv_fst_roundThreeCylinderVertical]
  have hzero := map_zero (roundTwoSphereShrinkerMetric.inner y)
  exact congrArg (fun L => L v) hzero

private theorem mfderiv_roundThreeCylinderCentralSliceDiffeomorph_horizontal
    (Φ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        RoundThreeCylinder)
    (hpotential : ∀ x,
      roundThreeCylinderShrinkerPotential (Φ x) =
        roundThreeCylinderShrinkerPotential x)
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1)
    (v : TangentSpace (𝓡 2) y) :
    mfderiv ((𝓡 2).prod 𝓘(Real, Real))
        ((𝓡 2).prod 𝓘(Real, Real)) Φ (y, 0)
          (roundThreeCylinderHorizontal y 0 v) =
      roundThreeCylinderHorizontal
        (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential y) 0
        (mfderiv (𝓡 2) (𝓡 2)
          (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential) y v) := by
  exact mfderiv_roundThreeCylinderCentralSliceDiffeomorph_horizontal_apply
    Φ hpotential y v

private def roundThreeCylinderLineUnit :
    TangentSpace 𝓘(Real, Real) (0 : Real) :=
  show TangentSpace 𝓘(Real, Real) (0 : Real) from (1 : Real)

private theorem roundThreeCylinderTangent_decompose
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (z : TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) (y, s)) :
    z =
      roundThreeCylinderHorizontal y s
          (mfderiv ((𝓡 2).prod 𝓘(Real, Real)) (𝓡 2)
            Prod.fst (y, s) z) +
        roundThreeCylinderVertical y s
          (mfderiv ((𝓡 2).prod 𝓘(Real, Real)) 𝓘(Real, Real)
            Prod.snd (y, s) z) := by
  rw [mfderiv_fst, mfderiv_snd]
  apply Prod.ext
  · change z.1 = z.1 + 0
    rw [add_zero]
  · change z.2 = 0 + z.2
    rw [zero_add]

private theorem roundThreeCylinderVertical_eq_smul_lineUnit
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1)
    (a : TangentSpace 𝓘(Real, Real) (0 : Real)) :
    roundThreeCylinderVertical y 0 a =
      (show Real from a) •
        roundThreeCylinderVertical y 0 roundThreeCylinderLineUnit := by
  apply Prod.ext
  · change (0 : TangentSpace (𝓡 2) y) =
      (show Real from a) • (0 : TangentSpace (𝓡 2) y)
    rw [smul_zero]
  · change (show Real from a) = (show Real from a) * 1
    rw [mul_one]

private theorem mfderiv_prodCongr_roundThreeCylinderHorizontal
    (φ : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1
      ≃ₘ⟮𝓡 2, 𝓡 2⟯
        Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1)
    (ψ : Real ≃ₘ⟮𝓘(Real, Real), 𝓘(Real, Real)⟯ Real)
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (v : TangentSpace (𝓡 2) y) :
    mfderiv ((𝓡 2).prod 𝓘(Real, Real))
        ((𝓡 2).prod 𝓘(Real, Real)) (φ.prodCongr ψ) (y, s)
          (roundThreeCylinderHorizontal y s v) =
      roundThreeCylinderHorizontal (φ y) (ψ s)
        (mfderiv (𝓡 2) (𝓡 2) φ y v) := by
  have hφ : MDifferentiableAt (𝓡 2) (𝓡 2) φ y :=
    φ.contMDiff.mdifferentiableAt (by simp)
  have hψ : MDifferentiableAt 𝓘(Real, Real) 𝓘(Real, Real) ψ s :=
    ψ.contMDiff.mdifferentiableAt (by simp)
  rw [Diffeomorph.coe_prodCongr, mfderiv_prodMap hφ hψ]
  change
    (mfderiv (𝓡 2) (𝓡 2) φ y v,
      mfderiv 𝓘(Real, Real) 𝓘(Real, Real) ψ s 0) =
        (mfderiv (𝓡 2) (𝓡 2) φ y v,
          (0 : TangentSpace 𝓘(Real, Real) (ψ s)))
  rw [map_zero]

private theorem mfderiv_prodCongr_roundThreeCylinderVertical
    (φ : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1
      ≃ₘ⟮𝓡 2, 𝓡 2⟯
        Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1)
    (ψ : Real ≃ₘ⟮𝓘(Real, Real), 𝓘(Real, Real)⟯ Real)
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (a : TangentSpace 𝓘(Real, Real) s) :
    mfderiv ((𝓡 2).prod 𝓘(Real, Real))
        ((𝓡 2).prod 𝓘(Real, Real)) (φ.prodCongr ψ) (y, s)
          (roundThreeCylinderVertical y s a) =
      roundThreeCylinderVertical (φ y) (ψ s)
        (mfderiv 𝓘(Real, Real) 𝓘(Real, Real) ψ s a) := by
  have hφ : MDifferentiableAt (𝓡 2) (𝓡 2) φ y :=
    φ.contMDiff.mdifferentiableAt (by simp)
  have hψ : MDifferentiableAt 𝓘(Real, Real) 𝓘(Real, Real) ψ s :=
    ψ.contMDiff.mdifferentiableAt (by simp)
  rw [Diffeomorph.coe_prodCongr, mfderiv_prodMap hφ hψ]
  change
    (mfderiv (𝓡 2) (𝓡 2) φ y 0,
      mfderiv 𝓘(Real, Real) 𝓘(Real, Real) ψ s a) =
        ((0 : TangentSpace (𝓡 2) (φ y)),
          mfderiv 𝓘(Real, Real) 𝓘(Real, Real) ψ s a)
  rw [map_zero]

private theorem mfderiv_roundThreeCylinderDiffeomorph_vertical_of_unit
    (Φ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        RoundThreeCylinder)
    (hpotential : ∀ x,
      roundThreeCylinderShrinkerPotential (Φ x) =
        roundThreeCylinderShrinkerPotential x)
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1)
    (ε : Real)
    (hunit :
      mfderiv ((𝓡 2).prod 𝓘(Real, Real))
          ((𝓡 2).prod 𝓘(Real, Real)) Φ (y, 0)
            (roundThreeCylinderVertical y 0 roundThreeCylinderLineUnit) =
        roundThreeCylinderVertical
          (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential y) 0 ε)
    (a : TangentSpace 𝓘(Real, Real) (0 : Real)) :
    mfderiv ((𝓡 2).prod 𝓘(Real, Real))
        ((𝓡 2).prod 𝓘(Real, Real)) Φ (y, 0)
          (roundThreeCylinderVertical y 0 a) =
      roundThreeCylinderVertical
        (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential y) 0
        ((show Real from a) * ε) := by
  rw [roundThreeCylinderVertical_eq_smul_lineUnit]
  rw [map_smul, hunit]
  apply Prod.ext
  · change (show Real from a) •
        (0 : TangentSpace (𝓡 2)
          (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential y)) = 0
    rw [smul_zero]
  · rfl

private theorem mfderiv_realNegDiffeomorph_zero
    (a : TangentSpace 𝓘(Real, Real) (0 : Real)) :
    mfderiv 𝓘(Real, Real) 𝓘(Real, Real)
        (ContinuousLinearEquiv.neg Real).toDiffeomorph 0 a =
      show TangentSpace 𝓘(Real, Real) (0 : Real) from
        -(show Real from a) := by
  rw [mfderiv_eq_fderiv]
  change (fderiv Real (fun q : Real => -q) 0 (show Real from a)) =
    -(show Real from a)
  rw [show (fun q : Real => -q) = -(id : Real → Real) by rfl,
    fderiv_neg, fderiv_id]
  rfl

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem roundThreeCylinderDiffeomorph_eq_of_point_mfderiv
    (Φ Ψ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        RoundThreeCylinder)
    (hΦmetric :
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric Φ =
        roundThreeCylinderShrinkerMetric)
    (hΨmetric :
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric Ψ =
        roundThreeCylinderShrinkerMetric)
    (p : RoundThreeCylinder)
    (hpoint : Φ p = Ψ p)
    (hmfderiv :
      mfderiv ((𝓡 2).prod 𝓘(Real, Real))
          ((𝓡 2).prod 𝓘(Real, Real)) Φ p =
        mfderiv ((𝓡 2).prod 𝓘(Real, Real))
          ((𝓡 2).prod 𝓘(Real, Real)) Ψ p) :
    Φ = Ψ := by
  have hfinrank :
      1 < Module.finrank Real (EuclideanSpace Real (Fin 3)) := by
    simp
  let : PreconnectedSpace
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) :=
    Subtype.preconnectedSpace
      (isPreconnected_sphere
        (Module.one_lt_rank_of_one_lt_finrank hfinrank)
        (0 : EuclideanSpace Real (Fin 3)) 1)
  have hΦpres
      (x : RoundThreeCylinder)
      (v w : TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) x) :
      roundThreeCylinderShrinkerMetric.inner x v w =
        roundThreeCylinderShrinkerMetric.inner (Φ x)
          (mfderiv ((𝓡 2).prod 𝓘(Real, Real))
            ((𝓡 2).prod 𝓘(Real, Real)) Φ x v)
          (mfderiv ((𝓡 2).prod 𝓘(Real, Real))
            ((𝓡 2).prod 𝓘(Real, Real)) Φ x w) := by
    calc
      _ = (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
          roundThreeCylinderShrinkerMetric Φ).inner x v w := by
            rw [hΦmetric]
      _ = _ := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner _ _ _ _ _
  have hΨpres
      (x : RoundThreeCylinder)
      (v w : TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) x) :
      roundThreeCylinderShrinkerMetric.inner x v w =
        roundThreeCylinderShrinkerMetric.inner (Ψ x)
          (mfderiv ((𝓡 2).prod 𝓘(Real, Real))
            ((𝓡 2).prod 𝓘(Real, Real)) Ψ x v)
          (mfderiv ((𝓡 2).prod 𝓘(Real, Real))
            ((𝓡 2).prod 𝓘(Real, Real)) Ψ x w) := by
    calc
      _ = (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
          roundThreeCylinderShrinkerMetric Ψ).inner x v w := by
            rw [hΨmetric]
      _ = _ := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner _ _ _ _ _
  have hfun :
      (Φ : RoundThreeCylinder → RoundThreeCylinder) =
        (Ψ : RoundThreeCylinder → RoundThreeCylinder) :=
    Geodesic.Naturality.LocalIsometry.localIso_rigid
      roundThreeCylinderShrinkerMetric
      roundThreeCylinderShrinkerMetric
      Φ.isLocalDiffeomorph Ψ.isLocalDiffeomorph
      hΦpres hΨpres p hpoint hmfderiv
  apply Diffeomorph.ext
  exact congrFun hfun

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem mfderiv_roundThreeCylinderDiffeomorph_vertical_unit
    (Φ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        RoundThreeCylinder)
    (hpotential : ∀ x,
      roundThreeCylinderShrinkerPotential (Φ x) =
        roundThreeCylinderShrinkerPotential x)
    (hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric Φ =
      roundThreeCylinderShrinkerMetric)
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) :
    ∃ ε : Real, (ε = 1 ∨ ε = -1) ∧
      mfderiv ((𝓡 2).prod 𝓘(Real, Real))
          ((𝓡 2).prod 𝓘(Real, Real)) Φ (y, 0)
            (roundThreeCylinderVertical y 0 roundThreeCylinderLineUnit) =
        roundThreeCylinderVertical
          (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential y) 0 ε := by
  let φ := roundThreeCylinderCentralSliceDiffeomorph Φ hpotential
  let p : RoundThreeCylinder := (y, 0)
  let q : RoundThreeCylinder := (φ y, 0)
  let vin := roundThreeCylinderVertical y 0 roundThreeCylinderLineUnit
  let z : TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) q :=
    mfderiv ((𝓡 2).prod 𝓘(Real, Real))
      ((𝓡 2).prod 𝓘(Real, Real)) Φ p vin
  let a : TangentSpace (𝓡 2) (φ y) :=
    mfderiv ((𝓡 2).prod 𝓘(Real, Real)) (𝓡 2)
      Prod.fst q z
  let b : TangentSpace 𝓘(Real, Real) (0 : Real) :=
    mfderiv ((𝓡 2).prod 𝓘(Real, Real)) 𝓘(Real, Real)
      Prod.snd q z
  let L : TangentSpace (𝓡 2) y ≃L[Real] TangentSpace (𝓡 2) (φ y) :=
    φ.mfderivToContinuousLinearEquiv (by decide) y
  let u : TangentSpace (𝓡 2) y := L.symm a
  have hLu : mfderiv (𝓡 2) (𝓡 2) φ y u = a := by
    rw [← φ.mfderivToContinuousLinearEquiv_coe (by decide)]
    exact L.apply_symm_apply a
  have hhorizontal :
      mfderiv ((𝓡 2).prod 𝓘(Real, Real))
          ((𝓡 2).prod 𝓘(Real, Real)) Φ p
            (roundThreeCylinderHorizontal y 0 u) =
        roundThreeCylinderHorizontal (φ y) 0 a := by
    simpa only [p, φ, hLu] using
      mfderiv_roundThreeCylinderCentralSliceDiffeomorph_horizontal
        Φ hpotential y u
  have hbase : Φ p = q := by
    simpa only [p, q, φ] using
      roundThreeCylinderCentralSliceDiffeomorph_apply Φ hpotential y
  have hisometry
      (v w : TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) p) :
      roundThreeCylinderShrinkerMetric.inner p v w =
        roundThreeCylinderShrinkerMetric.inner (Φ p)
          (mfderiv ((𝓡 2).prod 𝓘(Real, Real))
            ((𝓡 2).prod 𝓘(Real, Real)) Φ p v)
          (mfderiv ((𝓡 2).prod 𝓘(Real, Real))
            ((𝓡 2).prod 𝓘(Real, Real)) Φ p w) := by
    calc
      _ = (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
          roundThreeCylinderShrinkerMetric Φ).inner p v w := by
            rw [hmetric]
      _ = _ := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner _ _ _ _ _
  have hcross := hisometry vin (roundThreeCylinderHorizontal y 0 u)
  dsimp only [vin] at hcross
  rw [hhorizontal, hbase, show p = (y, 0) from rfl,
    roundThreeCylinderShrinkerMetric_inner_vertical_horizontal] at hcross
  have haa : roundTwoSphereShrinkerMetric.inner (φ y) a a = 0 := by
    rw [roundThreeCylinderShrinkerMetric_inner_horizontal] at hcross
    exact hcross.symm
  have ha : a = 0 := by
    by_contra hne
    have hpos := roundTwoSphereShrinkerMetric.pos (φ y) a hne
    rw [haa] at hpos
    exact lt_irrefl 0 hpos
  have hz : z = roundThreeCylinderVertical (φ y) 0 b := by
    apply Prod.ext
    · change z.1 = 0
      dsimp only [a] at ha
      rw [mfderiv_fst] at ha
      exact ha
    · change z.2 = b
      dsimp only [b]
      rw [mfderiv_snd]
      rfl
  have hnorm := hisometry vin vin
  rw [show p = (y, 0) from rfl,
    roundThreeCylinderShrinkerMetric_inner_vertical_vertical,
    hbase] at hnorm
  dsimp only [roundThreeCylinderLineUnit] at hnorm
  change inner Real (1 : Real) 1 =
    roundThreeCylinderShrinkerMetric.inner q z z at hnorm
  rw [hz, show q = (φ y, 0) from rfl,
    roundThreeCylinderShrinkerMetric_inner_vertical_vertical] at hnorm
  let ε : Real := show Real from b
  have hnorm_real : (1 : Real) * 1 = ε * ε := by
    rw [← Real.inner_apply, ← Real.inner_apply]
    exact hnorm
  have hε : ε ^ 2 = 1 := by
    simpa only [pow_two, one_mul] using hnorm_real.symm
  have hε_sign : ε = 1 ∨ ε = -1 := sq_eq_one_iff.mp hε
  refine ⟨ε, hε_sign, ?_⟩
  have hz' := hbase.symm ▸ hz
  simpa only [p, q, φ, vin, z, ε] using hz'

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem roundThreeCylinderDiffeomorph_eq_prodCongr_refl_or_neg
    (Φ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        RoundThreeCylinder)
    (hpotential : ∀ x,
      roundThreeCylinderShrinkerPotential (Φ x) =
        roundThreeCylinderShrinkerPotential x)
    (hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric Φ =
      roundThreeCylinderShrinkerMetric) :
    Φ =
        (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential).prodCongr
          (Diffeomorph.refl 𝓘(Real, Real) Real ∞) ∨
      Φ =
        (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential).prodCongr
          (ContinuousLinearEquiv.neg Real).toDiffeomorph := by
  obtain ⟨ψ, hΦ, -, hψ⟩ := roundThreeCylinder_isometry_splitting Φ hpotential hmetric
  rcases hψ with hψ | hψ
  · left
    nth_rewrite 1 [hΦ]
    rw [hψ]
  · right
    nth_rewrite 1 [hΦ]
    rw [hψ]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem roundThreeCylinderSolitonAutomorphism_normal_form
    (Φ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        RoundThreeCylinder)
    (hpotential : ∀ x,
      roundThreeCylinderShrinkerPotential (Φ x) =
        roundThreeCylinderShrinkerPotential x)
    (hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric Φ =
      roundThreeCylinderShrinkerMetric) :
    ∃ φ : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1
        ≃ₘ⟮𝓡 2, 𝓡 2⟯
          Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1,
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric roundTwoSphereShrinkerMetric φ =
        roundTwoSphereShrinkerMetric ∧
        (Φ = φ.prodCongr
            (Diffeomorph.refl 𝓘(Real, Real) Real ∞) ∨
          Φ = φ.prodCongr (ContinuousLinearEquiv.neg Real).toDiffeomorph) := by
  let φ := roundThreeCylinderCentralSliceDiffeomorph Φ hpotential
  have hφmetric :
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric roundTwoSphereShrinkerMetric φ =
        roundTwoSphereShrinkerMetric := by
    simpa only [φ] using
      roundThreeCylinderCentralSliceDiffeomorph_pullbackMetric
        Φ hpotential hmetric
  obtain hΦ | hΦ := roundThreeCylinderDiffeomorph_eq_prodCongr_refl_or_neg
    Φ hpotential hmetric
  · exact ⟨φ, hφmetric, Or.inl hΦ⟩
  · exact ⟨φ, hφmetric, Or.inr hΦ⟩

end DifferentialGeometry.Geometry
