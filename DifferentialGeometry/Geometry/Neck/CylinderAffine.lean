module

public import DifferentialGeometry.Geometry.Neck.StaticCap
public import DifferentialGeometry.Geometry.Neck.SpatialNeck
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
public import DifferentialGeometry.Topology.Manifold.OpenSubtype

@[expose] public section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Neck.StaticCap
open DifferentialGeometry.Geometry.Metric.Product
open DifferentialGeometry.Geometry.Metric

def cylinderAxialAffine (u lam : ℝ) (hlam : lam ≠ 0) :
    SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, SpatialNeckCylinderModel⟯
      SpatialNeckCylinder where
  toEquiv :=
    { toFun := fun x => (x.1, u + lam * x.2)
      invFun := fun x => (x.1, lam⁻¹ * (x.2 - u))
      left_inv := by
        intro x
        apply Prod.ext
        · rfl
        · change lam⁻¹ * (u + lam * x.2 - u) = x.2
          rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hlam, one_mul]
      right_inv := by
        intro x
        apply Prod.ext
        · rfl
        · change u + lam * (lam⁻¹ * (x.2 - u)) = x.2
          rw [← mul_assoc, mul_inv_cancel₀ hlam, one_mul, add_sub_cancel] }
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_const.add (contMDiff_const.mul contMDiff_snd))
  contMDiff_invFun :=
    contMDiff_fst.prodMk (contMDiff_const.mul (contMDiff_snd.sub contMDiff_const))

@[simp] theorem cylinderAxialAffine_apply (u lam : ℝ) (hlam : lam ≠ 0) (x : SpatialNeckCylinder) :
    cylinderAxialAffine u lam hlam x = (x.1, u + lam * x.2) := rfl

theorem cylinderAxialAffine_mfderiv (u lam : ℝ) (hlam : lam ≠ 0) (x : SpatialNeckCylinder)
    (V : TangentSpace SpatialNeckCylinderModel x) :
    mfderiv SpatialNeckCylinderModel SpatialNeckCylinderModel (cylinderAxialAffine u lam hlam) x V =
      (V.1, lam * V.2) := by
  have hd : HasFDerivAt (fun z : ℝ => u + lam * z) (lam • ContinuousLinearMap.id ℝ ℝ) x.2 :=
    ((hasFDerivAt_id x.2).const_smul lam).const_add u
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun z : ℝ => u + lam * z) x.2 :=
    hd.differentiableAt.mdifferentiableAt
  have hfun : (cylinderAxialAffine u lam hlam : SpatialNeckCylinder → SpatialNeckCylinder) =
      Prod.map (id : SpatialNeckSphere → SpatialNeckSphere) (fun z : ℝ => u + lam * z) := rfl
  rw [hfun, mfderiv_prodMap mdifferentiableAt_id hm, mfderiv_id]
  change (V.1, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun z : ℝ => u + lam * z) x.2 V.2) = _
  rw [mfderiv_eq_fderiv, hd.fderiv]
  rfl

def cylinderAxialAffineInto (ε δ u lam : ℝ) (hlam : lam ≠ 0)
    (W : TopologicalSpace.Opens (neckBuffer δ))
    (hW : ∀ z : Neck.SpatialNeck.spatialNeckBuffer ε, ∃ h : cylinderAxialAffine u lam hlam z.val ∈ neckBuffer δ,
      (⟨cylinderAxialAffine u lam hlam z.val, h⟩ : neckBuffer δ) ∈ W) :
    Neck.SpatialNeck.spatialNeckBuffer ε → W :=
  fun z => ⟨⟨cylinderAxialAffine u lam hlam z.val, (hW z).1⟩, (hW z).2⟩

section AxialAffineInto

variable {ε δ u lam : ℝ} {hlam : lam ≠ 0} {W : TopologicalSpace.Opens (neckBuffer δ)}
  {hW : ∀ z : Neck.SpatialNeck.spatialNeckBuffer ε, ∃ h : cylinderAxialAffine u lam hlam z.val ∈ neckBuffer δ,
    (⟨cylinderAxialAffine u lam hlam z.val, h⟩ : neckBuffer δ) ∈ W}

theorem cylinderAxialAffineInto_val (z : Neck.SpatialNeck.spatialNeckBuffer ε) :
    ((cylinderAxialAffineInto ε δ u lam hlam W hW z : neckBuffer δ) : NeckCylinder) =
      cylinderAxialAffine u lam hlam z.val := rfl

theorem cylinderAxialAffineInto_isLocalDiffeomorph :
    IsLocalDiffeomorph SpatialNeckCylinderModel NeckCylinderModel ∞
      (cylinderAxialAffineInto ε δ u lam hlam W hW) := by
  intro z
  have h0 : IsLocalDiffeomorph SpatialNeckCylinderModel SpatialNeckCylinderModel ∞
      (fun x : Neck.SpatialNeck.spatialNeckBuffer ε => cylinderAxialAffine u lam hlam x) :=
    DifferentialGeometry.isLocalDiffeomorph_restrict_open (Neck.SpatialNeck.spatialNeckBuffer ε)
      ((cylinderAxialAffine u lam hlam).isLocalDiffeomorph.isLocalDiffeomorphOn _)
  have h1 : IsLocalDiffeomorphAt SpatialNeckCylinderModel NeckCylinderModel ∞
      (fun x : Neck.SpatialNeck.spatialNeckBuffer ε =>
        (⟨cylinderAxialAffine u lam hlam x.val, (hW x).1⟩ : neckBuffer δ)) z :=
    DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict (fun x => (hW x).1) (h0 z)
  exact DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict (fun x => (hW x).2) h1

theorem cylinderAxialAffineInto_mfderiv (z : Neck.SpatialNeck.spatialNeckBuffer ε)
    (a : TangentSpace SpatialNeckCylinderModel z) :
    mfderiv SpatialNeckCylinderModel NeckCylinderModel
        (cylinderAxialAffineInto ε δ u lam hlam W hW) z a =
      (a.1, lam * a.2) := by
  let F := cylinderAxialAffineInto ε δ u lam hlam W hW
  have hF : MDifferentiableAt SpatialNeckCylinderModel NeckCylinderModel F z :=
    (cylinderAxialAffineInto_isLocalDiffeomorph z).mdifferentiableAt (by decide)
  have hv1 : MDifferentiableAt NeckCylinderModel NeckCylinderModel
      (Subtype.val : W → neckBuffer δ) (F z) :=
    (contMDiff_subtype_val (I := NeckCylinderModel) (U := W) (n := ∞)).mdifferentiableAt
      (by decide)
  have hv2 : MDifferentiableAt NeckCylinderModel NeckCylinderModel
      (Subtype.val : neckBuffer δ → NeckCylinder) (F z).val :=
    (contMDiff_subtype_val (I := NeckCylinderModel) (U := neckBuffer δ) (n := ∞)).mdifferentiableAt
      (by decide)
  have hv0 : MDifferentiableAt SpatialNeckCylinderModel SpatialNeckCylinderModel
      (Subtype.val : Neck.SpatialNeck.spatialNeckBuffer ε → SpatialNeckCylinder) z :=
    (contMDiff_subtype_val (I := SpatialNeckCylinderModel) (U := Neck.SpatialNeck.spatialNeckBuffer ε)
      (n := ∞)).mdifferentiableAt (by decide)
  have hE : MDifferentiableAt SpatialNeckCylinderModel SpatialNeckCylinderModel
      (cylinderAxialAffine u lam hlam) z.val :=
    (cylinderAxialAffine u lam hlam).mdifferentiable (by decide) z.val
  have hcomp : (fun x => ((F x : neckBuffer δ) : NeckCylinder)) =
      (cylinderAxialAffine u lam hlam) ∘
        (Subtype.val : Neck.SpatialNeck.spatialNeckBuffer ε → SpatialNeckCylinder) :=
    rfl
  have h1 : mfderiv SpatialNeckCylinderModel NeckCylinderModel
      (fun x => ((F x : neckBuffer δ))) z a =
      mfderiv SpatialNeckCylinderModel NeckCylinderModel F z a := by
    have h := mfderiv_comp_apply (I := SpatialNeckCylinderModel) (I' := NeckCylinderModel)
      (I'' := NeckCylinderModel) z hv1 hF a
    rw [mfderiv_subtype_val_apply] at h
    exact h
  have h2 : mfderiv SpatialNeckCylinderModel NeckCylinderModel
      (fun x => ((F x : neckBuffer δ) : NeckCylinder)) z a =
      mfderiv SpatialNeckCylinderModel NeckCylinderModel (fun x => ((F x : neckBuffer δ))) z a := by
    have h := mfderiv_comp_apply (I := SpatialNeckCylinderModel) (I' := NeckCylinderModel)
      (I'' := NeckCylinderModel) z hv2 (hv1.comp z hF) a
    rw [mfderiv_subtype_val_apply] at h
    exact h
  have hL := h2.trans h1
  have hR : mfderiv SpatialNeckCylinderModel NeckCylinderModel
      (fun x => ((F x : neckBuffer δ) : NeckCylinder)) z a = (a.1, lam * a.2) := by
    rw [hcomp]
    have h3 := mfderiv_comp_apply (I := SpatialNeckCylinderModel)
      (I' := SpatialNeckCylinderModel) (I'' := SpatialNeckCylinderModel) z hE hv0 a
    rw [mfderiv_subtype_val_apply] at h3
    exact h3.trans (cylinderAxialAffine_mfderiv u lam hlam z.val a)
  rw [← hL, hR]

theorem localPull_affine_cylinderMetric (g : SmoothRiemannianMetric (𝓡 2) SpatialNeckSphere)
    {κ : ℝ} (hκ : 0 < κ) :
    localPullMetric (scaleMetric κ hκ
        (((cylinderMetric g).restrictOpen (neckBuffer δ)).restrictOpen W))
        (cylinderAxialAffineInto ε δ u lam hlam W hW) cylinderAxialAffineInto_isLocalDiffeomorph =
      ((scaleMetric κ hκ g).prod
        (scaleMetric (κ * lam ^ 2)
          (mul_pos hκ (lt_of_le_of_ne (sq_nonneg lam) (pow_ne_zero 2 hlam).symm))
          lineMetric)).restrictOpen (Neck.SpatialNeck.spatialNeckBuffer ε) := by
  have hline (t p q : ℝ) : lineMetric.inner t p q = p * q := by
    exact mul_comm q p
  apply SmoothRiemannianMetric.ext_inner
  intro z a b
  rw [localPullMetric_inner, scaleMetric_inner, cylinderAxialAffineInto_mfderiv,
    cylinderAxialAffineInto_mfderiv]
  change κ * (cylinderMetric g).inner (cylinderAxialAffine u lam hlam z.val) (a.1, lam * a.2)
      (b.1, lam * b.2) =
    ((scaleMetric κ hκ g).prod (scaleMetric (κ * lam ^ 2) _ lineMetric)).inner z.val a b
  have e1 := cylinderMetric_inner g (cylinderAxialAffine u lam hlam z.val)
    ((a.1, lam * a.2) : TangentSpace SpatialNeckCylinderModel (cylinderAxialAffine u lam hlam z.val))
    (b.1, lam * b.2)
  have e2 := SmoothRiemannianMetric.prod_inner (scaleMetric κ hκ g)
    (scaleMetric (κ * lam ^ 2)
      (mul_pos hκ (lt_of_le_of_ne (sq_nonneg lam) (pow_ne_zero 2 hlam).symm)) lineMetric)
    z.val a b
  refine (congrArg (fun r => κ * r) e1).trans (Eq.trans ?_ e2.symm)
  change κ * (g.inner z.val.1 a.1 b.1 + lam * a.2 * (lam * b.2)) =
    κ * g.inner z.val.1 a.1 b.1 + κ * lam ^ 2 * lineMetric.inner z.val.2 a.2 b.2
  rw [hline]
  ring

end AxialAffineInto

end DifferentialGeometry.Geometry
