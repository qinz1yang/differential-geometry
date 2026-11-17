module

public import DifferentialGeometry.Geometry.Neck.GeneralMetricComparison
public import DifferentialGeometry.Geometry.Neck.CylinderReference
public import DifferentialGeometry.Geometry.Neck.CylinderCoOrientation
public import DifferentialGeometry.Geometry.Metric.Convergence.MetricComparisonTower
public import DifferentialGeometry.Geometry.Metric.CylinderAxial
public import DifferentialGeometry.Geometry.Metric.Comparison.Naturality

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

section CylinderReparametrization

def cylinderAxialReflection : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞ where
  toPartialEquiv :=
    { toFun := fun y : Cylinder => (y.1, -y.2)
      invFun := fun y : Cylinder => (y.1, -y.2)
      source := Set.univ
      target := Set.univ
      map_source' := fun _ _ => trivial
      map_target' := fun _ _ => trivial
      left_inv' := fun _ _ => by simp
      right_inv' := fun _ _ => by simp }
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := (contMDiff_fst.prodMk (contMDiff_snd.neg)).contMDiffOn
  contMDiffOn_invFun := (contMDiff_fst.prodMk (contMDiff_snd.neg)).contMDiffOn

@[simp]
theorem cylinderAxialReflection_apply (y : Cylinder) :
    cylinderAxialReflection y = (y.1, -y.2) := rfl

theorem cylinderAxialReflection_symm_apply (y : Cylinder) :
    cylinderAxialReflection.symm y = (y.1, -y.2) := rfl

theorem cylinderAxialReflection_axial_fderiv (z : Cylinder) :
    fderiv ℝ (fun a : ℝ => (cylinderAxialReflection (z.1, a)).2) z.2 1 = -1 := by
  have h : (fun a : ℝ => (cylinderAxialReflection (z.1, a)).2) = fun a : ℝ => -a := by
    funext a
    rw [cylinderAxialReflection_apply]
  rw [h]
  simp

theorem cylinderAxialReflection_trans_ne
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
    {Φ : PartialDiffeomorph CylinderModel J Cylinder M ∞}
    {q : Sphere 2} (hpos : (q, (1 : ℝ)) ∈ Φ.source) (hneg : (q, (-1 : ℝ)) ∈ Φ.source) :
    cylinderAxialReflection.trans Φ ≠ Φ := by
  intro h
  have hpt : (cylinderAxialReflection.trans Φ) (q, (1 : ℝ)) = Φ (q, (1 : ℝ)) := by rw [h]
  change Φ (cylinderAxialReflection (q, (1 : ℝ))) = Φ (q, (1 : ℝ)) at hpt
  rw [cylinderAxialReflection_apply] at hpt
  have hinj : (q, (-1 : ℝ)) = (q, (1 : ℝ)) := by
    have h2 : Φ.invFun (Φ (q, (-1 : ℝ))) = Φ.invFun (Φ (q, (1 : ℝ))) := by rw [hpt]
    rwa [Φ.left_inv' hneg, Φ.left_inv' hpos] at h2
  have : (-1 : ℝ) = 1 := congrArg Prod.snd hinj
  norm_num at this

def cylinderAxialReflectionTangent (y : Cylinder) (v : TangentSpace CylinderModel y) :
    TangentSpace CylinderModel (cylinderAxialReflection y) :=
  (v.1, -v.2)

theorem CylinderReference.inner_axialReflection (h : CylinderReference) {s : ℝ} (hs : s ≤ 0)
    (y : Cylinder) (v w : TangentSpace CylinderModel y) :
    (h.metric s).inner (cylinderAxialReflection y)
        (cylinderAxialReflectionTangent y v) (cylinderAxialReflectionTangent y w) =
      (h.metric s).inner y v w := by
  rw [h.inner_eq s hs (cylinderAxialReflection y) _ _, h.inner_eq s hs y v w]
  simp only [cylinderAxialReflection_apply, cylinderAxialReflectionTangent, neg_mul_neg]
  ac_rfl

theorem cylinderAxialReflection_fiberPreserving :
    CylinderFiberPreserving cylinderAxialReflection := by
  intro y a
  rfl

theorem cylinderAxialReflection_symm_fiberPreserving :
    CylinderFiberPreserving cylinderAxialReflection.symm := by
  intro y a
  rfl

theorem not_cylinderCoOriented_cylinderAxialReflection (z : Cylinder) :
    ¬ CylinderCoOriented cylinderAxialReflection := by
  intro h
  have hpos := h.2.2 z (by trivial)
  rw [cylinderAxialReflection_axial_fderiv z] at hpos
  norm_num at hpos

theorem not_cylinderCoOriented_of_eventuallyEq_axialReflection
    {Ψ : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞} {y : Cylinder}
    (hy : y ∈ Ψ.source)
    (h : ∀ᶠ a in 𝓝 y.2, Ψ (y.1, a) = cylinderAxialReflection (y.1, a)) :
    ¬ CylinderCoOriented Ψ := by
  intro hco
  have hpos := hco.2.2 y hy
  have hev : (fun a : ℝ => (Ψ (y.1, a)).2) =ᶠ[𝓝 y.2] fun a : ℝ => -a := by
    refine Filter.eventually_of_mem h fun a ha => ?_
    have ha' : Ψ (y.1, a) = cylinderAxialReflection (y.1, a) := ha
    simp only [ha', cylinderAxialReflection_apply]
  rw [hev.fderiv_eq] at hpos
  have hval : (fderiv ℝ (fun a : ℝ => -a) y.2) 1 = -1 := by simp
  rw [hval] at hpos
  norm_num at hpos

end CylinderReparametrization

local instance : IsManifold CylinderModel ((∞ : WithTop ℕ∞) + 1) Cylinder :=
  by simpa using (inferInstance : IsManifold CylinderModel (∞ : WithTop ℕ∞) Cylinder)

def cylinderAxialReflectionIsometry : Cylinder ≃ₘ⟮CylinderModel, CylinderModel⟯ Cylinder where
  toFun := (cylinderAxialReflection : Cylinder → Cylinder)
  invFun := (cylinderAxialReflection.symm : Cylinder → Cylinder)
  left_inv y := cylinderAxialReflection.left_inv' (mem_univ y)
  right_inv y := cylinderAxialReflection.right_inv' (mem_univ y)
  contMDiff_toFun := by
    have h : ContMDiffOn CylinderModel CylinderModel ∞ (cylinderAxialReflection : Cylinder → Cylinder) Set.univ :=
      cylinderAxialReflection.contMDiffOn_toFun
    exact contMDiffOn_univ.mp h
  contMDiff_invFun := by
    have h : ContMDiffOn CylinderModel CylinderModel ∞ (cylinderAxialReflection.symm : Cylinder → Cylinder) Set.univ :=
      cylinderAxialReflection.symm.contMDiffOn_toFun
    exact contMDiffOn_univ.mp h

theorem cylinderAxialReflectionIsometry_apply (y : Cylinder) :
    cylinderAxialReflectionIsometry y = (y.1, -y.2) := rfl

theorem cylinderAxialReflectionIsometry_coe :
    (cylinderAxialReflectionIsometry : Cylinder → Cylinder) =
      (cylinderAxialReflection : Cylinder → Cylinder) := rfl

theorem cylinderAxialReflectionIsometry_eq_diffeomorph :
    (cylinderAxialReflectionIsometry : Cylinder → Cylinder) =
      (DifferentialGeometry.Geometry.Metric.cylinderAxialDiffeomorph (I := 𝓡 2) 0 (-1)
        (by norm_num) : Cylinder → Cylinder) := by
  rw [cylinderAxialReflectionIsometry_coe]
  funext y
  simp

theorem cylinderAxialReflection_mfderiv (y : Cylinder) (v : TangentSpace CylinderModel y) :
    mfderiv CylinderModel CylinderModel (cylinderAxialReflection : Cylinder → Cylinder) y v =
      cylinderAxialReflectionTangent y v := by
  have hcoe : (cylinderAxialReflection : Cylinder → Cylinder) =
      (DifferentialGeometry.Geometry.Metric.cylinderAxialDiffeomorph (I := 𝓡 2) 0 (-1)
        (by norm_num) : Cylinder → Cylinder) :=
    cylinderAxialReflectionIsometry_eq_diffeomorph
  rw [hcoe, DifferentialGeometry.Geometry.Metric.cylinderAxialDiffeomorph_mfderiv]
  change (v.1, (-1 : ℝ) * v.2) = (v.1, -v.2)
  simp

theorem tensor02CovDerivNormWith_axialReflection (a : ℕ)
    (A : Tensor0SField (I := CylinderModel) (M := Cylinder) (n := ∞) 2)
    (g : SmoothRiemannianMetric CylinderModel Cylinder)
    (hg : ∀ y : Cylinder, ∀ v w : TangentSpace CylinderModel y,
      g.inner (cylinderAxialReflection y)
        (mfderiv CylinderModel CylinderModel (cylinderAxialReflection : Cylinder → Cylinder) y v)
        (mfderiv CylinderModel CylinderModel (cylinderAxialReflection : Cylinder → Cylinder) y w) =
          g.inner y v w)
    (y : Cylinder) :
    tensor02CovDerivNormWith a (Geometry.Metric.Convergence.pullbackTensor02FieldCross cylinderAxialReflectionIsometry A)
        g g y =
      tensor02CovDerivNormWith a A g g (cylinderAxialReflection y) := by
  have hδ : ∀ x ∈ (⊤ : Set Cylinder), ∀ v : Fin 2 → TangentSpace CylinderModel x,
      Geometry.Metric.Convergence.pullbackTensor02FieldCross cylinderAxialReflectionIsometry A x v =
        A (cylinderAxialReflection x)
          (fun q => mfderiv CylinderModel CylinderModel (cylinderAxialReflection : Cylinder → Cylinder) x (v q)) := by
    intro x _ v
    rw [Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply, cylinderAxialReflectionIsometry_coe]
  have hG : ∀ x ∈ (⊤ : Set Cylinder), ∀ v w : TangentSpace CylinderModel x,
      g.inner x v w =
        g.inner (cylinderAxialReflection x)
          (mfderiv CylinderModel CylinderModel (cylinderAxialReflection : Cylinder → Cylinder) x v)
          (mfderiv CylinderModel CylinderModel (cylinderAxialReflection : Cylinder → Cylinder) x w) := by
    intro x _ v w
    exact (hg x v w).symm
  exact tensor02_cov_deriv_norm_with_eq_of_partial_diffeomorph (Φ := cylinderAxialReflection)
    (V := ⊤) (fun _ _ => trivial) g A
    (Geometry.Metric.Convergence.pullbackTensor02FieldCross cylinderAxialReflectionIsometry A) g hδ hG a y trivial

theorem CylinderReference.covDerivNormWith_axialReflection (h : CylinderReference)
    (a : ℕ) (A : Tensor0SField (I := CylinderModel) (M := Cylinder) (n := ∞) 2) {s : ℝ} (hs : s ≤ 0)
    (y : Cylinder) :
    tensor02CovDerivNormWith a (Geometry.Metric.Convergence.pullbackTensor02FieldCross cylinderAxialReflectionIsometry A)
        (h.metric s) (h.metric s) y =
      tensor02CovDerivNormWith a A (h.metric s) (h.metric s) (cylinderAxialReflection y) :=
  tensor02CovDerivNormWith_axialReflection a A (h.metric s)
    (fun y v w => by
      rw [cylinderAxialReflection_mfderiv, cylinderAxialReflection_mfderiv]
      exact CylinderReference.inner_axialReflection h hs y v w) y

section Reflection

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

noncomputable def axialReflectionMetricComparison
    {h : ℝ → SmoothRiemannianMetric CylinderModel Cylinder}
    {g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} {F : Cylinder → M} {U : Set Cylinder}
    {times : Set ℝ} {order : ℕ} {eps : ℝ}
    (hiso : ∀ s ∈ times, ∀ y : Cylinder, ∀ v w : TangentSpace CylinderModel y,
      (h s).inner (cylinderAxialReflection y)
          (mfderiv CylinderModel CylinderModel (cylinderAxialReflection : Cylinder → Cylinder) y v)
          (mfderiv CylinderModel CylinderModel (cylinderAxialReflection : Cylinder → Cylinder) y w) =
        (h s).inner y v w)
    (hU : ∀ y ∈ U, cylinderAxialReflection y ∈ U)
    (hF : ∀ y ∈ U, MDifferentiableAt CylinderModel Topology.Manifold.ThreeSpaceModel F (cylinderAxialReflection y))
    (C : Metric.Comparison.MetricComparisonOn h g F U times order eps) :
    Metric.Comparison.MetricComparisonOn h g (fun y => F (cylinderAxialReflection y)) U times order eps := by
  have hT : ∀ s ∈ times, ∀ y : Cylinder, ∀ v w : TangentSpace CylinderModel y,
      (h s).inner (cylinderAxialReflectionIsometry y)
          (mfderiv CylinderModel CylinderModel (cylinderAxialReflectionIsometry : Cylinder → Cylinder) y v)
          (mfderiv CylinderModel CylinderModel (cylinderAxialReflectionIsometry : Cylinder → Cylinder) y w) =
        (h s).inner y v w := by
    intro s hs y v w
    change (h s).inner (cylinderAxialReflection y)
        (mfderiv CylinderModel CylinderModel (cylinderAxialReflection : Cylinder → Cylinder) y v)
        (mfderiv CylinderModel CylinderModel (cylinderAxialReflection : Cylinder → Cylinder) y w) =
      (h s).inner y v w
    exact hiso s hs y v w
  have hF' : ∀ y ∈ cylinderAxialReflectionIsometry ⁻¹' U,
      MDifferentiableAt CylinderModel Topology.Manifold.ThreeSpaceModel F (cylinderAxialReflectionIsometry y) := by
    intro y hy
    have hyU : y ∈ U := by
      have h := hU (cylinderAxialReflection y) hy
      simpa only [cylinderAxialReflection_apply, neg_neg] using h
    change MDifferentiableAt CylinderModel Topology.Manifold.ThreeSpaceModel F (cylinderAxialReflection y)
    exact hF y hyU
  let CG := toGeneralMetricComparison C
  let CG' : DifferentialGeometry.MetricComparison h g
      (fun y => F (cylinderAxialReflectionIsometry y))
      (cylinderAxialReflectionIsometry ⁻¹' U) times order eps :=
    CG.comp_model_isometry cylinderAxialReflectionIsometry hT hF'
  exact Metric.Comparison.MetricComparisonOn.mono (ofGeneralMetricComparison CG')
    (fun y hy => hU y hy) le_rfl le_rfl

end Reflection

end DifferentialGeometry.Geometry.Neck
