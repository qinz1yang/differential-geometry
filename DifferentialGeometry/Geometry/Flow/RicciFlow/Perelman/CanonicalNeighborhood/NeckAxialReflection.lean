import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapChainTransition
import DifferentialGeometry.Geometry.Metric.CylinderAxial
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import DifferentialGeometry.Geometry.Metric.Comparison.Naturality

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.CheegerGromovCompactness

private noncomputable def toGeneralMetricComparison
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeSpaceModel ∞ M]
    {h : ℝ → SmoothRiemannianMetric CylinderModel Cylinder}
    {g : ℝ → SmoothRiemannianMetric ThreeSpaceModel M} {F : Cylinder → M}
    {U : Set Cylinder} {times : Set ℝ} {order : ℕ} {eps : ℝ}
    (C : MetricComparisonOn h g F U times order eps) :
    DifferentialGeometry.MetricComparison h g F U times order eps where
  pullback := C.pullback
  pullback_eq := C.pullback_eq
  jet := C.jet
  jet_zero := C.jet_zero
  jet_succ := C.jet_succ
  equivalence := C.equivalence
  close := C.close

private noncomputable def ofGeneralMetricComparison
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeSpaceModel ∞ M]
    {h : ℝ → SmoothRiemannianMetric CylinderModel Cylinder}
    {g : ℝ → SmoothRiemannianMetric ThreeSpaceModel M} {F : Cylinder → M}
    {U : Set Cylinder} {times : Set ℝ} {order : ℕ} {eps : ℝ}
    (C : DifferentialGeometry.MetricComparison h g F U times order eps) :
    MetricComparisonOn h g F U times order eps where
  pullback := C.pullback
  pullback_eq := C.pullback_eq
  jet := C.jet
  jet_zero := C.jet_zero
  jet_succ := C.jet_succ
  equivalence := C.equivalence
  close := C.close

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
    tensor02CovDerivNormWith a (pullbackTensor02FieldCross cylinderAxialReflectionIsometry A)
        g g y =
      tensor02CovDerivNormWith a A g g (cylinderAxialReflection y) := by
  have hδ : ∀ x ∈ (⊤ : Set Cylinder), ∀ v : Fin 2 → TangentSpace CylinderModel x,
      pullbackTensor02FieldCross cylinderAxialReflectionIsometry A x v =
        A (cylinderAxialReflection x)
          (fun q => mfderiv CylinderModel CylinderModel (cylinderAxialReflection : Cylinder → Cylinder) x (v q)) := by
    intro x _ v
    rw [pullbackTensor02FieldCross_apply, cylinderAxialReflectionIsometry_coe]
  have hG : ∀ x ∈ (⊤ : Set Cylinder), ∀ v w : TangentSpace CylinderModel x,
      g.inner x v w =
        g.inner (cylinderAxialReflection x)
          (mfderiv CylinderModel CylinderModel (cylinderAxialReflection : Cylinder → Cylinder) x v)
          (mfderiv CylinderModel CylinderModel (cylinderAxialReflection : Cylinder → Cylinder) x w) := by
    intro x _ v w
    exact (hg x v w).symm
  exact tensor02_cov_deriv_norm_with_eq_of_partial_diffeomorph (Φ := cylinderAxialReflection)
    (V := ⊤) (fun _ _ => trivial) g A
    (pullbackTensor02FieldCross cylinderAxialReflectionIsometry A) g hδ hG a y trivial

theorem CylinderReference.covDerivNormWith_axialReflection (h : CylinderReference)
    (a : ℕ) (A : Tensor0SField (I := CylinderModel) (M := Cylinder) (n := ∞) 2) {s : ℝ} (hs : s ≤ 0)
    (y : Cylinder) :
    tensor02CovDerivNormWith a (pullbackTensor02FieldCross cylinderAxialReflectionIsometry A)
        (h.metric s) (h.metric s) y =
      tensor02CovDerivNormWith a A (h.metric s) (h.metric s) (cylinderAxialReflection y) :=
  tensor02CovDerivNormWith_axialReflection a A (h.metric s)
    (fun y v w => by
      rw [cylinderAxialReflection_mfderiv, cylinderAxialReflection_mfderiv]
      exact CylinderReference.inner_axialReflection h hs y v w) y

section Reflection

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

noncomputable def axialReflectionMetricComparison
    {h : ℝ → SmoothRiemannianMetric CylinderModel Cylinder}
    {g : ℝ → SmoothRiemannianMetric ThreeSpaceModel M} {F : Cylinder → M} {U : Set Cylinder}
    {times : Set ℝ} {order : ℕ} {eps : ℝ}
    (hiso : ∀ s ∈ times, ∀ y : Cylinder, ∀ v w : TangentSpace CylinderModel y,
      (h s).inner (cylinderAxialReflection y)
          (mfderiv CylinderModel CylinderModel (cylinderAxialReflection : Cylinder → Cylinder) y v)
          (mfderiv CylinderModel CylinderModel (cylinderAxialReflection : Cylinder → Cylinder) y w) =
        (h s).inner y v w)
    (hU : ∀ y ∈ U, cylinderAxialReflection y ∈ U)
    (hF : ∀ y ∈ U, MDifferentiableAt CylinderModel ThreeSpaceModel F (cylinderAxialReflection y))
    (C : MetricComparisonOn h g F U times order eps) :
    MetricComparisonOn h g (fun y => F (cylinderAxialReflection y)) U times order eps := by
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
      MDifferentiableAt CylinderModel ThreeSpaceModel F (cylinderAxialReflectionIsometry y) := by
    intro y hy
    have hyU : y ∈ U := by
      have h := hU (cylinderAxialReflection y) hy
      simpa only [cylinderAxialReflection_apply, neg_neg] using h
    change MDifferentiableAt CylinderModel ThreeSpaceModel F (cylinderAxialReflection y)
    exact hF y hyU
  let CG := toGeneralMetricComparison C
  let CG' : DifferentialGeometry.MetricComparison h g
      (fun y => F (cylinderAxialReflectionIsometry y))
      (cylinderAxialReflectionIsometry ⁻¹' U) times order eps :=
    CG.comp_model_isometry cylinderAxialReflectionIsometry hT hF'
  exact (ofGeneralMetricComparison CG').mono (fun y hy => hU y hy) le_rfl le_rfl

end Reflection

section NeckReflection

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval} {S : SolutionOn (I := ThreeSpaceModel) (M := M) D} {eps t : ℝ} {x : M}

noncomputable def StrongNeck.axialReflection (nk : StrongNeck S eps x t) :
    StrongNeck S eps x t := by
  have hU : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹,
      cylinderAxialReflection y ∈ Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹ := by
    intro y hy
    refine ⟨trivial, ?_⟩
    have h2 : y.2 ∈ Set.Ioo (-eps⁻¹) eps⁻¹ := hy.2
    simp only [cylinderAxialReflection_apply, Set.mem_Ioo] at *
    exact ⟨by linarith [h2.2], by linarith [h2.1]⟩
  have hF : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹,
      MDifferentiableAt CylinderModel ThreeSpaceModel (nk.map : Cylinder → M) (cylinderAxialReflection y) :=
    fun y hy => nk.map.mdifferentiableAt (by decide) (nk.domain (hU y hy))
  have hiso : ∀ s ∈ Set.Icc (-1 : ℝ) 0, ∀ y : Cylinder, ∀ v w : TangentSpace CylinderModel y,
      (nk.cylinder.metric s).inner (cylinderAxialReflection y)
          (mfderiv CylinderModel CylinderModel (cylinderAxialReflection : Cylinder → Cylinder) y v)
          (mfderiv CylinderModel CylinderModel (cylinderAxialReflection : Cylinder → Cylinder) y w) =
        (nk.cylinder.metric s).inner y v w := fun s hs y v w => by
    rw [cylinderAxialReflection_mfderiv, cylinderAxialReflection_mfderiv]
    exact CylinderReference.inner_axialReflection nk.cylinder hs.2 y v w
  refine
    { eps_pos := nk.eps_pos
      eps_small := nk.eps_small
      Q_pos := nk.Q_pos
      cylinder := nk.cylinder
      map := cylinderAxialReflection.trans nk.map
      center := nk.center
      center_eq := ?_
      domain := ?_
      time_domain := nk.time_domain
      comparison := ?_ }
  · change nk.map (cylinderAxialReflection (nk.center, 0)) = x
    rw [cylinderAxialReflection_apply]
    simpa using nk.center_eq
  · intro y hy
    exact ⟨mem_univ y, nk.domain (hU y hy)⟩
  · exact axialReflectionMetricComparison hiso hU hF nk.comparison

omit [T2Space M] [SigmaCompactSpace M] in
theorem StrongNeck.axialReflection_map (nk : StrongNeck S eps x t) :
    nk.axialReflection.map = cylinderAxialReflection.trans nk.map := rfl

omit [T2Space M] [SigmaCompactSpace M] in
theorem StrongNeck.axialReflection_transition_axial_fderiv (nk : StrongNeck S eps x t) :
    fderiv ℝ (fun a : ℝ => (nk.axialReflection.map.symm (nk.map (nk.center, a))).2) 0 1 =
      -1 := by
  have hz : (nk.center, (0 : ℝ)) ∈ nk.map.source := by
    refine nk.domain ⟨trivial, ?_⟩
    have hpos : (0 : ℝ) < eps⁻¹ := inv_pos.mpr nk.eps_pos
    exact ⟨by linarith, by linarith⟩
  exact StrongNeck.transition_axial_fderiv_eq_neg_one_of_axialReflection (nk₀ := nk)
    (nk₁ := nk.axialReflection) rfl hz

omit [T2Space M] [SigmaCompactSpace M] in
theorem StrongNeck.not_forall_transition_axial_fderiv_pos (nk : StrongNeck S eps x t) :
    ¬ (∀ (nk₀ nk₁ : StrongNeck S eps x t), ∀ z ∈ nk₀.map.source,
        nk₀.map z ∈ nk₁.map.target →
          0 < fderiv ℝ (fun a : ℝ => (nk₁.map.symm (nk₀.map (z.1, a))).2) z.2 1) := by
  intro h
  have hz : (nk.center, (0 : ℝ)) ∈ nk.map.source := by
    refine nk.domain ⟨trivial, ?_⟩
    have hpos : (0 : ℝ) < eps⁻¹ := inv_pos.mpr nk.eps_pos
    exact ⟨by linarith, by linarith⟩
  have hzt : nk.map (nk.center, 0) ∈ nk.axialReflection.map.target := by
    change nk.map (nk.center, 0) ∈ (cylinderAxialReflection.trans nk.map).target
    rw [PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.trans_target]
    exact ⟨nk.map.map_source' hz, mem_univ _⟩
  exact (StrongNeck.not_transition_axial_fderiv_pos_of_axialReflection (nk₀ := nk)
    (nk₁ := nk.axialReflection) rfl hz)
    (h nk nk.axialReflection (nk.center, 0) hz hzt)

end NeckReflection

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
