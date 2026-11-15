module

public import DifferentialGeometry.Geometry.Neck.AxialReflection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapChainTransition

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Tensor0SBundle

section NeckReflection

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval} {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D} {eps t : ℝ} {x : M}

noncomputable def StrongNeck.axialReflection (nk : StrongNeck S eps x t) :
    StrongNeck S eps x t := by
  have hU : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹,
      Geometry.Neck.cylinderAxialReflection y ∈ Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹ := by
    intro y hy
    refine ⟨trivial, ?_⟩
    have h2 : y.2 ∈ Set.Ioo (-eps⁻¹) eps⁻¹ := hy.2
    simp only [Geometry.Neck.cylinderAxialReflection_apply, Set.mem_Ioo] at *
    exact ⟨by linarith [h2.2], by linarith [h2.1]⟩
  have hF : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹,
      MDifferentiableAt Geometry.Neck.CylinderModel Topology.Manifold.ThreeSpaceModel (nk.map : Geometry.Neck.Cylinder → M) (Geometry.Neck.cylinderAxialReflection y) :=
    fun y hy => nk.map.mdifferentiableAt (by decide) (nk.domain (hU y hy))
  have hiso : ∀ s ∈ Set.Icc (-1 : ℝ) 0, ∀ y : Geometry.Neck.Cylinder, ∀ v w : TangentSpace Geometry.Neck.CylinderModel y,
      (nk.cylinder.metric s).inner (Geometry.Neck.cylinderAxialReflection y)
          (mfderiv Geometry.Neck.CylinderModel Geometry.Neck.CylinderModel (Geometry.Neck.cylinderAxialReflection : Geometry.Neck.Cylinder → Geometry.Neck.Cylinder) y v)
          (mfderiv Geometry.Neck.CylinderModel Geometry.Neck.CylinderModel (Geometry.Neck.cylinderAxialReflection : Geometry.Neck.Cylinder → Geometry.Neck.Cylinder) y w) =
        (nk.cylinder.metric s).inner y v w := fun s hs y v w => by
    rw [Geometry.Neck.cylinderAxialReflection_mfderiv, Geometry.Neck.cylinderAxialReflection_mfderiv]
    exact Geometry.Neck.CylinderReference.inner_axialReflection nk.cylinder hs.2 y v w
  refine
    { eps_pos := nk.eps_pos
      eps_small := nk.eps_small
      Q_pos := nk.Q_pos
      cylinder := nk.cylinder
      map := Geometry.Neck.cylinderAxialReflection.trans nk.map
      center := nk.center
      center_eq := ?_
      domain := ?_
      time_domain := nk.time_domain
      comparison := ?_ }
  · change nk.map (Geometry.Neck.cylinderAxialReflection (nk.center, 0)) = x
    rw [Geometry.Neck.cylinderAxialReflection_apply]
    simpa using nk.center_eq
  · intro y hy
    exact ⟨mem_univ y, nk.domain (hU y hy)⟩
  · exact Geometry.Neck.axialReflectionMetricComparison hiso hU hF nk.comparison

omit [T2Space M] [SigmaCompactSpace M] in
theorem StrongNeck.axialReflection_map (nk : StrongNeck S eps x t) :
    nk.axialReflection.map = Geometry.Neck.cylinderAxialReflection.trans nk.map := rfl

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
    change nk.map (nk.center, 0) ∈ (Geometry.Neck.cylinderAxialReflection.trans nk.map).target
    rw [PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.trans_target]
    exact ⟨nk.map.map_source' hz, mem_univ _⟩
  exact (StrongNeck.not_transition_axial_fderiv_pos_of_axialReflection (nk₀ := nk)
    (nk₁ := nk.axialReflection) rfl hz)
    (h nk nk.axialReflection (nk.center, 0) hz hzt)

end NeckReflection

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
