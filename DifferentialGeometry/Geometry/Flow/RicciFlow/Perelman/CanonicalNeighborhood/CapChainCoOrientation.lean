module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapChainTransition
public import DifferentialGeometry.Geometry.Neck.CylinderCoOrientation

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Neck

section Composition

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {J₁ : ModelWithCorners ℝ E₁ H₁}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {J₂ : ModelWithCorners ℝ E₂ H₂}
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  {H₃ : Type*} [TopologicalSpace H₃] {J₃ : ModelWithCorners ℝ E₃ H₃}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H₁ A]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H₂ B]
  {C : Type*} [TopologicalSpace C] [ChartedSpace H₃ C]

theorem _root_.DifferentialGeometry.Geometry.Neck.PartialDiffeomorph.eq_of_toPartialEquiv_eq {Φ Ψ : PartialDiffeomorph J₁ J₂ A B ∞}
    (h : Φ.toPartialEquiv = Ψ.toPartialEquiv) : Φ = Ψ :=
  (PartialDiffeomorph.mk.injEq Φ.toPartialEquiv Φ.open_source Φ.open_target Φ.contMDiffOn_toFun
    Φ.contMDiffOn_invFun Ψ.toPartialEquiv Ψ.open_source Ψ.open_target Ψ.contMDiffOn_toFun
    Ψ.contMDiffOn_invFun).mpr h

theorem _root_.DifferentialGeometry.Geometry.Neck.PartialDiffeomorph.trans_target (Φ : PartialDiffeomorph J₁ J₂ A B ∞)
    (Ψ : PartialDiffeomorph J₂ J₃ B C ∞) :
    (Φ.trans Ψ).target = Ψ.target ∩ Ψ.symm ⁻¹' Φ.target := by
  rw [PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.trans_toPartialEquiv,
    PartialEquiv.trans_target]
  rfl

end Composition

section CylinderModels

def _root_.DifferentialGeometry.Geometry.Neck.cylinderIdentity : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞ where
  toPartialEquiv := PartialEquiv.refl Cylinder
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := contMDiff_id.contMDiffOn
  contMDiffOn_invFun := contMDiff_id.contMDiffOn

variable {N : Type*} [TopologicalSpace N] [ChartedSpace ThreeSpace N]

theorem _root_.DifferentialGeometry.Geometry.Neck.cylinderIdentity_trans (Φ : PartialDiffeomorph CylinderModel Topology.Manifold.ThreeSpaceModel Cylinder N ∞) :
    cylinderIdentity.trans Φ = Φ := by
  apply PartialDiffeomorph.eq_of_toPartialEquiv_eq
  rw [PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.trans_toPartialEquiv]
  exact PartialEquiv.refl_trans Φ.toPartialEquiv

end CylinderModels

section CylinderCoOrientationModels

theorem _root_.DifferentialGeometry.Geometry.Neck.cylinderIdentity_cooriented : CylinderCoOriented cylinderIdentity := by
  refine ⟨?_, ?_, ?_⟩
  · intro y a
    rfl
  · intro y a
    rfl
  · intro y hy
    simp [cylinderIdentity]

theorem _root_.DifferentialGeometry.Geometry.Neck.cylinderAxialShift_cooriented (c : ℝ) : CylinderCoOriented (cylinderAxialShift c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y a
    rfl
  · intro y a
    rfl
  · intro y hy
    have hfun : (fun a : ℝ => ((cylinderAxialShift c) (y.1, a)).2) = fun a : ℝ => a + c := rfl
    rw [hfun]
    simp

theorem _root_.DifferentialGeometry.Geometry.Neck.cylinderAxialShift_symm_axial_fderiv_pos (c : ℝ) (z : Cylinder) :
    0 < fderiv ℝ (fun a : ℝ => ((cylinderAxialShift c).symm (z.1, a)).2) z.2 1 :=
  CylinderCoOriented.axial_fderiv_symm_pos (cylinderAxialShift_cooriented c) (by trivial)

theorem _root_.DifferentialGeometry.Geometry.Neck.cylinderAxialReflection_fiberPreserving :
    CylinderFiberPreserving cylinderAxialReflection := by
  intro y a
  rfl

theorem _root_.DifferentialGeometry.Geometry.Neck.cylinderAxialReflection_symm_fiberPreserving :
    CylinderFiberPreserving cylinderAxialReflection.symm := by
  intro y a
  rfl

theorem _root_.DifferentialGeometry.Geometry.Neck.not_cylinderCoOriented_cylinderAxialReflection (z : Cylinder) :
    ¬ CylinderCoOriented cylinderAxialReflection := by
  intro h
  have hpos := h.2.2 z (by trivial)
  rw [cylinderAxialReflection_axial_fderiv z] at hpos
  norm_num at hpos

end CylinderCoOrientationModels

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval} {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D} {eps t : ℝ} {x : M}

section TransitionReduction

variable {N : Type*} [TopologicalSpace N] [ChartedSpace ThreeSpace N]

theorem _root_.DifferentialGeometry.Geometry.Neck.PartialDiffeomorph.mem_target_of_mem_trans_target
    (Φ : PartialDiffeomorph CylinderModel Topology.Manifold.ThreeSpaceModel Cylinder N ∞) (ψ : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞)
    {z : Cylinder} (hz : z ∈ Φ.source)
    (hzt : Φ z ∈ (ψ.trans Φ).target) : z ∈ ψ.target := by
  rw [PartialDiffeomorph.trans_target] at hzt
  have h2 : Φ.symm (Φ z) ∈ ψ.target := hzt.2
  have h3 : Φ.symm (Φ z) = z := PartialEquiv.left_inv' _ hz
  rwa [h3] at h2

theorem _root_.DifferentialGeometry.Geometry.Neck.PartialDiffeomorph.trans_symm_axial_fderiv {Φ Ψ : PartialDiffeomorph CylinderModel Topology.Manifold.ThreeSpaceModel Cylinder N ∞}
    {ψ : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞} (h : Ψ = ψ.trans Φ) {z : Cylinder}
    (hz : z ∈ Φ.source) :
    fderiv ℝ (fun a : ℝ => (Ψ.symm (Φ (z.1, a))).2) z.2 1 =
      fderiv ℝ (fun a : ℝ => (ψ.symm (z.1, a)).2) z.2 1 := by
  have hev : (fun a : ℝ => (Ψ.symm (Φ (z.1, a))).2) =ᶠ[𝓝 z.2]
      fun a : ℝ => (ψ.symm (z.1, a)).2 := by
    refine Filter.eventually_of_mem (U := {a : ℝ | (z.1, a) ∈ Φ.source}) ?_ ?_
    · refine (Φ.open_source.preimage ?_).mem_nhds ?_
      · exact Continuous.prodMk_right z.1
      · simpa using hz
    · intro a ha
      rw [h]
      exact congrArg Prod.snd (PartialDiffeomorph.trans_symm_apply ψ Φ ha)
  rw [hev.fderiv_eq]

end TransitionReduction

structure CoOrientedNeckChain (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D) (eps t : ℝ) (V : Set M) where
  count : ℕ
  count_pos : 0 < count
  centers : Fin count → M
  necks : ∀ i, StrongNeck S eps (centers i) t
  lo : Fin count → ℝ
  hi : Fin count → ℝ
  lo_lt_hi : ∀ i, lo i < hi i
  inside : ∀ i, Set.univ ×ˢ Set.Icc (lo i) (hi i) ⊆ (necks i).map.source
  swept_eq : V = ⋃ i, (necks i).map '' (Set.univ ×ˢ Set.Icc (lo i) (hi i))
  reparam : ∀ i j : Fin count, j.val = i.val + 1 →
    PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞
  reparam_map : ∀ i j hij, (necks j).map = (reparam i j hij).trans (necks i).map
  reparam_cooriented : ∀ i j hij, CylinderCoOriented (reparam i j hij)

omit [T2Space M] [SigmaCompactSpace M] in
theorem CoOrientedNeckChain.transition_axial_fderiv_pos {V : Set M}
    (c : CoOrientedNeckChain S eps t V) {i j : Fin c.count} (hij : j.val = i.val + 1)
    {z : Cylinder} (hz : z ∈ (c.necks i).map.source)
    (hzt : (c.necks i).map z ∈ (c.necks j).map.target) :
    0 < fderiv ℝ (fun a : ℝ => ((c.necks j).map.symm ((c.necks i).map (z.1, a))).2) z.2 1 := by
  have hmap : (c.necks j).map = (c.reparam i j hij).trans (c.necks i).map := c.reparam_map i j hij
  have hzψ : z ∈ (c.reparam i j hij).target :=
    PartialDiffeomorph.mem_target_of_mem_trans_target (c.necks i).map (c.reparam i j hij) hz
      (by rw [← hmap]; exact hzt)
  rw [PartialDiffeomorph.trans_symm_axial_fderiv hmap hz]
  exact CylinderCoOriented.axial_fderiv_symm_pos (c.reparam_cooriented i j hij) hzψ

omit [T2Space M] [SigmaCompactSpace M] in
noncomputable def CoOrientedNeckChain.toOrderedNeckChain {V : Set M}
    (c : CoOrientedNeckChain S eps t V) : OrderedNeckChain S eps t V where
  count := c.count
  count_pos := c.count_pos
  centers := c.centers
  necks := c.necks
  lo := c.lo
  hi := c.hi
  lo_lt_hi := c.lo_lt_hi
  inside := c.inside
  swept_eq := c.swept_eq
  transition_increasing := fun _ _ hij _ hz hzt =>
    CoOrientedNeckChain.transition_axial_fderiv_pos c hij hz hzt

omit [T2Space M] [SigmaCompactSpace M] in
noncomputable def CoOrientedNeckChain.pairOfMapEq {eps t : ℝ} {x : M}
    (nk₀ nk₁ : StrongNeck S eps x t) (h : nk₁.map = nk₀.map) :
    CoOrientedNeckChain S eps t (nk₀.map '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)) where
  count := 2
  count_pos := by norm_num
  centers := fun _ => x
  necks := fun i => if i = 0 then nk₀ else nk₁
  lo := fun _ => 0
  hi := fun _ => 1
  lo_lt_hi := fun _ => by norm_num
  inside := fun i => by
    by_cases h0 : i = 0
    · rw [ite_eq_left h0]; exact nk₀.tube_window_subset_source
    · rw [ite_eq_right h0]; exact nk₁.tube_window_subset_source
  swept_eq := by
    refine Eq.symm ?_
    apply le_antisymm
    · intro y hy
      rw [Set.mem_iUnion] at hy
      obtain ⟨i, hi⟩ := hy
      by_cases h0 : i = 0
      · rw [ite_eq_left h0] at hi; exact hi
      · rw [ite_eq_right h0] at hi; rwa [h] at hi
    · intro y hy
      exact Set.mem_iUnion.mpr ⟨0, by simpa using hy⟩
  reparam := fun _ _ _ => cylinderIdentity
  reparam_map := fun i j hij => by
    have hi : i = 0 := by
      fin_cases i
      · rfl
      · fin_cases j <;> simp at hij
    subst hi
    have hj : j = 1 := by
      fin_cases j
      · simp at hij
      · rfl
    subst hj
    simpa [h] using (cylinderIdentity_trans nk₀.map).symm
  reparam_cooriented := fun _ _ _ => cylinderIdentity_cooriented

omit [T2Space M] [SigmaCompactSpace M] in
theorem nonempty_coOrientedNeckChain_of_map_eq {eps t : ℝ} {x : M}
    (nk₀ nk₁ : StrongNeck S eps x t) (h : nk₁.map = nk₀.map) :
    Nonempty (CoOrientedNeckChain S eps t
      (nk₀.map '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1))) :=
  ⟨CoOrientedNeckChain.pairOfMapEq nk₀ nk₁ h⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
