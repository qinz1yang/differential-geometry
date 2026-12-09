module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapChainTransition
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.Basic
public import DifferentialGeometry.Geometry.Neck.AxialReflection
public import DifferentialGeometry.Geometry.Neck.CylinderCoOrientation
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans

@[expose] public section
@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Neck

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

end CylinderCoOrientationModels

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval} {S : SolutionFamily (I := Topology.Manifold.ThreeSpaceModel) (M := M)} {eps t : ℝ} {x : M}

section TransitionReduction

end TransitionReduction

structure CoOrientedNeckChain (S : SolutionFamily (I := Topology.Manifold.ThreeSpaceModel) (M := M)) (D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval) (eps t : ℝ) (V : Set M) where
  count : ℕ
  count_pos : 0 < count
  centers : Fin count → M
  necks : ∀ i, StrongNeck S D eps (centers i) t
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
    (c : CoOrientedNeckChain S D eps t V) {i j : Fin c.count} (hij : j.val = i.val + 1)
    {z : Cylinder} (hz : z ∈ (c.necks i).map.source)
    (hzt : (c.necks i).map z ∈ (c.necks j).map.target) :
    0 < fderiv ℝ (fun a : ℝ => ((c.necks j).map.symm ((c.necks i).map (z.1, a))).2) z.2 1 := by
  have hmap : (c.necks j).map = (c.reparam i j hij).trans (c.necks i).map := c.reparam_map i j hij
  have hzψ : z ∈ (c.reparam i j hij).target :=
    PartialDiffeomorph.mem_target_of_mem_trans_target (c.necks i).map (c.reparam i j hij) hz
      (by rw [← hmap]; exact hzt)
  rw [partialDiffeomorph_trans_symm_axial_fderiv hmap hz]
  exact CylinderCoOriented.axial_fderiv_symm_pos (c.reparam_cooriented i j hij) hzψ

omit [T2Space M] [SigmaCompactSpace M] in
noncomputable def CoOrientedNeckChain.toOrderedNeckChain {V : Set M}
    (c : CoOrientedNeckChain S D eps t V) : OrderedNeckChain S D eps t V where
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
    (nk₀ nk₁ : StrongNeck S D eps x t) (h : nk₁.map = nk₀.map) :
    CoOrientedNeckChain S D eps t (nk₀.map '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)) where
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
    (nk₀ nk₁ : StrongNeck S D eps x t) (h : nk₁.map = nk₀.map) :
    Nonempty (CoOrientedNeckChain S D eps t
      (nk₀.map '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1))) :=
  ⟨CoOrientedNeckChain.pairOfMapEq nk₀ nk₁ h⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

section FiberPreserving

theorem cylinderIdentity_fiberPreserving : CylinderFiberPreserving Geometry.Neck.cylinderIdentity := fun _ _ => rfl

theorem cylinderAxialShift_fiberPreserving (c : ℝ) :
    CylinderFiberPreserving (cylinderAxialShift c) :=
  (Geometry.Neck.cylinderAxialShift_cooriented c).1

end FiberPreserving

section Distinctness

theorem cylinderAxialShift_ne_cylinderAxialShift {c d : ℝ} (hcd : c ≠ d) :
    cylinderAxialShift c ≠ cylinderAxialShift d := by
  intro h
  have hfun : (cylinderAxialShift c : Cylinder → Cylinder) =
      (cylinderAxialShift d : Cylinder → Cylinder) :=
    congrArg (fun Φ : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞ => (Φ : Cylinder → Cylinder)) h
  obtain ⟨y⟩ : Nonempty Cylinder :=
    ⟨(⟨EuclideanSpace.single 0 1, by simp [Sphere]⟩, 0)⟩
  have hy := congrFun hfun y
  have h2 : y.2 + c = y.2 + d := by
    have := congrArg Prod.snd hy
    simpa [cylinderAxialShift] using this
  exact hcd (by linarith)

theorem cylinderIdentity_ne_cylinderAxialShift {c : ℝ} (hc : c ≠ 0) :
    (Geometry.Neck.cylinderIdentity : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞) ≠ cylinderAxialShift c := by
  intro h
  have hfun : (Geometry.Neck.cylinderIdentity : Cylinder → Cylinder) =
      (cylinderAxialShift c : Cylinder → Cylinder) :=
    congrArg (fun Φ : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞ => (Φ : Cylinder → Cylinder)) h
  obtain ⟨y⟩ : Nonempty Cylinder :=
    ⟨(⟨EuclideanSpace.single 0 1, by simp [Sphere]⟩, 0)⟩
  have hy := congrFun hfun y
  have h2 : y.2 + c = y.2 := by
    have := congrArg Prod.snd hy
    simpa [Geometry.Neck.cylinderIdentity, cylinderAxialShift] using this
  exact hc (by linarith)

theorem cylinderAxialShift_trans_cooriented (c d : ℝ) :
    CylinderCoOriented ((cylinderAxialShift c).trans (cylinderAxialShift d)) :=
  (Geometry.Neck.cylinderAxialShift_cooriented c).trans (Geometry.Neck.cylinderAxialShift_cooriented d)

end Distinctness

end DifferentialGeometry.Geometry.Neck
