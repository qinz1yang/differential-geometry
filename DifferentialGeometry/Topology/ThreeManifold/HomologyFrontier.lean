module

public import DifferentialGeometry.Topology.Homology.Punctures.FundamentalClassRealizationCriterion
public import DifferentialGeometry.Topology.Homology.LocalOrientationClassGeneratorCriterion
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import DifferentialGeometry.Topology.ThreeManifold.LocalOrientation
public import DifferentialGeometry.Topology.ThreeManifold.Homology.FundamentalClassDegree
public import DifferentialGeometry.Topology.Homology.ComplementHomeomorphHomology
public import DifferentialGeometry.Topology.Homology.PuncturedVanishingHypotheses
public import DifferentialGeometry.Topology.Homology.Punctures.FundamentalClassInputReduction
public import DifferentialGeometry.Topology.ThreeManifold.FundamentalClassDisconnectedObstruction

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Bundle Manifold Set
open scoped Simplicial Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

open DifferentialGeometry.Topology.Manifold.Background

def EuclideanStandardSimplexNormalization : Prop :=
  euclideanStandardSimplexClass.{u} =
      integralEuclideanLocalTopGenerator (liftedSphereSpace.{u} 1) 1
        (liftedSphereSpace_finrank 1) 0 ∨
    euclideanStandardSimplexClass.{u} =
      -integralEuclideanLocalTopGenerator (liftedSphereSpace.{u} 1) 1
        (liftedSphereSpace_finrank 1) 0

theorem euclideanStandardSimplexNormalization_iff_bijective_zsmul :
    EuclideanStandardSimplexNormalization.{u} ↔
      Function.Bijective (fun z : ℤ => z • euclideanStandardSimplexClass.{u}) := by
  let E := liftedSphereSpace.{u} 1
  let hd : Module.finrank ℝ E = 1 + 2 := liftedSphereSpace_finrank 1
  let e := integralEuclideanLocalTopEquiv E 1 hd 0
  let g := integralEuclideanLocalTopGenerator E 1 hd 0
  have hgen : e g = 1 := by
    change (integralEuclideanLocalTopEquiv E 1 hd 0)
      ((integralEuclideanLocalTopEquiv E 1 hd 0).symm 1) = 1
    exact LinearEquiv.apply_symm_apply _ 1
  constructor
  · rintro (h | h)
    · rw [h]
      exact (isUnit_apply_iff_bijective_zsmul e g).mp (by rw [hgen]; exact isUnit_one)
    · rw [h]
      exact (isUnit_apply_iff_bijective_zsmul e (-g)).mp
        (by rw [map_neg, hgen]; exact Int.isUnit_iff.mpr (Or.inr rfl))
  · intro hb
    have hu : IsUnit (e euclideanStandardSimplexClass.{u}) :=
      (isUnit_apply_iff_bijective_zsmul e _).mpr hb
    rcases Int.isUnit_iff.mp hu with h | h
    · left
      exact e.injective (by rw [h, hgen])
    · right
      exact e.injective (by rw [h, map_neg, hgen])

theorem euclideanStandardSimplexNormalization_iff_puncturedBoundaryClassDetectingFunctional :
    EuclideanStandardSimplexNormalization.{u} ↔
      PuncturedBoundaryClassDetectingFunctional.{u} :=
  euclideanStandardSimplexNormalization_iff_bijective_zsmul.trans
    ThreeManifold.euclideanStandardSimplexClass_generator_iff_exists_boundary_functional_eq_one

theorem localOrientationClass_generator_of_euclideanStandardSimplexNormalization
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M] (o : TangentOrientationSection M) (x : M)
    (h : EuclideanStandardSimplexNormalization.{u}) :
    Function.Bijective (fun z : ℤ => z • localOrientationClass o x) :=
  localOrientationClass_generator_of_euclideanStandardSimplex o x
    (euclideanStandardSimplexNormalization_iff_bijective_zsmul.mp h)

def PuncturedFundamentalClassFrontier {M : Type u} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M]
    (o : TangentOrientationSection M) : Prop :=
  (∃ z : IntegralHomology M 3, ThreeManifold.IsFundamentalClass o z) ∧
    ∀ w w' : IntegralHomology M 3,
      (∀ x : M, absoluteToRelative M ({x}ᶜ) 3 w =
        absoluteToRelative M ({x}ᶜ) 3 w') → w = w'

theorem exists_unique_fundamentalClass_iff_puncturedFundamentalClassFrontier
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M] (o : TangentOrientationSection M) :
    (∃! z : IntegralHomology M 3, ThreeManifold.IsFundamentalClass o z) ↔
      PuncturedFundamentalClassFrontier o := by
  constructor
  · intro h
    obtain ⟨hP, hinj⟩ :=
      (ThreeManifold.exists_unique_fundamentalClass_iff_exists_and_injective_localization o).mp h
    refine ⟨⟨hP.choose, hP.choose_spec⟩, ?_⟩
    intro w w' hww
    apply hinj
    funext x
    exact hww x
  · rintro ⟨⟨z, hz⟩, hsep⟩
    refine ⟨z, hz, fun z' hz' => hsep z' z fun x => by rw [hz' x, hz x]⟩

theorem injective_localization_of_exists_injective_at
    {M : Type u} [TopologicalSpace M]
    (h : ∃ x : M, Function.Injective (absoluteToRelative M ({x}ᶜ) 3)) :
    ∀ w w' : IntegralHomology M 3,
      (∀ x : M, absoluteToRelative M ({x}ᶜ) 3 w =
        absoluteToRelative M ({x}ᶜ) 3 w') → w = w' := by
  obtain ⟨x, hx⟩ := h
  intro w w' hww
  exact hx (hww x)

theorem exists_unique_fundamentalClass_of_puncturedFundamentalClassFrontier
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M] (o : TangentOrientationSection M)
    (h : PuncturedFundamentalClassFrontier o) :
    ∃! z : IntegralHomology M 3, ThreeManifold.IsFundamentalClass o z :=
  (exists_unique_fundamentalClass_iff_puncturedFundamentalClassFrontier o).mpr h

theorem exists_fundamentalClass_generator_of_euclideanStandardSimplexNormalization
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M] (o : TangentOrientationSection M) (x : M)
    (hN : EuclideanStandardSimplexNormalization.{u})
    (h : ∃ z : IntegralHomology M 3, ThreeManifold.IsFundamentalClass o z)
    (hinj : Function.Injective (absoluteToRelative M ({x}ᶜ) 3)) :
    ∃ z : IntegralHomology M 3, ThreeManifold.IsFundamentalClass o z ∧
      Function.Bijective (fun k : ℤ => k • z) :=
  ⟨h.choose, h.choose_spec,
    ThreeManifold.bijective_zsmul_of_forall_absoluteToRelative_eq_and_injective o x h.choose
      h.choose_spec
      (localOrientationClass_generator_of_euclideanStandardSimplexNormalization o x hN) hinj⟩

theorem puncturedFundamentalClassFrontier_of_realization_and_injective_at
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M] (o : TangentOrientationSection M)
    (h : ∃ z : IntegralHomology M 3, ThreeManifold.IsFundamentalClass o z)
    (hinj : ∃ x : M, Function.Injective (absoluteToRelative M ({x}ᶜ) 3)) :
    PuncturedFundamentalClassFrontier o :=
  ⟨h, injective_localization_of_exists_injective_at hinj⟩

theorem puncturedFundamentalClassFrontier_of_subsingleton_punctured
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M] (o : TangentOrientationSection M) [ConnectedSpace M]
    (hprop : ThreeManifold.localClassRealizationLocallyConstant o) (x₀ : M)
    (h₂ : Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 2))
    (h₃ : Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 3)) :
    PuncturedFundamentalClassFrontier o := by
  have hunique := exists_unique_fundamentalClass_of_subsingleton_punctured o hprop x₀ h₂ h₃
  exact puncturedFundamentalClassFrontier_of_realization_and_injective_at o
    ⟨hunique.choose, fun x => (hunique.choose_spec).1 x⟩
    ⟨x₀, absoluteToRelative_compl_singleton_injective_of_subsingleton x₀ h₃⟩

theorem not_puncturedFundamentalClassFrontier_of_subsingleton_topHomology
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M] (o : TangentOrientationSection M) (x : M)
    (hsub : Subsingleton (IntegralHomology M 3))
    (hne : localOrientationClass o x ≠ 0) :
    ¬ PuncturedFundamentalClassFrontier o := by
  rintro ⟨⟨z, hz⟩, -⟩
  refine hne ?_
  have hz0 : absoluteToRelative M ({x}ᶜ) 3 z = 0 := by
    rw [hsub.allEq z 0]
    exact map_zero _
  exact (hz x).symm.trans hz0

end DifferentialGeometry.Topology.ThreeManifold

end

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology.Manifold.Background

universe u

def ClosedConnectedFundamentalClassLocalizationBijective : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] (x₀ : M),
    Function.Bijective (absoluteToRelative M ({x₀}ᶜ) 3)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold ThreeModel ∞ M]

theorem closedConnectedFundamentalClassLocalizationBijective_of_surjective_of_noncompactVanishing
    (hsurj : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
      [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] (x₀ : M),
      Function.Surjective (absoluteToRelative M ({x₀}ᶜ) 3))
    (hv : ThreeManifold.noncompactThreeManifoldTopHomologyVanishing.{u}) :
    ClosedConnectedFundamentalClassLocalizationBijective.{u} :=
  fun M _ _ _ _ _ _ x₀ => by
    have hsub :=
      ThreeManifold.subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
        hv x₀
    exact ⟨absoluteToRelative_compl_singleton_injective_of_subsingleton x₀ hsub, hsurj M x₀⟩

theorem closedConnectedFundamentalClassLocalizationBijective_of_connectingInput
    (h : ClosedThreeManifoldFundamentalClassConnectingInput.{u}) :
    ClosedConnectedFundamentalClassLocalizationBijective.{u} :=
  closedConnectedFundamentalClassLocalizationBijective_of_surjective_of_noncompactVanishing
    (fun M _ _ _ _ _ _ x₀ =>
      (absoluteToRelative_surjective_iff_integralRelativeConnecting_eq_zero x₀).mpr
        (h.1 M x₀))
    h.2.1

theorem exists_unique_fundamentalClass_of_localizationBijective
    (h : ClosedConnectedFundamentalClassLocalizationBijective.{u})
    (o : TangentOrientationSection M) [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hprop : ThreeManifold.localClassRealizationLocallyConstant o) (x₀ : M) :
    ∃! z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x := by
  have hb := h M x₀
  exact ThreeManifold.exists_unique_fundamentalClass_of_local_realization o hprop x₀
    ⟨(hb.2 (localOrientationClass o x₀)).choose,
      (hb.2 (localOrientationClass o x₀)).choose_spec⟩ hb.1

theorem exists_unique_fundamentalClass_of_localizationBijective_of_localClassTransport
    (h : ClosedConnectedFundamentalClassLocalizationBijective.{u})
    (o : TangentOrientationSection M) [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (htransport : ThreeManifold.localClassTransport o) (x₀ : M) :
    ∃! z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x :=
  exists_unique_fundamentalClass_of_localizationBijective h o
    (ThreeManifold.localClassRealizationLocallyConstant_of_localClassTransport o htransport) x₀

theorem realizationInput_connected_of_localizationBijective
    (h : ClosedConnectedFundamentalClassLocalizationBijective.{u})
    (o : TangentOrientationSection M) [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hprop : ThreeManifold.localClassRealizationLocallyConstant o) (x₀ : M) :
    ∃ z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x :=
  (exists_unique_fundamentalClass_of_localizationBijective h o hprop x₀).exists

theorem localizationInjective_connected_of_localizationBijective
    (h : ClosedConnectedFundamentalClassLocalizationBijective.{u})
    [T2Space M] [CompactSpace M] [ConnectedSpace M] (x₀ : M) :
    Function.Injective (fun w : IntegralHomology M 3 =>
      fun x : M => absoluteToRelative M ({x}ᶜ) 3 w) :=
  fun w w' hww =>
    injective_localization_of_exists_injective_at ⟨x₀, (h M x₀).1⟩ w w'
      fun x => congrFun hww x

private theorem not_subsingleton_integralSingularHomology_three_compl_singleton_sum_inr
    (x : SphereThree) :
    ¬ Subsingleton
      (integralSingularHomology 3 ({Sum.inr x}ᶜ : Set (SphereThree ⊕ SphereThree))) := by
  have hY : ¬ Subsingleton (integralSingularHomology 3 SphereThree) := by
    intro hsub
    obtain ⟨z, hz⟩ := ThreeManifold.exists_ne_zero_integralSingularHomology_three_sphereThree
    exact hz (hsub.allEq z 0)
  have hleft : ¬ Subsingleton
      (integralSingularHomology 3 ({Sum.inl x}ᶜ : Set (SphereThree ⊕ SphereThree))) :=
    not_subsingleton_homology_compl_singleton_sum 3 x hY
  intro hright
  have himage : (Homeomorph.sumComm SphereThree SphereThree) ''
      ({Sum.inl x} : Set (SphereThree ⊕ SphereThree)) = {Sum.inr x} := by
    simp [Homeomorph.coe_sumComm]
  exact hleft ((subsingleton_integralComplementHomology_iff 3
    (Homeomorph.sumComm SphereThree SphereThree) ({Sum.inl x})).mpr
      (by rwa [himage]))

theorem not_subsingleton_integralHomology_three_compl_singleton_sum_inr
    (x : SphereThree) :
    ¬ Subsingleton
      (IntegralHomology ({Sum.inr x}ᶜ : Set (SphereThree ⊕ SphereThree)) 3) :=
  not_subsingleton_integralSingularHomology_three_compl_singleton_sum_inr x

theorem not_injective_absoluteToRelative_compl_singleton_sum_inl (x : SphereThree) :
    ¬ Function.Injective
      (absoluteToRelative (SphereThree ⊕ SphereThree) ({Sum.inl x}ᶜ) 3) :=
  fun hinj =>
    ThreeManifold.not_subsingleton_integralHomology_three_compl_singleton_disjointUnion x
      ((subsingleton_integralHomology_compl_singleton_three_iff_injective_absoluteToRelative
        (M := SphereThree ⊕ SphereThree) (Sum.inl x)).mpr hinj)

theorem not_injective_absoluteToRelative_compl_singleton_sum_inr (x : SphereThree) :
    ¬ Function.Injective
      (absoluteToRelative (SphereThree ⊕ SphereThree) ({Sum.inr x}ᶜ) 3) :=
  fun hinj =>
    not_subsingleton_integralHomology_three_compl_singleton_sum_inr x
      ((subsingleton_integralHomology_compl_singleton_three_iff_injective_absoluteToRelative
        (M := SphereThree ⊕ SphereThree) (Sum.inr x)).mpr hinj)

theorem not_exists_injective_absoluteToRelative_compl_singleton_sum_sphereThree :
    ¬ ∃ x : SphereThree ⊕ SphereThree,
      Function.Injective (absoluteToRelative (SphereThree ⊕ SphereThree) ({x}ᶜ) 3) := by
  rintro ⟨x, hx⟩
  rcases x with a | b
  · exact not_injective_absoluteToRelative_compl_singleton_sum_inl a hx
  · exact not_injective_absoluteToRelative_compl_singleton_sum_inr b hx

end DifferentialGeometry.Topology.ThreeManifold

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let ns : Name := `DifferentialGeometry.Topology.ThreeManifold
  let decls : List String :=
    ["ClosedConnectedFundamentalClassLocalizationBijective",
      "closedConnectedFundamentalClassLocalizationBijective_of_surjective_of_noncompactVanishing",
      "closedConnectedFundamentalClassLocalizationBijective_of_connectingInput",
      "exists_unique_fundamentalClass_of_localizationBijective",
      "exists_unique_fundamentalClass_of_localizationBijective_of_localClassTransport",
      "realizationInput_connected_of_localizationBijective",
      "localizationInjective_connected_of_localizationBijective",
      "not_subsingleton_integralHomology_three_compl_singleton_sum_inr",
      "not_injective_absoluteToRelative_compl_singleton_sum_inl",
      "not_injective_absoluteToRelative_compl_singleton_sum_inr",
      "not_exists_injective_absoluteToRelative_compl_singleton_sum_sphereThree"]
  for s in decls do
    let n := ns.str s
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => allowed.contains a) do
      throwError "unexpected axioms for {n}: {axs}"

end
