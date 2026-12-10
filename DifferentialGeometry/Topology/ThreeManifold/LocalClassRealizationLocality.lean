module

public import DifferentialGeometry.Topology.Homology.Punctures.FundamentalClassRealizationCriterion
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import DifferentialGeometry.Topology.ThreeManifold.Homology
public import DifferentialGeometry.Topology.ThreeManifold.Homology.LocalOrientationDegree
public import DifferentialGeometry.Topology.Homology.LocalizationTransport

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Bundle Manifold Set
open scoped Simplicial Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]

def localOrientationPreservingSelfDiffeomorphismTransitive (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) : Prop :=
  ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U,
    ∃ e : M ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ M, e x = y ∧
      DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientation o o e ∧
      (⟨e, e.continuous⟩ : C(M, M)).Homotopic (ContinuousMap.id M)

theorem preservesTangentOrientation_refl (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) :
    DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientation o o (Diffeomorph.refl DifferentialGeometry.Topology.Manifold.Background.ThreeModel M ∞) := by
  constructor
  · exact contMDiff_id
  · intro x
    have hd : mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (⇑(Diffeomorph.refl DifferentialGeometry.Topology.Manifold.Background.ThreeModel M ∞)) x
        = ContinuousLinearMap.id ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) := mfderiv_id
    have hbij : Function.Bijective
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (⇑(Diffeomorph.refl DifferentialGeometry.Topology.Manifold.Background.ThreeModel M ∞)) x) :=
      hd ▸ Function.bijective_id
    refine ⟨hbij, ?_⟩
    unfold DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientationAt
    have he : LinearEquiv.ofBijective
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (⇑(Diffeomorph.refl DifferentialGeometry.Topology.Manifold.Background.ThreeModel M ∞)) x).toLinearMap hbij
        = LinearEquiv.refl ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) := by
      ext v
      change mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (⇑(Diffeomorph.refl DifferentialGeometry.Topology.Manifold.Background.ThreeModel M ∞)) x v = v
      rw [hd]
      rfl
    have hm := congrArg (fun e : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x ≃ₗ[ℝ] TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x =>
      Orientation.map (Fin 3) e (o.orientation x)) he
    have hr := congrArg (fun e : Orientation ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) (Fin 3) ≃
      Orientation ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) (Fin 3) => e (o.orientation x))
      (Orientation.map_refl (R := ℝ) (M := TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) (Fin 3))
    exact hm.trans hr

theorem exists_orientationPreservingSelfDiffeomorphism_eq_self (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M)
    (x : M) :
    ∃ e : M ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ M, e x = x ∧
      DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientation o o e ∧
      (⟨e, e.continuous⟩ : C(M, M)).Homotopic (ContinuousMap.id M) :=
  ⟨Diffeomorph.refl DifferentialGeometry.Topology.Manifold.Background.ThreeModel M ∞, rfl, preservesTangentOrientation_refl o,
    ContinuousMap.Homotopic.refl _⟩

omit [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] in
theorem integralHomologyMap_self_eq_of_homotopic_id {X : Type u} [TopologicalSpace X]
    (f : C(X, X)) (hf : f.Homotopic (ContinuousMap.id X)) (z : Topology.IntegralHomology X 3) :
    Topology.integralHomologyMap 3 f z = z := by
  have h : Topology.integralHomologyMap 3 f =
      Topology.integralHomologyMap 3 (ContinuousMap.id X) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (C := ModuleCat.{u} ℤ) (f := TopCat.ofHom f)
      (g := TopCat.ofHom (ContinuousMap.id X))
      (Classical.choice hf) DifferentialGeometry.Topology.Homology.integerCoefficients 3
  rw [h]
  simp only [Topology.integralHomologyMap, TopCat.ofHom_id]
  rw [CategoryTheory.Functor.map_id (Topology.integralHomologyFunctor 3) (TopCat.of X)]
  exact ModuleCat.id_apply (Topology.IntegralHomology X 3) z

theorem localClassRealizationLocallyConstant_of_localOrientationPreservingSelfDiffeomorphismTransitive
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M)
    (h : localOrientationPreservingSelfDiffeomorphismTransitive o) :
    localClassRealizationLocallyConstant o := by
  intro z x
  obtain ⟨U, hU, hxU, hloc⟩ := h x
  refine ⟨U, hU, hxU, ?_⟩
  intro y hy
  obtain ⟨e, hex, heo, hhom⟩ := hloc y hy
  subst hex
  have hmapsTo : Set.MapsTo (⟨e, e.continuous⟩ : C(M, M)) ({x}ᶜ : Set M) ({e x}ᶜ : Set M) :=
    fun p hp hp' => hp (e.injective hp')
  have hmapsTo' : Set.MapsTo e.symm ({e x}ᶜ : Set M) ({x}ᶜ : Set M) :=
    fun p hp hp' => hp (by
      have h1 : e.symm p = x := hp'
      calc p = e (e.symm p) := (e.apply_symm_apply p).symm
        _ = e x := by rw [h1])
  have hinj : Function.Injective
      (DifferentialGeometry.Topology.ThreeManifold.relativeIntegralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, M)) ({x}ᶜ) ({e x}ᶜ) hmapsTo).hom :=
    DifferentialGeometry.Topology.injective_integralRelativeHomologyMap_of_homeomorph 3
      e.toHomeomorph hmapsTo hmapsTo'
  have hA : (DifferentialGeometry.Topology.ThreeManifold.relativeIntegralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, M)) ({x}ᶜ) ({e x}ᶜ) hmapsTo)
      (DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3 z) = DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({e x}ᶜ) 3 z := by
    have hnat := DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative_naturality 3 (⟨e, e.continuous⟩ : C(M, M))
      ({x}ᶜ) ({e x}ᶜ) hmapsTo
    have happ := congrArg
      (fun k : Topology.IntegralHomology M 3 ⟶ DifferentialGeometry.Topology.ThreeManifold.LocalIntegralHomology M (e x) 3 => k z) hnat
    simp only [ModuleCat.comp_apply] at happ
    rw [happ, integralHomologyMap_self_eq_of_homotopic_id (⟨e, e.continuous⟩ : C(M, M)) hhom z]
  have hlc : (DifferentialGeometry.Topology.ThreeManifold.relativeIntegralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, M)) ({x}ᶜ) ({e x}ᶜ) hmapsTo)
      (DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o x) = DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o (e x) :=
    ThreeManifold.localOrientationClass_natural_diffeomorph o o e heo x
  constructor
  · intro hyz
    exact hinj (by rw [hA, hlc]; exact hyz)
  · intro hxz
    rw [← hA, hxz, hlc]

theorem exists_unique_fundamentalClass_of_subsingleton_punctured_of_localOrientationPreservingSelfDiffeomorphismTransitive
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) [ConnectedSpace M]
    (h : localOrientationPreservingSelfDiffeomorphismTransitive o) (x₀ : M)
    (h₂ : Subsingleton (Topology.IntegralHomology ({x₀}ᶜ : Set M) 2))
    (h₃ : Subsingleton (Topology.IntegralHomology ({x₀}ᶜ : Set M) 3)) :
    ∃! z : Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o x :=
  exists_unique_fundamentalClass_of_local_realization o
    (localClassRealizationLocallyConstant_of_localOrientationPreservingSelfDiffeomorphismTransitive o h)
    x₀
    ((DifferentialGeometry.Topology.absoluteToRelative_surjective_of_subsingleton_punctured x₀ h₂)
      (DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o x₀))
    (DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative_compl_singleton_injective_of_subsingleton x₀ h₃)

end DifferentialGeometry.Topology.ThreeManifold
