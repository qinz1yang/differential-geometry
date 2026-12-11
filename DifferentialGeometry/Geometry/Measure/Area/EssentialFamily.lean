module

public import DifferentialGeometry.Geometry.Measure.Area.FreeLoopLeastArea
public import DifferentialGeometry.Topology.LoopSpace.FreeLoopClass
public import DifferentialGeometry.Geometry.Measure.Area.ShortLoopFillingFamilies

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Measure.Area

open DifferentialGeometry.Topology.Homotopy.LoopModel DifferentialGeometry.Topology.LoopSpace

variable {Q : Type*} [TopologicalSpace Q]

def IsEssentialFamilyClass (ξ : FreeContractibleSphereClass Q) : Prop :=
  ∀ f : C(Sphere 2, Q), FreeHomotopyClass.mk ((DifferentialGeometry.Geometry.constantContractibleLoops Q).comp f) ≠ ξ

theorem not_isEssentialFamilyClass_constant (f : C(Sphere 2, Q)) :
    ¬ IsEssentialFamilyClass (FreeHomotopyClass.mk ((DifferentialGeometry.Geometry.constantContractibleLoops Q).comp f)) := by
  intro h
  exact h f rfl

theorem isEssentialFamilyClass_of_pi2_zero
    (hpi2 : ∀ q : Q, Subsingleton (HomotopyGroup (Fin 2) Q q))
    (ξ : FreeContractibleSphereClass Q)
    (hnonnull : ∀ q : Q, ξ ≠ FreeHomotopyClass.mk
      (ContinuousMap.const (Sphere 2)
        (⟨constantLoops q, DifferentialGeometry.Topology.Homotopy.isContractibleLoop_constant q⟩ : ContractibleContinuousLoop Q))) :
    IsEssentialFamilyClass ξ := by
  intro f hf
  obtain ⟨q, hq⟩ := Topology.sphereFamily_homotopic_const_of_pi2_subsingleton hpi2 f
  have hconst : ContinuousMap.Homotopic ((DifferentialGeometry.Geometry.constantContractibleLoops Q).comp f)
      (ContinuousMap.const (Sphere 2)
        (⟨constantLoops q, DifferentialGeometry.Topology.Homotopy.isContractibleLoop_constant q⟩ : ContractibleContinuousLoop Q)) := by
    exact (ContinuousMap.Homotopic.refl (DifferentialGeometry.Geometry.constantContractibleLoops Q)).comp hq
  exact hnonnull q (hf.symm.trans ((FreeHomotopyClass.mk_eq_mk_iff _ _).mpr hconst))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [ChartedSpace H Q] [IsManifold I ∞ Q]
    [hT2 : T2Space Q] [hCompact : CompactSpace Q]
    [hConnected : ConnectedSpace Q] [hBoundary : I.Boundaryless]

include hT2 hCompact hConnected hBoundary

theorem rfs_essential_short_family (g : SmoothRiemannianMetric I Q) :
    ∃ sigma K : ℝ, 0 < sigma ∧ 0 ≤ K ∧
      (∀ (ξ : FreeContractibleSphereClass Q), IsEssentialFamilyClass ξ →
        ∀ Γ : RegularRepresentative (I := I) ξ,
          ∀ ell : ℝ, 0 < ell → ell ≤ sigma →
            ∃ p : Sphere 2, ell ≤ loopLength g (Γ.1 p).1.toContinuousLoop) ∧
      (∀ (γ : ContractibleRegularLoop (I := I) (Q := Q)) (ell : ℝ),
        0 < ell → ell ≤ sigma → loopLength g γ.1.toContinuousLoop < ell →
          DifferentialGeometry.Geometry.Measure.Area.regularLeastArea g γ ≤ K * ell ^ 2) := by
  obtain ⟨sigma, K, hsigma, hK, hfill, hlong⟩ :=
    Geometry.exists_short_loop_filling_and_long_nonconstant_family (I := I) (Q := Q) g
  refine ⟨sigma, K, hsigma, hK, ?_, ?_⟩
  · intro ξ hξ Γ ell hell hellsigma
    refine hlong ξ ?_ Γ ell hell hellsigma
    intro f
    exact hξ f
  · intro γ ell hell hellsigma hshort
    obtain ⟨u, hu⟩ := hfill γ.1.toContinuousLoop (γ.1.isLipschitz g)
      (hshort.trans_le hellsigma)
    have hsq : loopLength g γ.1.toContinuousLoop ^ 2 ≤ ell ^ 2 := by
      nlinarith [loopLength_nonneg g γ.1.toContinuousLoop]
    exact (DifferentialGeometry.Geometry.Measure.Area.leastArea_le_competitor g γ.1.toContinuousLoop u).trans
      (hu.trans (mul_le_mul_of_nonneg_left hsq hK))

end DifferentialGeometry.Geometry.Measure.Area
