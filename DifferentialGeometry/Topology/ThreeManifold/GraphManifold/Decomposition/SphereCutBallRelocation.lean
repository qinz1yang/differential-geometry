module

public import DifferentialGeometry.Topology.Manifold.ClosedBall.InteriorChart
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutRelocationApplications
public import DifferentialGeometry.Topology.Manifold.Isotopy.BallChart

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

section Cap

local instance relocationCellCharts : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2

local instance relocationCellSmooth : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  Handle.closedCellIsManifold 2

theorem exists_capRelocation_into_fibrePiece (Q : CompactCarrier.{u}) [ConnectedSpace Q.Carrier]
    (R : RawGraphPresentation Q) (c : ClosedCell 3 → Q.Carrier)
    (hc : IsSmoothEmbedding (𝓡∂ 3) Q.model ∞ c) (hcI : range c ⊆ Q.interior) :
    ∃ Ψ : ℝ → (Q.Carrier ≃ₘ⟮Q.model, Q.model⟯ Q.Carrier),
      ContMDiff (Q.model.prod 𝓘(ℝ, ℝ)) Q.model ∞ (fun x : Q.Carrier × ℝ => Ψ x.2 x.1) ∧
      (∀ x, Ψ 0 x = x) ∧
      (∃ U : Set Q.Carrier, IsOpen U ∧ Q.model.boundary Q.Carrier ⊆ U ∧
        ∀ t, ∀ x ∈ U, Ψ t x = x) ∧
      ∃ (j : Fin R.components.count) (b : (R.fibration j).base.Carrier),
        range (Ψ 1 ∘ c) ⊆ (R.reconstruction ∘ R.pairing.quotientMap) ''
          ((Subtype.val '' (TopologicalSpace.Opens.comap (R.fibration j).projection
              ((R.fibration j).neighborhood b) : Set (R.components.piece j))) ∩
            (R.cutCarrier.interior : Set R.cutCarrier.Carrier)) := by
  have hcI' : ∀ x, Q.model.IsInteriorPoint (c x) := fun x => hcI ⟨x, rfl⟩
  have _ : IsManifold Q.model ∞ Q.Carrier := Q.smooth
  obtain ⟨φ₀, hφ₀, hφ₀I, hφ₀c⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_ballChart_of_closedCell_interior (m := 2) c
      hc.contMDiff hc.isEmbedding.injective
      (fun x =>
        have hinj : Injective (mfderiv (𝓡∂ 3) Q.model c x) :=
          hc.isImmersion.mfderiv_injective (by simp) x
        ⟨hinj, LinearMap.injective_iff_surjective.mp
          (show Injective (mfderiv (𝓡∂ 3) Q.model c x).toLinearMap from hinj)⟩)
      hcI'
  obtain ⟨j, b, hOpen, hne⟩ := exists_capRelocationTarget_inter_interior R
  obtain ⟨Ψ, hΨ, hΨ0, ⟨K, hK, hKI, hfix⟩, hA⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_interiorIsotopy_image_subset_of_ballChart φ₀ hφ₀ hφ₀I
      (isOpen_capRelocationTarget R j b) hne
  refine ⟨Ψ, hΨ.comp (contMDiff_snd.prodMk contMDiff_fst), fun x => by rw [hΨ0]; rfl,
    ⟨Kᶜ, hK.isClosed.isOpen_compl, fun x hx hxK => ?_, fun t x hx => hfix t x hx⟩, j, b, ?_⟩
  · exact ((Q.model.isBoundaryPoint_iff_not_isInteriorPoint x).mp hx) (hKI hxK)
  · rintro _ ⟨x, rfl⟩
    apply hA
    refine ⟨c x, ⟨x.val, mem_closedBall_zero_iff.mpr x.property, hφ₀c x⟩, rfl⟩

end Cap

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
