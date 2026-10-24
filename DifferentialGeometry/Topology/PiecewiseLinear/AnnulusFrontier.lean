import DifferentialGeometry.External.Schoenflies.MatchedArc
import DifferentialGeometry.Topology.Connected.TwoComponentPartition
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryDiskPersistence
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryInwardPush
import DifferentialGeometry.Topology.PiecewiseLinear.ChartLocalApproximation
import DifferentialGeometry.Topology.PiecewiseLinear.CircleArcs
import DifferentialGeometry.Topology.PiecewiseLinear.CompactRelativeApproximation
import DifferentialGeometry.Topology.PiecewiseLinear.FiniteGraphCircles
import DifferentialGeometry.Topology.PiecewiseLinear.InwardPushComposition
import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SurfaceNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.PLSphereLocallyPlanar
import DifferentialGeometry.Topology.PiecewiseLinear.PieceInclusion
import DifferentialGeometry.Topology.PiecewiseLinear.AnnulusDiskLocalization
import DifferentialGeometry.Topology.PiecewiseLinear.Section34Endpoint
import DifferentialGeometry.Topology.PiecewiseLinear.TaperedInwardPush
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.Frontier

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem frontier_range_cylinder_eq {E M N : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [CompactSpace M] [ChartedSpace E (M × ℝ)]
    [TopologicalSpace N] [T2Space N] [ChartedSpace E N]
    (g : M × unitInterval → N) (hg : Continuous g) (hinj : Function.Injective g) :
    frontier (range g) =
      g '' {p | (p.2 : ℝ) = 0} ∪ g '' {p | (p.2 : ℝ) = 1} := by
  exact DifferentialGeometry.Topology.Manifold.frontier_range_prod_Icc_eq
    (E := E) (M := M) (N := N) g hg hinj

theorem IsAnnulusOn.frontier_eq_ends {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {A A₀ A₁ : Set M}
    (hA : IsAnnulusOn A A₀ A₁) : frontier A = A₀ ∪ A₁ := by
  let E := EuclideanSpace ℝ (Fin 1) × ℝ
  let C := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [E, Module.finrank_prod])
  let _ : ChartedSpace E (C × ℝ) := prodChartedSpace _ _ _ _
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) E := e.symm.toHomeomorph.chartedSpace
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (C × ℝ) :=
    ChartedSpace.comp _ E (C × ℝ)
  obtain ⟨φ, h₀, h₁⟩ := hA
  let g : C × unitInterval → M := fun p => (φ p).val
  have hg : Continuous g := continuous_subtype_val.comp φ.continuous
  have hi : Function.Injective g := Subtype.val_injective.comp φ.injective
  have hrange : range g = A := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact (φ p).property
    · intro hx
      obtain ⟨p, hp⟩ := φ.surjective ⟨x, hx⟩
      exact ⟨p, congrArg Subtype.val hp⟩
  rw [← hrange]
  simpa only [g, image_image, h₀, h₁] using
    DifferentialGeometry.Topology.Manifold.frontier_range_prod_Icc_eq
      (E := EuclideanSpace ℝ (Fin 2)) g hg hi

theorem IsAnnulusOn.ends_disjoint_interior_of_inter {M : Type*}
    [TopologicalSpace M] [T2Space M] {A A₀ A₁ S T : Set M}
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (hA : IsAnnulusOn A A₀ A₁) (hAT : A = S ∩ T) : Disjoint (A₀ ∪ A₁) (interior T) := by
  have hAS : A ⊆ S := hAT ▸ inter_subset_left
  have hfront := (hA.preimage_subtype hAS).frontier_eq_ends
  have hsub : (Subtype.val : S → M) ⁻¹' interior T ⊆ Subtype.val ⁻¹' A := by
    intro x hx
    rw [hAT]
    exact ⟨x.2, interior_subset hx⟩
  have hint := interior_maximal hsub (isOpen_interior.preimage continuous_subtype_val)
  refine disjoint_left.mpr ?_
  intro x hx hxT
  have hxS : x ∈ S := hAS ((union_subset hA.first_subset hA.second_subset) hx)
  have hxfront : (⟨x, hxS⟩ : S) ∈ frontier ((Subtype.val : S → M) ⁻¹' A) := by
    rw [hfront]
    exact hx
  exact hxfront.2 (hint hxT)

theorem IsAnnulusOn.disjoint_ends_of_subset {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    {A A₀ A₁ B B₀ B₁ : Set M} (hA : IsAnnulusOn A A₀ A₁) (hB : IsAnnulusOn B B₀ B₁)
    (hAB : A ⊆ B) (hends : Disjoint (A₀ ∪ A₁) (B₀ ∪ B₁)) : Disjoint A (B₀ ∪ B₁) := by
  refine disjoint_left.mpr ?_
  intro x hxA hxB
  have hxfrontB : x ∈ frontier B := hB.frontier_eq_ends.symm ▸ hxB
  have hxfrontA : x ∈ frontier A :=
    ⟨subset_closure hxA, fun hx => hxfrontB.2 (interior_mono hAB hx)⟩
  exact disjoint_left.mp hends (hA.frontier_eq_ends ▸ hxfrontA) hxB

theorem IsAnnulusOn.disjoint_ends_of_subset_within {M : Type*}
    [TopologicalSpace M] [T2Space M] {A A₀ A₁ B B₀ B₁ S : Set M}
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (hA : IsAnnulusOn A A₀ A₁) (hB : IsAnnulusOn B B₀ B₁) (hBS : B ⊆ S)
    (hAB : A ⊆ B) (hends : Disjoint (A₀ ∪ A₁) (B₀ ∪ B₁)) : Disjoint A (B₀ ∪ B₁) := by
  have hsub : (Subtype.val : S → M) ⁻¹' A ⊆ Subtype.val ⁻¹' B := fun _ hx => hAB hx
  have hdis := (hA.preimage_subtype (hAB.trans hBS)).disjoint_ends_of_subset
    (hB.preimage_subtype hBS) hsub
    (disjoint_left.mpr fun _ hx hy => disjoint_left.mp hends hx hy)
  refine disjoint_left.mpr fun x hx hy => ?_
  have hx' : (⟨x, hBS (hAB hx)⟩ : S) ∈ (Subtype.val : S → M) ⁻¹' A := hx
  exact disjoint_left.mp hdis hx' hy

end DifferentialGeometry.Topology.PiecewiseLinear
