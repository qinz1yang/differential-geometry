module

public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalCompactHomology
public import DifferentialGeometry.Topology.ThreeManifold.ChartLocalOrientation

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits Set ContinuousMap
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold
universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M]
  [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M] [T2Space M]

omit [T2Space M] in
private theorem localOrientationClass_chart_normalization_of_chart_eq
    {o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M} {x : M} (S : DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedChartSimplex o x) (e : OpenPartialHomeomorph M DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace)
    (he : S.chart = e) (hx : x ∈ e.source) :
    let eU := e.trans
      (Homeomorph.ulift (X := DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace) : liftedSphereSpace.{u} 1 ≃ₜ DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace).symm.toOpenPartialHomeomorph
    let _ : T1Space M := ChartedSpace.t1Space DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M
    integralRelativeHomologyMap 3 (toContinuousMap (Homeomorph.subRight (eU x)))
      (show MapsTo (Homeomorph.subRight (eU x)) ({eU x}ᶜ : Set (liftedSphereSpace.{u} 1))
        ({0}ᶜ : Set (liftedSphereSpace.{u} 1)) from fun _ hz => sub_ne_zero.mpr hz)
      ((integralLocalHomologyOpenPartialHomeomorphIso 3 eU x
        (show x ∈ eU.source from ⟨hx, Set.mem_univ _⟩)).hom.hom
        (DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x)) = DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexClass.{u} := by
  subst e
  exact S.localOrientationClass_chart_normalization

private theorem localOrientationClass_locally_realized_of_chart_neighborhood
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (p : M)
    (e : OpenPartialHomeomorph M DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace) (U : Set M) (hU : IsOpen U) (hpU : p ∈ U)
    (hchart : ∀ y ∈ U, ∃ S : DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedChartSimplex o y, S.chart = e) :
    ∃ L : Set M, IsCompact L ∧ p ∈ interior L ∧
      ∃ a : integralRelativeHomology 3 Lᶜ, ∀ y (hy : y ∈ L),
        integralRelativeHomologyMap 3 (ContinuousMap.id M)
          (show Lᶜ ⊆ ({y}ᶜ : Set M) from
            compl_subset_compl.mpr (singleton_subset_iff.mpr hy)) a = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o y := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M
  let eU := e.trans
    (Homeomorph.ulift (X := DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace) : liftedSphereSpace.{u} 1 ≃ₜ DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace).symm.toOpenPartialHomeomorph
  obtain ⟨S, hS⟩ := hchart p hpU
  have hp : p ∈ eU.source := by
    exact ⟨hS ▸ S.center_mem, Set.mem_univ _⟩
  obtain ⟨K, hKs, hK, hpK, a, ha, _⟩ := exists_compact_chart_neighborhood_class 3 eU p hp
    DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexClass.{u}
  obtain ⟨L, hL, hpL, hLU⟩ := exists_compact_between isCompact_singleton
    (isOpen_interior.inter hU) (singleton_subset_iff.mpr ⟨hpK, hpU⟩)
  have hLK : L ⊆ K := hLU.trans (inter_subset_left.trans interior_subset)
  let hKL : MapsTo (ContinuousMap.id M) Kᶜ Lᶜ := compl_subset_compl.mpr hLK
  let b := integralRelativeHomologyMap 3 (ContinuousMap.id M) hKL a
  refine ⟨L, hL, hpL (mem_singleton p), b, ?_⟩
  intro y hy
  obtain ⟨T, hT⟩ := hchart y (hLU hy).2
  let J := integralLocalHomologyOpenPartialHomeomorphIso 3 eU y (hKs (hLK hy))
  let Z := integralRelativeHomologyHomeomorphIso 3 (Homeomorph.subRight (eU y))
    ({eU y}ᶜ : Set (liftedSphereSpace.{u} 1)) ({0}ᶜ : Set (liftedSphereSpace.{u} 1))
    (fun _ hz => sub_ne_zero.mpr hz)
    (fun z hz heq => by
      apply hz
      change z + eU y = eU y at heq
      exact add_right_cancel (heq.trans (zero_add _).symm))
  apply (J ≪≫ Z).toLinearEquiv.injective
  change Z.hom.hom (J.hom.hom _) = Z.hom.hom (J.hom.hom (DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o y))
  have hpoint := localOrientationClass_chart_normalization_of_chart_eq T e hT
    (show y ∈ e.source from (hKs (hLK hy)).1)
  rw [show Z.hom.hom (J.hom.hom (DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o y)) =
    DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexClass.{u} from hpoint]
  let hLy : MapsTo (ContinuousMap.id M) Lᶜ ({y}ᶜ : Set M) :=
    compl_subset_compl.mpr (singleton_subset_iff.mpr hy)
  have hcomp := LinearMap.congr_fun (integralRelativeHomologyMap_comp 3
    (ContinuousMap.id M) (ContinuousMap.id M) hKL hLy) a
  exact (congrArg (fun c => Z.hom.hom (J.hom.hom c)) hcomp.symm).trans (ha y (hLK hy))

theorem localOrientationClass_locally_realized (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (p : M) :
    ∃ L : Set M, IsCompact L ∧ p ∈ interior L ∧
      ∃ a : integralRelativeHomology 3 Lᶜ, ∀ y (hy : y ∈ L),
        integralRelativeHomologyMap 3 (ContinuousMap.id M)
          (show Lᶜ ⊆ ({y}ᶜ : Set M) from
            compl_subset_compl.mpr (singleton_subset_iff.mpr hy)) a = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o y := by
  obtain ⟨e, U, hU, hpU, hchart⟩ := DifferentialGeometry.RicciFlow.Surgery.Topology.exists_open_orientedChartSimplex o p
  exact localOrientationClass_locally_realized_of_chart_neighborhood o p e U hU hpU hchart

end DifferentialGeometry.Topology.ThreeManifold
