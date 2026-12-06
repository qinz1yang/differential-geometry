module

public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ManifoldFundamentalClass
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalCompactHomology
public import DifferentialGeometry.Topology.Homology.PositiveAffineNormalization
public import DifferentialGeometry.Topology.Homology.SimplexDegreeNaturality
public import DifferentialGeometry.Topology.Homology.EuclideanSimplexGenerator
public import DifferentialGeometry.Topology.Homology.EuclideanLocalTop
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Set ContinuousMap
open DifferentialGeometry.Topology
open Convexity.StdSimplex (coordinateSet coordinateHomeomorph coordinateEquiv)
open scoped ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] {o : TangentOrientationSection M} {x : M}

def OrientedChartSimplex.localHomologyNormalizationIso
    (S : OrientedChartSimplex o x) :
    integralLocalHomology 3 x ≅ integralLocalHomology 3 (0 : liftedSphereSpace.{u} 1) := by
  let _ : T1Space M := ChartedSpace.t1Space ThreeSpace M
  let e := S.chart.trans
    (Homeomorph.ulift (X := ThreeSpace) : liftedSphereSpace.{u} 1 ≃ₜ ThreeSpace).symm.toOpenPartialHomeomorph
  have hx : x ∈ e.source := ⟨S.center_mem, Set.mem_univ _⟩
  let N : liftedSphereSpace.{u} 1 ≃ₜ liftedSphereSpace.{u} 1 :=
    (Homeomorph.addRight (-(e x))).trans
      (Homeomorph.smulOfNeZero S.radius⁻¹ (inv_ne_zero (ne_of_gt S.radius_pos)))
  have hN : N (e x) = 0 := by
    change S.radius⁻¹ • (e x - e x) = 0
    rw [sub_self, smul_zero]
  exact integralLocalHomologyOpenPartialHomeomorphIso 3 e x hx ≪≫
    integralRelativeHomologyHomeomorphIso 3 N ({e x}ᶜ : Set (liftedSphereSpace.{u} 1))
      ({0}ᶜ : Set (liftedSphereSpace.{u} 1))
      (fun _ hy heq => hy (N.injective (heq.trans hN.symm)))
      (fun y hy heq => hy ((N.apply_symm_apply y).symm.trans ((congrArg N heq).trans hN)))

theorem OrientedChartSimplex.localHomologyNormalizationIso_localOrientationClass
    (S : OrientedChartSimplex o x) :
    S.localHomologyNormalizationIso.hom.hom (localOrientationClass o x) =
      euclideanStandardSimplexClass.{u} := by
  let _ : T1Space M := ChartedSpace.t1Space ThreeSpace M
  let e := S.chart.trans
    (Homeomorph.ulift (X := ThreeSpace) : liftedSphereSpace.{u} 1 ≃ₜ ThreeSpace).symm.toOpenPartialHomeomorph
  have hx : x ∈ e.source := ⟨S.center_mem, Set.mem_univ _⟩
  let σ := S.simplex.comp
    ⟨(coordinateHomeomorph ℝ _).symm, (coordinateHomeomorph ℝ _).symm.continuous⟩
  have hσsource : ∀ q : coordinateSet ℝ (Fin 4), σ q ∈ e.source :=
    fun q => ⟨S.chart.map_target (S.simplex_inside _), Set.mem_univ _⟩
  have hσ : ∀ (i : Fin 4) (q : coordinateSet ℝ (Fin 3)),
      σ (SimplexDegree.orientedSimplexFace i q) ≠ x := by
    intro i q heq
    let t := (coordinateHomeomorph ℝ _).symm (SimplexDegree.orientedSimplexFace i q)
    have h := congrArg S.chart heq
    change S.chart (S.chart.symm (S.chart x + S.radius • positiveTetrahedron t)) =
      S.chart x at h
    rw [S.chart.right_inv (S.simplex_inside t)] at h
    have hs : S.radius • positiveTetrahedron t = 0 :=
      add_left_cancel (h.trans (add_zero _).symm)
    apply SimplexDegree.standardTetrahedronSimplex_face_ne_zero.{u} i q
    exact congrArg ULift.up ((smul_eq_zero.mp hs).resolve_left (ne_of_gt S.radius_pos))
  have hσround :
      σ.comp ⟨coordinateEquiv ℝ _, (coordinateHomeomorph ℝ _).continuous⟩ = S.simplex := by
    ext q
    rfl
  have hclass : localOrientationClass o x = SimplexDegree.simplexLocalClass x σ hσ := by
    rw [← localOrientationClass_spec o x S]
    unfold SimplexDegree.simplexLocalClass SimplexDegree.integralSimplexChain
    simp only [hσround]
    rfl
  let σE : C(coordinateSet ℝ (Fin 4), liftedSphereSpace.{u} 1) :=
    ⟨fun q => e (σ q), e.continuousOn.comp_continuous σ.continuous hσsource⟩
  have hσE : ∀ (i : Fin 4) (q : coordinateSet ℝ (Fin 3)),
      σE (SimplexDegree.orientedSimplexFace i q) ≠ e x :=
    fun i q h => hσ i q (e.injOn (hσsource _) hx h)
  let N : liftedSphereSpace.{u} 1 ≃ₜ liftedSphereSpace.{u} 1 :=
    (Homeomorph.addRight (-(e x))).trans
      (Homeomorph.smulOfNeZero S.radius⁻¹ (inv_ne_zero (ne_of_gt S.radius_pos)))
  have hN : N (e x) = 0 := by
    change S.radius⁻¹ • (e x - e x) = 0
    rw [sub_self, smul_zero]
  have hNmap : MapsTo N ({e x}ᶜ : Set (liftedSphereSpace.{u} 1))
      ({0}ᶜ : Set (liftedSphereSpace.{u} 1)) :=
    fun _ hy heq => hy (N.injective (heq.trans hN.symm))
  have hNinv : MapsTo N.symm ({0}ᶜ : Set (liftedSphereSpace.{u} 1))
      ({e x}ᶜ : Set (liftedSphereSpace.{u} 1)) :=
    fun y hy heq => hy ((N.apply_symm_apply y).symm.trans ((congrArg N heq).trans hN))
  change (integralRelativeHomologyHomeomorphIso 3 N _ _ hNmap hNinv).hom.hom
    ((integralLocalHomologyOpenPartialHomeomorphIso 3 e x hx).hom.hom
      (localOrientationClass o x)) = _
  rw [hclass,
    SimplexDegree.integralLocalHomologyOpenPartialHomeomorphIso_simplexLocalClass
      e x hx σ hσsource hσ]
  change (integralRelativeHomologyHomeomorphIso 3 N _ _ hNmap hNinv).hom.hom
    (SimplexDegree.simplexLocalClass (e x) σE hσE) = _
  change integralRelativeHomologyMap 3 (⟨N, N.continuous⟩ : C(liftedSphereSpace.{u} 1, liftedSphereSpace.{u} 1)) hNmap
    (SimplexDegree.simplexLocalClass (e x) σE hσE) = _
  rw [SimplexDegree.integralRelativeHomologyMap_simplexLocalClass]
  have hσN : (⟨N, N.continuous⟩ : C(liftedSphereSpace.{u} 1, liftedSphereSpace.{u} 1)).comp σE =
      SimplexDegree.standardTetrahedronSimplex := by
    apply ContinuousMap.ext
    intro q
    let t := (coordinateHomeomorph ℝ _).symm q
    change (ULift.up (S.radius⁻¹ •
      (S.chart (S.chart.symm (S.chart x + S.radius • positiveTetrahedron t)) - S.chart x)) :
      liftedSphereSpace.{u} 1) = ULift.up (positiveTetrahedron t)
    rw [S.chart.right_inv (S.simplex_inside t), add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ (ne_of_gt S.radius_pos), one_smul]
  simp only [hσN]
  unfold SimplexDegree.simplexLocalClass SimplexDegree.integralSimplexChain
    euclideanStandardSimplexClass simplexLocalClass
  congr 1

theorem OrientedChartSimplex.localOrientationClass_chart_normalization
    (S : OrientedChartSimplex o x) :
    let e := S.chart.trans
      (Homeomorph.ulift (X := ThreeSpace) : liftedSphereSpace.{u} 1 ≃ₜ ThreeSpace).symm.toOpenPartialHomeomorph
    let _ : T1Space M := ChartedSpace.t1Space ThreeSpace M
    integralRelativeHomologyMap 3 (ContinuousMap.ofClass (Homeomorph.addRight (-(e x))))
      (show MapsTo (Homeomorph.addRight (-(e x))) ({e x}ᶜ : Set (liftedSphereSpace.{u} 1))
        ({0}ᶜ : Set (liftedSphereSpace.{u} 1)) from fun _ hz => sub_ne_zero.mpr hz)
      ((integralLocalHomologyOpenPartialHomeomorphIso 3 e x
        (show x ∈ e.source from ⟨S.center_mem, Set.mem_univ _⟩)).hom.hom
        (localOrientationClass o x)) = euclideanStandardSimplexClass.{u} := by
  let _ : T1Space M := ChartedSpace.t1Space ThreeSpace M
  let e := S.chart.trans
    (Homeomorph.ulift (X := ThreeSpace) : liftedSphereSpace.{u} 1 ≃ₜ ThreeSpace).symm.toOpenPartialHomeomorph
  have h := S.localHomologyNormalizationIso_localOrientationClass
  change integralRelativeHomologyMap 3
    (ContinuousMap.ofClass ((Homeomorph.addRight (-(e x))).trans
      (Homeomorph.smulOfNeZero S.radius⁻¹ (inv_ne_zero (ne_of_gt S.radius_pos)))))
    (show MapsTo (fun y : liftedSphereSpace.{u} 1 => S.radius⁻¹ • (y - e x))
      ({e x}ᶜ : Set (liftedSphereSpace.{u} 1)) ({0}ᶜ : Set (liftedSphereSpace.{u} 1)) from
      fun _ hy hz => hy (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left
        (inv_ne_zero (ne_of_gt S.radius_pos)))))
    ((integralLocalHomologyOpenPartialHomeomorphIso 3 e x
      (show x ∈ e.source from ⟨S.center_mem, Set.mem_univ _⟩)).hom.hom
      (localOrientationClass o x)) = _ at h
  rw [integralRelativeHomologyMap_smul_sub_eq_sub 3 (e x) (inv_pos.mpr S.radius_pos)] at h
  exact h

end DifferentialGeometry.RicciFlow.Surgery.Topology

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
    integralRelativeHomologyMap 3 (ContinuousMap.ofClass (Homeomorph.subRight (eU x)))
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
  obtain ⟨e, U, hU, hpU, hchart⟩ := ThreeManifold.exists_open_orientedChartSimplex o p
  exact localOrientationClass_locally_realized_of_chart_neighborhood o p e U hU hpU hchart

end DifferentialGeometry.Topology.ThreeManifold

noncomputable section

open scoped ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M]
    [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M]

private theorem euclideanStandardSimplexClass_eq_or_eq_neg_generator :
    DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexClass.{u} =
        DifferentialGeometry.Topology.integralEuclideanLocalTopGenerator
          (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 1
          (DifferentialGeometry.Topology.liftedSphereSpace_finrank 1) 0 ∨
      DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexClass.{u} =
        -DifferentialGeometry.Topology.integralEuclideanLocalTopGenerator
          (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 1
          (DifferentialGeometry.Topology.liftedSphereSpace_finrank 1) 0 := by
  let E := DifferentialGeometry.Topology.liftedSphereSpace.{u} 1
  let hd : Module.finrank ℝ E = 1 + 2 :=
    DifferentialGeometry.Topology.liftedSphereSpace_finrank 1
  let e := DifferentialGeometry.Topology.integralEuclideanLocalTopEquiv E 1 hd 0
  let g := DifferentialGeometry.Topology.integralEuclideanLocalTopGenerator E 1 hd 0
  have hgen : e g = 1 := by
    simpa only [e, g] using
      DifferentialGeometry.Topology.integralEuclideanLocalTopGenerator_coordinate E 1 hd 0
  have hu : IsUnit (e DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexClass.{u}) :=
    (DifferentialGeometry.RicciFlow.Surgery.Topology.isUnit_apply_iff_bijective_zsmul e DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexClass.{u}).mpr
      DifferentialGeometry.Topology.SimplexDegree.euclideanStandardSimplexClass_generator
  rcases Int.isUnit_iff.mp hu with h | h
  · left
    exact e.injective (by rw [h, hgen])
  · right
    exact e.injective (by rw [h, map_neg, hgen])

theorem localOrientationClass_generator (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (x : M) :
    Function.Bijective (fun z : ℤ => z • DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x) := by
  apply DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass_generator_of_euclideanStandardSimplex o x
  rcases euclideanStandardSimplexClass_eq_or_eq_neg_generator with h | h
  · rw [h]
    exact DifferentialGeometry.Topology.integralEuclideanLocalTopGenerator_zsmul_bijective
      (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 1
      (DifferentialGeometry.Topology.liftedSphereSpace_finrank 1) 0
  · rw [h]
    have hg := DifferentialGeometry.Topology.integralEuclideanLocalTopGenerator_zsmul_bijective
      (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 1
      (DifferentialGeometry.Topology.liftedSphereSpace_finrank 1) 0
    have hfun : (fun z : ℤ => z • -DifferentialGeometry.Topology.integralEuclideanLocalTopGenerator
        (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 1
        (DifferentialGeometry.Topology.liftedSphereSpace_finrank 1) 0) =
        (fun z : ℤ => z • DifferentialGeometry.Topology.integralEuclideanLocalTopGenerator
          (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 1
          (DifferentialGeometry.Topology.liftedSphereSpace_finrank 1) 0) ∘
          (fun z : ℤ => -z) := by
      funext z
      simp only [Function.comp_apply]
      rw [zsmul_neg, neg_zsmul]
    rw [hfun]
    exact hg.comp neg_bijective

end DifferentialGeometry.Topology.ThreeManifold

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Bundle Manifold Set
open scoped Simplicial Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

variable (X : Type u) [TopologicalSpace X]
variable {X} {Y : Type u} [TopologicalSpace Y]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M]
    [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M]
variable {o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M} {x : M}

variable [hT2 : T2Space M] [hCompact : CompactSpace M]
include hT2 hCompact

theorem exists_unique_fundamentalClass (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) :
    ∃! z : Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x := by
  let uliftChart := (Homeomorph.ulift (X := DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace)).symm.toOpenPartialHomeomorph
  let : ChartedSpace (ULift.{u} DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace) M :=
    { atlas := (fun e : OpenPartialHomeomorph M DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace => e.trans uliftChart) ''
        atlas DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M
      chartAt := fun x => (chartAt DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace x).trans uliftChart
      mem_chart_source := fun x => by
        rw [OpenPartialHomeomorph.trans_source]
        exact ⟨mem_chart_source DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace x, trivial⟩
      chart_mem_atlas := fun x => ⟨chartAt DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace x, chart_mem_atlas DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace x, rfl⟩ }
  exact DifferentialGeometry.Topology.exists_unique_absolute_class_of_locally_realized_family
    (E := ULift.{u} DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace) 3
    (by rw [(ULift.moduleEquiv (R := ℝ) (M := DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace)).finrank_eq]; simp)
    (DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o) (localOrientationClass_locally_realized o)

def fundamentalClass (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) : Topology.IntegralHomology M 3 :=
  Classical.choose (exists_unique_fundamentalClass o)

theorem fundamentalClass_local (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (x : M) :
    DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 (fundamentalClass o) = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x :=
  (Classical.choose_spec (exists_unique_fundamentalClass o)).1 x

variable [hConnected : ConnectedSpace M]
include hConnected

theorem fundamentalClass_generator (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) :
    Function.Bijective (fun z : ℤ => z • fundamentalClass o) := by
  let uliftChart := (Homeomorph.ulift (X := DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace)).symm.toOpenPartialHomeomorph
  let : ChartedSpace (ULift.{u} DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace) M :=
    { atlas := (fun e : OpenPartialHomeomorph M DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace => e.trans uliftChart) ''
        atlas DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M
      chartAt := fun x => (chartAt DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace x).trans uliftChart
      mem_chart_source := fun x => by
        rw [OpenPartialHomeomorph.trans_source]
        exact ⟨mem_chart_source DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace x, trivial⟩
      chart_mem_atlas := fun x => ⟨chartAt DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace x, chart_mem_atlas DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace x, rfl⟩ }
  obtain ⟨a, _, hu, ha, _⟩ :=
    DifferentialGeometry.Topology.exists_unique_absolute_generator_of_locally_realized_family
      (E := ULift.{u} DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace) 3
      (by rw [(ULift.moduleEquiv (R := ℝ) (M := DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace)).finrank_eq]; simp)
      (DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o) (localOrientationClass_generator o)
      (localOrientationClass_locally_realized o)
  rw [hu (fundamentalClass o) (fundamentalClass_local o)]
  exact ha

omit hT2 hCompact hConnected in
theorem exists_unique_fundamentalClass_of_exists (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M)
    (h : ∃ z : Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x)
    (hinj : ∃ x : M, Function.Injective (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3)) :
    ∃! z : Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z, hz, ?_⟩
  intro z' hz'
  obtain ⟨x, hx⟩ := hinj
  exact hx (by rw [hz, hz'])

omit hConnected in
theorem fundamentalClass_generator_of (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (x : M)
    (hlocal : Function.Bijective (fun z : ℤ => z • DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x))
    (hinj : Function.Injective (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3)) :
    Function.Bijective (fun z : ℤ => z • fundamentalClass o) := by
  let A : Topology.IntegralHomology M 3 →ₗ[ℤ] DifferentialGeometry.RicciFlow.Surgery.Topology.LocalIntegralHomology M x 3 :=
    (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3).hom
  have hA : ∀ z : ℤ, A (z • fundamentalClass o) = z • DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x := by
    intro z
    rw [map_zsmul, fundamentalClass_local]
  constructor
  · intro a b hab
    apply hlocal.injective
    have h := congrArg A hab
    rwa [hA, hA] at h
  · intro w
    obtain ⟨z, hz⟩ := hlocal.surjective (A w)
    exact ⟨z, hinj (hA z ▸ hz)⟩

def fundamentalClassEquiv (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) :
    ℤ ≃ₗ[ℤ] Topology.IntegralHomology M 3 :=
  (AddEquiv.ofBijective
    ({ toFun := fun z : ℤ => z • fundamentalClass o
       map_zero' := zero_zsmul (fundamentalClass o)
       map_add' := fun z w => add_zsmul (fundamentalClass o) z w } :
      ℤ →+ Topology.IntegralHomology M 3)
    (fundamentalClass_generator o)).toIntLinearEquiv

@[simp] theorem fundamentalClassEquiv_one (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) :
    fundamentalClassEquiv o 1 = fundamentalClass o := by
  change (1 : ℤ) • fundamentalClass o = fundamentalClass o
  exact one_smul ℤ (fundamentalClass o)

variable {N : Type u} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace N]
    [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]

def orientedDegree (oM : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (oN : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection N)
    (f : C(M, N)) : ℤ :=
  Classical.choose ((fundamentalClass_generator oN).surjective
    (Topology.integralHomologyMap 3 f (fundamentalClass oM)))

omit hConnected in
theorem orientedDegree_spec (oM : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (oN : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection N)
    (f : C(M, N)) :
    Topology.integralHomologyMap 3 f (fundamentalClass oM) =
      orientedDegree oM oN f • fundamentalClass oN :=
  (Classical.choose_spec ((fundamentalClass_generator oN).surjective
    (Topology.integralHomologyMap 3 f (fundamentalClass oM)))).symm

omit hConnected in
theorem orientedDegree_eq_iff (oM : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (oN : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection N)
    (f : C(M, N)) (d : ℤ) :
    orientedDegree oM oN f = d ↔
      Topology.integralHomologyMap 3 f (fundamentalClass oM) = d • fundamentalClass oN := by
  rw [orientedDegree_spec]
  exact (fundamentalClass_generator oN).injective.eq_iff.symm

end DifferentialGeometry.Topology.ThreeManifold
