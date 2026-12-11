module

public import DifferentialGeometry.Topology.Manifold.InvarianceOfDomainManifold
public import DifferentialGeometry.Topology.Manifold.HalfLine
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicDeepFun
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.CollarInterior
public import DifferentialGeometry.Topology.Manifold.Boundary.Collar
public import DifferentialGeometry.Topology.Manifold.CollarStretch
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Hyperbolic.HyperbolicTruncation
  DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.Geometry.Hyperbolic.HyperbolicTruncation

variable {H : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation H)

def boundaryBicollarCoordinateDomain : TopologicalSpace.Opens (Topology.Torus × ℝ) :=
  ⟨{y | -1 < y.2 ∧ y.2 < 1}, (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_const)⟩

def boundaryBicollarCoordinate (k : Fin T.count) (y : Topology.Torus × ℝ) : H.Carrier :=
  open Classical in
  if 0 ≤ y.2 then T.cuspMap k (y.1, halfSpaceOneLift y.2)
  else T.inclusion (T.boundary.collar k (y.1, halfSpaceOneLift (-y.2)))

theorem boundaryBicollarCoordinate_zero (k : Fin T.count) (x : Topology.Torus) :
    boundaryBicollarCoordinate T k (x, 0) = T.cuspMap k (x, halfZero) := by
  classical
  have h : halfSpaceOneLift 0 = halfZero := by
    apply Subtype.ext; ext j; rw [Subsingleton.elim j 0]
    change max (0 : ℝ) 0 = 0
    exact max_self 0
  simp [boundaryBicollarCoordinate, h]

theorem boundaryBicollarCoordinate_of_nonneg (k : Fin T.count) {y : Topology.Torus × ℝ} (hy : 0 ≤ y.2) :
    boundaryBicollarCoordinate T k y = T.cuspMap k (y.1, halfSpaceOneLift y.2) := by
  classical
  simp [boundaryBicollarCoordinate, hy]

theorem boundaryBicollarCoordinate_of_neg (k : Fin T.count) {y : Topology.Torus × ℝ} (hy : y.2 < 0) :
    boundaryBicollarCoordinate T k y = T.inclusion (T.boundary.collar k (y.1, halfSpaceOneLift (-y.2))) := by
  classical
  simp [boundaryBicollarCoordinate, not_le.mpr hy]

theorem continuous_boundaryBicollarCoordinate (k : Fin T.count) :
    Continuous fun z : boundaryBicollarCoordinateDomain => boundaryBicollarCoordinate T k z.val := by
  classical
  have hpos : Continuous fun z : boundaryBicollarCoordinateDomain =>
      T.cuspMap k (z.val.1, halfSpaceOneLift z.val.2) :=
    (T.cuspEmbedding k).contMDiff.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (Topology.Manifold.continuous_lift.comp (continuous_snd.comp continuous_subtype_val)))
  have hneg : Continuous fun z : boundaryBicollarCoordinateDomain =>
      T.inclusion (T.boundary.collar k (z.val.1, halfSpaceOneLift (-z.val.2))) := by
    refine T.inclusion.continuous.comp ?_
    have hc : ContinuousOn (T.boundary.collar k) (T.boundary.collar k).source :=
      (T.boundary.collar k).contMDiffOn.continuousOn
    refine hc.comp_continuous
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (Topology.Manifold.continuous_lift.comp (continuous_snd.comp continuous_subtype_val).neg))
      fun z => ?_
    rw [T.boundary.source_eq]
    have h1 : z.val.2 < 1 := z.2.2
    have h2 : -1 < z.val.2 := z.2.1
    change max (-z.val.2) 0 < 1
    exact max_lt (by linarith) one_pos
  have h := Continuous.if_le (f := fun _ : boundaryBicollarCoordinateDomain => (0 : ℝ)) (g := fun z => z.val.2)
    (f' := fun z : boundaryBicollarCoordinateDomain => T.cuspMap k (z.val.1, halfSpaceOneLift z.val.2))
    (g' := fun z : boundaryBicollarCoordinateDomain =>
      T.inclusion (T.boundary.collar k (z.val.1, halfSpaceOneLift (-z.val.2))))
    hpos hneg continuous_const (continuous_snd.comp continuous_subtype_val) (fun z hz => by
      have h0 : z.val.2 = 0 := hz.symm
      have hl : halfSpaceOneLift z.val.2 = halfZero := by
        rw [h0]
        apply Subtype.ext; ext j; rw [Subsingleton.elim j 0]
        change max (0 : ℝ) 0 = 0
        exact max_self 0
      have hl' : halfSpaceOneLift (-z.val.2) = halfZero := by
        rw [h0, neg_zero]
        apply Subtype.ext; ext j; rw [Subsingleton.elim j 0]
        change max (0 : ℝ) 0 = 0
        exact max_self 0
      change T.cuspMap k (z.val.1, halfSpaceOneLift z.val.2) =
        T.inclusion (T.boundary.collar k (z.val.1, halfSpaceOneLift (-z.val.2)))
      rw [hl, hl', T.cusp_zero]
      rfl)
  convert h using 2 with z
  classical
  by_cases hz : 0 ≤ z.val.2
  · simp [boundaryBicollarCoordinate, hz]
  · simp [boundaryBicollarCoordinate, hz]

theorem injective_boundaryBicollarCoordinate (k : Fin T.count) :
    Injective fun z : boundaryBicollarCoordinateDomain => boundaryBicollarCoordinate T k z.val := by
  classical
  have hsrc : ∀ {t : ℝ}, t < 0 → -1 < t → (halfSpaceOneLift (-t)).val 0 < 1 := by
    intro t ht h1
    rw [DifferentialGeometry.Topology.Manifold.lift_val_of_nonneg (by linarith)]; linarith
  intro z z' h
  obtain ⟨⟨y1, y2⟩, hz1, hz2⟩ := z
  obtain ⟨⟨y1', y2'⟩, hz1', hz2'⟩ := z'
  simp only at hz1 hz2 hz1' hz2' h
  apply Subtype.ext
  by_cases h0 : 0 ≤ y2 <;> by_cases h0' : 0 ≤ y2'
  · rw [boundaryBicollarCoordinate_of_nonneg T k (by exact h0), boundaryBicollarCoordinate_of_nonneg T k (by exact h0')] at h
    have := (T.cuspEmbedding k).isEmbedding.injective h
    have e1 : y1 = y1' := congrArg Prod.fst this
    have e2 := congrArg (fun u : EuclideanHalfSpace 1 => u.val 0) (congrArg Prod.snd this)
    change (halfSpaceOneLift y2).val 0 = (halfSpaceOneLift y2').val 0 at e2
    rw [DifferentialGeometry.Topology.Manifold.lift_val_of_nonneg h0, DifferentialGeometry.Topology.Manifold.lift_val_of_nonneg h0'] at e2
    exact Prod.ext e1 e2
  · exfalso
    rw [boundaryBicollarCoordinate_of_nonneg T k (by exact h0), boundaryBicollarCoordinate_of_neg T k (by exact not_le.mp h0')] at h
    exact inclusion_collar_not_mem_range T k k (hsrc (not_le.mp h0') hz1')
      (halfSpaceOneLift_coord_pos (by linarith [not_le.mp h0'])) y1' ⟨_, h⟩
  · exfalso
    rw [boundaryBicollarCoordinate_of_neg T k (by exact not_le.mp h0), boundaryBicollarCoordinate_of_nonneg T k (by exact h0')] at h
    exact inclusion_collar_not_mem_range T k k (hsrc (not_le.mp h0) hz1)
      (halfSpaceOneLift_coord_pos (by linarith [not_le.mp h0])) y1 ⟨_, h.symm⟩
  · rw [boundaryBicollarCoordinate_of_neg T k (by exact not_le.mp h0), boundaryBicollarCoordinate_of_neg T k (by exact not_le.mp h0')] at h
    have hc := T.embedding.isEmbedding.injective h
    have hsa : (y1, halfSpaceOneLift (-y2)) ∈ (T.boundary.collar k).source := by
      rw [T.boundary.source_eq]; exact hsrc (not_le.mp h0) hz1
    have hsb : (y1', halfSpaceOneLift (-y2')) ∈ (T.boundary.collar k).source := by
      rw [T.boundary.source_eq]; exact hsrc (not_le.mp h0') hz1'
    have := (T.boundary.collar k).toPartialEquiv.injOn hsa hsb hc
    have e1 : y1 = y1' := congrArg Prod.fst this
    have e2 := congrArg (fun u : EuclideanHalfSpace 1 => u.val 0) (congrArg Prod.snd this)
    change (halfSpaceOneLift (-y2)).val 0 = (halfSpaceOneLift (-y2')).val 0 at e2
    rw [DifferentialGeometry.Topology.Manifold.lift_val_of_nonneg (by linarith [not_le.mp h0]), DifferentialGeometry.Topology.Manifold.lift_val_of_nonneg (by linarith [not_le.mp h0'])] at e2
    exact Prod.ext e1 (by linarith)

end DifferentialGeometry.Geometry.Hyperbolic.HyperbolicTruncation
