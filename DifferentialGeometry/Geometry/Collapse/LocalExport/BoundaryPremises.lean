module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.FirstScaleEverywhere
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarLevelTorus
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspHeightDifferential
public import DifferentialGeometry.Geometry.Connection.Hessian.ChartEstimate
public import DifferentialGeometry.Topology.Manifold.SmoothApproximation.Boundary.RelativeEuclidean
public import DifferentialGeometry.Topology.Compactness.EventualLocality
public import DifferentialGeometry.Topology.Manifold.SmoothApproximation.Extension
public import DifferentialGeometry.Analysis.Calculus.SmoothApproximation.SmoothC2
public import DifferentialGeometry.Geometry.Collapse.CuspEmbeddingOpenImage
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarHeightGeometryCore
public import DifferentialGeometry.Topology.Manifold.Boundary.Collar

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature Bundle Manifold
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Collapse
universe u

structure BoundaryCollapsePremises (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) (K : ℕ) (A : ℝ → ℝ) (w₀ : ℝ) where
  cusp : NearlyCuspidalBoundary W g K w₀
  volume : boundaryVolumeCollapsed W g w₀
  derivatives : CurvatureRadius.VolumeScale.curvatureDerivativesControlled g K A w₀

namespace BoundaryCollapsePremises

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
  {K : ℕ} {A : ℝ → ℝ} {w₀ : ℝ}

theorem nonempty_iff :
    Nonempty (BoundaryCollapsePremises W g K A w₀) ↔ boundaryCollapseHypotheses W g K A w₀ :=
  ⟨fun ⟨P⟩ => ⟨⟨P.cusp⟩, P.volume, P.derivatives⟩,
    fun ⟨⟨B⟩, hv, hd⟩ => ⟨⟨B, hv, hd⟩⟩⟩

def ofHypotheses (h : boundaryCollapseHypotheses W g K A w₀) :
    BoundaryCollapsePremises W g K A w₀ :=
  Classical.choice (nonempty_iff.mpr h)

def weaken (P : BoundaryCollapsePremises W g K A w₀) {w₁ : ℝ} (hw : w₀ ≤ w₁) :
    BoundaryCollapsePremises W g K A w₁ where
  cusp := P.cusp.weaken hw
  volume := fun p hp => volumeCollapsedAtCurvatureScale_mono g hw p (P.volume p hp)
  derivatives := CurvatureRadius.curvatureDerivativesControlled_mono_threshold g K A hw P.derivatives

def restrictOrder (P : BoundaryCollapsePremises W g K A w₀) {K' : ℕ} (hK : K' ≤ K) :
    BoundaryCollapsePremises W g K' A w₀ where
  cusp := P.cusp.restrictOrder hK
  volume := P.volume
  derivatives := fun p w' hw' hwc r hr hR hv k hk q hq =>
    P.derivatives p w' hw' hwc r hr hR hv k (hk.trans hK) q hq

end BoundaryCollapsePremises

theorem mem_cuspDomain_halfZero (t : Topology.Torus) : ((t, halfZero) : CuspHalfSpace) ∈ cuspDomain := by
  change (halfZero : EuclideanHalfSpace 1).val 0 < cuspDepth
  rw [Topology.ThreeManifold.halfZero_coord, cuspDepth]
  norm_num

section PairCollar

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
  {K : ℕ} {δ : ℝ} {X : Set W.Carrier}

theorem CuspEmbedding.subset_boundary (e : CuspEmbedding W g K δ X) :
    X ⊆ W.model.boundary W.Carrier := by
  intro x hx
  rw [← e.boundary_image] at hx
  obtain ⟨t, rfl⟩ := hx
  exact (e.boundary_preimage (mem_cuspDomain_halfZero t)).mpr Topology.ThreeManifold.halfZero_coord

theorem CuspEmbedding.image_face_eq (e : CuspEmbedding W g K δ X) :
    e.toFun '' {p | p ∈ cuspDomain ∧ p.2.val 0 = 0} = X := by
  refine Eq.trans ?_ e.boundary_image
  ext x
  constructor
  · rintro ⟨p, ⟨-, hz⟩, rfl⟩
    refine ⟨p.1, ?_⟩
    rw [← GraphManifold.Seifert.TorusPresentation.eq_halfZero_of_coord hz]
  · rintro ⟨t, rfl⟩
    exact ⟨(t, halfZero), ⟨mem_cuspDomain_halfZero t, Topology.ThreeManifold.halfZero_coord⟩, rfl⟩

theorem CuspEmbedding.preimage_boundary_eq (e : CuspEmbedding W g K δ X) :
    {p | p ∈ cuspDomain ∧ e.toFun p ∈ W.model.boundary W.Carrier} =
      {p | p ∈ cuspDomain ∧ p.2.val 0 = 0} := by
  ext p
  exact ⟨fun h => ⟨h.1, (e.boundary_preimage h.1).mp h.2⟩,
    fun h => ⟨h.1, (e.boundary_preimage h.1).mpr h.2⟩⟩

theorem CuspEmbedding.notMem_boundary_of_depth_pos (e : CuspEmbedding W g K δ X)
    {p : CuspHalfSpace} (hp : p ∈ cuspDomain) (hz : 0 < p.2.val 0) :
    e.toFun p ∉ W.model.boundary W.Carrier :=
  fun hb => hz.ne' ((e.boundary_preimage hp).mp hb)

theorem CuspEmbedding.mem_interior_of_depth_pos (e : CuspEmbedding W g K δ X)
    {p : CuspHalfSpace} (hp : p ∈ cuspDomain) (hz : 0 < p.2.val 0) :
    e.toFun p ∈ W.model.interior W.Carrier :=
  (W.model.isInteriorPoint_iff_not_isBoundaryPoint (e.toFun p)).mpr
    (e.notMem_boundary_of_depth_pos hp hz)

end PairCollar

section Centres

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
  {K : ℕ} {δ : ℝ}

theorem NearlyCuspidalBoundary.boundary_nonempty (B : NearlyCuspidalBoundary W g K δ) :
    (W.model.boundary W.Carrier).Nonempty := by
  obtain ⟨x, hx⟩ := (B.connected ⟨0, B.count_pos⟩).nonempty
  exact ⟨x, B.covers ▸ Set.mem_iUnion.mpr ⟨_, hx⟩⟩

theorem NearlyCuspidalBoundary.exists_face_of_mem_boundary (B : NearlyCuspidalBoundary W g K δ)
    {x : W.Carrier} (hx : x ∈ W.model.boundary W.Carrier) :
    ∃ (i : Fin B.count) (t : Topology.Torus), x ∈ B.component i ∧ (B.collar i).toFun (t, halfZero) = x := by
  rw [← B.covers] at hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  have hi' := hi
  rw [← (B.collar i).boundary_image] at hi'
  obtain ⟨t, ht⟩ := hi'
  exact ⟨i, t, hi, ht⟩

theorem NearlyCuspidalBoundary.eq_of_mem_component (B : NearlyCuspidalBoundary W g K δ)
    {x : W.Carrier} {i j : Fin B.count} (hi : x ∈ B.component i) (hj : x ∈ B.component j) :
    i = j := by
  by_contra hij
  exact Set.disjoint_left.mp (B.disjoint hij) hi hj

theorem CuspEmbedding.firstVolumeScale_spec_face {X : Set W.Carrier}
    (e : CuspEmbedding W g K δ X) (t : Topology.Torus) {w : ℝ} (hw : 0 < w)
    (hwc : w < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume / 2) :
    0 < Comparison.Volume.firstVolumeScale g (e.toFun (t, halfZero)) w ∧
      (DifferentialGeometry.Geometry.Measure.ballVolume g (e.toFun (t, halfZero)) (Comparison.Volume.firstVolumeScale g (e.toFun (t, halfZero)) w)).toReal =
        w * Comparison.Volume.firstVolumeScale g (e.toFun (t, halfZero)) w ^ 3 ∧
      ∀ r : ℝ, 0 < r → r < Comparison.Volume.firstVolumeScale g (e.toFun (t, halfZero)) w →
        w * r ^ 3 < (DifferentialGeometry.Geometry.Measure.ballVolume g (e.toFun (t, halfZero)) r).toReal :=
  firstVolumeScale_spec_of_boundary W g _
    ((e.boundary_preimage (mem_cuspDomain_halfZero t)).mpr Topology.ThreeManifold.halfZero_coord) hw hwc

theorem NearlyCuspidalBoundary.boundary_centre (B : NearlyCuspidalBoundary W g K δ)
    {x : W.Carrier} (hx : x ∈ W.model.boundary W.Carrier) {w : ℝ} (hw : 0 < w)
    (hwc : w < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume / 2) :
    (∃ i : Fin B.count, x ∈ B.component i ∧ (∃ t : Topology.Torus, (B.collar i).toFun (t, halfZero) = x) ∧
        ∀ j : Fin B.count, x ∈ B.component j → j = i) ∧
      0 < Comparison.Volume.firstVolumeScale g x w ∧
      (DifferentialGeometry.Geometry.Measure.ballVolume g x (Comparison.Volume.firstVolumeScale g x w)).toReal = w * Comparison.Volume.firstVolumeScale g x w ^ 3 := by
  obtain ⟨i, t, hi, ht⟩ := B.exists_face_of_mem_boundary hx
  obtain ⟨h1, h2, -⟩ := firstVolumeScale_spec_of_boundary W g x hx hw hwc
  exact ⟨⟨i, hi, ⟨t, ht⟩, fun j hj => B.eq_of_mem_component hj hi⟩, h1, h2⟩

end Centres

end DifferentialGeometry.Geometry.Collapse
