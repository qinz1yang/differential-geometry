module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckRegionBall
public import DifferentialGeometry.Geometry.Neck.SpatialOverlap
public import DifferentialGeometry.Geometry.Neck.CapSeparation
public import DifferentialGeometry.Topology.Homotopy.LoopModel

@[expose] public section
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.Manifold

noncomputable section
open DifferentialGeometry.CheegerGromovCompactness

open Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery.Topology
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric ThreeSpaceModel M} {p : M} {eps : ℝ}

theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.disjoint_unit_slab_of_frontier_neck
    (cut : SpatialNeck g eps p) {epsb : ℝ} {pb : M}
    (boundary : SpatialNeck g epsb pb) (hb : epsb ≤ 1 / 1000)
    {s : ℝ} (hs : s ∈ Ioo (-epsb⁻¹) epsb⁻¹)
    {K : Set M} (hK : IsCompact K) (hinterior : (interior K).Nonempty)
    (hfront : frontier K = range (fun z : Sphere 2 => boundary.map (z, s)))
    {q C D c : ℝ} (hq : 0 < q) (hC : 0 < C) (hD : 0 ≤ D)
    (heps : 4323 * eps ≤ 1 / 2)
    (hscalar : ∀ x ∈ K, metricScalarAt g x ≤ C * q)
    (hboundary : c * q ≤ metricScalarAt g pb)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K,
      riemannianEDistOf (DifferentialGeometry.scaleMetric q hq g) x y ≤ ENNReal.ofReal D)
    (hfit : 2 * (15 + Real.sqrt (2 * C) * D) < eps⁻¹)
    (hsmall : 23040 * C * eps < c) :
    Disjoint K (cut.map '' (univ ×ˢ Icc (-1 : ℝ) 1)) := by
  exact (DifferentialGeometry.Geometry.Neck.SpatialNeck.disjoint_unit_slab_of_frontier_neck_of_subset cut) boundary hb hs Subset.rfl hK hinterior hfront
    hq hC hD heps hscalar hboundary hdiam hfit hsmall

omit [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M] [T2Space M] in
theorem _root_.DifferentialGeometry.Geometry.Neck.exists_neck_cap_separation_tolerance
    {C D c : ℝ} (hC : 0 < C) (hD : 0 ≤ D) (hc : 0 < c) :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold ThreeSpaceModel ∞ M] [T2Space M] (g : SmoothRiemannianMetric ThreeSpaceModel M)
      (eps epsb : ℝ) (p pb : M), eps ≤ eta →
      ∀ (cut : SpatialNeck g eps p) (boundary : SpatialNeck g epsb pb),
        epsb ≤ 1 / 1000 → ∀ s ∈ Ioo (-epsb⁻¹) epsb⁻¹,
        ∀ (K : Set M), IsCompact K → (interior K).Nonempty →
          frontier K = range (fun z : Sphere 2 => boundary.map (z, s)) →
          ∀ (q : ℝ) (hq : 0 < q),
            (∀ x ∈ K, metricScalarAt g x ≤ C * q) →
            c * q ≤ metricScalarAt g pb →
            (∀ x ∈ K, ∀ y ∈ K,
              riemannianEDistOf (DifferentialGeometry.scaleMetric q hq g) x y ≤ ENNReal.ofReal D) →
            Disjoint K (cut.map '' (univ ×ˢ Icc (-1 : ℝ) 1)) := by
  obtain ⟨eta, heta, hsep⟩ := exists_neck_cap_separation_tolerance_of_subset hC hD hc
  refine ⟨eta, heta, ?_⟩
  intro M _ _ _ _ g eps epsb p pb heps cut boundary hb s hs K hK hKi hfront q hq hscalar hboundary hdiam
  exact hsep M g eps epsb p pb heps cut boundary hb s hs K K Subset.rfl hK hKi hfront q hq
    hscalar hboundary hdiam

section


theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.disjoint_unit_slab_of_frontier_sectional_lower_bound
    (cut : SpatialNeck g eps p)
    (f : Sphere 2 → M) (hf : IsSmoothEmbedding SphereModel ThreeSpaceModel ∞ f)
    {L K : Set M} (hLK : L ⊆ K) (hL : IsCompact L) (hinterior : (interior L).Nonempty)
    (hfront : frontier L = range f)
    {q C D c : ℝ} (hq : 0 < q) (hC : 0 < C) (hD : 0 ≤ D)
    (heps : 4323 * eps ≤ 1 / 2)
    (hscalar : ∀ x ∈ K, metricScalarAt g x ≤ C * q)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K,
      riemannianEDistOf (DifferentialGeometry.scaleMetric q hq g) x y ≤ ENNReal.ofReal D)
    (hfit : 2 * (15 + Real.sqrt (2 * C) * D) < eps⁻¹)
    (hsmall : 1440 * C * eps < c)
    (hsec : ∀ (z : Sphere 2) (u v : TangentSpace SphereModel z),
      (c * q) * (g.inner (f z) (mfderiv SphereModel ThreeSpaceModel f z u) (mfderiv SphereModel ThreeSpaceModel f z u) *
        g.inner (f z) (mfderiv SphereModel ThreeSpaceModel f z v) (mfderiv SphereModel ThreeSpaceModel f z v) -
        (g.inner (f z) (mfderiv SphereModel ThreeSpaceModel f z u) (mfderiv SphereModel ThreeSpaceModel f z v)) ^ 2) ≤
      metricRm04StandardAt g (f z) (mfderiv SphereModel ThreeSpaceModel f z u) (mfderiv SphereModel ThreeSpaceModel f z v)
        (mfderiv SphereModel ThreeSpaceModel f z v) (mfderiv SphereModel ThreeSpaceModel f z u)) :
    Disjoint K (cut.map '' (univ ×ˢ Icc (-1 : ℝ) 1)) := by
  apply disjoint_iff_inter_eq_empty.mpr
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hQ, hcapture⟩ := (DifferentialGeometry.Geometry.Neck.SpatialNeck.set_subset_image_slab_of_intersects_unit_slab cut)
    hq hC hD heps hscalar hdiam ⟨x, hx⟩ hfit
  have htarget : K ⊆ cut.cylindricalChart.target := by
    apply hcapture.trans
    change cut.map '' _ ⊆ cut.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)
    apply image_mono
    intro z hz
    exact ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have hratio : 720 * eps < c * q / metricScalarAt g p := by
    apply (lt_div_iff₀ cut.Q_pos).mpr
    have hmul := mul_le_mul_of_nonneg_left hQ
      (by have := cut.eps_pos; positivity : 0 ≤ 720 * eps)
    have hstrict := mul_lt_mul_of_pos_right hsmall hq
    nlinarith
  have hempty := cut.interior_eq_empty_of_frontier_sectional_lower_bound
    f hf hL (hLK.trans htarget) hfront hratio hsec
  exact Set.not_nonempty_empty (hempty ▸ hinterior)

omit [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M] [T2Space M] in
theorem _root_.DifferentialGeometry.Geometry.Neck.exists_neck_cap_separation_tolerance_of_frontier_sectional_lower_bound
    {C D c : ℝ} (hC : 0 < C) (hD : 0 ≤ D) (hc : 0 < c) :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold ThreeSpaceModel ∞ M] [T2Space M] (g : SmoothRiemannianMetric ThreeSpaceModel M)
        (eps : ℝ) (p : M), eps ≤ eta → ∀ cut : SpatialNeck g eps p,
        ∀ (f : Sphere 2 → M), IsSmoothEmbedding SphereModel ThreeSpaceModel ∞ f →
        ∀ (L K : Set M), L ⊆ K → IsCompact L → (interior L).Nonempty →
          frontier L = range f → ∀ (q : ℝ) (hq : 0 < q),
            (∀ x ∈ K, metricScalarAt g x ≤ C * q) →
            (∀ x ∈ K, ∀ y ∈ K,
              riemannianEDistOf (DifferentialGeometry.scaleMetric q hq g) x y ≤ ENNReal.ofReal D) →
            (∀ (z : Sphere 2) (u v : TangentSpace SphereModel z),
              (c * q) * (g.inner (f z) (mfderiv SphereModel ThreeSpaceModel f z u) (mfderiv SphereModel ThreeSpaceModel f z u) *
                g.inner (f z) (mfderiv SphereModel ThreeSpaceModel f z v) (mfderiv SphereModel ThreeSpaceModel f z v) -
                (g.inner (f z) (mfderiv SphereModel ThreeSpaceModel f z u) (mfderiv SphereModel ThreeSpaceModel f z v)) ^ 2) ≤
              metricRm04StandardAt g (f z) (mfderiv SphereModel ThreeSpaceModel f z u) (mfderiv SphereModel ThreeSpaceModel f z v)
                (mfderiv SphereModel ThreeSpaceModel f z v) (mfderiv SphereModel ThreeSpaceModel f z u)) →
            Disjoint K (cut.map '' (univ ×ˢ Icc (-1 : ℝ) 1)) := by
  let R := 2 * (15 + Real.sqrt (2 * C) * D)
  have hR : 0 < R := by dsimp [R]; positivity
  let eta := min (1 / 10000) (min ((2 * R)⁻¹) (c / (2880 * C)))
  have heta : 0 < eta := by dsimp [eta]; positivity
  refine ⟨eta, heta, ?_⟩
  intro M _ _ _ _ g eps p heps cut f hf L K hLK hL hLi hfront q hq hscalar hdiam hsec
  have hepsbound : eps ≤ 1 / 10000 := heps.trans (min_le_left _ _)
  have hepsR : eps ≤ (2 * R)⁻¹ := heps.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hepsc : eps ≤ c / (2880 * C) := heps.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hfit : R < eps⁻¹ := by
    have hh := inv_anti₀ cut.eps_pos hepsR
    rw [inv_inv] at hh
    linarith
  have hsmall : 1440 * C * eps < c := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2880 * C)).mp hepsc
    nlinarith
  exact (DifferentialGeometry.Geometry.Neck.SpatialNeck.disjoint_unit_slab_of_frontier_sectional_lower_bound cut) f hf hLK hL hLi hfront
    hq hC hD (by linarith) hscalar hdiam hfit hsmall hsec

end

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
