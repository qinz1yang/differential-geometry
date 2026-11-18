module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Neck.CylinderBallCapture
public import DifferentialGeometry.Geometry.Neck.CollarBallSubsetImage

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Neck

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M]


theorem StrongNeck.sqrt_one_sub_mul_le_edistOf_of_height
    {J : RealTimeInterval} {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) J}
    {eps : ℝ} {x : M} {t : ℝ} (neck : StrongNeck S eps x t)
    {R : ℝ} (hR : 0 < R) {q : Sphere 2} {l : ℝ}
    (hRl : R < |l|) (hl : |l| < eps⁻¹) :
    ENNReal.ofReal (Real.sqrt (1 - eps) * R) ≤
      riemannianEDistOf (rescaledMetric S t (S.scalar t x) neck.Q_pos 0) x
        (neck.map (q, l)) := by
  have hRe : R < eps⁻¹ := hRl.trans hl
  have hslab : (univ : Set (Sphere 2)) ×ˢ Icc (-R) R ⊆
      (univ : Set (Sphere 2)) ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
    rintro ⟨y, c⟩ ⟨_, hc⟩
    exact ⟨mem_univ _, by constructor <;> linarith [hc.1, hc.2]⟩
  have hcapture := collar_ball_subset_image_of_eps_lt_one neck.cylinder
    (rescaledMetric S t (S.scalar t x) neck.Q_pos) neck.map neck.comparison rfl
    (by linarith [neck.eps_small]) ⟨by norm_num, le_rfl⟩ hR neck.domain hslab neck.center
  rw [neck.center_eq] at hcapture
  by_contra hnot
  have hmem : neck.map (q, l) ∈
      riemannianBallOf (rescaledMetric S t (S.scalar t x) neck.Q_pos 0) x
        (Real.sqrt (1 - eps) * R) := not_le.mp hnot
  obtain ⟨z, hz, hzeq⟩ := hcapture hmem
  have hqsrc : ((q, l) : Cylinder) ∈ neck.map.source :=
    neck.domain ⟨mem_univ _, abs_lt.mp hl⟩
  have hzsrc : z ∈ neck.map.source := neck.domain (hslab hz)
  have hzq : z = (q, l) := by
    have hleft := neck.map.left_inv' hzsrc
    rw [hzeq] at hleft
    exact hleft.symm.trans (neck.map.left_inv' hqsrc)
  rw [hzq] at hz
  have hh : |l| ≤ R := abs_le.mpr ⟨hz.2.1, hz.2.2⟩
  exact (not_lt_of_ge hh) hRl

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
