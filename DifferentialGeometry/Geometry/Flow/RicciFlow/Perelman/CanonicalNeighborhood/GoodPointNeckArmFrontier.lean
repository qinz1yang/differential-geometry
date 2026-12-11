module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckArmNoReturn
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransverseCrossingPath

@[expose] public section

section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]

theorem exists_transversePath_of_neg_pos [T2Space M] {J : Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {eps : ℝ} {x : M} {t : ℝ}
    (neck : StrongNeck S J eps x t) (a b : Topology.ThreeManifold.MinimizingArm (S.metric t) x) {s v : ℝ}
    (hs : s ∈ Icc (0 : ℝ) a.length) (hv : v ∈ Icc (0 : ℝ) b.length)
    {p q : Sphere 2} {k l : ℝ}
    (ha : a.point s = neck.map (p, k)) (hb : b.point v = neck.map (q, l))
    (hkneg : k < 0) (hlpos : 0 < l) (hk : -k < eps⁻¹) (hl : l < eps⁻¹)
    (hano : ∀ w ∈ Icc s a.length, a.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ)))
    (hbno : ∀ w ∈ Icc v b.length, b.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) :
    ∃ path : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransversePath (a.point a.length) (b.point b.length)
        (neck.map '' (univ ×ˢ ({0} : Set ℝ))),
      path.intersection = 1 := by
  obtain ⟨path, h1, -⟩ := exists_transversePath_of_opposite_arms neck a b hs hv ha hb
    (mul_neg_of_neg_of_pos hkneg hlpos) (by rw [abs_of_neg hkneg]; exact hk)
    (by rw [abs_of_pos hlpos]; exact hl) hano hbno
  exact ⟨path, h1 hlpos⟩

theorem exists_transversePath_of_pos_neg [T2Space M] {J : Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {eps : ℝ} {x : M} {t : ℝ}
    (neck : StrongNeck S J eps x t) (a b : Topology.ThreeManifold.MinimizingArm (S.metric t) x) {s v : ℝ}
    (hs : s ∈ Icc (0 : ℝ) a.length) (hv : v ∈ Icc (0 : ℝ) b.length)
    {p q : Sphere 2} {k l : ℝ}
    (ha : a.point s = neck.map (p, k)) (hb : b.point v = neck.map (q, l))
    (hkpos : 0 < k) (hlneg : l < 0) (hk : k < eps⁻¹) (hl : -l < eps⁻¹)
    (hano : ∀ w ∈ Icc s a.length, a.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ)))
    (hbno : ∀ w ∈ Icc v b.length, b.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) :
    ∃ path : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransversePath (a.point a.length) (b.point b.length)
        (neck.map '' (univ ×ˢ ({0} : Set ℝ))),
      path.intersection = -1 := by
  obtain ⟨path, -, h2⟩ := exists_transversePath_of_opposite_arms neck a b hs hv ha hb
    (mul_neg_of_pos_of_neg hkpos hlneg) (by rw [abs_of_pos hkpos]; exact hk)
    (by rw [abs_of_neg hlneg]; exact hl) hano hbno
  exact ⟨path, h2 hlneg⟩

theorem exists_transversePath_of_far_arms [T2Space M] :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (J : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
      (eps : ℝ) (x : M) (t : ℝ) (neck : StrongNeck S J eps x t)
      (a b : Topology.ThreeManifold.MinimizingArm (S.metric t) x) (s v : ℝ),
      s ∈ Icc (0 : ℝ) a.length → v ∈ Icc (0 : ℝ) b.length →
      ∀ (p q : Sphere 2) (k l : ℝ),
      a.point s = neck.map (p, k) → b.point v = neck.map (q, l) →
      k * l < 0 → H₀ ≤ |k| → |k| < eps⁻¹ → H₀ ≤ |l| → |l| < eps⁻¹ →
      ∃ path : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransversePath (a.point a.length) (b.point b.length)
          (neck.map '' (univ ×ˢ ({0} : Set ℝ))),
        (path.intersection = 1 ∨ path.intersection = -1) ∧
        (∀ w ∈ Icc s a.length, a.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) ∧
        (∀ w ∈ Icc v b.length, b.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) := by
  obtain ⟨H₀, hH₀, hno⟩ := exists_fixed_neck_two_arm_no_return_depth (M := M)
  refine ⟨H₀, hH₀, ?_⟩
  intro J S eps x t neck a b s v hs hv p q k l ha hb hkl hkdeep hk hldeep hl
  obtain ⟨hano, hbno⟩ :=
    hno J S eps x t neck a b s v hs hv p q k l ha hb hkdeep hk hldeep hl
  obtain ⟨path, h1, h2⟩ :=
    exists_transversePath_of_opposite_arms neck a b hs hv ha hb hkl hk hl hano hbno
  refine ⟨path, ?_, hano, hbno⟩
  rcases lt_trichotomy l 0 with hneg | hzero | hpos
  · exact Or.inr (h2 hneg)
  · exfalso
    rw [hzero, mul_zero] at hkl
    exact absurd hkl (lt_irrefl 0)
  · exact Or.inl (h1 hpos)

noncomputable def twoArmNoReturnDepth [T2Space M] : ℝ :=
  Classical.choose (exists_transversePath_of_far_arms (M := M))

theorem twoArmNoReturnDepth_pos [T2Space M] : 0 < twoArmNoReturnDepth (M := M) :=
  (Classical.choose_spec (exists_transversePath_of_far_arms (M := M))).1

theorem twoArmNoReturnDepth_spec [T2Space M]
    {J : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {eps : ℝ} {x : M} {t : ℝ}
    (neck : StrongNeck S J eps x t) (a b : Topology.ThreeManifold.MinimizingArm (S.metric t) x) {s v : ℝ}
    (hs : s ∈ Icc (0 : ℝ) a.length) (hv : v ∈ Icc (0 : ℝ) b.length)
    {p q : Sphere 2} {k l : ℝ}
    (ha : a.point s = neck.map (p, k)) (hb : b.point v = neck.map (q, l))
    (hkl : k * l < 0) (hk : twoArmNoReturnDepth (M := M) ≤ |k|) (hk' : |k| < eps⁻¹)
    (hl : twoArmNoReturnDepth (M := M) ≤ |l|) (hl' : |l| < eps⁻¹) :
    ∃ path : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransversePath (a.point a.length) (b.point b.length)
        (neck.map '' (univ ×ˢ ({0} : Set ℝ))),
      (path.intersection = 1 ∨ path.intersection = -1) ∧
      (∀ w ∈ Icc s a.length, a.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) ∧
      (∀ w ∈ Icc v b.length, b.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) :=
  (Classical.choose_spec (exists_transversePath_of_far_arms (M := M))).2 J S eps x t neck a b s v
    hs hv p q k l ha hb hkl hk hk' hl hl'

theorem exists_transversePath_of_neck_heights [T2Space M] {J : Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {alpha : ℝ} {x : M} {t : ℝ}
    (neck : StrongNeck S J (2 * alpha) x t) (a b : Topology.ThreeManifold.MinimizingArm (S.metric t) x)
    {s v : ℝ} (hs : s ∈ Set.Ioc 0 a.length) (hv : v ∈ Set.Ioc 0 b.length)
    {p q : Sphere 2} {k l : ℝ}
    (ha : a.point s = neck.map (p, k)) (hb : b.point v = neck.map (q, l))
    (hkl : k * l < 0) (hk : twoArmNoReturnDepth (M := M) ≤ |k|)
    (hk' : |k| < (2 * alpha)⁻¹) (hl : twoArmNoReturnDepth (M := M) ≤ |l|)
    (hl' : |l| < (2 * alpha)⁻¹) :
    ∃ path : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransversePath (a.point a.length) (b.point b.length)
        (neck.map '' (univ ×ˢ ({0} : Set ℝ))),
      (path.intersection = 1 ∨ path.intersection = -1) ∧
      (∀ w ∈ Icc s a.length, a.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) ∧
      (∀ w ∈ Icc v b.length, b.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) :=
  twoArmNoReturnDepth_spec neck a b ⟨hs.1.le, hs.2⟩ ⟨hv.1.le, hv.2⟩ ha hb hkl hk hk' hl hl'

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
end

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood


open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

def ArmNeckHeights {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] {D : Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {alpha : ℝ} {x : M} {t : ℝ}
    (neck : StrongNeck S D (2 * alpha) x t) (a b : Topology.ThreeManifold.MinimizingArm (S.metric t) x)
    (s v : ℝ) : Prop :=
  ∃ (p q : Sphere 2) (k l : ℝ),
    a.point s = neck.map (p, k) ∧ b.point v = neck.map (q, l) ∧
      k * l < 0 ∧
      twoArmNoReturnDepth (M := M) ≤ |k| ∧ |k| < (2 * alpha)⁻¹ ∧
      twoArmNoReturnDepth (M := M) ≤ |l| ∧ |l| < (2 * alpha)⁻¹

theorem exists_transversePath_of_armNeckHeights {M : Type u} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {alpha : ℝ}
    {x : M} {t : ℝ} (neck : StrongNeck S D (2 * alpha) x t)
    (a b : Topology.ThreeManifold.MinimizingArm (S.metric t) x) {s v : ℝ}
    (hs : s ∈ Set.Ioc 0 a.length) (hv : v ∈ Set.Ioc 0 b.length)
    (h : ArmNeckHeights neck a b s v) :
    ∃ path : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransversePath (a.point a.length) (b.point b.length)
        (neck.map '' (Set.univ ×ˢ ({0} : Set ℝ))),
      (path.intersection = 1 ∨ path.intersection = -1) ∧
      (∀ w ∈ Set.Icc s a.length,
        a.point w ∉ neck.map '' (Set.univ ×ˢ ({0} : Set ℝ))) ∧
      (∀ w ∈ Set.Icc v b.length,
        b.point w ∉ neck.map '' (Set.univ ×ˢ ({0} : Set ℝ))) := by
  obtain ⟨p, q, k, l, ha, hb, hkl, hk, hk', hl, hl'⟩ := h
  exact exists_transversePath_of_neck_heights neck a b hs hv ha hb hkl hk hk' hl hl'

def GoodPointNeckArmFrontier (kappa alpha theta C epsStar : ℝ) (Lmin Lmax : ℝ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M) (t : ℝ),
    OrientedWitness S D o epsStar kappa x t →
    ∀ a b : Topology.ThreeManifold.MinimizingArm (S.metric t) x, ∀ s v : ℝ,
      s ∈ Set.Ioc 0 a.length → v ∈ Set.Ioc 0 b.length →
      Real.sqrt (S.scalar t x) * s ∈ Set.Icc Lmin Lmax →
      Real.sqrt (S.scalar t x) * v ∈ Set.Icc Lmin Lmax →
      theta ≤ Real.arccos ((s ^ 2 + v ^ 2 -
        DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) (a.point s) (b.point v) ^ 2) / (2 * s * v)) →
      ∃ neck : StrongNeck S D (2 * alpha) x t,
        ArmNeckHeights neck a b s v ∧
        (∀ y ∈ neck.map '' (Set.univ ×ˢ Set.Icc (-10) 10),
          ∀ z ∈ neck.map '' (Set.univ ×ˢ Set.Icc (-10) 10),
            DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) y z ≤ C / Real.sqrt (S.scalar t x))

theorem good_point_neck_separation_of_frontier {kappa alpha theta C epsStar : ℝ}
    {Lmin Lmax : ℝ}
    (h : GoodPointNeckArmFrontier.{u} kappa alpha theta C epsStar Lmin Lmax) :
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
      (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
      (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M) (t : ℝ),
      OrientedWitness S D o epsStar kappa x t →
      ∀ a b : Topology.ThreeManifold.MinimizingArm (S.metric t) x, ∀ s v : ℝ,
        s ∈ Set.Ioc 0 a.length → v ∈ Set.Ioc 0 b.length →
        Real.sqrt (S.scalar t x) * s ∈ Set.Icc Lmin Lmax →
        Real.sqrt (S.scalar t x) * v ∈ Set.Icc Lmin Lmax →
        theta ≤ Real.arccos ((s ^ 2 + v ^ 2 -
          DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) (a.point s) (b.point v) ^ 2) / (2 * s * v)) →
        ∃ (neck : StrongNeck S D (2 * alpha) x t)
          (path : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransversePath (a.point a.length) (b.point b.length)
            (neck.map '' (Set.univ ×ˢ ({0} : Set ℝ)))),
          (path.intersection = 1 ∨ path.intersection = -1) ∧
          (∀ w ∈ Set.Icc s a.length,
            a.point w ∉ neck.map '' (Set.univ ×ˢ ({0} : Set ℝ))) ∧
          (∀ w ∈ Set.Icc v b.length,
            b.point w ∉ neck.map '' (Set.univ ×ˢ ({0} : Set ℝ))) ∧
          (∀ y ∈ neck.map '' (Set.univ ×ˢ Set.Icc (-10) 10),
            ∀ z ∈ neck.map '' (Set.univ ×ˢ Set.Icc (-10) 10),
              DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) y z ≤ C / Real.sqrt (S.scalar t x)) := by
  intro M _ _ _ _ _ D S o x t hw a b s v hs hv hsL hvL hang
  obtain ⟨neck, hheights, hdiam⟩ := h M D S o x t hw a b s v hs hv hsL hvL hang
  obtain ⟨path, hsign, hnoA, hnoB⟩ :=
    exists_transversePath_of_armNeckHeights neck a b hs hv hheights
  exact ⟨neck, path, hsign, hnoA, hnoB, hdiam⟩

def NeckCoreDiameterBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
      (J : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
      (eps : ℝ) (x : M) (t : ℝ) (neck : StrongNeck S J eps x t),
      ∀ y ∈ neck.map '' (Set.univ ×ˢ Set.Icc (-10 : ℝ) 10),
        ∀ z ∈ neck.map '' (Set.univ ×ˢ Set.Icc (-10 : ℝ) 10),
          riemannianEDistOf (rescaledMetric S t (S.scalar t x) neck.Q_pos 0) y z ≤
            ENNReal.ofReal C

def NeckAxialBound : Prop :=
  ∃ Ax : ℝ, 0 < Ax ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
      (J : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
      (eps : ℝ) (x : M) (t : ℝ) (neck : StrongNeck S J eps x t)
      (p : Sphere 2) (k : ℝ), |k| ≤ 10 →
        riemannianEDistOf (rescaledMetric S t (S.scalar t x) neck.Q_pos 0)
          (neck.map (p, k)) (neck.map (p, 0)) ≤ ENNReal.ofReal Ax

theorem metricDistance_core_le_of_neckCoreDiameterBound
    (h : NeckCoreDiameterBound.{u}) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        (J : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
        (eps : ℝ) (x : M) (t : ℝ) (neck : StrongNeck S J eps x t),
        ∀ y ∈ neck.map '' (Set.univ ×ˢ Set.Icc (-10 : ℝ) 10),
          ∀ z ∈ neck.map '' (Set.univ ×ˢ Set.Icc (-10 : ℝ) 10),
            DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) y z ≤ C / Real.sqrt (S.scalar t x) := by
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ J S eps x t neck y hy z hz
  have hb := hbound M J S eps x t neck y hy z hz
  have hscale : riemannianEDistOf (rescaledMetric S t (S.scalar t x) neck.Q_pos 0) y z =
      ENNReal.ofReal (Real.sqrt (S.scalar t x)) *
        riemannianEDistOf (S.metric t) y z :=
    edistOf_rescaledMetric_zero S t (S.scalar t x) neck.Q_pos y z
  rw [hscale] at hb
  have hQpos : 0 < Real.sqrt (S.scalar t x) := Real.sqrt_pos.mpr neck.Q_pos
  have hreal : Real.sqrt (S.scalar t x) *
      (riemannianEDistOf (S.metric t) y z).toReal ≤ C := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hQpos.le, ENNReal.toReal_ofReal hC.le] at h1
  have hdiv : (riemannianEDistOf (S.metric t) y z).toReal ≤
      C / Real.sqrt (S.scalar t x) := by
    rw [le_div_iff₀ hQpos]
    simpa only [mul_comm] using hreal
  simpa only [DifferentialGeometry.Geometry.Neck.metricDistance] using hdiv

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.two_mul_lt_one_div_eleven_of_lt_one_div_fortyfour {a : ℝ} (h : a < 1 / 44) :
    2 * a < 1 / 11 := by
  linarith

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ten_lt_inv_two_mul_of_pos_of_lt_one_div_fortyfour {a : ℝ} (ha : 0 < a) (h : a < 1 / 44) :
    10 < (2 * a)⁻¹ := by
  have hpos : 0 < 2 * a := by linarith
  rw [inv_eq_one_div, lt_div_iff₀ hpos]
  linarith

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
