module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointNeckArmFrontier
public import DifferentialGeometry.Geometry.Comparison.CollarDiameter

public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem neckAxialBound_holds : NeckAxialBound.{u} := by
  obtain ⟨V, hV, hax⟩ := collarAxialBound_exists
  refine ⟨V, hV, ?_⟩
  intro M _ _ _ _ _ J S eps x t neck p k hk
  have heps1 : eps ≤ 1 := by linarith [neck.eps_small]
  have h11 : (11 : ℝ) < eps⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ neck.eps_pos]
    linarith [neck.eps_small]
  have hslab : Set.univ ×ˢ Set.Icc (-10 : ℝ) 10 ⊆
      (Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹ : Set Geometry.Neck.Cylinder) := by
    rintro ⟨u, v⟩ ⟨-, hv⟩
    obtain ⟨h1, h2⟩ := Set.mem_Icc.mp hv
    exact ⟨mem_univ _, by constructor <;> linarith⟩
  exact hax M neck.cylinder (rescaledMetric S t (S.scalar t x) neck.Q_pos) neck.map
    (Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹) (Set.Icc (-1) 0) ⌈eps⁻¹⌉₊ eps
    neck.cylinder.metric neck.comparison rfl neck.eps_pos.le heps1 (by simp) neck.domain
    hslab p k hk

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem neckCoreDiameterBound_holds : NeckCoreDiameterBound.{u} := by
  obtain ⟨D, hD, hsec⟩ := collarSectionDiameter_exists
  obtain ⟨V, hV, hax⟩ := collarAxialBound_exists
  refine ⟨D + 2 * V, by positivity, ?_⟩
  intro M _ _ _ _ _ J S eps x t neck y hy z hz
  obtain ⟨vx, hvx, rfl⟩ := hy
  obtain ⟨wx, hwx, rfl⟩ := hz
  have heps1 : eps ≤ 1 := by linarith [neck.eps_small]
  have h11 : (11 : ℝ) < eps⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ neck.eps_pos]
    linarith [neck.eps_small]
  have hU : Set.univ ×ˢ Set.Icc (-10 : ℝ) 10 ⊆
      (Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹ : Set Geometry.Neck.Cylinder) := by
    rintro ⟨u, v⟩ ⟨-, hv⟩
    obtain ⟨h1, h2⟩ := Set.mem_Icc.mp hv
    exact ⟨mem_univ _, by constructor <;> linarith⟩
  have hzero : (0 : ℝ) ∈ Set.Ioo (-eps⁻¹) eps⁻¹ := by constructor <;> linarith
  have hlevel : ∀ w : Sphere 2,
      (w, (0 : ℝ)) ∈ (Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹ : Set Geometry.Neck.Cylinder) :=
    fun w => ⟨mem_univ _, hzero⟩
  have hvV := hax M neck.cylinder (rescaledMetric S t (S.scalar t x) neck.Q_pos) neck.map
    (Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹) (Set.Icc (-1) 0) ⌈eps⁻¹⌉₊ eps
    neck.cylinder.metric neck.comparison rfl neck.eps_pos.le heps1 (by simp) neck.domain hU
    vx.1 vx.2
    (abs_le.mpr hvx.2)
  let g0 : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M :=
    rescaledMetric S t (S.scalar t x) neck.Q_pos 0
  let : Bundle.RiemannianBundle (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel : M → Type _) :=
    ⟨g0.toRiemannianMetric⟩
  have hwV : riemannianEDistOf (rescaledMetric S t (S.scalar t x) neck.Q_pos 0)
      (neck.map (wx.1, 0)) (neck.map wx) ≤ ENNReal.ofReal V :=
    ((Manifold.riemannianEDist_comm (x := neck.map (wx.1, 0)) (y := neck.map wx)) :
      riemannianEDistOf g0 (neck.map (wx.1, 0)) (neck.map wx) =
        riemannianEDistOf g0 (neck.map wx) (neck.map (wx.1, 0))).trans_le
      (hax M neck.cylinder (rescaledMetric S t (S.scalar t x) neck.Q_pos) neck.map
        (Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹) (Set.Icc (-1) 0) ⌈eps⁻¹⌉₊ eps
        neck.cylinder.metric neck.comparison rfl neck.eps_pos.le heps1 (by simp) neck.domain
        hU wx.1 wx.2 (abs_le.mpr hwx.2))
  have hsection := hsec M neck.cylinder neck.cylinder.metric
    (rescaledMetric S t (S.scalar t x) neck.Q_pos) neck.map
    (Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹) (Set.Icc (-1) 0) ⌈eps⁻¹⌉₊ eps 0
    neck.comparison rfl neck.eps_pos.le heps1 (by simp) neck.domain hlevel vx.1 wx.1
  have htri : riemannianEDistOf g0 (neck.map vx) (neck.map wx) ≤
      riemannianEDistOf g0 (neck.map vx) (neck.map (vx.1, 0)) +
        riemannianEDistOf g0 (neck.map (vx.1, 0)) (neck.map wx) :=
    Manifold.riemannianEDist_triangle
      (x := neck.map vx) (y := neck.map (vx.1, 0)) (z := neck.map wx)
  have htri' : riemannianEDistOf g0 (neck.map (vx.1, 0)) (neck.map wx) ≤
      riemannianEDistOf g0 (neck.map (vx.1, 0)) (neck.map (wx.1, 0)) +
        riemannianEDistOf g0 (neck.map (wx.1, 0)) (neck.map wx) :=
    Manifold.riemannianEDist_triangle
      (x := neck.map (vx.1, 0)) (y := neck.map (wx.1, 0)) (z := neck.map wx)
  have hsum : ENNReal.ofReal V + (ENNReal.ofReal D + ENNReal.ofReal V) =
      ENNReal.ofReal (D + 2 * V) := by
    rw [← add_assoc, ← ENNReal.ofReal_add hV.le hD.le,
      ← ENNReal.ofReal_add (by linarith : (0 : ℝ) ≤ V + D) hV.le]
    congr 1
    ring
  refine htri.trans ((add_le_add hvV (htri'.trans (add_le_add hsection hwV))).trans hsum.le)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
