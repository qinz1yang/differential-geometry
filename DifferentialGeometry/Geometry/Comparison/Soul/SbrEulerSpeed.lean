module

public import Mathlib.Algebra.Order.Floor.Semiring
public import DifferentialGeometry.Geometry.Comparison.Soul.SbrEulerLimit
public import DifferentialGeometry.Geometry.Comparison.Soul.SbrLocalStep
public import DifferentialGeometry.Topology.Metric.Approximation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal BigOperators
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Topology

section Metric

variable {X : Type*} [MetricSpace X]


end Metric

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem exists_nearest_superlevel_limit_with_local_speed
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (F : M → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F)
    (hconc : ∀ (p : M) (v : TangentSpace I p),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))
    (hC : IsCompact {z : M | 0 ≤ F z})
    {a T m : ℝ} (ha : 0 ≤ a) (haT : a < T) (hTm : T < m)
    (hmax : ∃ q : M, F q = m ∧ ∀ z : M, F z ≤ m)
    (x : M) (hx : F x = a) :
    ∃ eta : ℝ → M,
      LipschitzWith (Real.toNNReal (Metric.diam {z : M | 0 ≤ F z} / (m - T))) eta ∧
      eta a = x ∧ MapsTo eta (Icc a T) {z : M | 0 ≤ F z} ∧
      (∀ t ∈ Icc a T, F (eta t) = t) ∧
      ∀ s ∈ Ico a T, ∀ v : TangentSpace I (eta s), g.inner (eta s) v v = 1 →
        ∀ a0 : ℝ, 0 < a0 → a0 < intrinsicRightDerivative g hEnorm F (eta s) v →
          ∃ delta : ℝ, 0 < delta ∧ ∀ h : ℝ, 0 < h → h < delta → s + h ≤ T →
            dist (eta (s + h)) (eta s) ≤ h / a0 := by
  obtain ⟨node, _v, polygon, phi, eta, hpolygons, _hphi, hmesh, hconv,
    hetaLip, hetaStart, hetaMaps, hetaLevel⟩ :=
    exists_nearest_superlevel_euler_limit g hEnorm F L hF hconc hC ha haT hTm hmax x hx
  refine ⟨eta, hetaLip, hetaStart, hetaMaps, hetaLevel, ?_⟩
  intro s hs w hw a0 ha0 hder
  obtain ⟨U, hU, hp, epsilon, hepsilon, hlocal⟩ :=
    exists_local_superlevel_step_of_positive_direction g hEnorm hF.continuous hconc
      (eta s) w hw ha0 hder
  apply DifferentialGeometry.Topology.Metric.local_speed_of_nearest_mesh_limit F haT (fun n => phi n + 1)
    (fun n => Nat.succ_pos (phi n))
    (Real.toNNReal (Metric.diam {z : M | 0 ≤ F z} / (m - T)))
    (fun n => node (phi n)) (fun n => polygon (phi n)) eta hmesh
    ?_ ?_ ?_ ?_ hconv ⟨hs.1, hs.2.le⟩ ha0 U hU hp epsilon hepsilon hlocal
  · intro n i hi
    obtain ⟨_h0, hlevels, _hC, _hsteps, _hmin, _hLip, _hstart, _hnodes, _hpieces,
      _hmaps, _hvalues⟩ := hpolygons (phi n)
    exact hlevels i hi
  · intro n i hi
    obtain ⟨_h0, _hlevels, _hC, hsteps, _hmin, _hLip, _hstart, _hnodes, _hpieces,
      _hmaps, _hvalues⟩ := hpolygons (phi n)
    exact (hsteps i hi).1
  · intro n
    obtain ⟨_h0, _hlevels, _hC, _hsteps, _hmin, hLip, _hstart, _hnodes, _hpieces,
      _hmaps, _hvalues⟩ := hpolygons (phi n)
    exact hLip
  · intro n i hi
    obtain ⟨_h0, _hlevels, _hC, _hsteps, _hmin, _hLip, _hstart, hnodes, _hpieces,
      _hmaps, _hvalues⟩ := hpolygons (phi n)
    exact hnodes i hi

end DifferentialGeometry.Geometry.Topology

end
