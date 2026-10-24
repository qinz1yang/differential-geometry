import Mathlib.Geometry.Manifold.Instances.Real
import DifferentialGeometry.Topology.Manifold.Orientation
import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

theorem manifoldOrientation_orientation_eq_euclidean {n : ℕ}
    (o : ManifoldOrientation (𝓡 n) (EuclideanSpace ℝ (Fin n)) n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    o.orientation x = o.orientation y := by
  let f : EuclideanSpace ℝ (Fin n) → Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) :=
    fun z => o.orientation z
  have hlc : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_exists_open _).2 ?_
    intro z
    have hzbase : z ∈ (trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n)) z).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact mem_chart_source (EuclideanSpace ℝ (Fin n)) z
    obtain ⟨U, hU, hzU, hUsub, hconst⟩ := o.locally_constant z z hzbase
    refine ⟨U, hU, hzU, fun w hw => ?_⟩
    have hwbase : w ∈ (trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n)) z).baseSet := hUsub hw
    have hwchart : w ∈ (chartAt (EuclideanSpace ℝ (Fin n)) z).source := by
      rwa [TangentBundle.trivializationAt_baseSet] at hwbase
    have hzchart : z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) z).source :=
      mem_chart_source (EuclideanSpace ℝ (Fin n)) z
    have hw' := hconst w hw
    rw [DifferentialGeometry.Topology.Manifold.tangentChartEquiv_eq_preferredChartTangentEquiv
        (𝓡 n) z w hwchart,
      DifferentialGeometry.Topology.Manifold.preferredChartTangentEquiv_model
        (EuclideanSpace ℝ (Fin n)) z w hwchart,
      DifferentialGeometry.Topology.Manifold.tangentChartEquiv_eq_preferredChartTangentEquiv
        (𝓡 n) z z hzchart,
      DifferentialGeometry.Topology.Manifold.preferredChartTangentEquiv_model
        (EuclideanSpace ℝ (Fin n)) z z hzchart] at hw'
    have hw1 : Orientation.map (Fin n) (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))
        (o.orientation w) = o.orientation w :=
      congrArg (fun e : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) ≃
          Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) => e (o.orientation w))
        (Orientation.map_refl (R := ℝ) (M := EuclideanSpace ℝ (Fin n)) (Fin n))
    have hz1 : Orientation.map (Fin n) (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))
        (o.orientation z) = o.orientation z :=
      congrArg (fun e : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) ≃
          Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) => e (o.orientation z))
        (Orientation.map_refl (R := ℝ) (M := EuclideanSpace ℝ (Fin n)) (Fin n))
    exact hw1.symm.trans (hw'.trans hz1)
  exact hlc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ y)

end DifferentialGeometry.Topology
