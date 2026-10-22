import DifferentialGeometry.Geometry.Hyperbolic.TruncationVolume
import DifferentialGeometry.Geometry.Hyperbolic.TruncationEnds

set_option autoImplicit false

open Set Manifold DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic

universe u

theorem truncation_endCount_and_complement_volume_HGI
    {H : FiniteVolumeHyperbolicModel.{u}} (Tr : HyperbolicTruncation H) :
    DifferentialGeometry.Geometry.Topology.endCount H.Carrier = (Tr.count : ℕ∞) ∧
      Integral.Measure.riemannianVolumeMeasure (𝓡 3) H.Carrier H.metric (range Tr.inclusion)ᶜ =
        ∑ i, Integral.Measure.riemannianVolumeMeasure torusModel Topology.Torus
          (Tr.cusp i).torusMetric univ :=
  ⟨Tr.endCount_eq_count, Tr.volume_compl_range_inclusion⟩
