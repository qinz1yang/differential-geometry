module

public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Collar

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.SelfAttachment

abbrev LocalMaps.E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace LocalMaps.E3 M] [T2Space M]
  (c d : BallChart 3 (𝓡 3) M)
  (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
  (a : Defs.Sphere (n := 3) ≃ₜ Defs.Sphere (n := 3))

def coreInterior : TopologicalSpace.Opens M :=
  ⟨(c.chart '' Metric.closedBall 0 1 ∪ d.chart '' Metric.closedBall 0 1)ᶜ,
    (c.isCompact_closedBall_image.isClosed.union d.isCompact_closedBall_image.isClosed).isOpen_compl⟩

def coreInteriorToCore (x : coreInterior c d) : c.DoublePunctured d :=
  ⟨x.val, by
    rintro (hc | hd)
    · exact x.property (Or.inl (Set.image_mono Metric.ball_subset_closedBall hc))
    · exact x.property (Or.inr (Set.image_mono Metric.ball_subset_closedBall hd))⟩

def coreInteriorInclusion : coreInterior c d → Defs.Quotient c d hcd a :=
  Defs.coreInclusion c d hcd a ∘ coreInteriorToCore c d

def bandInterior : TopologicalSpace.Opens (Defs.Sphere (n := 3) × ℝ) :=
  ⟨univ ×ˢ Ioo (0 : ℝ) 1, isOpen_univ.prod isOpen_Ioo⟩

def bandInteriorInclusion (p : bandInterior) : Defs.Quotient c d hcd a :=
  Defs.bandInclusion c d hcd a (p.val.1, ⟨p.val.2, p.property.2.1.le, p.property.2.2.le⟩)

def collarZero (z : Defs.Sphere (n := 3)) : CollarDomain :=
  (z, ⟨0, by constructor <;> norm_num [ConnectedSumQuotient.collarInterval]⟩)

end DifferentialGeometry.Topology.ThreeManifold.SelfAttachment
