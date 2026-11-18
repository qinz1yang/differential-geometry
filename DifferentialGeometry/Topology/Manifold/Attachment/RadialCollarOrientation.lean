module

public import DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Topology.Manifold.Attachment.RadialEmbedding
public import DifferentialGeometry.Topology.Manifold.ImmersionDifferential
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingFromOpen
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationComparison
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationPullback
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.Manifold.Attachment
abbrev RadialCollarOrientation.E3 := EuclideanSpace ℝ (Fin 3)
abbrev RadialCollarOrientation.S2 := Metric.sphere (0 : RadialCollarOrientation.E3) 1
abbrev RadialCollarOrientation.Collar (B : ℝ) := RadialCollarOrientation.S2 × Ico (0 : ℝ) B

def radialCollarOrientationMap (L B : ℝ) (q : RadialCollarOrientation.Collar B) : RadialCollarOrientation.E3 := (L + q.2.val) • q.1.val

theorem radialCollarOrientationMap_isSmoothEmbedding {L B : ℝ} (hL : 0 < L) (hB : 0 < B) :
    letI := halfClosedIntervalChartedSpace hB
    IsSmoothEmbedding ProductHalfSpaceBoundary.SphereHalfSpaceModel (𝓡 3) ∞ (radialCollarOrientationMap L B) := by
  let := halfClosedIntervalChartedSpace hB
  exact isSmoothEmbedding_fromOpen ProductHalfSpaceBoundary.SphereHalfSpaceModel (𝓡 3) _ (retainedRadialMap hL)
    (isSmoothEmbedding_retainedRadialMap hL hB)

theorem radialCollarOrientationMap_mfderiv_bijective {L B : ℝ} (hL : 0 < L) (hB : 0 < B)
    (q : RadialCollarOrientation.Collar B) :
    letI := halfClosedIntervalChartedSpace hB
    Bijective (mfderiv ProductHalfSpaceBoundary.SphereHalfSpaceModel (𝓡 3) (radialCollarOrientationMap L B) q) := by
  let := halfClosedIntervalChartedSpace hB
  exact bijective_mfderiv_of_isImmersionAt ProductHalfSpaceBoundary.SphereHalfSpaceModel (𝓡 3) _ q
    ((radialCollarOrientationMap_isSmoothEmbedding hL hB).isImmersion.isImmersionAt q) (by simp)

def radialCollarSmoothOrientation {L B : ℝ} (hL : 0 < L) (hB : 0 < B)
    (o : Orientation ℝ RadialCollarOrientation.E3 (Fin (Module.finrank ℝ RadialCollarOrientation.E3))) :
    letI := halfClosedIntervalChartedSpace hB
    letI := halfClosedInterval_isManifold hB
    SmoothOrientation ProductHalfSpaceBoundary.SphereHalfSpaceModel (RadialCollarOrientation.Collar B) := by
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  exact pullbackSmoothOrientation ProductHalfSpaceBoundary.SphereHalfSpaceModel (𝓡 3) (radialCollarOrientationMap L B)
    (radialCollarOrientationMap_isSmoothEmbedding hL hB).contMDiff
    (radialCollarOrientationMap_mfderiv_bijective hL hB) (euclideanSmoothOrientation RadialCollarOrientation.E3 o)

theorem radialCollarSmoothOrientation_neg_apply {L B : ℝ} (hL : 0 < L) (hB : 0 < B)
    (o : Orientation ℝ RadialCollarOrientation.E3 (Fin (Module.finrank ℝ RadialCollarOrientation.E3))) (q : RadialCollarOrientation.Collar B) :
    letI := halfClosedIntervalChartedSpace hB
    letI := halfClosedInterval_isManifold hB
    (radialCollarSmoothOrientation hL hB (-o)).val q =
      -(radialCollarSmoothOrientation hL hB o).val q := by
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  exact tangentOrientationEquiv_neg
    (differentialEquivOfBijective ProductHalfSpaceBoundary.SphereHalfSpaceModel (𝓡 3) (radialCollarOrientationMap L B)
      (radialCollarOrientationMap_mfderiv_bijective hL hB) q).symm.toLinearEquiv o

theorem exists_radialCollarSmoothOrientation {L B : ℝ} (hL : 0 < L) (hB : 0 < B) :
    letI := halfClosedIntervalChartedSpace hB
    letI := halfClosedInterval_isManifold hB
    ∀ O : SmoothOrientation ProductHalfSpaceBoundary.SphereHalfSpaceModel (RadialCollarOrientation.Collar B),
      ∃ o : Orientation ℝ RadialCollarOrientation.E3 (Fin (Module.finrank ℝ RadialCollarOrientation.E3)),
        (o = (Module.finBasis ℝ RadialCollarOrientation.E3).orientation ∨ o = -(Module.finBasis ℝ RadialCollarOrientation.E3).orientation) ∧
        ∀ q : RadialCollarOrientation.Collar B, (radialCollarSmoothOrientation hL hB o).val q = O.val q := by
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  refine fun O => ?_
  let : ConnectedSpace RadialCollarOrientation.S2 := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) (0 : RadialCollarOrientation.E3) (by norm_num : (0 : ℝ) ≤ 1))
  let : PreconnectedSpace (Ico (0 : ℝ) B) := Subtype.preconnectedSpace isPreconnected_Ico
  let o₀ : Orientation ℝ RadialCollarOrientation.E3 (Fin (Module.finrank ℝ RadialCollarOrientation.E3)) := (Module.finBasis ℝ RadialCollarOrientation.E3).orientation
  let y : RadialCollarOrientation.S2 := Classical.choice (NormedSpace.sphere_nonempty_rclike ℝ (E := RadialCollarOrientation.E3) (r := (1 : ℝ)) zero_le_one)
  let q₀ : RadialCollarOrientation.Collar B := (y, ⟨0, le_rfl, hB⟩)
  rcases smoothOrientation_eq_or_eq_neg ProductHalfSpaceBoundary.SphereHalfSpaceModel O (radialCollarSmoothOrientation hL hB o₀) q₀ with h | h
  · exact ⟨o₀, Or.inl rfl, fun q => (h q).symm⟩
  · refine ⟨-o₀, Or.inr rfl, ?_⟩
    intro q
    rw [radialCollarSmoothOrientation_neg_apply]
    exact (h q).symm
end DifferentialGeometry.Topology.Manifold.Attachment
