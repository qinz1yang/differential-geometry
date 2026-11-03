module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusBigonRegular
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusMappingClass

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

def IsRegularHeight (φ : TDiff) (s : Circle) : Prop :=
  ∀ z, heightOnCircle φ z = s → mfderiv (𝓡 1) (𝓡 1) (heightOnCircle φ) z ≠ 0

theorem contMDiff_alphaCircle : ContMDiff (𝓡 1) torusModel ∞ alphaCircle :=
  contMDiff_id.prodMk contMDiff_const

theorem contMDiff_heightOnCircle (φ : TDiff) :
    ContMDiff (𝓡 1) (𝓡 1) ∞ (heightOnCircle φ) :=
  contMDiff_snd.comp (φ.contMDiff.comp contMDiff_alphaCircle)

theorem exists_isRegularHeight_mem (φ : TDiff) {U : Set Circle} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ s ∈ U, IsRegularHeight φ s :=
  circle_exists_regular_mem (contMDiff_heightOnCircle φ) hU hne

theorem exists_isRegularHeight (φ : TDiff) : ∃ s : Circle, IsRegularHeight φ s := by
  obtain ⟨s, -, hs⟩ := exists_isRegularHeight_mem φ isOpen_univ univ_nonempty
  exact ⟨s, hs⟩

theorem IsRegularHeight.finite {φ : TDiff} {s : Circle} (hs : IsRegularHeight φ s) :
    {z | heightOnCircle φ z = s}.Finite :=
  circle_finite_fiber_of_regular (contMDiff_heightOnCircle φ) hs

end DifferentialGeometry.Topology.ThreeManifold.Seifert
