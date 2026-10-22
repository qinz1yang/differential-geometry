import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblyInverseSmooth
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblyCutSystem

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace PieceFold

variable {W : CompactCarrier.{u}} (P : PieceFold W)

theorem isClosedEmbedding_map (hinj : Injective P.map) :
    _root_.Topology.IsClosedEmbedding P.map :=
  P.continuous_map.isClosedEmbedding hinj

theorem exists_lift_of_injective (hinj : Injective P.map)
    {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {K : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold K ∞ X]
    (c : PartialDiffeomorph K W.model X W.Carrier ∞) (hc : c.target ⊆ range P.map) :
    ∃ c' : PartialDiffeomorph K (𝓡∂ 3) X P.Piece ∞,
      c'.source = c.source ∧ c'.target = P.map ⁻¹' c.target ∧
      ∀ p, p ∈ c.source → P.map (c' p) = c p := by
  classical
  let g : X → P.Piece := fun p => Function.invFun P.map (c p)
  let f : P.Piece → X := fun q => c.symm (P.map q)
  have hmg : ∀ p, p ∈ c.source → P.map (g p) = c p :=
    fun p hp => Function.invFun_eq (hc (c.map_source hp))
  have hgm : ∀ q, Function.invFun P.map (P.map q) = q := Function.leftInverse_invFun hinj
  let A : Set P.Piece := P.map ⁻¹' c.target
  have hA : IsOpen A := c.open_target.preimage P.continuous_map
  have hf : ContMDiffOn (𝓡∂ 3) K ∞ f A :=
    c.contMDiffOn_invFun.comp P.smooth.contMDiffOn (fun _ hq => hq)
  have hfA : MapsTo f A c.source := fun q hq => c.map_target hq
  have hgB : MapsTo g c.source A := by
    intro p hp
    change P.map (g p) ∈ c.target
    rw [hmg p hp]
    exact c.map_source hp
  have hfg : ∀ p ∈ c.source, f (g p) = p := by
    intro p hp
    change c.symm (P.map (g p)) = p
    rw [hmg p hp]
    exact c.left_inv hp
  have hgf : ∀ q ∈ A, g (f q) = q := by
    intro q hq
    have hr : c.toPartialEquiv (c.symm.toPartialEquiv (P.map q)) = P.map q :=
      c.toPartialEquiv.right_inv hq
    change Function.invFun P.map (c.toPartialEquiv (c.symm.toPartialEquiv (P.map q))) = q
    rw [hr, hgm]
  have hgc : ContinuousOn g c.source := by
    rw [(P.isClosedEmbedding_map hinj).isInducing.continuousOn_iff]
    exact c.contMDiffOn_toFun.continuousOn.congr fun p hp => hmg p hp
  have hbij : ∀ q ∈ A, Bijective (mfderiv (𝓡∂ 3) K f q) := by
    intro q hq
    have hloc := c.symm.isLocalDiffeomorphAt W.model K ∞ (show P.map q ∈ c.symm.source from hq)
    have hc' : MDifferentiableAt W.model K c.symm (P.map q) :=
      hloc.mdifferentiableAt (by simp)
    rw [show f = c.symm ∘ P.map from rfl,
      mfderiv_comp q hc' (P.mdifferentiable_map q), ContinuousLinearMap.coe_comp,
      ← hloc.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (hloc.mfderivToContinuousLinearEquiv (by simp)).bijective.comp (P.mfderiv_bijective q)
  have hgs : ContMDiffOn K (𝓡∂ 3) ∞ g c.source :=
    contMDiffOn_of_leftInverse_of_bijective_mfderiv hA c.open_source hf hfA hgB hfg hgf hgc hbij
  refine ⟨{ toFun := g
            invFun := f
            source := c.source
            target := A
            map_source' := hgB
            map_target' := hfA
            left_inv' := hfg
            right_inv' := hgf
            open_source := c.open_source
            open_target := hA
            contMDiffOn_toFun := hgs
            contMDiffOn_invFun := hf }, rfl, rfl, hmg⟩

theorem exists_halfCollarLift_of_injective (hinj : Injective P.map)
    (c : PartialDiffeomorph halfCollarModel W.model (Torus × EuclideanHalfSpace 1) W.Carrier ∞)
    (hcs : c.source = halfCollarSource) (hc : c.target ⊆ range P.map) :
    ∃ c' : PartialDiffeomorph halfCollarModel (𝓡∂ 3) (Torus × EuclideanHalfSpace 1) P.Piece ∞,
      c'.source = halfCollarSource ∧ c'.target = P.map ⁻¹' c.target ∧
      ∀ p, p ∈ halfCollarSource → P.map (c' p) = c p := by
  obtain ⟨c', hs, ht, hv⟩ := P.exists_lift_of_injective hinj c hc
  exact ⟨c', hs.trans hcs, ht, fun p hp => hv p (hcs ▸ hp)⟩

end PieceFold

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
