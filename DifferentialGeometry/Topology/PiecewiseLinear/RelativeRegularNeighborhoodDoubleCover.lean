module

public import Mathlib.Topology.FiberBundle.Constructions
public import Mathlib.Topology.Homotopy.Lifting
public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.SpanningDisk
public import DifferentialGeometry.Topology.PiecewiseLinear.HomologyCocycle
public import DifferentialGeometry.Topology.Covering.DoubleCover

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Bundle Topology DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Core

variable {M : Type u} [TopologicalSpace M] [T2Space M]

theorem exists_double_cover_core
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [ConnectedSpace K.space]
    (ε : SimplicialBoolCocycle K) (hε : ¬ ε.IsCoboundary)
    {Nb : Set M} (e : K.space ≃ₜ Nb)
    {f : C(closedDisk, M)} (hLN : range f ⊆ Nb) {R : M → M} (hRmaps : MapsTo R Nb (range f))
    {H : unitInterval × M → M} (hHc : ContinuousOn H (univ ×ˢ Nb))
    (hH0 : ∀ x ∈ Nb, H (0, x) = x) (hH1 : ∀ x ∈ Nb, H (1, x) = R x)
    (hHfix : ∀ t, ∀ x ∈ range f, H (t, x) = x) (hHmaps : ∀ t, MapsTo (fun x => H (t, x)) Nb Nb)
    {O : Set M} (hO : IsOpen O) (hNO : Nb ⊆ O) {G : unitInterval × M → M}
    (hGc : ContinuousOn G (univ ×ˢ O)) (hG0 : ∀ x ∈ O, G (0, x) = x)
    (hG1 : ∀ x ∈ O, G (1, x) ∈ Nb) (hGfix : ∀ t, ∀ x ∈ Nb, G (t, x) = x)
    (hGmaps : ∀ t, MapsTo (fun x => G (t, x)) O O) :
    ∃ (X' : Type u) (_ : TopologicalSpace X') (p : X' → M) (τ : X' → X') (f' : C(closedDisk, X')),
      T2Space X' ∧ Continuous p ∧ range p = O ∧ IsCoveringMapOn p O ∧ ConnectedSpace X' ∧
      IsConnected O ∧ Continuous τ ∧ (∀ x, p (τ x) = p x) ∧ (∀ x, τ (τ x) = x) ∧
      (∀ x, τ x ≠ x) ∧ (∀ x y, p x = p y → y = x ∨ y = τ x) ∧
      IsConnected (p ⁻¹' range f) ∧ (∀ z, p (f' z) = f z) := by
  let _ : LocallyPathConnectedSpace closedDisk :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  exact DifferentialGeometry.Topology.Covering.exists_connected_double_cover_of_not_is_coboundary
    ε hε e hLN hRmaps hHc hH0 hH1 hHfix hHmaps hO hNO hGc hG0 hG1 hGfix hGmaps

theorem exists_homeomorph_of_presentation {N' : ℕ}
    {Ab : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N'))}
    (hAb : Ab.faces.Finite) {hb : EuclideanSpace ℝ (Fin N') → M}
    (hbc : ContinuousOn hb Ab.space) (hbi : InjOn hb Ab.space) {Nb : Set M}
    (hbN : hb '' Ab.space = Nb) : ∃ e : Ab.space ≃ₜ Nb, ∀ x, (e x : M) = hb x := by
  have : CompactSpace Ab.space := isCompact_iff_compactSpace.mp
    (hAb.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ)
  have hcont : Continuous fun x : Ab.space => hb x := hbc.domRestrict
  have hinj : Function.Injective fun x : Ab.space => hb x := fun x y hxy =>
    Subtype.ext (hbi x.2 y.2 hxy)
  have hrange : range (fun x : Ab.space => hb x) = Nb := by
    rw [← hbN]
    ext x
    simp
  exact ⟨(hcont.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hrange), fun _ => rfl⟩

theorem exists_double_cover_of_relRegularNbhd
    {N' : ℕ} {Ab : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N'))}
    (hAb : Ab.faces.Finite) {hb : EuclideanSpace ℝ (Fin N') → M}
    (hbc : ContinuousOn hb Ab.space) (hbi : InjOn hb Ab.space) {Nb : Set M}
    (hbN : hb '' Ab.space = Nb) (hNb : IsConnected Nb)
    (ε : SimplicialBoolCocycle Ab) (hε : ¬ ε.IsCoboundary)
    {f : C(closedDisk, M)} (hLN : range f ⊆ Nb) {R : M → M} (hRmaps : MapsTo R Nb (range f))
    {H : unitInterval × M → M} (hHc : ContinuousOn H (univ ×ˢ Nb))
    (hH0 : ∀ x ∈ Nb, H (0, x) = x) (hH1 : ∀ x ∈ Nb, H (1, x) = R x)
    (hHfix : ∀ t, ∀ x ∈ range f, H (t, x) = x) (hHmaps : ∀ t, MapsTo (fun x => H (t, x)) Nb Nb)
    {O : Set M} (hO : IsOpen O) (hNO : Nb ⊆ O) {G : unitInterval × M → M}
    (hGc : ContinuousOn G (univ ×ˢ O)) (hG0 : ∀ x ∈ O, G (0, x) = x)
    (hG1 : ∀ x ∈ O, G (1, x) ∈ Nb) (hGfix : ∀ t, ∀ x ∈ Nb, G (t, x) = x)
    (hGmaps : ∀ t, MapsTo (fun x => G (t, x)) O O) :
    ∃ (X' : Type u) (_ : TopologicalSpace X') (p : X' → M) (τ : X' → X') (f' : C(closedDisk, X')),
      T2Space X' ∧ Continuous p ∧ range p = O ∧ IsCoveringMapOn p O ∧ ConnectedSpace X' ∧
      IsConnected O ∧ Continuous τ ∧ (∀ x, p (τ x) = p x) ∧ (∀ x, τ (τ x) = x) ∧
      (∀ x, τ x ≠ x) ∧ (∀ x y, p x = p y → y = x ∨ y = τ x) ∧
      IsConnected (p ⁻¹' range f) ∧ (∀ z, p (f' z) = f z) := by
  have : Finite Ab.faces := hAb.to_subtype
  obtain ⟨e, -⟩ := exists_homeomorph_of_presentation hAb hbc hbi hbN
  have : ConnectedSpace Nb := isConnected_iff_connectedSpace.mp hNb
  have : ConnectedSpace Ab.space := e.symm.surjective.connectedSpace e.symm.continuous
  exact exists_double_cover_core ε hε e hLN hRmaps hHc hH0 hH1 hHfix hHmaps hO hNO hGc hG0 hG1
    hGfix hGmaps

end Core

section Betti

theorem exists_double_cover_of_relRegularNbhd_of_betti {M : Type} [TopologicalSpace M]
    [T2Space M] {Nb : Set M}
    (hpres : ∃ (N' : ℕ) (Ab : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N')))
      (hb : EuclideanSpace ℝ (Fin N') → M), Ab.faces.Finite ∧ ContinuousOn hb Ab.space ∧
      InjOn hb Ab.space ∧ hb '' Ab.space = Nb)
    (hNb : IsConnected Nb) (hbetti : 0 < Homology.bettiNumber (ZMod 2) (TopCat.of Nb) 1)
    {f : C(closedDisk, M)} (hLN : range f ⊆ Nb) {R : M → M} (hRmaps : MapsTo R Nb (range f))
    {H : unitInterval × M → M} (hHc : ContinuousOn H (univ ×ˢ Nb))
    (hH0 : ∀ x ∈ Nb, H (0, x) = x) (hH1 : ∀ x ∈ Nb, H (1, x) = R x)
    (hHfix : ∀ t, ∀ x ∈ range f, H (t, x) = x) (hHmaps : ∀ t, MapsTo (fun x => H (t, x)) Nb Nb)
    {O : Set M} (hO : IsOpen O) (hNO : Nb ⊆ O) {G : unitInterval × M → M}
    (hGc : ContinuousOn G (univ ×ˢ O)) (hG0 : ∀ x ∈ O, G (0, x) = x)
    (hG1 : ∀ x ∈ O, G (1, x) ∈ Nb) (hGfix : ∀ t, ∀ x ∈ Nb, G (t, x) = x)
    (hGmaps : ∀ t, MapsTo (fun x => G (t, x)) O O) :
    ∃ (X' : Type) (_ : TopologicalSpace X') (p : X' → M) (τ : X' → X') (f' : C(closedDisk, X')),
      T2Space X' ∧ Continuous p ∧ range p = O ∧ IsCoveringMapOn p O ∧ ConnectedSpace X' ∧
      IsConnected O ∧ Continuous τ ∧ (∀ x, p (τ x) = p x) ∧ (∀ x, τ (τ x) = x) ∧
      (∀ x, τ x ≠ x) ∧ (∀ x y, p x = p y → y = x ∨ y = τ x) ∧
      IsConnected (p ⁻¹' range f) ∧ (∀ z, p (f' z) = f z) := by
  obtain ⟨N', Ab, hb, hAb, hbc, hbi, hbN⟩ := hpres
  have : Finite Ab.faces := hAb.to_subtype
  obtain ⟨e, -⟩ := exists_homeomorph_of_presentation hAb hbc hbi hbN
  have : ConnectedSpace Nb := isConnected_iff_connectedSpace.mp hNb
  have : ConnectedSpace Ab.space := e.symm.surjective.connectedSpace e.symm.continuous
  have hpos : 0 < Homology.bettiNumber (ZMod 2) (TopCat.of Ab.space) 1 := by
    rw [Homology.bettiNumber_eq_of_homotopyEquiv (ZMod 2) (X := TopCat.of Ab.space)
      (Y := TopCat.of Nb) e.toHomotopyEquiv 1]
    exact hbetti
  obtain ⟨ε, hε⟩ := SimplicialBoolCocycle.exists_not_isCoboundary_of_bettiNumber_one_pos Ab hpos
  exact exists_double_cover_core ε hε e hLN hRmaps hHc hH0 hH1 hHfix hHmaps hO hNO hGc hG0 hG1
    hGfix hGmaps

end Betti

end DifferentialGeometry.Topology.PiecewiseLinear
