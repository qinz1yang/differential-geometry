import DifferentialGeometry.Topology.PiecewiseLinear.DoubleCoverExistence
import DifferentialGeometry.Topology.PiecewiseLinear.HomologyCocycle
import DifferentialGeometry.Topology.Homology.BettiNumber
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.Homotopy.Lifting
import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.SpanningDisk

set_option autoImplicit false
noncomputable section

open Set Bundle Topology DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section PullbackCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces] (ε : SimplicialBoolCocycle K)
  {B : Type u} [TopologicalSpace B] (g : C(B, K.space))

instance fiberNonempty_R11PL (b : K.space) :
    Nonempty (ε.toBoolCocycle.toFiberBundleCore.Fiber b) :=
  inferInstanceAs (Nonempty Bool)

abbrev PullbackCoverSpace_R11PL : Type u :=
  Bundle.TotalSpace Bool ((g : B → K.space) *ᵖ ε.toBoolCocycle.toFiberBundleCore.Fiber)

theorem isCoveringMap_pullbackCover_R11PL :
    IsCoveringMap (Bundle.TotalSpace.proj : PullbackCoverSpace_R11PL ε g → B) :=
  FiberBundle.isCoveringMap

def pullbackDeck_R11PL (y : PullbackCoverSpace_R11PL ε g) : PullbackCoverSpace_R11PL ε g :=
  ⟨y.1, !y.2⟩

theorem continuous_pullbackDeck_R11PL : Continuous (pullbackDeck_R11PL ε g) := by
  rw [(inducing_pullbackTotalSpaceEmbedding Bool ε.toBoolCocycle.toFiberBundleCore.Fiber
    (g : B → K.space)).continuous_iff]
  exact (Pullback.continuous_proj Bool _ _).prodMk
    (ε.deck_continuous.comp (Pullback.continuous_lift Bool _ _))

theorem pullbackDeck_deck_R11PL (y : PullbackCoverSpace_R11PL ε g) :
    pullbackDeck_R11PL ε g (pullbackDeck_R11PL ε g y) = y := by
  obtain ⟨x, b⟩ := y
  cases b <;> rfl

theorem pullbackDeck_ne_R11PL (y : PullbackCoverSpace_R11PL ε g) :
    pullbackDeck_R11PL ε g y ≠ y := by
  obtain ⟨x, b⟩ := y
  intro h
  have h2 : (!b) = b := congrArg (fun w : PullbackCoverSpace_R11PL ε g => (w.2 : Bool)) h
  cases b <;> simp at h2

theorem pullbackCover_fiber_cases_R11PL (y y' : PullbackCoverSpace_R11PL ε g)
    (h : y.proj = y'.proj) : y' = y ∨ y' = pullbackDeck_R11PL ε g y := by
  obtain ⟨x, b⟩ := y
  obtain ⟨x', b'⟩ := y'
  change x = x' at h
  subst h
  cases b <;> cases b' <;> simp [pullbackDeck_R11PL]

theorem t2Space_pullbackCover_R11PL [T2Space B] : T2Space (PullbackCoverSpace_R11PL ε g) := by
  refine ⟨fun y₁ y₂ hne => ?_⟩
  by_cases h : y₁.proj = y₂.proj
  · exact (isCoveringMap_pullbackCover_R11PL ε g).isSeparatedMap y₁ y₂ h hne
  · obtain ⟨u, v, hu, hv, hy₁, hy₂, huv⟩ := t2_separation h
    exact ⟨_, _, hu.preimage (Pullback.continuous_proj Bool _ _),
      hv.preimage (Pullback.continuous_proj Bool _ _), hy₁, hy₂, huv.preimage _⟩

def pbMk_R11PL (x : B) (b : Bool) : PullbackCoverSpace_R11PL ε g := ⟨x, b⟩

end PullbackCover

section Core

variable {M : Type u} [TopologicalSpace M] [T2Space M]

theorem exists_double_cover_core_R11PL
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
  classical
  have hc1 : Continuous (fun x : O => G (1, (x : M))) :=
    hGc.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      (fun x => ⟨mem_univ _, x.2⟩)
  let r : C(O, Nb) := ⟨fun x => ⟨G (1, (x : M)), hG1 x x.2⟩, hc1.subtype_mk _⟩
  let g : C(O, K.space) := (⟨e.symm, e.symm.continuous⟩ : C(Nb, K.space)).comp r
  have hg : ∀ (x : O) (hx : (x : M) ∈ Nb), g x = e.symm ⟨x, hx⟩ := fun x hx => by
    change e.symm ⟨G (1, (x : M)), hG1 x x.2⟩ = e.symm ⟨x, hx⟩
    exact congrArg e.symm (Subtype.ext (hGfix 1 x hx))
  have hcov := isCoveringMap_pullbackCover_R11PL ε g
  let X' := PullbackCoverSpace_R11PL ε g
  let pO : X' → O := Bundle.TotalSpace.proj
  have hπc : Continuous pO := Pullback.continuous_proj Bool _ _
  let p : X' → M := fun y => (pO y : M)
  have hpc : Continuous p := continuous_subtype_val.comp hπc
  have hrange : range p = O := by
    ext x
    refine ⟨fun ⟨y, hy⟩ => hy ▸ (pO y).2, fun hx => ⟨pbMk_R11PL ε g ⟨x, hx⟩ false, rfl⟩⟩
  have hcovOn : IsCoveringMapOn p O :=
    IsCoveringMapOn.of_isCoveringMap_subtype hO (fun y => (pO y).2) hcov
  let Z := ε.toBoolCocycle.toFiberBundleCore
  have hAconn : ConnectedSpace Z.TotalSpace := (ε.connectedSpace_iff).mpr hε
  have hprojc : Continuous Z.proj := ε.isCoveringMap.continuous
  let ι₀ : Z.TotalSpace → O := fun z => ⟨(e (Z.proj z) : M), hNO (e (Z.proj z)).2⟩
  have hι₀ : Continuous ι₀ :=
    (continuous_subtype_val.comp (e.continuous.comp hprojc)).subtype_mk _
  have hgι : ∀ z : Z.TotalSpace, g (ι₀ z) = Z.proj z := fun z => by
    rw [hg (ι₀ z) (e (Z.proj z)).2]
    exact e.symm_apply_apply _
  let j : Z.TotalSpace → X' := fun z => pbMk_R11PL ε g (ι₀ z) z.2
  have hlift : ∀ z : Z.TotalSpace, Pullback.lift (g : O → K.space) (j z) = z := by
    intro z
    obtain ⟨a, b⟩ := z
    change (⟨g (ι₀ ⟨a, b⟩), b⟩ : Z.TotalSpace) = ⟨a, b⟩
    rw [hgι]
  have hjc : Continuous j := by
    rw [(inducing_pullbackTotalSpaceEmbedding Bool Z.Fiber (g : O → K.space)).continuous_iff]
    have : (pullbackTotalSpaceEmbedding (F := Bool) (E := Z.Fiber) (g : O → K.space)) ∘ j =
        fun z => (ι₀ z, z) := by
      funext z
      exact Prod.ext rfl (hlift z)
    rw [this]
    exact hι₀.prodMk continuous_id
  have hQ : ∀ y : X', (pO y : M) ∈ Nb → ∃ z : Z.TotalSpace, j z = y := by
    intro y hy
    obtain ⟨x, b⟩ := y
    refine ⟨⟨e.symm ⟨x, hy⟩, b⟩, ?_⟩
    have hx : ι₀ ⟨e.symm ⟨(x : M), hy⟩, b⟩ = x := Subtype.ext (by simp [ι₀])
    change pbMk_R11PL ε g (ι₀ ⟨e.symm ⟨(x : M), hy⟩, b⟩) b = pbMk_R11PL ε g x b
    rw [hx]
  have hHc' : Continuous fun w : unitInterval × Z.TotalSpace => H (w.1, (e (Z.proj w.2) : M)) :=
    hHc.comp_continuous (continuous_fst.prodMk
      (continuous_subtype_val.comp (e.continuous.comp (hprojc.comp continuous_snd))))
      (fun w => ⟨mem_univ _, (e (Z.proj w.2)).2⟩)
  let Hh : C(unitInterval × Z.TotalSpace, O) :=
    ⟨fun w => ⟨H (w.1, (e (Z.proj w.2) : M)), hNO (hHmaps w.1 (e (Z.proj w.2)).2)⟩,
      hHc'.subtype_mk _⟩
  let j' : C(Z.TotalSpace, X') := ⟨j, hjc⟩
  have hH_0 : ∀ z, Hh (0, z) = Bundle.TotalSpace.proj (j' z) := fun z =>
    Subtype.ext (hH0 _ (e (Z.proj z)).2)
  let Λ := hcov.liftHomotopy Hh j' hH_0
  have hΛlift : ∀ t z, Bundle.TotalSpace.proj (Λ (t, z)) = Hh (t, z) := fun t z =>
    congr_fun (hcov.liftHomotopy_lifts Hh j' hH_0) (t, z)
  have hΛzero : ∀ z, Λ (0, z) = j z := fun z => hcov.liftHomotopy_zero Hh j' hH_0 z
  have hKc : Continuous fun z => Λ (1, z) :=
    Λ.continuous.comp (continuous_const.prodMk continuous_id)
  have hKrange : ∀ z, p (Λ (1, z)) ∈ range f := fun z => by
    have h1 : p (Λ (1, z)) = H (1, (e (Z.proj z) : M)) := congrArg Subtype.val (hΛlift 1 z)
    rw [h1, hH1 _ (e (Z.proj z)).2]
    exact hRmaps (e (Z.proj z)).2
  have hKfix : ∀ z, (e (Z.proj z) : M) ∈ range f → Λ (1, z) = j z := fun z hz => by
    have key : (fun t : unitInterval => Λ (t, z)) = fun _ => j z := by
      refine hcov.eq_of_comp_eq (A := unitInterval)
        (Λ.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const ?_ 0
        (hΛzero z)
      funext t
      exact Subtype.ext ((congrArg Subtype.val (hΛlift t z)).trans (hHfix t _ hz))
    exact congr_fun key 1
  have hpre : p ⁻¹' range f = range fun z => Λ (1, z) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, rfl⟩ := hQ y (hLN hy)
      exact ⟨z, hKfix z hy⟩
    · rintro ⟨z, rfl⟩
      exact hKrange z
  have hconnL : IsConnected (p ⁻¹' range f) := by
    rw [hpre]
    exact isConnected_range hKc
  have hconnX : ConnectedSpace X' := by
    obtain ⟨z₀⟩ := (inferInstance : Nonempty Z.TotalSpace)
    refine connectedSpace_iff_univ.mpr ⟨⟨j z₀, mem_univ _⟩, ?_⟩
    refine isPreconnected_of_forall (j z₀) fun y _ => ?_
    have hγc : Continuous fun t : unitInterval => G (t, (pO y : M)) :=
      hGc.comp_continuous (continuous_id.prodMk continuous_const) (fun t => ⟨mem_univ _, (pO y).2⟩)
    let γ : C(unitInterval, O) := ⟨fun t => ⟨G (t, (pO y : M)), hGmaps t (pO y).2⟩,
      hγc.subtype_mk _⟩
    have hγ0 : γ 0 = Bundle.TotalSpace.proj y := Subtype.ext (hG0 _ (pO y).2)
    let Γ := hcov.liftPath γ y hγ0
    have hΓ1 : (pO (Γ 1) : M) ∈ Nb := by
      have h1 : Bundle.TotalSpace.proj (Γ 1) = γ 1 := congr_fun (hcov.liftPath_lifts γ y hγ0) 1
      rw [show (pO (Γ 1) : M) = (γ 1 : M) from congrArg Subtype.val h1]
      exact hG1 _ (pO y).2
    obtain ⟨z₁, hz₁⟩ := hQ (Γ 1) hΓ1
    refine ⟨range Γ ∪ range j, subset_univ _, Or.inr ⟨z₀, rfl⟩,
      Or.inl ⟨0, hcov.liftPath_zero γ y hγ0⟩, ?_⟩
    exact IsPreconnected.union (Γ 1) ⟨1, rfl⟩ ⟨z₁, hz₁⟩
      (isConnected_range Γ.continuous).isPreconnected
      (isConnected_range hjc).isPreconnected
  have hconnO : IsConnected O := hrange ▸ isConnected_range hpc
  have : LocallyPathConnectedSpace closedDisk :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let fO : C(closedDisk, O) := ⟨fun z => ⟨f z, hNO (hLN ⟨z, rfl⟩)⟩, f.continuous.subtype_mk _⟩
  let a₀ : closedDisk := ⟨0, by simp⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts fO a₀
    (pbMk_R11PL ε g (fO a₀) false) rfl
  refine ⟨X', inferInstance, p, pullbackDeck_R11PL ε g, F, t2Space_pullbackCover_R11PL ε g,
    hpc, hrange, hcovOn, hconnX, hconnO, continuous_pullbackDeck_R11PL ε g, fun _ => rfl,
    pullbackDeck_deck_R11PL ε g, pullbackDeck_ne_R11PL ε g, fun x y h => ?_, hconnL, fun z => ?_⟩
  · exact pullbackCover_fiber_cases_R11PL ε g x y (Subtype.ext h)
  · exact congrArg Subtype.val (congr_fun hF z)

theorem exists_homeomorph_of_presentation_R11PL {N' : ℕ}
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

theorem exists_double_cover_of_relRegularNbhd_R11PL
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
  obtain ⟨e, -⟩ := exists_homeomorph_of_presentation_R11PL hAb hbc hbi hbN
  have : ConnectedSpace Nb := isConnected_iff_connectedSpace.mp hNb
  have : ConnectedSpace Ab.space := e.symm.surjective.connectedSpace e.symm.continuous
  exact exists_double_cover_core_R11PL ε hε e hLN hRmaps hHc hH0 hH1 hHfix hHmaps hO hNO hGc hG0 hG1
    hGfix hGmaps

end Core

section Betti

theorem exists_double_cover_of_relRegularNbhd_of_betti_R11PL {M : Type} [TopologicalSpace M]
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
  obtain ⟨e, -⟩ := exists_homeomorph_of_presentation_R11PL hAb hbc hbi hbN
  have : ConnectedSpace Nb := isConnected_iff_connectedSpace.mp hNb
  have : ConnectedSpace Ab.space := e.symm.surjective.connectedSpace e.symm.continuous
  have hpos : 0 < Homology.bettiNumber (ZMod 2) (TopCat.of Ab.space) 1 := by
    rw [Homology.bettiNumber_eq_of_homotopyEquiv (ZMod 2) (X := TopCat.of Ab.space)
      (Y := TopCat.of Nb) e.toHomotopyEquiv 1]
    exact hbetti
  obtain ⟨ε, hε⟩ := SimplicialBoolCocycle.exists_not_isCoboundary_of_bettiNumber_one_pos Ab hpos
  exact exists_double_cover_core_R11PL ε hε e hLN hRmaps hHc hH0 hH1 hHfix hHmaps hO hNO hGc hG0 hG1
    hGfix hGmaps

end Betti

end DifferentialGeometry.Topology.PiecewiseLinear
