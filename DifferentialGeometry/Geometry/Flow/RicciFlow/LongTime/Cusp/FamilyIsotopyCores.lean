module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ExteriorKernel
public import DifferentialGeometry.Topology.FundamentalGroup.StageTransportBasic
public import DifferentialGeometry.Topology.Manifold.FamilyIsotopyMain

public section

section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology Set Filter Topology
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {K : ℕ} {slices : ℕ → RegularSlice F.observation}

theorem image_region_eq_of_ambient {L : LateCutFamily F K slices}
    (E : PersistentCuspExterior L.cores) (s t : ℝ) (hs : E.start ≤ s) (ht : E.start ≤ t)
    (Φ : (postStage F.observation s).Carrier ≃ₜ (postStage F.observation t).Carrier)
    (hΦ : ∀ (i : Fin L.cores.count) (c : (E.truncation i).core.Carrier),
      Φ (L.cores.map i s (E.after_cores.trans hs) ((E.truncation i).inclusion c)) =
        L.cores.map i t (E.after_cores.trans ht) ((E.truncation i).inclusion c)) :
    Φ '' (E.region s) = E.region t := by
  unfold PersistentCuspExterior.region
  rw [dite_eq_left hs, dite_eq_left ht, Φ.image_compl, image_iUnion]
  congr 2
  funext i
  simp only [image_image, hΦ]

theorem exists_regionHomeo_of_ambient {L : LateCutFamily F K slices}
    (E : PersistentCuspExterior L.cores) (s t : ℝ) (hs : E.start ≤ s) (ht : E.start ≤ t)
    (Φ : (postStage F.observation s).Carrier ≃ₜ (postStage F.observation t).Carrier)
    (hΦ : ∀ (i : Fin L.cores.count) (c : (E.truncation i).core.Carrier),
      Φ (L.cores.map i s (E.after_cores.trans hs) ((E.truncation i).inclusion c)) =
        L.cores.map i t (E.after_cores.trans ht) ((E.truncation i).inclusion c)) :
    ∃ e : E.region s ≃ₜ E.region t, ∀ (i : Fin L.cores.count) (q : Fin (E.truncation i).count)
      (z : Torus), e (portLoopRegionMap E i q s hs z) = portLoopRegionMap E i q t ht z := by
  refine ⟨(Φ.image (E.region s)).trans (Homeomorph.setCongr (image_region_eq_of_ambient E s t hs ht Φ hΦ)),
    fun i q z => ?_⟩
  apply Subtype.ext
  change Φ (portLoopMap E i q s hs z : (postStage F.observation s).Carrier) =
    portLoopMap E i q t ht z
  simp only [portLoopMap_apply]
  rw [(E.truncation i).cusp_zero q z]
  exact hΦ i _

theorem kernel_region_eq_of_ambient {L : LateCutFamily F K slices}
    (E : PersistentCuspExterior L.cores) (s t : ℝ) (hs : E.start ≤ s) (ht : E.start ≤ t)
    (Φ : (postStage F.observation s).Carrier ≃ₜ (postStage F.observation t).Carrier)
    (hΦ : ∀ (i : Fin L.cores.count) (c : (E.truncation i).core.Carrier),
      Φ (L.cores.map i s (E.after_cores.trans hs) ((E.truncation i).inclusion c)) =
        L.cores.map i t (E.after_cores.trans ht) ((E.truncation i).inclusion c))
    (i : Fin L.cores.count) (q : Fin (E.truncation i).count) (x : Torus) :
    (FundamentalGroup.map (portLoopRegionMap E i q s hs) x).ker =
      (FundamentalGroup.map (portLoopRegionMap E i q t ht) x).ker := by
  obtain ⟨e, he⟩ := exists_regionHomeo_of_ambient E s t hs ht Φ hΦ
  have : portLoopRegionMap E i q t ht =
      (e : C(E.region s, E.region t)).comp (portLoopRegionMap E i q s hs) :=
    ContinuousMap.ext fun z => (he i q z).symm
  rw [this, kernel_comp_homeomorph]

theorem hlocal_of_common_retained {L : LateCutFamily F K slices}
    (hret : ∀ (E : PersistentCuspExterior L.cores) (i : Fin L.cores.count)
      (q : Fin (E.truncation i).count) (x : Torus) (τ : Ici E.start),
      ∀ᶠ s : Ici E.start in 𝓝 τ, ∃ (C : Type u) (_ : TopologicalSpace C) (a : C(Torus, C))
        (jA : C(C, E.region s.1)) (jB : C(C, E.region τ.1)),
        (∀ z, jA (a z) = portLoopRegionMap E i q s.1 s.2 z) ∧
        (∀ z, jB (a z) = portLoopRegionMap E i q τ.1 τ.2 z) ∧
        Function.Injective (FundamentalGroup.map jA (a x)) ∧
        Function.Injective (FundamentalGroup.map jB (a x))) :
    ∀ (E : PersistentCuspExterior L.cores) (i : Fin L.cores.count)
      (q : Fin (E.truncation i).count) (x : Torus),
      IsLocallyConstant (fun τ : Ici E.start =>
        (FundamentalGroup.map (portLoopRegionMap E i q τ.1 τ.2) x).ker) := by
  intro E i q x
  rw [IsLocallyConstant.iff_eventually_eq]
  intro τ
  filter_upwards [hret E i q x τ] with s ⟨C, _, a, jA, jB, hA, hB, hjA, hjB⟩
  have hsA : portLoopRegionMap E i q s.1 s.2 = jA.comp a := ContinuousMap.ext fun z => (hA z).symm
  have hsB : portLoopRegionMap E i q τ.1 τ.2 = jB.comp a := ContinuousMap.ext fun z => (hB z).symm
  obtain ⟨h1, h2⟩ := kernel_common_core a jA jB x hjA hjB
  rw [hsA, hsB]
  exact h1.trans h2

end DifferentialGeometry.RicciFlow.LongTime
end
end

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology Set Filter Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {P₀ : EventData.OrientedThreeStage.{u}} {g : P₀.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P₀ g}
  {K : ℕ} {slices : ℕ → RegularSlice F.observation}

theorem exists_ambient_of_smooth_cores {L : LateCutFamily F K slices}
    (E : PersistentCuspExterior L.cores) (s t : ℝ) (hs : E.start ≤ s) (ht : E.start ≤ t)
    {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
    [IsManifold (𝓡 3) ∞ P] [T2Space P] [SigmaCompactSpace P]
    (Fam : ∀ i : Fin L.cores.count, ℝ × (L.cores.model i).Carrier → P)
    {J : Set ℝ} {U : ∀ i : Fin L.cores.count, Set (L.cores.model i).Carrier}
    (hJ : IsOpen J) (hU : ∀ i, IsOpen (U i))
    (hKU : ∀ i, range (E.truncation i).inclusion ⊆ U i) {a b : ℝ} (hab : a ≤ b)
    (hJab : Icc a b ⊆ J)
    (hF : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (Fam i) (J ×ˢ U i))
    (himm : ∀ i, ∀ τ ∈ J, ∀ x ∈ U i,
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) (fun y => Fam i (τ, y)) x))
    (hinj : ∀ i, ∀ τ ∈ J, InjOn (fun y => Fam i (τ, y)) (range (E.truncation i).inclusion))
    (hdisj : ∀ i j, i ≠ j → ∀ τ ∈ J, ∀ x ∈ range (E.truncation i).inclusion,
      ∀ x' ∈ range (E.truncation j).inclusion, Fam i (τ, x) ≠ Fam j (τ, x'))
    (ιs : P → (postStage F.observation s).Carrier) (hιs : IsOpenEmbedding ιs)
    (ιt : P → (postStage F.observation t).Carrier)
    (e : (postStage F.observation s).Carrier ≃ₜ (postStage F.observation t).Carrier)
    (he : ∀ p, e (ιs p) = ιt p) (hs' : s ∈ Icc a b) (ht' : t ∈ Icc a b)
    (hfs : ∀ (i : Fin L.cores.count) (c : (E.truncation i).core.Carrier),
      L.cores.map i s (E.after_cores.trans hs) ((E.truncation i).inclusion c) =
        ιs (Fam i (s, (E.truncation i).inclusion c)))
    (hft : ∀ (i : Fin L.cores.count) (c : (E.truncation i).core.Carrier),
      L.cores.map i t (E.after_cores.trans ht) ((E.truncation i).inclusion c) =
        ιt (Fam i (t, (E.truncation i).inclusion c))) :
    ∃ Φ : (postStage F.observation s).Carrier ≃ₜ (postStage F.observation t).Carrier,
      ∀ (i : Fin L.cores.count) (c : (E.truncation i).core.Carrier),
        Φ (L.cores.map i s (E.after_cores.trans hs) ((E.truncation i).inclusion c)) =
          L.cores.map i t (E.after_cores.trans ht) ((E.truncation i).inclusion c) := by
  classical
  have hK : ∀ i, IsCompact (range (E.truncation i).inclusion) := fun i =>
    isCompact_range (E.truncation i).inclusion.continuous
  obtain ⟨Φ, hΦ⟩ := DifferentialGeometry.Topology.Manifold.Isotopy.exists_ambient_homeo_of_smooth_families (I := 𝓡 3) hJ hU hK hKU hab hJab
    hF himm hinj hdisj hιs e he
    (fs := fun i x => ιs (Fam i (s, x)))
    (ft := fun i x => ιt (Fam i (t, x))) hs' ht' (fun i x _ => rfl) (fun i x _ => rfl)
  refine ⟨Φ, fun i c => ?_⟩
  rw [hfs i c, hft i c]
  exact hΦ i _ ⟨c, rfl⟩

theorem exists_regionHomeo_of_smooth_cores {L : LateCutFamily F K slices}
    (E : PersistentCuspExterior L.cores) (s t : ℝ) (hs : E.start ≤ s) (ht : E.start ≤ t)
    {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
    [IsManifold (𝓡 3) ∞ P] [T2Space P] [SigmaCompactSpace P]
    (Fam : ∀ i : Fin L.cores.count, ℝ × (L.cores.model i).Carrier → P)
    {J : Set ℝ} {U : ∀ i : Fin L.cores.count, Set (L.cores.model i).Carrier}
    (hJ : IsOpen J) (hU : ∀ i, IsOpen (U i))
    (hKU : ∀ i, range (E.truncation i).inclusion ⊆ U i) {a b : ℝ} (hab : a ≤ b)
    (hJab : Icc a b ⊆ J)
    (hF : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (Fam i) (J ×ˢ U i))
    (himm : ∀ i, ∀ τ ∈ J, ∀ x ∈ U i,
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) (fun y => Fam i (τ, y)) x))
    (hinj : ∀ i, ∀ τ ∈ J, InjOn (fun y => Fam i (τ, y)) (range (E.truncation i).inclusion))
    (hdisj : ∀ i j, i ≠ j → ∀ τ ∈ J, ∀ x ∈ range (E.truncation i).inclusion,
      ∀ x' ∈ range (E.truncation j).inclusion, Fam i (τ, x) ≠ Fam j (τ, x'))
    (ιs : P → (postStage F.observation s).Carrier) (hιs : IsOpenEmbedding ιs)
    (ιt : P → (postStage F.observation t).Carrier)
    (e : (postStage F.observation s).Carrier ≃ₜ (postStage F.observation t).Carrier)
    (he : ∀ p, e (ιs p) = ιt p) (hs' : s ∈ Icc a b) (ht' : t ∈ Icc a b)
    (hfs : ∀ (i : Fin L.cores.count) (c : (E.truncation i).core.Carrier),
      L.cores.map i s (E.after_cores.trans hs) ((E.truncation i).inclusion c) =
        ιs (Fam i (s, (E.truncation i).inclusion c)))
    (hft : ∀ (i : Fin L.cores.count) (c : (E.truncation i).core.Carrier),
      L.cores.map i t (E.after_cores.trans ht) ((E.truncation i).inclusion c) =
        ιt (Fam i (t, (E.truncation i).inclusion c))) :
    ∃ e : E.region s ≃ₜ E.region t, ∀ (i : Fin L.cores.count) (q : Fin (E.truncation i).count)
      (z : Torus), e (portLoopRegionMap E i q s hs z) = portLoopRegionMap E i q t ht z := by
  obtain ⟨Φ, hΦ⟩ := exists_ambient_of_smooth_cores E s t hs ht Fam hJ hU hKU hab hJab hF himm
    hinj hdisj ιs hιs ιt e he hs' ht' hfs hft
  exact exists_regionHomeo_of_ambient E s t hs ht Φ hΦ

end DifferentialGeometry.RicciFlow.LongTime
