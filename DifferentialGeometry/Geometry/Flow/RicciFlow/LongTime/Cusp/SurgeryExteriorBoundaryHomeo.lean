module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.FamilyIsotopyCores
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryExteriorBoundaryDatum
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspExterior
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutGeometry
public import DifferentialGeometry.Topology.Manifold.OpenSubtypeDifferential

@[expose] public section

section SurgeryExteriorBoundarySlice

set_option autoImplicit false
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {K : ℕ} {slices : ℕ → RegularSlice F.observation}

theorem sliceFacts {L : LateCutFamily F K slices}
    (E : PersistentCuspExterior L.cores) (N : ℕ)
    (Fs Ls : Fin ((F.observation.history N).eventCount + 1)) (hFL : Fs ≤ Ls) (c : ℝ)
    (U : ∀ i, Set (L.cores.model i).Carrier)
    (D : ∀ i, SmoothDatumC F.observation L.cores.start (L.cores.map i) N
      (Ico L.cores.start c) (U i) Fs Ls hFL)
    (hUo : ∀ i, IsOpen (U i)) (hSU : ∀ i, range (E.truncation i).inclusion ⊆ U i)
    (hUd : ∀ i, ∀ t ∈ Ico L.cores.start c, ∀ (_ : L.cores.start ≤ t),
      U i ⊆ L.cores.domain i t)
    (hJh : ∀ t ∈ Ico L.cores.start c, 0 ≤ t ∧ t ≤ (F.observation.history N).horizon)
    (hst : ∀ t (h0 : 0 ≤ t) (h1 : t ≤ (F.observation.history N).horizon),
      t ∈ Ico L.cores.start c →
      Fs ≤ (F.observation.history N).activeStage ⟨t, h0, h1⟩ ∧
      (F.observation.history N).activeStage ⟨t, h0, h1⟩ ≤ Ls) :
    (∀ i, ∀ u ∈ Ico L.cores.start c, ∀ x ∈ U i,
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) (fun y => (D i).z (u, y)) x)) ∧
    (∀ i, ∀ u ∈ Ico L.cores.start c,
      InjOn (fun y => (D i).z (u, y)) (range (E.truncation i).inclusion)) ∧
    (∀ i j, i ≠ j → ∀ u ∈ Ico L.cores.start c, ∀ x ∈ range (E.truncation i).inclusion,
      ∀ x' ∈ range (E.truncation j).inclusion, (D i).z (u, x) ≠ (D j).z (u, x')) := by
  classical
  let cores := L.cores
  let T := F.observation
  let Pd := (T.history N).backwardSurvivorDomain Fs Ls hFL
  let jj : ∀ u, u ∈ Ico cores.start c → Fin ((T.history N).eventCount + 1) := fun u hu =>
    (T.history N).activeStage ⟨u, (hJh u hu).1, (hJh u hu).2⟩
  have hjj : ∀ u (hu : u ∈ Ico cores.start c), Fs ≤ jj u hu ∧ jj u hu ≤ Ls := fun u hu =>
    hst u (hJh u hu).1 (hJh u hu).2 hu
  let Φ : ∀ u (hu : u ∈ Ico cores.start c), Pd → ((T.history N).stage (jj u hu)).Carrier :=
    fun u hu =>
    (T.history N).backwardSurvivorMap Fs Ls hFL (jj u hu) (hjj u hu).1 (hjj u hu).2
  have hueq : ∀ u (hu : u ∈ Ico cores.start c), postStage T u = (T.history N).stage (jj u hu) :=
    fun u hu => postStage_eq_stage_active T N ⟨u, (hJh u hu).1, (hJh u hu).2⟩
  have hcast : ∀ i u (hu : u ∈ Ico cores.start c) (y : (cores.model i).Carrier),
      y ∈ U i → Φ u hu ((D i).z (u, y)) = carrierHomeo (hueq u hu) (cores.map i u hu.1 y) := by
    intro i u hu y hy
    exact (carrierHomeo_eq_of_heq (hueq u hu) _ _ ((D i).agrees u hu y hy).symm).symm
  have hΦsm : ∀ u (hu : u ∈ Ico cores.start c), ContMDiff (𝓡 3) (𝓡 3) ∞ (Φ u hu) := fun u hu =>
    contMDiff_survivorMap _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro i τ hτ x hx
    have hτ' : cores.start ≤ τ := hτ.1
    have hgat : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y => (D i).z (τ, y)) x :=
      ((D i).slice_smooth hτ).contMDiffAt ((hUo i).mem_nhds hx)
    have hdx : x ∈ cores.domain i τ := hUd i τ hτ hτ' hx
    have hmap : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (cores.map i τ hτ') x :=
      (cores.smooth i τ hτ').contMDiffAt ((cores.domain i τ).isOpen.mem_nhds hdx)
    have hinjmap : Function.Injective (mfderiv (𝓡 3) (𝓡 3) (cores.map i τ hτ') x) :=
      DifferentialGeometry.Topology.Manifold.mfderiv_injective_of_subtype
        (I := 𝓡 3) (J := 𝓡 3) (cores.domain i τ) _ ⟨x, hdx⟩
        (hmap.mdifferentiableAt (by simp))
        ((cores.embedding i τ hτ').isImmersion.mfderiv_injective (by decide) ⟨x, hdx⟩)
    have h2 := (mfderiv_injective_carrierHomeo (hueq τ hτ) (cores.map i τ hτ') x).mpr hinjmap
    have hev : (fun y => Φ τ hτ ((D i).z (τ, y))) =ᶠ[𝓝 x]
        fun y => carrierHomeo (hueq τ hτ) (cores.map i τ hτ' y) := by
      filter_upwards [(hUo i).mem_nhds hx] with y hy
      exact hcast i τ hτ y hy
    have h3 : mfderiv (𝓡 3) (𝓡 3) (fun y => Φ τ hτ ((D i).z (τ, y))) x =
        (mfderiv (𝓡 3) (𝓡 3) (Φ τ hτ) ((D i).z (τ, x))).comp
          (mfderiv (𝓡 3) (𝓡 3) (fun y => (D i).z (τ, y)) x) :=
      mfderiv_comp x ((hΦsm τ hτ).contMDiffAt.mdifferentiableAt (by simp))
        (hgat.mdifferentiableAt (by simp))
    have h4 := hev.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
    rw [h3] at h4
    have h5 : Function.Injective
        ((mfderiv (𝓡 3) (𝓡 3) (Φ τ hτ) ((D i).z (τ, x))).comp
          (mfderiv (𝓡 3) (𝓡 3) (fun y => (D i).z (τ, y)) x)) := by rw [h4]; exact h2
    exact Function.Injective.of_comp (f := mfderiv (𝓡 3) (𝓡 3) (Φ τ hτ) ((D i).z (τ, x))) h5
  · intro i τ hτ x hx x' hx' h
    have hτ' : cores.start ≤ τ := hτ.1
    have h1 := hcast i τ hτ x (hSU i hx)
    have h2 := hcast i τ hτ x' (hSU i hx')
    have h12 : cores.map i τ hτ' x = cores.map i τ hτ' x' := by
      apply (carrierHomeo (hueq τ hτ)).injective
      rw [← h1, ← h2]
      exact congrArg (Φ τ hτ) h
    have hdx : x ∈ cores.domain i τ := hUd i τ hτ hτ' (hSU i hx)
    have hdx' : x' ∈ cores.domain i τ := hUd i τ hτ hτ' (hSU i hx')
    exact congrArg Subtype.val ((cores.embedding i τ hτ').isEmbedding.injective
      (a₁ := ⟨x, hdx⟩) (a₂ := ⟨x', hdx'⟩) h12)
  · intro i j hij τ hτ x hx x' hx' h
    have hτ' : cores.start ≤ τ := hτ.1
    have h1 := hcast i τ hτ x (hSU i hx)
    have h2 := hcast j τ hτ x' (hSU j hx')
    have h12 : cores.map i τ hτ' x = cores.map j τ hτ' x' := by
      apply (carrierHomeo (hueq τ hτ)).injective
      rw [← h1, ← h2]
      exact congrArg (Φ τ hτ) h
    exact Set.disjoint_left.mp (cores.disjoint τ hτ' hij) ⟨x, hUd i τ hτ hτ' (hSU i hx), rfl⟩
      (h12 ▸ ⟨x', hUd j τ hτ hτ' (hSU j hx'), rfl⟩)

end DifferentialGeometry.RicciFlow.LongTime
end
end SurgeryExteriorBoundarySlice

set_option autoImplicit false
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {K : ℕ} {slices : ℕ → RegularSlice F.observation}

def reparamBd (a d : ℝ) (τ : ℝ) : ℝ := a + (τ - a) ^ 2 / d

theorem contDiff_reparamBd (a d : ℝ) : ContDiff ℝ ∞ (reparamBd a d) := by
  unfold reparamBd
  fun_prop

theorem exists_regionHomeo_of_boundaryWindow {L : LateCutFamily F K slices}
    (E : PersistentCuspExterior L.cores) (N : ℕ)
    (Fs Ls : Fin ((F.observation.history N).eventCount + 1)) (hFL : Fs ≤ Ls) (c : ℝ)
    (U : ∀ i, Set (L.cores.model i).Carrier)
    (D : ∀ i, SmoothDatumC F.observation L.cores.start (L.cores.map i) N
      (Ico L.cores.start c) (U i) Fs Ls hFL)
    (hUo : ∀ i, IsOpen (U i)) (hSU : ∀ i, range (E.truncation i).inclusion ⊆ U i)
    (hUd : ∀ i, ∀ t ∈ Ico L.cores.start c, ∀ (_ : L.cores.start ≤ t),
      U i ⊆ L.cores.domain i t)
    (hJh : ∀ t ∈ Ico L.cores.start c, 0 ≤ t ∧ t ≤ (F.observation.history N).horizon)
    (hst : ∀ t (h0 : 0 ≤ t) (h1 : t ≤ (F.observation.history N).horizon),
      t ∈ Ico L.cores.start c →
      Fs ≤ (F.observation.history N).activeStage ⟨t, h0, h1⟩ ∧
      (F.observation.history N).activeStage ⟨t, h0, h1⟩ ≤ Ls)
    (s t : ℝ) (hs : E.start ≤ s) (hsc : s = L.cores.start) (ht : E.start ≤ t)
    (hsJ : s ∈ Ico L.cores.start c) (htJ : t ∈ Ico L.cores.start c)
    (hseq : (F.observation.history N).activeStage ⟨s, (hJh s hsJ).1, (hJh s hsJ).2⟩ =
      (F.observation.history N).activeStage ⟨t, (hJh t htJ).1, (hJh t htJ).2⟩) :
    ∃ e : E.region s ≃ₜ E.region t, ∀ (i : Fin L.cores.count) (q : Fin (E.truncation i).count)
      (z : Torus), e (portLoopRegionMap E i q s hs z) = portLoopRegionMap E i q t ht z := by
  classical
  have hle : s ≤ t := by rw [hsc]; exact htJ.1
  rcases eq_or_lt_of_le hle with h | h
  · subst h
    exact ⟨Homeomorph.refl _, fun i q z => rfl⟩
  have hd : 0 < t - s := sub_pos.mpr h
  let cores := L.cores
  let T := F.observation
  obtain ⟨himm, hinj, hdisj⟩ := sliceFacts E N Fs Ls hFL c U D hUo hSU hUd hJh hst
  let φ : ℝ → ℝ := reparamBd s (t - s)
  have hφge : ∀ τ, s ≤ φ τ := fun τ => by
    simp only [φ, reparamBd]
    have : 0 ≤ (τ - s) ^ 2 / (t - s) := div_nonneg (sq_nonneg _) hd.le
    linarith
  have hφs : φ s = s := by simp [φ, reparamBd]
  have hφt : φ t = t := by
    simp only [φ, reparamBd]
    field_simp
    ring
  have hφc : Continuous φ := (contDiff_reparamBd s (t - s)).continuous
  let J' : Set ℝ := φ ⁻¹' Iio c
  have hJ'o : IsOpen J' := isOpen_Iio.preimage hφc
  have hφJ : ∀ τ ∈ J', φ τ ∈ Ico cores.start c := fun τ hτ => ⟨hsc ▸ hφge τ, hτ⟩
  have hJab : Icc s t ⊆ J' := by
    intro τ hτ
    have h1 : φ τ ≤ τ := by
      simp only [φ, reparamBd]
      have : (τ - s) ^ 2 / (t - s) ≤ τ - s := by
        rw [div_le_iff₀ hd]
        nlinarith [hτ.1, hτ.2]
      linarith
    change φ τ < c
    exact lt_of_le_of_lt (h1.trans hτ.2) htJ.2
  let jj : ∀ u, u ∈ Ico cores.start c → Fin ((T.history N).eventCount + 1) := fun u hu =>
    (T.history N).activeStage ⟨u, (hJh u hu).1, (hJh u hu).2⟩
  have hjj : ∀ u (hu : u ∈ Ico cores.start c), Fs ≤ jj u hu ∧ jj u hu ≤ Ls := fun u hu =>
    hst u (hJh u hu).1 (hJh u hu).2 hu
  let Pd := (T.history N).backwardSurvivorDomain Fs Ls hFL
  let Φ : ∀ u (hu : u ∈ Ico cores.start c), Pd → ((T.history N).stage (jj u hu)).Carrier :=
    fun u hu =>
    (T.history N).backwardSurvivorMap Fs Ls hFL (jj u hu) (hjj u hu).1 (hjj u hu).2
  have hΦo : ∀ u (hu : u ∈ Ico cores.start c), Topology.IsOpenEmbedding (Φ u hu) := fun u hu =>
    isOpenEmbedding_survivorMap _ _ _ _ _ _ _
  have hueq : ∀ u (hu : u ∈ Ico cores.start c), postStage T u = (T.history N).stage (jj u hu) :=
    fun u hu => postStage_eq_stage_active T N ⟨u, (hJh u hu).1, (hJh u hu).2⟩
  have hcast : ∀ i u (hu : u ∈ Ico cores.start c) (y : (cores.model i).Carrier),
      y ∈ U i → Φ u hu ((D i).z (u, y)) = carrierHomeo (hueq u hu) (cores.map i u hu.1 y) := by
    intro i u hu y hy
    exact (carrierHomeo_eq_of_heq (hueq u hu) _ _ ((D i).agrees u hu y hy).symm).symm
  have hcast' : ∀ i u (hu : u ∈ Ico cores.start c) (y : (cores.model i).Carrier),
      y ∈ U i → ∀ (j : Fin ((T.history N).eventCount + 1)) (hj : jj u hu = j) (h1 : Fs ≤ j)
        (h2 : j ≤ Ls), (T.history N).backwardSurvivorMap Fs Ls hFL j h1 h2 ((D i).z (u, y)) =
          carrierHomeo ((hueq u hu).trans (congrArg (T.history N).stage hj))
            (cores.map i u hu.1 y) := by
    intro i u hu y hy j hj
    subst hj
    intro h1 h2
    exact hcast i u hu y hy
  have hhs : s ∈ Icc s t := ⟨le_rfl, hle⟩
  have hht : t ∈ Icc s t := ⟨hle, le_rfl⟩
  let ht_eq : postStage T t = (T.history N).stage (jj s hsJ) :=
    (hueq t htJ).trans (congrArg (T.history N).stage hseq.symm)
  let ιs : Pd → (postStage T s).Carrier := fun p =>
    (carrierHomeo (hueq s hsJ)).symm (Φ s hsJ p)
  let ιt : Pd → (postStage T t).Carrier := fun p => (carrierHomeo ht_eq).symm (Φ s hsJ p)
  have hιs : Topology.IsOpenEmbedding ιs :=
    (carrierHomeo (hueq s hsJ)).symm.isOpenEmbedding.comp (hΦo s hsJ)
  let e : (postStage T s).Carrier ≃ₜ (postStage T t).Carrier :=
    (carrierHomeo (hueq s hsJ)).trans (carrierHomeo ht_eq).symm
  have he : ∀ p, e (ιs p) = ιt p := by
    intro p
    simp [e, ιs, ιt]
  have hfs : ∀ (i : Fin cores.count) (c' : (E.truncation i).core.Carrier),
      cores.map i s (E.after_cores.trans hs) ((E.truncation i).inclusion c') =
        ιs ((D i).z (φ s, (E.truncation i).inclusion c')) := by
    intro i c'
    rw [hφs]
    simp only [ιs]
    rw [hcast i s hsJ _ (hSU i ⟨c', rfl⟩)]
    simp
  have hft : ∀ (i : Fin cores.count) (c' : (E.truncation i).core.Carrier),
      cores.map i t (E.after_cores.trans ht) ((E.truncation i).inclusion c') =
        ιt ((D i).z (φ t, (E.truncation i).inclusion c')) := by
    intro i c'
    rw [hφt]
    simp only [ιt]
    have := hcast' i t htJ _ (hSU i ⟨c', rfl⟩) (jj s hsJ) hseq.symm (hjj s hsJ).1 (hjj s hsJ).2
    change (T.history N).backwardSurvivorMap Fs Ls hFL (jj s hsJ) _ _ _ = _ at this
    change _ = (carrierHomeo ht_eq).symm ((T.history N).backwardSurvivorMap Fs Ls hFL
      (jj s hsJ) (hjj s hsJ).1 (hjj s hsJ).2 _)
    rw [this]
    simp
  have hF : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun p : ℝ × (cores.model i).Carrier => (D i).z (φ p.1, p.2)) (J' ×ˢ U i) := by
    intro i
    have hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun p : ℝ × (cores.model i).Carrier => (φ p.1, p.2)) :=
      (((contDiff_reparamBd s (t - s)).contMDiff).comp contMDiff_fst).prodMk contMDiff_snd
    exact ((D i).smooth).comp hg.contMDiffOn (fun p hp => ⟨hφJ p.1 hp.1, hp.2⟩)
  exact exists_regionHomeo_of_smooth_cores E s t hs ht
    (fun i p => (D i).z (φ p.1, p.2)) hJ'o hUo hSU hle hJab hF
    (fun i τ hτ x hx => himm i (φ τ) (hφJ τ hτ) x hx)
    (fun i τ hτ => hinj i (φ τ) (hφJ τ hτ))
    (fun i j hij τ hτ x hx x' hx' => hdisj i j hij (φ τ) (hφJ τ hτ) x hx x' hx')
    ιs hιs ιt e he hhs hht hfs hft

end DifferentialGeometry.RicciFlow.LongTime
