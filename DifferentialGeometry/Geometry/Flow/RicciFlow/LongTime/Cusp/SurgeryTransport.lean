module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspExterior
public import DifferentialGeometry.Topology.Manifold.FamilyIsotopyMain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryStaticIdentification
public import DifferentialGeometry.Topology.Manifold.IsotopyTransport
public import DifferentialGeometry.Topology.Manifold.OpenSubtypeDifferential

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.Surgery DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

section Isotopy

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}

theorem exists_window_isotopy (cores : PersistentHyperbolicCores F K) (N : ℕ)
    (Fs Ls : Fin ((F.observation.history N).eventCount + 1)) (hFL : Fs ≤ Ls)
    (J : Set ℝ) (hJh : ∀ t ∈ J, 0 ≤ t ∧ t ≤ (F.observation.history N).horizon)
    (hst : ∀ t (h0 : 0 ≤ t) (h1 : t ≤ (F.observation.history N).horizon), t ∈ J →
      Fs ≤ (F.observation.history N).activeStage ⟨t, h0, h1⟩ ∧
        (F.observation.history N).activeStage ⟨t, h0, h1⟩ ≤ Ls)
    (z : ∀ i, ℝ × (cores.model i).Carrier →
      (F.observation.history N).backwardSurvivorDomain Fs Ls hFL)
    (U S : ∀ i, Set (cores.model i).Carrier)
    (hJo : IsOpen J) (hJstart : J ⊆ Ioi cores.start) (hUo : ∀ i, IsOpen (U i))
    (hSc : ∀ i, IsCompact (S i)) (hSU : ∀ i, S i ⊆ U i)
    (hUd : ∀ i, ∀ t ∈ J, cores.start ≤ t → U i ⊆ cores.domain i t)
    (hz : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (z i) (J ×ˢ U i))
    (hag : ∀ i (t : ℝ) (ht : t ∈ J) (hts : cores.start ≤ t) (y : (cores.model i).Carrier),
      y ∈ U i → windowEmbed F.observation N Fs Ls hFL J hJh hst t ht (z i (t, y)) =
        cores.map i t hts y)
    {a b : ℝ} (hab : a ≤ b) (hJab : Icc a b ⊆ J) :
    ∃ (Φ : ℝ → ℝ → (F.observation.history N).backwardSurvivorDomain Fs Ls hFL →
        (F.observation.history N).backwardSurvivorDomain Fs Ls hFL)
      (C : Set ((F.observation.history N).backwardSurvivorDomain Fs Ls hFL)),
      IsCompact C ∧
      ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞
        (fun q : (ℝ × ℝ) × (F.observation.history N).backwardSurvivorDomain Fs Ls hFL =>
          Φ q.1.1 q.1.2 q.2) ∧
      (∀ s y, Φ s s y = y) ∧ (∀ s t u y, Φ t u (Φ s t y) = Φ s u y) ∧
      (∀ s t y, y ∉ C → Φ s t y = y) ∧
      ∀ i, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x ∈ S i, Φ s t (z i (s, x)) = z i (t, x) := by
  have himm : ∀ i, ∀ t ∈ J, ∀ x ∈ U i,
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) (fun y => z i (t, y)) x) := by
    intro i t ht x hx
    have hts : cores.start ≤ t := (hJstart ht).le
    have hzat : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (z i) (t, x) :=
      (hz i).contMDiffAt ((hJo.prod (hUo i)).mem_nhds ⟨ht, hx⟩)
    have hgat : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y => z i (t, y)) x :=
      hzat.comp x (contMDiffAt_const.prodMk contMDiffAt_id)
    have hdx : x ∈ cores.domain i t := hUd i t ht hts hx
    have hmap : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (cores.map i t hts) x :=
      (cores.smooth i t hts).contMDiffAt ((cores.domain i t).isOpen.mem_nhds hdx)
    have hinjmap : Function.Injective (mfderiv (𝓡 3) (𝓡 3) (cores.map i t hts) x) :=
      DifferentialGeometry.Topology.Manifold.mfderiv_injective_of_subtype
        (I := 𝓡 3) (J := 𝓡 3) (cores.domain i t) _ ⟨x, hdx⟩
        (hmap.mdifferentiableAt (by simp))
        ((cores.embedding i t hts).isImmersion.mfderiv_injective (by decide) ⟨x, hdx⟩)
    have hev : (fun y => windowEmbed F.observation N Fs Ls hFL J hJh hst t ht (z i (t, y)))
        =ᶠ[nhds x] cores.map i t hts := by
      filter_upwards [(hUo i).mem_nhds hx] with y hy
      exact hag i t ht hts y hy
    have h3 : mfderiv (𝓡 3) (𝓡 3)
        (fun y => windowEmbed F.observation N Fs Ls hFL J hJh hst t ht (z i (t, y))) x =
        (mfderiv (𝓡 3) (𝓡 3) (windowEmbed F.observation N Fs Ls hFL J hJh hst t ht)
          (z i (t, x))).comp (mfderiv (𝓡 3) (𝓡 3) (fun y => z i (t, y)) x) :=
      mfderiv_comp x
        ((windowEmbed_contMDiff F.observation N Fs Ls hFL J hJh hst t ht).contMDiffAt
          |>.mdifferentiableAt (by simp))
        (hgat.mdifferentiableAt (by simp))
    have h4 := hev.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
    rw [h3] at h4
    have h5 : Function.Injective
        ((mfderiv (𝓡 3) (𝓡 3) (windowEmbed F.observation N Fs Ls hFL J hJh hst t ht)
          (z i (t, x))).comp (mfderiv (𝓡 3) (𝓡 3) (fun y => z i (t, y)) x)) := by
      rw [h4]
      exact hinjmap
    exact Function.Injective.of_comp h5
  have hinj : ∀ i, ∀ t ∈ J, InjOn (fun y => z i (t, y)) (S i) := by
    intro i t ht
    have hts : cores.start ≤ t := (hJstart ht).le
    exact (windowPoint_injOn cores i N Fs Ls hFL J hJh hst (z i) (U i) t ht hts
      (hUd i t ht hts) (fun y hy => hag i t ht hts y hy)).mono (hSU i)
  have hdisj : ∀ i j, i ≠ j → ∀ t ∈ J, ∀ x ∈ S i, ∀ x' ∈ S j, z i (t, x) ≠ z j (t, x') := by
    intro i j hij t ht x hx x' hx' h
    have hts : cores.start ≤ t := (hJstart ht).le
    have h12 : cores.map i t hts x = cores.map j t hts x' := by
      rw [← hag i t ht hts x (hSU i hx), ← hag j t ht hts x' (hSU j hx')]
      exact congrArg _ h
    exact Set.disjoint_left.mp (cores.disjoint t hts hij)
      ⟨x, hUd i t ht hts (hSU i hx), rfl⟩ (h12 ▸ ⟨x', hUd j t ht hts (hSU j hx'), rfl⟩)
  exact DifferentialGeometry.Topology.Manifold.Isotopy.exists_ambient_isotopy_of_smooth_families (F := z) hJo hUo hSc hSU hab hJab hz himm
    hinj hdisj

end Isotopy

section Transport

variable {P : OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g) (N : ℕ)
    (Fs Ls : Fin ((T.history N).eventCount + 1)) (hFL : Fs ≤ Ls) (J : Set ℝ)
    (hJh : ∀ t ∈ J, 0 ≤ t ∧ t ≤ (T.history N).horizon)
    (hst : ∀ t (h0 : 0 ≤ t) (h1 : t ≤ (T.history N).horizon), t ∈ J →
      Fs ≤ (T.history N).activeStage ⟨t, h0, h1⟩ ∧ (T.history N).activeStage ⟨t, h0, h1⟩ ≤ Ls)

def windowTransport
    (Φ : ℝ → ℝ → (T.history N).backwardSurvivorDomain Fs Ls hFL →
      (T.history N).backwardSurvivorDomain Fs Ls hFL)
    (s t : ℝ) (hs : s ∈ J) (ht : t ∈ J) (w₀ : (T.history N).backwardSurvivorDomain Fs Ls hFL) :
    (postStage T s).Carrier → (postStage T t).Carrier :=
  Function.extend (windowEmbed T N Fs Ls hFL J hJh hst s hs)
    (fun w => windowEmbed T N Fs Ls hFL J hJh hst t ht (Φ s t w))
    (fun _ => windowEmbed T N Fs Ls hFL J hJh hst t ht w₀)

variable
    (Φ : ℝ → ℝ → (T.history N).backwardSurvivorDomain Fs Ls hFL →
      (T.history N).backwardSurvivorDomain Fs Ls hFL)
    (s t : ℝ) (hs : s ∈ J) (ht : t ∈ J) (w₀ : (T.history N).backwardSurvivorDomain Fs Ls hFL)

theorem windowTransport_apply (w : (T.history N).backwardSurvivorDomain Fs Ls hFL) :
    windowTransport T N Fs Ls hFL J hJh hst Φ s t hs ht w₀
        (windowEmbed T N Fs Ls hFL J hJh hst s hs w) =
      windowEmbed T N Fs Ls hFL J hJh hst t ht (Φ s t w) :=
  (windowEmbed_injective T N Fs Ls hFL J hJh hst s hs).extend_apply _ _ w

theorem isotopy_slice_contMDiff
    (hsm : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞
      (fun q : (ℝ × ℝ) × (T.history N).backwardSurvivorDomain Fs Ls hFL => Φ q.1.1 q.1.2 q.2)) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (Φ s t) :=
  hsm.comp (f := fun y => ((s, t), y)) (contMDiff_const.prodMk contMDiff_id)

theorem windowTransport_contMDiffOn
    (hsm : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞
      (fun q : (ℝ × ℝ) × (T.history N).backwardSurvivorDomain Fs Ls hFL => Φ q.1.1 q.1.2 q.2)) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (windowTransport T N Fs Ls hFL J hJh hst Φ s t hs ht w₀)
      (range (windowEmbed T N Fs Ls hFL J hJh hst s hs)) := by
  have h := DifferentialGeometry.Topology.Manifold.contMDiffOn_transport_of_ambient_isotopy
    (e_s := windowEmbed T N Fs Ls hFL J hJh hst s hs)
    (e_t := windowEmbed T N Fs Ls hFL J hJh hst t ht)
    (he_s := windowEmbed_isOpenEmbedding T N Fs Ls hFL J hJh hst s hs)
    (hld_s := windowEmbed_isLocalDiffeomorph T N Fs Ls hFL J hJh hst s hs)
    (hld_t := windowEmbed_isLocalDiffeomorph T N Fs Ls hFL J hJh hst t ht)
    (Phi := Φ) (hsm := hsm) (w₀ := windowEmbed T N Fs Ls hFL J hJh hst t ht w₀)
    (s := s) (t := t)
  simpa [windowTransport] using h

theorem isotopy_slice_injective
    (hself : ∀ s y, Φ s s y = y) (hcoc : ∀ s t u y, Φ t u (Φ s t y) = Φ s u y) :
    Function.Injective (Φ s t) := by
  intro y y' h
  have h1 : ∀ y, Φ t s (Φ s t y) = y := fun y => by rw [hcoc, hself]
  rw [← h1 y, ← h1 y', h]

theorem windowTransport_injOn
    (hself : ∀ s y, Φ s s y = y) (hcoc : ∀ s t u y, Φ t u (Φ s t y) = Φ s u y) :
    InjOn (windowTransport T N Fs Ls hFL J hJh hst Φ s t hs ht w₀)
      (range (windowEmbed T N Fs Ls hFL J hJh hst s hs)) := by
  have h := DifferentialGeometry.Topology.Manifold.injOn_image_transport_of_ambient_isotopy
    (e_s := windowEmbed T N Fs Ls hFL J hJh hst s hs)
    (e_t := windowEmbed T N Fs Ls hFL J hJh hst t ht)
    (he_s := windowEmbed_isOpenEmbedding T N Fs Ls hFL J hJh hst s hs)
    (he_t := windowEmbed_isOpenEmbedding T N Fs Ls hFL J hJh hst t ht)
    (Phi := Φ) (C := univ) (hself := hself) (hcoc := hcoc)
    (hsupp := fun _ _ _ hy => (hy (mem_univ _)).elim)
    (w₀ := windowEmbed T N Fs Ls hFL J hJh hst t ht w₀) (s := s) (t := t)
  simpa [windowTransport] using h.1

theorem windowTransport_image
    (hself : ∀ s y, Φ s s y = y) (hcoc : ∀ s t u y, Φ t u (Φ s t y) = Φ s u y) :
    windowTransport T N Fs Ls hFL J hJh hst Φ s t hs ht w₀ ''
        (range (windowEmbed T N Fs Ls hFL J hJh hst s hs)) =
      range (windowEmbed T N Fs Ls hFL J hJh hst t ht) := by
  have h := DifferentialGeometry.Topology.Manifold.injOn_image_transport_of_ambient_isotopy
    (e_s := windowEmbed T N Fs Ls hFL J hJh hst s hs)
    (e_t := windowEmbed T N Fs Ls hFL J hJh hst t ht)
    (he_s := windowEmbed_isOpenEmbedding T N Fs Ls hFL J hJh hst s hs)
    (he_t := windowEmbed_isOpenEmbedding T N Fs Ls hFL J hJh hst t ht)
    (Phi := Φ) (C := univ) (hself := hself) (hcoc := hcoc)
    (hsupp := fun _ _ _ hy => (hy (mem_univ _)).elim)
    (w₀ := windowEmbed T N Fs Ls hFL J hJh hst t ht w₀) (s := s) (t := t)
  simpa [windowTransport] using h.2.1

end Transport

section Region

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
    {cores : PersistentHyperbolicCores F K}

theorem mem_region_iff {E : PersistentCuspExterior cores} {r : ℝ} (hr : E.start ≤ r)
    {p : (postStage F.observation r).Carrier} :
    p ∈ E.region r ↔ ∀ (i : Fin cores.count) (c : (E.truncation i).core.Carrier),
      c ∈ ((E.truncation i).core.interior : Set (E.truncation i).core.Carrier) →
        p ≠ cores.map i r (E.after_cores.trans hr) ((E.truncation i).inclusion c) := by
  simp only [PersistentCuspExterior.region, hr, ↓reduceDIte, mem_compl_iff, mem_iUnion,
    mem_image, not_exists, not_and]
  constructor
  · intro h i c hc hp
    exact h i _ ⟨c, hc, rfl⟩ hp.symm
  · rintro h i _ ⟨c, hc, rfl⟩ hp
    exact h i c hc hp.symm

end Region

section CoreTransport

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
    (cores : PersistentHyperbolicCores F K) (N : ℕ)
    (Fs Ls : Fin ((F.observation.history N).eventCount + 1)) (hFL : Fs ≤ Ls) (J : Set ℝ)
    (hJh : ∀ t ∈ J, 0 ≤ t ∧ t ≤ (F.observation.history N).horizon)
    (hst : ∀ t (h0 : 0 ≤ t) (h1 : t ≤ (F.observation.history N).horizon), t ∈ J →
      Fs ≤ (F.observation.history N).activeStage ⟨t, h0, h1⟩ ∧
        (F.observation.history N).activeStage ⟨t, h0, h1⟩ ≤ Ls)
    (z : ∀ i, ℝ × (cores.model i).Carrier →
      (F.observation.history N).backwardSurvivorDomain Fs Ls hFL)
    (U S : ∀ i, Set (cores.model i).Carrier) (hSU : ∀ i, S i ⊆ U i)
    (hag : ∀ i (t : ℝ) (ht : t ∈ J) (hts : cores.start ≤ t) (y : (cores.model i).Carrier),
      y ∈ U i → windowEmbed F.observation N Fs Ls hFL J hJh hst t ht (z i (t, y)) =
        cores.map i t hts y)
    (Φ : ℝ → ℝ → (F.observation.history N).backwardSurvivorDomain Fs Ls hFL →
      (F.observation.history N).backwardSurvivorDomain Fs Ls hFL)
    (s t : ℝ) (hs : s ∈ J) (ht : t ∈ J) (hs' : cores.start ≤ s) (ht' : cores.start ≤ t)
    (w₀ : (F.observation.history N).backwardSurvivorDomain Fs Ls hFL)

include hSU hag

theorem windowTransport_core (i : Fin cores.count)
    (hΦ : ∀ x ∈ S i, Φ s t (z i (s, x)) = z i (t, x)) (x : (cores.model i).Carrier)
    (hx : x ∈ S i) :
    windowTransport F.observation N Fs Ls hFL J hJh hst Φ s t hs ht w₀
        (cores.map i s hs' x) = cores.map i t ht' x := by
  rw [← hag i s hs hs' x (hSU i hx), windowTransport_apply F.observation N Fs Ls hFL J hJh hst
    Φ s t hs ht w₀, hΦ x hx, hag i t ht ht' x (hSU i hx)]

theorem windowTransport_region (E : PersistentCuspExterior cores)
    (hSE : ∀ i, range (E.truncation i).inclusion ⊆ S i)
    (hΦ : ∀ i, ∀ x ∈ S i, Φ s t (z i (s, x)) = z i (t, x))
    (hΦ' : ∀ i, ∀ x ∈ S i, Φ t s (z i (t, x)) = z i (s, x))
    (hself : ∀ s y, Φ s s y = y) (hcoc : ∀ s t u y, Φ t u (Φ s t y) = Φ s u y)
    (hsE : E.start ≤ s) (htE : E.start ≤ t) :
    windowTransport F.observation N Fs Ls hFL J hJh hst Φ s t hs ht w₀ ''
        (E.region s ∩ range (windowEmbed F.observation N Fs Ls hFL J hJh hst s hs)) =
      E.region t ∩ range (windowEmbed F.observation N Fs Ls hFL J hJh hst t ht) := by
  have hinjΦ : ∀ a b, Function.Injective (Φ a b) := fun a b =>
    isotopy_slice_injective F.observation N Fs Ls hFL Φ a b hself hcoc
  have key : ∀ (a b : ℝ) (ha : a ∈ J) (hb : b ∈ J) (ha' : E.start ≤ a) (hb' : E.start ≤ b),
      (∀ i, ∀ x ∈ S i, Φ a b (z i (a, x)) = z i (b, x)) → ∀ w,
      windowEmbed F.observation N Fs Ls hFL J hJh hst a ha w ∈ E.region a →
        windowEmbed F.observation N Fs Ls hFL J hJh hst b hb (Φ a b w) ∈ E.region b := by
    intro a b ha hb ha' hb' hΦab w hw
    rw [mem_region_iff hb']
    intro i c hc hp
    rw [mem_region_iff ha'] at hw
    apply hw i c hc
    have hmem : (E.truncation i).inclusion c ∈ S i := hSE i ⟨c, rfl⟩
    have h1 := hag i b hb (E.after_cores.trans hb') _ (hSU i hmem)
    have h2 : Φ a b w = z i (b, (E.truncation i).inclusion c) :=
      windowEmbed_injective F.observation N Fs Ls hFL J hJh hst b hb (hp.trans h1.symm)
    have h3 : w = z i (a, (E.truncation i).inclusion c) :=
      hinjΦ a b (h2.trans (hΦab i _ hmem).symm)
    rw [h3]
    exact hag i a ha (E.after_cores.trans ha') _ (hSU i hmem)
  ext q
  constructor
  · rintro ⟨_, ⟨hr, ⟨w, rfl⟩⟩, rfl⟩
    rw [windowTransport_apply F.observation N Fs Ls hFL J hJh hst Φ s t hs ht w₀ w]
    exact ⟨key s t hs ht hsE htE hΦ w hr, ⟨_, rfl⟩⟩
  · rintro ⟨hq, ⟨v, rfl⟩⟩
    refine ⟨windowEmbed F.observation N Fs Ls hFL J hJh hst s hs (Φ t s v),
      ⟨key t s ht hs htE hsE hΦ' v hq, ⟨_, rfl⟩⟩, ?_⟩
    rw [windowTransport_apply F.observation N Fs Ls hFL J hJh hst Φ s t hs ht w₀, hcoc, hself]

theorem windowTransport_transported (M : PrescribedCuspMeridian cores)
    (hSM : range (M.exterior.truncation M.model).inclusion ⊆ S M.model)
    (hΦ : ∀ x ∈ S M.model, Φ s t (z M.model (s, x)) = z M.model (t, x))
    (hsE : M.exterior.start ≤ s) (htE : M.exterior.start ≤ t) (x : loopCircle) :
    windowTransport F.observation N Fs Ls hFL J hJh hst Φ s t hs ht w₀
        (M.transported s hsE x) = M.transported t htE x := by
  have hmem : (M.exterior.truncation M.model).cuspMap M.port (M.loop x, halfZero) ∈
      S M.model := hSM ⟨(M.exterior.truncation M.model).boundary.torusMap M.port (M.loop x),
        ((M.exterior.truncation M.model).cusp_zero M.port (M.loop x)).symm⟩
  rw [M.prescribed s hsE x, M.prescribed t htE x]
  exact windowTransport_core cores N Fs Ls hFL J hJh hst z U S hSU hag Φ s t hs ht
    (M.exterior.after_cores.trans hsE) (M.exterior.after_cores.trans htE) w₀ M.model hΦ _ hmem

end CoreTransport

section Final

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}

theorem exists_surgery_transport (cores : PersistentHyperbolicCores F K)
    (M : PrescribedCuspMeridian cores) {τ₀ : ℝ} (hτ₀ : M.exterior.start < τ₀) :
    ∃ (N : ℕ) (Fs Ls : Fin ((F.observation.history N).eventCount + 1)) (hFL : Fs ≤ Ls)
      (J : Set ℝ) (hJh : ∀ t ∈ J, 0 ≤ t ∧ t ≤ (F.observation.history N).horizon)
      (hst : ∀ t (h0 : 0 ≤ t) (h1 : t ≤ (F.observation.history N).horizon), t ∈ J →
        Fs ≤ (F.observation.history N).activeStage ⟨t, h0, h1⟩ ∧
          (F.observation.history N).activeStage ⟨t, h0, h1⟩ ≤ Ls)
      (a b : ℝ) (hJab : Icc a b ⊆ J) (hE : ∀ t ∈ Icc a b, M.exterior.start ≤ t)
      (Φ : ℝ → ℝ → (F.observation.history N).backwardSurvivorDomain Fs Ls hFL →
        (F.observation.history N).backwardSurvivorDomain Fs Ls hFL)
      (C : Set ((F.observation.history N).backwardSurvivorDomain Fs Ls hFL)),
      a < τ₀ ∧ τ₀ < b ∧
      Nonempty ((F.observation.history N).backwardSurvivorDomain Fs Ls hFL) ∧ IsCompact C ∧
      ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞
        (fun q : (ℝ × ℝ) × (F.observation.history N).backwardSurvivorDomain Fs Ls hFL =>
          Φ q.1.1 q.1.2 q.2) ∧
      (∀ s y, Φ s s y = y) ∧ (∀ s t u y, Φ t u (Φ s t y) = Φ s u y) ∧
      (∀ s t y, y ∉ C → Φ s t y = y) ∧
      ∀ (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b)
        (w₀ : (F.observation.history N).backwardSurvivorDomain Fs Ls hFL),
        IsOpen (range (windowEmbed F.observation N Fs Ls hFL J hJh hst s (hJab hs))) ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞
          (windowTransport F.observation N Fs Ls hFL J hJh hst Φ s t (hJab hs) (hJab ht) w₀)
          (range (windowEmbed F.observation N Fs Ls hFL J hJh hst s (hJab hs))) ∧
        InjOn (windowTransport F.observation N Fs Ls hFL J hJh hst Φ s t (hJab hs) (hJab ht) w₀)
          (range (windowEmbed F.observation N Fs Ls hFL J hJh hst s (hJab hs))) ∧
        windowTransport F.observation N Fs Ls hFL J hJh hst Φ s t (hJab hs) (hJab ht) w₀ ''
            (range (windowEmbed F.observation N Fs Ls hFL J hJh hst s (hJab hs))) =
          range (windowEmbed F.observation N Fs Ls hFL J hJh hst t (hJab ht)) ∧
        (∀ w, w ∉ C →
          windowTransport F.observation N Fs Ls hFL J hJh hst Φ s t (hJab hs) (hJab ht) w₀
              (windowEmbed F.observation N Fs Ls hFL J hJh hst s (hJab hs) w) =
            windowEmbed F.observation N Fs Ls hFL J hJh hst t (hJab ht) w) ∧
        (∀ x, windowTransport F.observation N Fs Ls hFL J hJh hst Φ s t (hJab hs) (hJab ht) w₀
            (M.transported s (hE s hs) x) = M.transported t (hE t ht) x) ∧
        windowTransport F.observation N Fs Ls hFL J hJh hst Φ s t (hJab hs) (hJab ht) w₀ ''
            (M.exterior.region s ∩
              range (windowEmbed F.observation N Fs Ls hFL J hJh hst s (hJab hs))) =
          M.exterior.region t ∩
            range (windowEmbed F.observation N Fs Ls hFL J hJh hst t (hJab ht)) := by
  have hEs : M.exterior.start ≤ τ₀ := hτ₀.le
  have hcs : cores.start < τ₀ := lt_of_le_of_lt M.exterior.after_cores hτ₀
  have hSc : ∀ i, IsCompact (range (M.exterior.truncation i).inclusion) := fun i =>
    isCompact_range (M.exterior.truncation i).inclusion.continuous
  have hdom : ∀ i, range (M.exterior.truncation i).inclusion ⊆ cores.domain i τ₀ :=
    fun i y hy => cores.advertised_ball i τ₀ (M.exterior.after_cores.trans hEs)
      (M.exterior.in_ball i τ₀ hEs hy)
  obtain ⟨N, Fs, Ls, hFL, J, U, z, hJh, hst, hτJ, hJo, -, hJstart, hUo, hSU, hUd, hz, -, hag, -⟩ :=
    exists_static_identification cores hcs (fun i => range (M.exterior.truncation i).inclusion)
      hSc hdom
  have hJ' : IsOpen (J ∩ Ioi M.exterior.start) := hJo.inter isOpen_Ioi
  obtain ⟨l, u, ⟨hl, hu⟩, hIoo⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJ'.mem_nhds ⟨hτJ, hτ₀⟩)
  obtain ⟨a, b, hτab, hIcc⟩ : ∃ a b : ℝ, (a < τ₀ ∧ τ₀ < b) ∧
      Icc a b ⊆ J ∩ Ioi M.exterior.start :=
    ⟨(l + τ₀) / 2, (τ₀ + u) / 2, ⟨by linarith, by linarith⟩,
      fun t ht => hIoo ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have hJab : Icc a b ⊆ J := fun t ht => (hIcc ht).1
  have hE : ∀ t ∈ Icc a b, M.exterior.start ≤ t := fun t ht => (hIcc ht).2.le
  obtain ⟨Φ, C, hCc, hsm, hself, hcoc, hsupp, hmap⟩ := exists_window_isotopy cores N Fs Ls hFL
    J hJh hst z U (fun i => range (M.exterior.truncation i).inclusion) hJo hJstart hUo hSc hSU hUd
    hz hag (a := a) (b := b) (hτab.1.le.trans hτab.2.le) hJab
  refine ⟨N, Fs, Ls, hFL, J, hJh, hst, a, b, hJab, hE, Φ, C, hτab.1, hτab.2,
    ⟨z M.model (τ₀, (cores.model M.model).basepoint)⟩, hCc, hsm, hself, hcoc, hsupp, ?_⟩
  intro s hs t ht w₀
  have hΦ : ∀ i, ∀ x ∈ range (M.exterior.truncation i).inclusion,
      Φ s t (z i (s, x)) = z i (t, x) := fun i x hx => hmap i s hs t ht x hx
  have hΦ' : ∀ i, ∀ x ∈ range (M.exterior.truncation i).inclusion,
      Φ t s (z i (t, x)) = z i (s, x) := fun i x hx => hmap i t ht s hs x hx
  refine ⟨(windowEmbed_isOpenEmbedding F.observation N Fs Ls hFL J hJh hst s
      (hJab hs)).isOpen_range,
    windowTransport_contMDiffOn F.observation N Fs Ls hFL J hJh hst Φ s t (hJab hs) (hJab ht)
      w₀ hsm,
    windowTransport_injOn F.observation N Fs Ls hFL J hJh hst Φ s t (hJab hs) (hJab ht) w₀
      hself hcoc,
    windowTransport_image F.observation N Fs Ls hFL J hJh hst Φ s t (hJab hs) (hJab ht) w₀
      hself hcoc, ?_, ?_, ?_⟩
  · intro w hw
    rw [windowTransport_apply F.observation N Fs Ls hFL J hJh hst Φ s t (hJab hs) (hJab ht)
      w₀ w, hsupp s t w hw]
  · intro x
    exact windowTransport_transported cores N Fs Ls hFL J hJh hst z U
      (fun i => range (M.exterior.truncation i).inclusion) hSU hag Φ s t (hJab hs) (hJab ht) w₀
      M (fun _ hx => hx) (hΦ M.model) (hE s hs) (hE t ht) x
  · exact windowTransport_region cores N Fs Ls hFL J hJh hst z U
      (fun i => range (M.exterior.truncation i).inclusion) hSU hag Φ s t (hJab hs) (hJab ht)
      w₀ M.exterior (fun _ _ hx => hx) hΦ hΦ' hself hcoc (hE s hs) (hE t ht)

theorem exists_tpw_nonmetric (cores : PersistentHyperbolicCores F K)
    (M : PrescribedCuspMeridian cores) {τ₀ : ℝ} (hτ₀ : M.exterior.start < τ₀) :
    ∃ (a b : ℝ) (hE : ∀ t ∈ Icc a b, M.exterior.start ≤ t), a < τ₀ ∧ τ₀ < b ∧
      ∀ (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b),
        ∃ (K₀ : Set (postStage F.observation s).Carrier)
          (φ : (postStage F.observation s).Carrier → (postStage F.observation t).Carrier),
          IsOpen K₀ ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ K₀ ∧
          MapsTo φ (K₀ ∩ M.exterior.region s) (M.exterior.region t) ∧
          ∀ θ, φ (M.transported s (hE s hs) θ) = M.transported t (hE t ht) θ := by
  obtain ⟨N, Fs, Ls, hFL, J, hJh, hst, a, b, hJab, hE, Φ, C, hτa, hτb, ⟨w₀⟩, hCc, hsm, hself, hcoc,
    hsupp, hall⟩ := exists_surgery_transport cores M hτ₀
  refine ⟨a, b, hE, hτa, hτb, fun s hs t ht => ?_⟩
  obtain ⟨hopen, hsmooth, -, -, -, htr, hreg⟩ := hall s hs t ht w₀
  refine ⟨_, _, hopen, hsmooth, ?_, htr⟩
  intro p hp
  have hmem := mem_image_of_mem
    (windowTransport F.observation N Fs Ls hFL J hJh hst Φ s t (hJab hs) (hJab ht) w₀)
    (show p ∈ M.exterior.region s ∩ _ from ⟨hp.2, hp.1⟩)
  rw [hreg] at hmem
  exact hmem.1

end Final

end DifferentialGeometry.RicciFlow.LongTime
