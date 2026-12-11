module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceLocalChart
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Embedding

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace BackwardPointTrace

variable {H : EventData.ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)} {hle : first ≤ last}
  {x y : (H.stage last).Carrier}

theorem endpoint_eq_of_point_first_eq
    (A : BackwardPointTrace H first last hle x) (B : BackwardPointTrace H first last hle y)
    (hfirst : A.point first le_rfl hle = B.point first le_rfl hle) : x = y := by
  have hall : ∀ j (hj : first ≤ j) (hl : j ≤ last), A.point j hj hl = B.point j hj hl := by
    intro j
    induction j using Fin.induction with
    | zero =>
      intro hj hl
      have he : first = 0 := le_antisymm hj (Fin.zero_le _)
      subst first
      exact hfirst
    | succ i ih =>
      intro hj hl
      by_cases he : first = i.succ
      · subst first
        exact hfirst
      · have hf : first ≤ i.castSucc := by
          apply Fin.le_iff_val_le_val.mpr
          have hlt : first < i.succ := lt_of_le_of_ne hj he
          change first.val ≤ i.val
          exact Nat.le_of_lt_succ hlt
        have hp := ih hf (i.castSucc_lt_succ.le.trans hl)
        have ha := A.crossing i hf hl
        have hb := B.crossing i hf hl
        rw [hp] at ha
        exact (H.event i).regularCrossing_right_unique ha hb
  exact A.endpoint_eq.symm.trans ((hall last hle le_rfl).trans B.endpoint_eq)

section

variable {H : EventData.ObservedHistory.{u}} {first last₁ last₂ : Fin (H.eventCount + 1)}
  {h₁ : first ≤ last₁} {h₂ : first ≤ last₂}
  {x : (H.stage last₁).Carrier} {y : (H.stage last₂).Carrier}

theorem point_eq_of_point_first_eq
    (A : BackwardPointTrace H first last₁ h₁ x) (B : BackwardPointTrace H first last₂ h₂ y)
    (hfirst : A.point first le_rfl h₁ = B.point first le_rfl h₂)
    (j : Fin (H.eventCount + 1)) (hf : first ≤ j) (hj₁ : j ≤ last₁) (hj₂ : j ≤ last₂) :
    A.point j hf hj₁ = B.point j hf hj₂ :=
  (A.restrictLast hf hj₁).endpoint_eq_of_point_first_eq (B.restrictLast hf hj₂) hfirst

end

end BackwardPointTrace

namespace ObservedHistory


variable (H : EventData.ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)

def _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.backwardSurvivorDomain : Opens (H.stage last).Carrier :=
  ⟨{q | Nonempty (BackwardPointTrace H first last hle q)},
    BackwardPointTrace.isOpen_setOf_nonempty first last hle⟩

def _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.backwardSurvivorMap (j : Fin (H.eventCount + 1)) (hj : first ≤ j) (hl : j ≤ last) :
    H.backwardSurvivorDomain first last hle → (H.stage j).Carrier := fun x =>
  (Classical.choice x.property).point j hj hl

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.backwardSurvivorMap_eq_point
    (j : Fin (H.eventCount + 1)) (hj : first ≤ j) (hl : j ≤ last)
    (x : H.backwardSurvivorDomain first last hle)
    (A : BackwardPointTrace H first last hle x.val) :
    H.backwardSurvivorMap first last hle j hj hl x = A.point j hj hl := by
  exact congrArg (fun B => B.point j hj hl) (Subsingleton.elim (Classical.choice x.property) A)

@[simp] theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.backwardSurvivorMap_last (x : H.backwardSurvivorDomain first last hle) :
    H.backwardSurvivorMap first last hle last hle le_rfl x = x.val :=
  (Classical.choice x.property).endpoint_eq

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.backwardSurvivorMap_crossing
    (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last)
    (x : H.backwardSurvivorDomain first last hle) :
    (H.event i).RegularCrossing
      (H.backwardSurvivorMap first last hle i.castSucc hf (i.castSucc_lt_succ.le.trans hl) x)
      (H.backwardSurvivorMap first last hle i.succ (hf.trans i.castSucc_lt_succ.le) hl x) :=
  (Classical.choice x.property).crossing i hf hl

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.backwardSurvivorMap_injective
    (j : Fin (H.eventCount + 1)) (hj : first ≤ j) (hl : j ≤ last) :
    Function.Injective (H.backwardSurvivorMap first last hle j hj hl) := by
  intro x y hxy
  apply Subtype.ext
  let A := (Classical.choice x.property).restrictFirst hj hl
  let B := (Classical.choice y.property).restrictFirst hj hl
  exact A.endpoint_eq_of_point_first_eq B hxy

section

variable (last₁ last₂ : Fin (H.eventCount + 1)) (h₁ : first ≤ last₁) (h₂ : first ≤ last₂)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.backwardSurvivorMap_eq_of_initial_eq
    (x : H.backwardSurvivorDomain first last₁ h₁)
    (y : H.backwardSurvivorDomain first last₂ h₂)
    (hfirst : H.backwardSurvivorMap first last₁ h₁ first le_rfl h₁ x =
      H.backwardSurvivorMap first last₂ h₂ first le_rfl h₂ y)
    (j : Fin (H.eventCount + 1)) (hf : first ≤ j) (hj₁ : j ≤ last₁) (hj₂ : j ≤ last₂) :
    H.backwardSurvivorMap first last₁ h₁ j hf hj₁ x =
      H.backwardSurvivorMap first last₂ h₂ j hf hj₂ y :=
  (Classical.choice x.property).point_eq_of_point_first_eq
    (Classical.choice y.property) hfirst j hf hj₁ hj₂

end

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.backwardSurvivorMap_isLocalDiffeomorph
    (j : Fin (H.eventCount + 1)) (hj : first ≤ j) (hl : j ≤ last) :
    IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (H.backwardSurvivorMap first last hle j hj hl) := by
  let U := H.backwardSurvivorDomain first last hle
  let f := H.backwardSurvivorMap first last hle j hj hl
  have hlocal (x : U) : ∃ F : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.stage last).Carrier (H.stage j).Carrier ∞,
      x.val ∈ F.source ∧ f =ᶠ[𝓝 x] (fun y : U => F y.val) := by
    let A := (Classical.choice x.property).restrictFirst hj hl
    obtain ⟨F, hxF, _, htrace⟩ :=
      BackwardPointTrace.exists_partialDiffeomorph_point_traces last j hl x.val A
    refine ⟨F, hxF, ?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (F.open_source.mem_nhds hxF)] with y hy
    obtain ⟨B, hB⟩ := htrace y.val hy
    have he : (Classical.choice y.property).restrictFirst hj hl = B := Subsingleton.elim _ _
    exact (congrArg (fun C => C.point j le_rfl hl) he).trans hB
  have hfd : ContMDiff DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f := by
    intro x
    obtain ⟨F, hxF, heq⟩ := hlocal x
    have hf := (F.contMDiffOn.contMDiffAt (F.open_source.mem_nhds hxF)).comp x
      contMDiff_subtype_val.contMDiffAt
    exact hf.congr_of_eventuallyEq heq
  apply DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv f hfd _ rfl
  intro x
  obtain ⟨F, hxF, heq⟩ := hlocal x
  rw [heq.mfderiv_eq]
  have hh := (DifferentialGeometry.isLocalDiffeomorph_subtype_val
    (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) U x).comp DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage j).Carrier
    (F.isLocalDiffeomorphAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ hxF)
  exact (hh.mfderivToContinuousLinearEquiv (by decide)).injective

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.backwardSurvivorMap_isSmoothEmbedding
    (j : Fin (H.eventCount + 1)) (hj : first ≤ j) (hl : j ≤ last) :
    IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (H.backwardSurvivorMap first last hle j hj hl) :=
  Topology.Manifold.localDiffeomorph_isSmoothEmbedding_of_injective
    (H.backwardSurvivorMap_isLocalDiffeomorph first last hle j hj hl)
    (H.backwardSurvivorMap_injective first last hle j hj hl)

def _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.backwardSurvivorTerminalMap
    (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last) :
    H.backwardSurvivorDomain first last hle → (H.event i).incoming.terminalRegularOpen := fun x =>
  ⟨H.backwardSurvivorMap first last hle i.castSucc hf (i.castSucc_lt_succ.le.trans hl) x,
    (H.backwardSurvivorMap_crossing first last hle i hf hl x).mem_terminalRegularRegion (H.event i)⟩

@[simp] theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.backwardSurvivorTerminalMap_val
    (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last)
    (x : H.backwardSurvivorDomain first last hle) :
    (H.backwardSurvivorTerminalMap first last hle i hf hl x).val =
      H.backwardSurvivorMap first last hle i.castSucc hf (i.castSucc_lt_succ.le.trans hl) x := rfl

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.backwardSurvivorTerminalMap_isSmoothEmbedding
    (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last) :
    IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (H.backwardSurvivorTerminalMap first last hle i hf hl) :=
  DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
    (H.event i).incoming.terminalRegularOpen _
    (H.backwardSurvivorMap_isSmoothEmbedding first last hle i.castSucc hf
      (i.castSucc_lt_succ.le.trans hl))

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.backwardSurvivorMap_metric_crossing
    (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last)
    (x : H.backwardSurvivorDomain first last hle) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    (H.initialMetric i.succ).inner
        (H.backwardSurvivorMap first last hle i.succ (hf.trans i.castSucc_lt_succ.le) hl x)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (H.backwardSurvivorMap first last hle i.succ (hf.trans i.castSucc_lt_succ.le) hl) x v)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (H.backwardSurvivorMap first last hle i.succ (hf.trans i.castSucc_lt_succ.le) hl) x w) =
      (H.event i).terminal.metric.inner
        (H.backwardSurvivorTerminalMap first last hle i hf hl x)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (H.backwardSurvivorTerminalMap first last hle i hf hl) x v)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (H.backwardSurvivorTerminalMap first last hle i hf hl) x w) := by
  rw [← H.event_output i]
  exact (H.event i).regularCrossing_chart_metric_inner
    (H.backwardSurvivorTerminalMap first last hle i hf hl)
    (H.backwardSurvivorMap first last hle i.succ (hf.trans i.castSucc_lt_succ.le) hl)
    (H.backwardSurvivorTerminalMap_isSmoothEmbedding first last hle i hf hl) rfl
    (H.backwardSurvivorMap_crossing first last hle i hf hl) x v w

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u}) {first next last : Fin (H.eventCount + 1)}
  {hfirst : first ≤ last} {hnext : next ≤ last} (hfn : first ≤ next)

include hfn in
theorem backwardSurvivorDomain_mono_first :
    H.backwardSurvivorDomain first last hfirst ≤ H.backwardSurvivorDomain next last hnext := by
  intro x hx
  exact ⟨(Classical.choice hx).restrictFirst hfn hnext⟩

theorem backwardSurvivorMap_comp_inclusion_first
    (j : Fin (H.eventCount + 1)) (hj : next ≤ j) (hl : j ≤ last) :
    H.backwardSurvivorMap next last hnext j hj hl ∘
      Opens.inclusion (H.backwardSurvivorDomain_mono_first hfn) =
      H.backwardSurvivorMap first last hfirst j (hfn.trans hj) hl := by
  funext x
  let A := Classical.choice x.property
  exact (H.backwardSurvivorMap_eq_point next last hnext j hj hl
    (Opens.inclusion (H.backwardSurvivorDomain_mono_first hfn) x)
    (A.restrictFirst hfn hnext)).trans
      (H.backwardSurvivorMap_eq_point first last hfirst j (hfn.trans hj) hl x A).symm

theorem backwardSurvivorTerminalMap_comp_inclusion_first
    (j : Fin H.eventCount) (hj : next ≤ j.castSucc) (hl : j.succ ≤ last) :
    H.backwardSurvivorTerminalMap next last hnext j hj hl ∘
      Opens.inclusion (H.backwardSurvivorDomain_mono_first hfn) =
      H.backwardSurvivorTerminalMap first last hfirst j (hfn.trans hj) hl := by
  funext x
  apply Subtype.ext
  exact congrFun (H.backwardSurvivorMap_comp_inclusion_first hfn j.castSucc hj
    (j.castSucc_lt_succ.le.trans hl)) x

include hfn in
theorem backwardSurvivorDomain_inclusion_isLocalDiffeomorph :
    IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (Opens.inclusion (H.backwardSurvivorDomain_mono_first (hfirst := hfirst)
        (hnext := hnext) hfn)) := by
  apply DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv _
    (contMDiff_inclusion (H.backwardSurvivorDomain_mono_first hfn)) _ rfl
  intro x
  rw [mfderiv_opens_incl]
  exact Function.injective_id

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
