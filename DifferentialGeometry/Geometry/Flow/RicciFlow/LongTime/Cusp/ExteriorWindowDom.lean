module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.CompactPatchMain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SeamDecompositionPresentation

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {K : ℕ} {slices : ℕ → RegularSlice F.observation}

def persistentModelPatch_of_le {H : FiniteVolumeHyperbolicModel.{u}} {T T' : ℝ}
    (hTT : T ≤ T') {α : ℝ → ℝ} {domain : ℝ → TopologicalSpace.Opens H.Carrier}
    {f : (t : ℝ) → T ≤ t → H.Carrier → (postStage F.observation t).Carrier} {t₀ : ℝ}
    {x₀ : H.Carrier} (p : PersistentModelPatch F H T α domain f t₀ x₀) :
    PersistentModelPatch F H T' α domain (fun t ht => f t (hTT.trans ht)) t₀ x₀ where
  n := p.n
  first := p.first
  last := p.last
  ordered := p.ordered
  a := p.a
  b := p.b
  a_nonneg := p.a_nonneg
  before := p.before
  after := p.after
  horizon := p.horizon
  neighborhood := p.neighborhood
  mem_neighborhood := p.mem_neighborhood
  in_domain := fun t ht hT => p.in_domain t ht (hTT.trans hT)
  stages := p.stages
  map := p.map
  smooth := p.smooth
  agrees := fun t ht hT x hx => p.agrees t ht (hTT.trans hT) x hx
  speed := fun t ht hT x hx => p.speed t ht (hTT.trans hT) x hx

theorem kernel_portLoop_const {L : LateCutFamily F K slices}
    (E : PersistentCuspExterior L.cores) (i : Fin L.cores.count)
    (q : Fin (E.truncation i).count) (x : Torus) {s t : ℝ} (hs : E.start ≤ s) (ht : E.start ≤ t) :
    (FundamentalGroup.map (portLoopMap E i q s hs) x).ker =
      (FundamentalGroup.map (portLoopMap E i q t ht) x).ker := by
  let ι : C(Torus, (L.cores.model i).Carrier) :=
    ⟨fun z => (E.truncation i).cuspMap q (z, halfZero), by
      have := ((E.truncation i).cuspEmbedding q).contMDiff.continuous
      exact this.comp (continuous_id.prodMk continuous_const)⟩
  have hdom : ∀ τ (hτ : E.start ≤ τ) (y : Torus), ι y ∈ L.cores.domain i τ := by
    intro τ hτ y
    change (E.truncation i).cuspMap q (y, halfZero) ∈ _
    rw [(E.truncation i).cusp_zero q y]
    exact L.cores.advertised_ball i τ (E.after_cores.trans hτ) (E.in_ball i τ hτ ⟨_, rfl⟩)
  refine kernel_const_Ici_pointwise (F := F) (T₀ := E.start) (α := L.cores.accuracy)
    (domain := L.cores.domain i)
    (f := fun t ht => L.cores.map i t (E.after_cores.trans ht)) ι ?_
    (fun t ht => portLoopMap E i q t ht) (fun t ht y => rfl) x hs ht
  intro τ hτ y
  have h := L.cores.static_patches i τ (E.after_cores.trans hτ) (ι y) (hdom τ hτ y)
  exact ⟨ι y, persistentModelPatch_of_le E.after_cores h.some, h.some.mem_neighborhood⟩

end DifferentialGeometry.RicciFlow.LongTime
