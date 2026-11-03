module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace DifferentialGeometry.Topology

theorem tendsto_conj_of_tendsto
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] {p : X} (e : {x : X // x ≠ p} ≃ₜ Y)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    (Qn : ι → X ≃ₜ X) (Q : X ≃ₜ X)
    (hn : ∀ n, Qn n p = p) (hQ : Q p = p)
    (hlim : Tendsto (fun n => (Qn n : C(X, X))) l (𝓝 (Q : C(X, X)))) :
    Tendsto (fun n =>
        (e.symm.trans (((Qn n).subtype (p := fun x : X => x ≠ p)
          (q := fun x : X => x ≠ p) (by
            intro x
            constructor
            · intro hx h
              exact hx ((Qn n).injective (h.trans (hn n).symm))
            · intro hx h
              exact hx (h ▸ hn n))).trans e) : C(Y, Y)))
      l (𝓝
        (e.symm.trans ((Q.subtype (p := fun x : X => x ≠ p)
          (q := fun x : X => x ≠ p) (by
            intro x
            constructor
            · intro hx h
              exact hx (Q.injective (h.trans hQ.symm))
            · intro hx h
              exact hx (h ▸ hQ))).trans e) : C(Y, Y))) := by
  let P := {x : X // x ≠ p}
  let incl : C(P, X) := ContinuousMap.subtypeVal {x : X | x ≠ p}
  let Rn (n : ι) : C(P, P) :=
    (((Qn n).subtype (p := fun x : X => x ≠ p)
      (q := fun x : X => x ≠ p) (by
        intro x
        constructor
        · intro hx h
          exact hx ((Qn n).injective (h.trans (hn n).symm))
        · intro hx h
          exact hx (h ▸ hn n))) : C(P, P))
  let R : C(P, P) := ((Q.subtype (p := fun x : X => x ≠ p)
    (q := fun x : X => x ≠ p) (by
      intro x
      constructor
      · intro hx h
        exact hx (Q.injective (h.trans hQ.symm))
      · intro hx h
        exact hx (h ▸ hQ))) : C(P, P))
  have hpre := ((ContinuousMap.continuous_precomp incl).tendsto (Q : C(X, X))).comp hlim
  have hR : Tendsto Rn l (𝓝 R) :=
    (ContinuousMap.isEmbedding_postcomp incl Topology.IsEmbedding.subtypeVal).tendsto_nhds_iff.mpr hpre
  have hchartIn := ((ContinuousMap.continuous_precomp
    (e.symm : C(Y, P))).tendsto R).comp hR
  have hchartOut := ((ContinuousMap.continuous_postcomp
    (e : C(P, Y))).tendsto
      (R.comp (e.symm : C(Y, P)))).comp hchartIn
  exact hchartOut

end DifferentialGeometry.Topology
