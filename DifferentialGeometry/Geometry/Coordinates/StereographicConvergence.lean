module

public import Mathlib.Topology.CompactOpen
public import DifferentialGeometry.Geometry.Coordinates.StereographicComplex
public import DifferentialGeometry.Topology.CompactOpen.Conjugation

@[expose] public section

noncomputable section

open scoped Topology

namespace DifferentialGeometry

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "P" => {ξ : S2 // ξ ≠ sphereNorthPole}

theorem ne_sphereNorthPole_iff_of_map_sphereNorthPole_eq (Q : S2 ≃ₜ S2) (hQ : Q sphereNorthPole = sphereNorthPole)
    (ξ : S2) : ξ ≠ sphereNorthPole ↔ Q ξ ≠ sphereNorthPole := by
  constructor
  · intro hξ h
    exact hξ (Q.injective (h.trans hQ.symm))
  · intro hξ h
    exact hξ (h ▸ hQ)

theorem tendsto_stereographicComplex_conjugate_of_fixed_northPole
    {ι : Type*} {l : Filter ι} [l.NeBot]
    (Qn : ι → S2 ≃ₜ S2) (Q : S2 ≃ₜ S2)
    (hn : ∀ n, Qn n sphereNorthPole = sphereNorthPole)
    (hlim : Filter.Tendsto (fun n => (Qn n : C(S2, S2))) l (𝓝 (Q : C(S2, S2)))) :
    ∃ hQ : Q sphereNorthPole = sphereNorthPole,
      Filter.Tendsto (fun n =>
        (stereographicComplex.symm.trans
          (((Qn n).subtype (ne_sphereNorthPole_iff_of_map_sphereNorthPole_eq (Qn n) (hn n))).trans stereographicComplex) : C(ℂ, ℂ)))
        l (𝓝
          (stereographicComplex.symm.trans
            ((Q.subtype (ne_sphereNorthPole_iff_of_map_sphereNorthPole_eq Q hQ)).trans stereographicComplex) : C(ℂ, ℂ))) := by
  have heval := ((continuous_eval_const sphereNorthPole).tendsto (Q : C(S2, S2))).comp hlim
  have hQ : Q sphereNorthPole = sphereNorthPole :=
    tendsto_nhds_unique heval (by simpa only [Function.comp_def, ContinuousMap.coe_apply, hn] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ι => sphereNorthPole) l (𝓝 sphereNorthPole)))
  refine ⟨hQ, ?_⟩
  exact DifferentialGeometry.Topology.tendsto_conj_of_tendsto
    (p := sphereNorthPole) stereographicComplex Qn Q hn hQ hlim

end DifferentialGeometry
