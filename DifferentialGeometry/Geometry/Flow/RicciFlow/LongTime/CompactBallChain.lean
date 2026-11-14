module

public import DifferentialGeometry.Geometry.Geodesic.SeedSegment
public import DifferentialGeometry.Topology.ThreeManifold.EventData
public import DifferentialGeometry.Geometry.Metric.BallChain

@[expose] public section

open DifferentialGeometry.Geometry.Riemannian.Geodesic

set_option autoImplicit false

noncomputable section

open Bundle Set DifferentialGeometry
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Bundle Manifold ContDiff ENNReal Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_uniform_compact_ball_chain {S δ : ℝ} (hS : 0 ≤ S) (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ {P : OrientedThreeStage.{u}} (g : P.Metric) (p x : P.Carrier),
      x ∈ riemannianClosedBallOf g p S → ∃ points : ℕ → P.Carrier,
        points 0 = p ∧ points N = x ∧
        (∀ k ≤ N, points k ∈ riemannianClosedBallOf g p S) ∧
        ∀ k < N, riemannianEDistOf g (points k) (points (k + 1)) ≤ ENNReal.ofReal δ := by
  let N := Nat.ceil (S / δ) + 1
  have hN : 0 < N := Nat.succ_pos _
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hstep : S / (N : ℝ) ≤ δ := by
    have hceil := Nat.le_ceil (S / δ)
    have hbound : S / δ ≤ (N : ℝ) := by dsimp [N]; push_cast; linarith
    have hmul := (div_le_iff₀ hδ).mp hbound
    exact (div_le_iff₀ hNr).mpr (by nlinarith)
  refine ⟨N, hN, ?_⟩
  intro P g p x hx
  let : RiemannianBundle (TangentSpace ThreeModel : P.Carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ThreeSpace (TangentSpace ThreeModel : P.Carrier → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : RegularSpace P.Carrier := inferInstance
  let : PseudoEMetricSpace P.Carrier :=
    PseudoEMetricSpace.ofEDistOfTopology (riemannianEDistOf g)
      (fun a => riemannianEDistOf_self g a)
      (fun a b => riemannianEDistOf_comm g a b)
      (fun a b c => riemannianEDistOf_triangle g a b c)
      (fun a => (Filter.basis_sets (𝓝 a)).to_hasBasis'
        (fun _ hs => setOfPred_riemannianEDist_lt_subset_nhds' (I := ThreeModel) hs)
        (fun _ hc => eventually_riemannianEDist_lt (I := ThreeModel) a hc))
  have hseg : ∀ z, edist p z ≤ ENNReal.ofReal S →
      ∃ γ : ℝ → P.Carrier, γ 0 = p ∧ γ (edist p z).toReal = z ∧
        ∀ s ∈ Icc 0 (edist p z).toReal, ∀ t ∈ Icc 0 (edist p z).toReal,
          edist (γ s) (γ t) = ENNReal.ofReal |s - t| := by
    intro z hz
    by_cases hpz : p = z
    · subst z
      refine ⟨fun _ => p, rfl, ?_, ?_⟩
      · rfl
      · intro s hs t ht
        have hzero : (edist p p).toReal = 0 := by simp
        have hs0 : s = 0 := le_antisymm (by simpa [hzero] using hs.2) hs.1
        have ht0 : t = 0 := le_antisymm (by simpa [hzero] using ht.2) ht.1
        subst s
        subst t
        simp
    · have hzS : riemannianEDistOf g p z ≤ ENNReal.ofReal S := hz
      have hzopen : z ∈ riemannianBallOf g p (S + 1) :=
        hzS.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
      obtain ⟨L, γ, hL, -, hstart, hend, -, -, hdist⟩ :=
        exists_seed_segment_of_compact g p z hzopen hpz
      have hdistpz : riemannianEDistOf g p z = ENNReal.ofReal L := by
        rw [← hstart, ← hend, hdist 0 ⟨le_rfl, hL⟩ L ⟨hL, le_rfl⟩,
          zero_sub, abs_neg, abs_of_nonneg hL]
      have hLz : (edist p z).toReal = L := by
        change (riemannianEDistOf g p z).toReal = L
        rw [hdistpz, ENNReal.toReal_ofReal hL]
      refine ⟨γ, hstart, ?_, ?_⟩
      · rw [hLz]
        exact hend
      · intro s hs t ht
        have hs' : s ∈ Icc 0 L := by simpa only [hLz] using hs
        have ht' : t ∈ Icc 0 L := by simpa only [hLz] using ht
        change riemannianEDistOf g (γ s) (γ t) = ENNReal.ofReal |s - t|
        exact hdist s hs' t ht'
  have hxS : edist p x ≤ ENNReal.ofReal S := hx
  obtain ⟨points, hstart, hend, hinside, hstepdist⟩ :=
    Geometry.Metric.exists_ball_chain_of_radial_geodesics_of_step p hS N hN hstep hseg x hxS
  refine ⟨points, hstart, hend, ?_, ?_⟩
  · intro k hk
    exact hinside k hk
  · intro k hk
    exact hstepdist k hk

end DifferentialGeometry.RicciFlow.LongTime
