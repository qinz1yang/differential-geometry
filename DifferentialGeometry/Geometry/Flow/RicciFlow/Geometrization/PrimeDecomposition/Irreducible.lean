module

public import DifferentialGeometry.Topology.VanKampen.Pi1FiniteConnectedSumSimplyConnected
public import DifferentialGeometry.Topology.ThreeManifold.Poincare

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology Set Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.PrimeDecomposition

universe u

theorem nonempty_diffeomorph_standardThreeSphereLift_of_simplyConnected
    (A : ConnectedClosedOrientedManifold.{u} 3) [SimplyConnectedSpace A.Carrier] :
    Nonempty (A.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier) := by
  obtain ⟨f⟩ := smooth_poincare_conjecture A.Carrier
  exact ⟨f.trans standardThreeSphereLiftDiffeomorph⟩

private theorem diffeomorph_sphere_of_mem_of_diffeomorph
    {R : List (ConnectedClosedOrientedManifold.{u} 3)}
    (f : (finiteConnectedSum R).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      standardThreeSphereLift.{u}.Carrier)
    {B : ConnectedClosedOrientedManifold.{u} 3} (hB : B ∈ R) :
    Nonempty (B.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier) := by
  have := ThreeManifold.simplyConnectedSpace_standardThreeSphereLift.{u}
  have hR : SimplyConnectedSpace (finiteConnectedSum R).Carrier :=
    f.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
  have := (simplyConnectedSpace_finiteConnectedSum_iff R).mp hR B hB
  exact nonempty_diffeomorph_standardThreeSphereLift_of_simplyConnected B

theorem diffeomorph_sphere_or_of_subperm_of_isPrime {M : ConnectedClosedOrientedManifold.{u} 3}
    (hM : ThreeManifold.IsPrime M) {F : List (ConnectedClosedOrientedManifold.{u} 3)}
    (d : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (finiteConnectedSum F).Carrier)
    {A B : ConnectedClosedOrientedManifold.{u} 3} (h : [A, B].Subperm F) :
    Nonempty (A.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier) ∨
      Nonempty (B.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier) := by
  obtain ⟨l, hl, hs⟩ := h
  obtain ⟨R, hR⟩ := hs.exists_perm_append
  obtain ⟨g⟩ := finiteConnectedSum_perm (hR.trans (hl.append_right R))
  have d' : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (connectedSum A (finiteConnectedSum (B :: R))).Carrier :=
    d.trans g.1
  rcases hM A (finiteConnectedSum (B :: R)) ⟨d'⟩ with hA | ⟨⟨f⟩⟩
  · exact Or.inl hA
  · exact Or.inr (diffeomorph_sphere_of_mem_of_diffeomorph f List.mem_cons_self)

theorem diffeomorph_sphereTwoTimesCircle_or_exists_capComponent_of_isPrime
    {M : ConnectedClosedOrientedManifold.{u} 3} (hM : ThreeManifold.IsPrime M)
    {Q : ClosedOrientedManifold.{u} 3}
    (E : SphericalCutCapTransition M.toClosedOrientedManifold Q) :
    Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (sphereTwoTimesCircleLift.ulift.{0, u}).Carrier) ∨
      ∃ K₀ : ConnectedComponents E.capped.Carrier,
        Nonempty ((E.capped.component K₀).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.Carrier) ∧
        ∀ K, K ≠ K₀ → Nonempty ((E.capped.component K).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
          standardThreeSphereLift.{u}.Carrier) := by
  classical
  have := ThreeManifold.simplyConnectedSpace_standardThreeSphereLift.{u}
  obtain ⟨W, hW, assign, L, k, hm, hn, hne, ⟨D⟩⟩ :=
    E.exists_diffeomorph_finiteConnectedSum_capComponents
  obtain ⟨w₀, hall, ⟨D₀⟩⟩ := ThreeManifold.nonempty_diffeomorph_sigma_fiber
    (fun w => finiteConnectedSum ((L w).map E.capped.component ++
      List.replicate (k w) sphereTwoTimesCircleLift.ulift.{0, u})) D
  have hmem : ∀ K, K ∈ L w₀ := fun K => (hm w₀ K).mpr (hall (assign K))
  by_cases hk : k w₀ = 0
  · rw [hk, List.replicate_zero, List.append_nil] at D₀
    right
    by_cases hS : ∀ K, Nonempty ((E.capped.component K).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
        standardThreeSphereLift.{u}.Carrier)
    · obtain ⟨K₀, -⟩ := List.exists_mem_of_ne_nil _ (hne w₀)
      have hsc : SimplyConnectedSpace
          (finiteConnectedSum ((L w₀).map E.capped.component)).Carrier := by
        refine (simplyConnectedSpace_finiteConnectedSum_iff _).mpr fun F hF => ?_
        obtain ⟨K, -, rfl⟩ := List.mem_map.mp hF
        obtain ⟨f⟩ := hS K
        exact f.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
      have : SimplyConnectedSpace M.Carrier :=
        D₀.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mpr hsc
      obtain ⟨g⟩ := nonempty_diffeomorph_standardThreeSphereLift_of_simplyConnected M
      obtain ⟨f⟩ := hS K₀
      exact ⟨K₀, ⟨f.trans g.symm⟩, fun K _ => hS K⟩
    · obtain ⟨K₀, hK₀⟩ := not_forall.mp hS
      refine ⟨K₀, ?_, fun K hK => ?_⟩
      · rcases ThreeManifold.diffeomorph_sphere_or_diffeomorph_of_mem_of_isPrime hM D₀
          (List.mem_map_of_mem (hmem K₀)) with h | h
        · exact absurd h hK₀
        · exact h
      · have hsub : [K₀, K].Subperm (L w₀) :=
          List.subperm_of_subset (by simp [Ne.symm hK]) (by simp [hmem])
        obtain ⟨l, hl, hs⟩ := hsub
        rcases diffeomorph_sphere_or_of_subperm_of_isPrime hM D₀
          ⟨l.map E.capped.component, hl.map _, hs.map _⟩ with h | h
        · exact absurd h hK₀
        · exact h
  · left
    have hZ : sphereTwoTimesCircleLift.ulift.{0, u} ∈ (L w₀).map E.capped.component ++
        List.replicate (k w₀) sphereTwoTimesCircleLift.ulift.{0, u} :=
      List.mem_append_right _ (List.mem_replicate.mpr ⟨hk, rfl⟩)
    rcases ThreeManifold.diffeomorph_sphere_or_diffeomorph_of_mem_of_isPrime hM D₀ hZ with h | ⟨⟨f⟩⟩
    · exact absurd h ThreeManifold.not_diffeomorph_sphereTwoTimesCircle_sphere
    · exact ⟨f.symm⟩

theorem diffeomorph_sphereTwoTimesCircle_or_capSide_sphere_of_isPrime
    {M : ConnectedClosedOrientedManifold.{u} 3} (hM : ThreeManifold.IsPrime M)
    {Q : ClosedOrientedManifold.{u} 3}
    (E : SphericalCutCapTransition M.toClosedOrientedManifold Q) (a : E.tubes.Index)
    (hsep : E.cutCapVertex a false ≠ E.cutCapVertex a true) :
    Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (sphereTwoTimesCircleLift.ulift.{0, u}).Carrier) ∨
      ∃ side : Bool, Nonempty ((E.capped.component (E.cutCapVertex a side)).Carrier
        ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier) := by
  rcases diffeomorph_sphereTwoTimesCircle_or_exists_capComponent_of_isPrime hM E with h |
    ⟨K₀, -, hK⟩
  · exact Or.inl h
  · by_cases h : E.cutCapVertex a false = K₀
    · exact Or.inr ⟨true, hK _ fun ht => hsep (h.trans ht.symm)⟩
    · exact Or.inr ⟨false, hK _ h⟩

theorem orientedDiffeomorph_sphereTwoTimesCircle_or_capSide_sphere_of_isPrime
    {M : ConnectedClosedOrientedManifold.{u} 3} (hM : ThreeManifold.IsPrime M)
    {Q : ClosedOrientedManifold.{u} 3}
    (E : SphericalCutCapTransition M.toClosedOrientedManifold Q) (a : E.tubes.Index)
    [Subsingleton E.tubes.Index] :
    (Nonempty (ClosedOrientedManifold.OrientedDiffeomorph M.toClosedOrientedManifold
        sphereTwoTimesCircleLift.ulift.{0, u}.toClosedOrientedManifold) ∨
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph M.toClosedOrientedManifold
        sphereTwoTimesCircleLift.ulift.{0, u}.opposite.toClosedOrientedManifold)) ∨
      E.cutCapVertex a false ≠ E.cutCapVertex a true ∧
        ∃ side : Bool, Nonempty ((E.capped.component (E.cutCapVertex a side)).Carrier
          ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier) := by
  by_cases hsep : E.cutCapVertex a false = E.cutCapVertex a true
  · obtain ⟨f⟩ := ThreeManifold.diffeomorph_sphereTwoTimesCircle_of_cutCapVertex_eq_of_isPrime hM E a hsep
    exact Or.inl (orientedDiffeomorph_or_opposite_of_diffeomorph M _ f)
  · rcases diffeomorph_sphereTwoTimesCircle_or_capSide_sphere_of_isPrime hM E a hsep with
      ⟨⟨f⟩⟩ | h
    · exact Or.inl (orientedDiffeomorph_or_opposite_of_diffeomorph M _ f)
    · exact Or.inr ⟨hsep, h⟩

theorem isIrreducible_or_orientedDiffeomorph_sphereTwoTimesCircle_of_isPrime
    (h₁ : ThreeManifold.SphereTubeExtension.{u}) (h₂ : ThreeManifold.SphereSystemCapping.{u})
    (h₃ : ThreeManifold.CapSideBallRecognition.{u})
    {M : ConnectedClosedOrientedManifold.{u} 3} (hM : ThreeManifold.IsPrime M) :
    ThreeManifold.IsIrreducible M ∨
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph M.toClosedOrientedManifold
        sphereTwoTimesCircleLift.ulift.{0, u}.toClosedOrientedManifold) ∨
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph M.toClosedOrientedManifold
        sphereTwoTimesCircleLift.ulift.{0, u}.opposite.toClosedOrientedManifold) := by
  by_cases hS : Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (sphereTwoTimesCircleLift.ulift.{0, u}).Carrier)
  · obtain ⟨f⟩ := hS
    exact Or.inr (orientedDiffeomorph_or_opposite_of_diffeomorph M _ f)
  refine Or.inl fun e he => ?_
  obtain ⟨T, hT, a, rfl⟩ := h₁ M e he
  obtain ⟨Q, E, rfl⟩ := h₂ M T ⟨a⟩
  by_cases hsep : E.cutCapVertex a false = E.cutCapVertex a true
  · exact absurd (ThreeManifold.diffeomorph_sphereTwoTimesCircle_of_cutCapVertex_eq_of_isPrime hM E a hsep) hS
  · rcases diffeomorph_sphereTwoTimesCircle_or_capSide_sphere_of_isPrime hM E a hsep with h |
      ⟨side, hside⟩
    · exact absurd h hS
    · exact h₃ M Q E a side hT hsep hside

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.PrimeDecomposition
