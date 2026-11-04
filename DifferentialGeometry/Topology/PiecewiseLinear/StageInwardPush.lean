/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.StageInwardPushFrame
public import DifferentialGeometry.Topology.ThreeManifold.PL.InwardPush

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCombinatorialManifoldWithBoundary.exists_piecewiseAffineOn_stage_inward_dist_lt
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {A C U : Set E} (hA : IsCompact A)
    (hAB : A ⊆ (@boundaryComplex E _ _ (Classical.decEq _) 3 K).space) (hC : IsCompact C)
    (hCK : C ⊆ K.space)
    (hCB : ∀ x ∈ C, x ∉ (@boundaryComplex E _ _ (Classical.decEq _) 3 K).space)
    (hU : IsOpen U) (hAU : A ⊆ U) {Y : Type*} [MetricSpace Y] {h : E → Y}
    (hh : ContinuousOn h K.space) {ε : ℝ} (hε : 0 < ε) :
    ∃ f f' : E → E, ∃ S : Set E, IsCompact S ∧ S ⊆ K.space ∧ S ⊆ U ∧
      IsPiecewiseAffineOn f K.space ∧ InjOn f K.space ∧ MapsTo f K.space K.space ∧
      (∀ x ∈ K.space, f x ∈ (@boundaryComplex E _ _ (Classical.decEq _) 3 K).space → f x = x) ∧
      (∀ x ∈ A, f x ∉ (@boundaryComplex E _ _ (Classical.decEq _) 3 K).space) ∧
      EqOn f id C ∧ EqOn f id (K.space \ S) ∧ IsPiecewiseAffineOn f' K.space ∧
      MapsTo f' K.space K.space ∧ EqOn f' id C ∧ EqOn f' id (K.space \ S) ∧
      LeftInvOn f' f K.space ∧ ∀ x ∈ K.space, dist (h (f x)) (h x) < ε := by
  exact IsCombinatorialManifoldWithBoundary.exists_piecewiseAffineOn_inwardPush_dist_lt
    K hK hA hAB hC hCK hCB hU hAU hh hε
end Complex

section Manifold

variable {M₁ M₂ : Type*} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [MetricSpace M₂]

theorem IsLocallyFinitePolyhedralManifoldWithBoundary.exists_isPLOn_stage_inward_dist_lt
    {K : Set M₁} (hK : IsLocallyFinitePolyhedralManifoldWithBoundary (n := 3) 3 K) {A C : Set M₁}
    (hA : IsCompact A) (hC : IsCompact C) (hAK : A ⊆ K \ interior K) (hCK : C ⊆ interior K)
    {h : M₁ → M₂} (hh : ContinuousOn h K) {δ : M₁ → ℝ} (hδ : ContinuousOn δ K)
    (hδpos : ∀ x ∈ K, 0 < δ x) :
    ∃ p q : M₁ → M₁, IsPLOn 3 3 p K ∧ InjOn p K ∧ MapsTo p K K ∧
      (∀ x ∈ K, p x ∈ interior K ∨ p x = x) ∧ (∀ x ∈ A, p x ∈ interior K) ∧ EqOn p id C ∧
      IsPLOn 3 3 q K ∧ MapsTo q K K ∧ EqOn q id C ∧ LeftInvOn q p K ∧
      ∀ x ∈ K, dist (h (p x)) (h x) < δ x := by
  classical
  obtain ⟨O, hO, hAO, hCO, P, hP, hPK, hOP, hAfr, hCint, -⟩ :=
    hK.exists_isOpen_inter_eq_frontier_of_isCompact hA hC hAK hCK
  obtain ⟨T, hT⟩ := id hP
  have _ : Finite T.piece.complex.faces := T.piece.finite_faces.to_subtype
  have hbij : BijOn T.piece.map T.piece.complex.space P := T.piece.bijOn
  have hinvmap : MapsTo (Function.invFunOn T.piece.map T.piece.complex.space) P
      T.piece.complex.space := fun _ hy => hbij.surjOn.mapsTo_invFunOn hy
  have hleft : LeftInvOn (Function.invFunOn T.piece.map T.piece.complex.space) T.piece.map
      T.piece.complex.space := hbij.invOn_invFunOn.1
  have hright : RightInvOn (Function.invFunOn T.piece.map T.piece.complex.space) T.piece.map P :=
    hbij.invOn_invFunOn.2
  have hPcompact : IsCompact P := hP.isCompact
  have hPcl : IsClosed P := hPcompact.isClosed
  have hfrP : frontier P ⊆ P := by
    rw [hPcl.frontier_eq]
    exact sdiff_subset
  have hmapK : MapsTo T.piece.map T.piece.complex.space K := hbij.mapsTo.mono_right hPK
  obtain ⟨U, hUopen, hU⟩ := continuousOn_iff'.mp T.piece.continuousOn O hO
  set A' := T.piece.complex.space ∩ T.piece.map ⁻¹' A with hA'def
  set C' := T.piece.complex.space ∩ T.piece.map ⁻¹' C with hC'def
  have hA'c : IsCompact A' :=
    IsCompact.of_isClosed_subset (isPolyhedron_space T.piece.complex).isCompact
      (T.piece.continuousOn.preimage_isClosed_of_isClosed
        (isPolyhedron_space T.piece.complex).isClosed hA.isClosed) inter_subset_left
  have hC'c : IsCompact C' :=
    IsCompact.of_isClosed_subset (isPolyhedron_space T.piece.complex).isCompact
      (T.piece.continuousOn.preimage_isClosed_of_isClosed
        (isPolyhedron_space T.piece.complex).isClosed hC.isClosed) inter_subset_left
  have hA'B : A' ⊆ (@boundaryComplex _ _ _ (Classical.decEq _) 3 T.piece.complex).space := by
    intro z hz
    by_contra hmem
    have hint : T.piece.map z ∈ interior P :=
      (T.piece.mem_interior_iff_not_mem_boundaryComplex_space hT hz.1).mpr hmem
    exact (hAK hz.2).2 (interior_mono hPK hint)
  have hC'B : ∀ z ∈ C',
      z ∉ (@boundaryComplex _ _ _ (Classical.decEq _) 3 T.piece.complex).space := fun z hz =>
    (T.piece.mem_interior_iff_not_mem_boundaryComplex_space hT hz.1).mp (hCint hz.2)
  have hA'U : A' ⊆ U := by
    intro z hz
    have hmem : z ∈ T.piece.map ⁻¹' O ∩ T.piece.complex.space := ⟨hAO hz.2, hz.1⟩
    rw [hU] at hmem
    exact hmem.1
  obtain ⟨ε, hε, hεle⟩ :=
    exists_pos_forall_le_of_continuousOn hPcompact (hδ.mono hPK) fun x hx => hδpos x (hPK hx)
  obtain ⟨f, f', S, hSc, hSK, hSU, hfpl, hfinj, hfmap, hfBfix, hfA, hfC, hfS, hf'pl, hf'map,
      hf'C, hf'S, hfinv, hfdist⟩ :=
    IsCombinatorialManifoldWithBoundary.exists_piecewiseAffineOn_stage_inward_dist_lt
      T.piece.complex hT hA'c hA'B hC'c inter_subset_left hC'B hUopen hA'U
      (hh.comp T.piece.continuousOn hmapK) hε
  have hSPc : IsCompact (T.piece.map '' S) :=
    hSc.image_of_continuousOn (T.piece.continuousOn.mono hSK)
  have hSPO : T.piece.map '' S ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    have hmem : z ∈ U ∩ T.piece.complex.space := ⟨hSU hz, hSK hz⟩
    rw [← hU] at hmem
    exact hmem.1
  set p : M₁ → M₁ :=
    P.piecewise (fun x => T.piece.map (f (Function.invFunOn T.piece.map
      T.piece.complex.space x))) id with hpdef
  set q : M₁ → M₁ :=
    P.piecewise (fun x => T.piece.map (f' (Function.invFunOn T.piece.map
      T.piece.complex.space x))) id with hqdef
  have hpP : ∀ x ∈ P,
      p x = T.piece.map (f (Function.invFunOn T.piece.map T.piece.complex.space x)) :=
    fun x hx => P.piecewise_eqOn _ _ hx
  have hqP : ∀ x ∈ P,
      q x = T.piece.map (f' (Function.invFunOn T.piece.map T.piece.complex.space x)) :=
    fun x hx => P.piecewise_eqOn _ _ hx
  have hpout : ∀ x ∉ P, p x = x := fun x hx => Set.piecewise_eq_of_notMem _ _ _ hx
  have hqout : ∀ x ∉ P, q x = x := fun x hx => Set.piecewise_eq_of_notMem _ _ _ hx
  have hplP : IsPLOn 3 3 p P := by
    intro x hx
    exact piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_mem
      (T.isPLOn_transport hfpl hfmap x hx) (fun y hy => hpP y hy) hx
  have hqlP : IsPLOn 3 3 q P := by
    intro x hx
    exact piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_mem
      (T.isPLOn_transport hf'pl hf'map x hx) (fun y hy => hqP y hy) hx
  have hpid : EqOn p id (K \ T.piece.map '' S) := by
    intro x hx
    by_cases hxP : x ∈ P
    · rw [hpP x hxP]
      have hfix : f (Function.invFunOn T.piece.map T.piece.complex.space x) =
          Function.invFunOn T.piece.map T.piece.complex.space x :=
        hfS ⟨hinvmap hxP, fun hmem => hx.2 ⟨_, hmem, hright hxP⟩⟩
      rw [hfix]
      exact hright hxP
    · exact hpout x hxP
  have hqid : EqOn q id (K \ T.piece.map '' S) := by
    intro x hx
    by_cases hxP : x ∈ P
    · rw [hqP x hxP]
      have hfix : f' (Function.invFunOn T.piece.map T.piece.complex.space x) =
          Function.invFunOn T.piece.map T.piece.complex.space x :=
        hf'S ⟨hinvmap hxP, fun hmem => hx.2 ⟨_, hmem, hright hxP⟩⟩
      rw [hfix]
      exact hright hxP
    · exact hqout x hxP
  refine ⟨p, q, isPLOn_of_isPLOn_local_of_eqOn_id hK hO hOP hSPc.isClosed hSPO hplP hpid, ?_,
    ?_, ?_, ?_, ?_, isPLOn_of_isPLOn_local_of_eqOn_id hK hO hOP hSPc.isClosed hSPO hqlP hqid,
    ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    by_cases hxP : x ∈ P <;> by_cases hyP : y ∈ P
    · rw [hpP x hxP, hpP y hyP] at hxy
      have h1 := hbij.injOn (hfmap (hinvmap hxP)) (hfmap (hinvmap hyP)) hxy
      have h2 := hfinj (hinvmap hxP) (hinvmap hyP) h1
      rw [← hright hxP, ← hright hyP, h2]
    · exfalso
      rw [hpP x hxP, hpout y hyP] at hxy
      exact hyP (by rw [← hxy]; exact hbij.mapsTo (hfmap (hinvmap hxP)))
    · exfalso
      rw [hpP y hyP, hpout x hxP] at hxy
      exact hxP (by rw [hxy]; exact hbij.mapsTo (hfmap (hinvmap hyP)))
    · rwa [hpout x hxP, hpout y hyP] at hxy
  · intro x hx
    by_cases hxP : x ∈ P
    · rw [hpP x hxP]
      exact hPK (hbij.mapsTo (hfmap (hinvmap hxP)))
    · rw [hpout x hxP]
      exact hx
  · intro x hx
    by_cases hxP : x ∈ P
    · by_cases hmem : f (Function.invFunOn T.piece.map T.piece.complex.space x) ∈
          (@boundaryComplex _ _ _ (Classical.decEq _) 3 T.piece.complex).space
      · refine Or.inr ?_
        rw [hpP x hxP, hfBfix _ (hinvmap hxP) hmem]
        exact hright hxP
      · refine Or.inl ?_
        rw [hpP x hxP]
        exact interior_mono hPK
          ((T.piece.mem_interior_iff_not_mem_boundaryComplex_space hT
            (hfmap (hinvmap hxP))).mpr hmem)
    · exact Or.inr (hpout x hxP)
  · intro x hx
    have hxP : x ∈ P := hfrP (hAfr hx)
    have hxA' : Function.invFunOn T.piece.map T.piece.complex.space x ∈ A' :=
      ⟨hinvmap hxP, by rw [mem_preimage, hright hxP]; exact hx⟩
    rw [hpP x hxP]
    exact interior_mono hPK
      ((T.piece.mem_interior_iff_not_mem_boundaryComplex_space hT
        (hfmap (hinvmap hxP))).mpr (hfA _ hxA'))
  · intro x hx
    have hxP : x ∈ P := interior_subset (hCint hx)
    have hxC' : Function.invFunOn T.piece.map T.piece.complex.space x ∈ C' :=
      ⟨hinvmap hxP, by rw [mem_preimage, hright hxP]; exact hx⟩
    rw [hpP x hxP]
    have hfix : f (Function.invFunOn T.piece.map T.piece.complex.space x) =
        Function.invFunOn T.piece.map T.piece.complex.space x := hfC hxC'
    rw [hfix]
    exact hright hxP
  · intro x hx
    by_cases hxP : x ∈ P
    · rw [hqP x hxP]
      exact hPK (hbij.mapsTo (hf'map (hinvmap hxP)))
    · rw [hqout x hxP]
      exact hx
  · intro x hx
    have hxP : x ∈ P := interior_subset (hCint hx)
    have hxC' : Function.invFunOn T.piece.map T.piece.complex.space x ∈ C' :=
      ⟨hinvmap hxP, by rw [mem_preimage, hright hxP]; exact hx⟩
    rw [hqP x hxP]
    have hfix : f' (Function.invFunOn T.piece.map T.piece.complex.space x) =
        Function.invFunOn T.piece.map T.piece.complex.space x := hf'C hxC'
    rw [hfix]
    exact hright hxP
  · intro x hx
    by_cases hxP : x ∈ P
    · have hfx : T.piece.map (f (Function.invFunOn T.piece.map T.piece.complex.space x)) ∈ P :=
        hbij.mapsTo (hfmap (hinvmap hxP))
      rw [hpP x hxP, hqP _ hfx, hleft (hfmap (hinvmap hxP)), hfinv (hinvmap hxP)]
      exact hright hxP
    · rw [hpout x hxP, hqout x hxP]
  · intro x hx
    by_cases hxP : x ∈ P
    · rw [hpP x hxP]
      have hd := hfdist _ (hinvmap hxP)
      simp only [Function.comp_apply] at hd
      rw [hright hxP] at hd
      exact hd.trans_le (hεle x hxP)
    · rw [hpout x hxP]
      simpa using hδpos x hx

end Manifold

end DifferentialGeometry.Topology.PiecewiseLinear
