/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.LemmaTwoOrientable
public import DifferentialGeometry.Topology.PiecewiseLinear.TameNestedCells

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem NormalSystem.isOrientableManifold_of_isSubdivision
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : NormalSystem E) {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hsubdiv : IsSubdivision S.ambientComplex K) (hor : IsOrientable 3 K) :
    S.IsOrientableManifold := by
  let _ : Finite S.ambientComplex.faces := S.finite_ambient.to_subtype
  let _ : Finite S.manifoldComplex.faces := S.manifoldComplex_faces_finite.to_subtype
  have hamb : IsCombinatorialManifoldWithBoundary 3 S.ambientComplex :=
    hK.of_isSubdivision hsubdiv
  exact IsOrientable.of_space_subset (derivedNeighborhood S.ambientComplex S.imageComplex)
    S.manifoldComplex S.manifold_space.subset (hamb.derivedNeighborhood S.imageComplex)
    S.isManifold (IsOrientable.derivedNeighborhood hamb (hor.subdivision hK hsubdiv))

def OrientableCoverReductionStatement : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : NormalSystem E),
    S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space →
    S.basepoint = S.boundaryLoop 0 →
    S.IsOrientableManifold →
    ¬IsPLSphere 2 S.boundaryComponent →
    ∃ (N : ℕ) (T : NormalSystem (EuclideanSpace ℝ (Fin N)))
      (R : NormalSystem.DoubleCoverReduction S T),
      T.basepoint = T.boundaryLoop 0 ∧
      T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
        frontier T.sourceComplex.space ∧
      T.IsOrientableManifold ∧
      ∀ x ∈ T.boundaryNeighborhood.space,
        S.boundaryNeighborhood.space ∈ 𝓝[S.boundaryComplex.space] (R.projection x)

theorem exists_embeddedDisk_of_stallings_induction_orientable_buffered
    (coverStep : OrientableCoverReductionStatement)
    (lemmaTwo :
      ∀ {M M' : ℕ} {S : NormalSystem (EuclideanSpace ℝ (Fin M))}
        {T : NormalSystem (EuclideanSpace ℝ (Fin M'))}
        (R : NormalSystem.DoubleCoverReduction S T),
        S.IsOrientableManifold →
        T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
          frontier T.sourceComplex.space →
        T.basepoint = T.boundaryLoop 0 →
        (∀ x ∈ T.boundaryNeighborhood.space,
          S.boundaryNeighborhood.space ∈ 𝓝[S.boundaryComplex.space] (R.projection x)) →
        Nonempty (NormalSystem.EmbeddedDisk T) → Nonempty (NormalSystem.EmbeddedDisk S))
    {N : ℕ} (S : NormalSystem (EuclideanSpace ℝ (Fin N)))
    (hor : S.IsOrientableManifold)
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space) :
    Nonempty (NormalSystem.EmbeddedDisk S) := by
  classical
  let State := Σ M : ℕ, NormalSystem (EuclideanSpace ℝ (Fin M))
  let measure : State → ℕ := fun p =>
    if IsPLSphere 2 p.2.boundaryComponent then 0 else p.2.complexity
  let good : State → Prop := fun p =>
    p.2.IsOrientableManifold ∧
    p.2.sourceComplex.space ∩ p.2.singularMap ⁻¹' p.2.boundaryComplex.space =
      frontier p.2.sourceComplex.space ∧
    p.2.basepoint = p.2.boundaryLoop 0
  let bad : State → Prop := fun p => ¬ Nonempty (NormalSystem.EmbeddedDisk p.2)
  have descent : ∀ p : State, measure p ≠ 0 → good p ∧ bad p →
      ∃ q, measure q < measure p ∧ good q ∧ bad q := by
    rintro ⟨M, R⟩ hne ⟨⟨horR, hproperR, hbaseR⟩, hbadR⟩
    have hnotsphere : ¬ IsPLSphere 2 R.boundaryComponent := by
      intro hsphere
      exact hne (by simp [measure, hsphere])
    obtain ⟨M', T, reduction, hbaseT, hproperT, horT, hbufferT⟩ :=
      coverStep R hproperR hbaseR horR hnotsphere
    refine ⟨⟨M', T⟩, ?_, ⟨⟨horT, hproperT, hbaseT⟩, ?_⟩⟩
    · have hlt : T.complexity < R.complexity := reduction.complexity_lt
      have hR : measure ⟨M, R⟩ = R.complexity := by simp [measure, hnotsphere]
      have hT : measure ⟨M', T⟩ ≤ T.complexity := by
        by_cases hsphereT : IsPLSphere 2 T.boundaryComponent
        · simp [measure, hsphereT]
        · simp [measure, hsphereT]
      omega
    · intro hdiskT
      exact hbadR (lemmaTwo reduction horR hproperT hbaseT hbufferT hdiskT)
  by_contra hnotS
  have hnotAt : ¬ Nonempty (NormalSystem.EmbeddedDisk S.atBoundaryLoop) := by
    intro h
    exact hnotS (NormalSystem.nonempty_embeddedDisk_of_atBoundaryLoop h)
  obtain ⟨⟨_, T⟩, hzero, _, hbad⟩ :=
    Combinatorics.exists_measure_eq_zero_of_step measure (fun p => good p ∧ bad p) descent
      ⟨N, S.atBoundaryLoop⟩ ⟨⟨hor, hproper, rfl⟩, hnotAt⟩
  by_cases hsphere : IsPLSphere 2 T.boundaryComponent
  · exact hbad (T.nonempty_embeddedDisk_of_isPLSphere_boundaryComponent hsphere)
  · have hcomplexity : T.complexity = 0 := by
      simpa [measure, hsphere] using hzero
    exact hbad (T.exists_embeddedDisk_of_isNonsingular
      (T.complexity_eq_zero_iff_isNonsingular.mp hcomplexity))

theorem exists_embeddedDisk_of_stallings_induction_general_orientable_buffered
    (coverStep : OrientableCoverReductionStatement)
    (lemmaTwo : LemmaTwoBufferedOrientableStatement)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : NormalSystem E) (hor : S.IsOrientableManifold)
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space) :
    Nonempty (NormalSystem.EmbeddedDisk S) := by
  classical
  let State := Σ M : ℕ, NormalSystem (EuclideanSpace ℝ (Fin M))
  let measure : State → ℕ := fun p =>
    if IsPLSphere 2 p.2.boundaryComponent then 0 else p.2.complexity
  let good : State → Prop := fun p =>
    p.2.IsOrientableManifold ∧
    p.2.sourceComplex.space ∩ p.2.singularMap ⁻¹' p.2.boundaryComplex.space =
      frontier p.2.sourceComplex.space ∧
    p.2.basepoint = p.2.boundaryLoop 0
  let bad : State → Prop := fun p => ¬ Nonempty (NormalSystem.EmbeddedDisk p.2)
  have descent : ∀ p : State, measure p ≠ 0 → good p ∧ bad p →
      ∃ q, measure q < measure p ∧ good q ∧ bad q := by
    rintro ⟨M, R⟩ hne ⟨⟨horR, hproperR, hbaseR⟩, hbadR⟩
    have hnotsphere : ¬ IsPLSphere 2 R.boundaryComponent := by
      intro hsphere
      exact hne (by simp [measure, hsphere])
    obtain ⟨M', T, reduction, hbaseT, hproperT, horT, hbufferT⟩ :=
      coverStep R hproperR hbaseR horR hnotsphere
    refine ⟨⟨M', T⟩, ?_, ⟨⟨horT, hproperT, hbaseT⟩, ?_⟩⟩
    · have hlt : T.complexity < R.complexity := reduction.complexity_lt
      have hR : measure ⟨M, R⟩ = R.complexity := by simp [measure, hnotsphere]
      have hT : measure ⟨M', T⟩ ≤ T.complexity := by
        by_cases hsphereT : IsPLSphere 2 T.boundaryComponent
        · simp [measure, hsphereT]
        · simp [measure, hsphereT]
      omega
    · intro hdiskT
      exact hbadR (lemmaTwo reduction horR hproperT hbaseT hbufferT hdiskT)
  by_cases hsphere : IsPLSphere 2 S.atBoundaryLoop.boundaryComponent
  · exact NormalSystem.nonempty_embeddedDisk_of_atBoundaryLoop
      (S.atBoundaryLoop.nonempty_embeddedDisk_of_isPLSphere_boundaryComponent hsphere)
  · obtain ⟨M, T, reduction, hbaseT, hproperT, horT, hbufferT⟩ :=
      coverStep S.atBoundaryLoop hproper rfl hor hsphere
    have hdiskT : Nonempty (NormalSystem.EmbeddedDisk T) := by
      by_contra hbadT
      obtain ⟨⟨_, T'⟩, hzero, _, hbad⟩ :=
        Combinatorics.exists_measure_eq_zero_of_step measure (fun p => good p ∧ bad p) descent
          ⟨M, T⟩ ⟨⟨horT, hproperT, hbaseT⟩, hbadT⟩
      by_cases hsphereT : IsPLSphere 2 T'.boundaryComponent
      · exact hbad (T'.nonempty_embeddedDisk_of_isPLSphere_boundaryComponent hsphereT)
      · have hcomplexity : T'.complexity = 0 := by
          simpa [measure, hsphereT] using hzero
        exact hbad (T'.exists_embeddedDisk_of_isNonsingular
          (T'.complexity_eq_zero_iff_isNonsingular.mp hcomplexity))
    exact NormalSystem.nonempty_embeddedDisk_of_atBoundaryLoop
      (lemmaTwo reduction hor hproperT hbaseT hbufferT hdiskT)

open Classical in
theorem orientable_loop_theorem_of_normal_system_disk_orientable
    (hdisk : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (S : NormalSystem E), S.IsOrientableManifold →
      S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
        frontier S.sourceComplex.space → Nonempty (NormalSystem.EmbeddedDisk S)) :
    OrientableLoopTheorem := by
  intro E _ _ _ K hKfin hK hor c hsub γ hnull hess
  let _ : Finite K.faces := hKfin
  have hVB : (connectedComponentComplex (boundaryComplex 3 K) c).space ⊆
      (boundaryComplex 3 K).space :=
    space_mono_of_faces_subset (restrict_faces_subset (boundaryComplex 3 K) _)
  have hVcomp : ∀ z ∈ (connectedComponentComplex (boundaryComplex 3 K) c).space,
      connectedComponentIn (boundaryComplex 3 K).space z =
        (connectedComponentComplex (boundaryComplex 3 K) c).space := fun z hz =>
    (connectedComponentComplex_space_eq_connectedComponentIn (boundaryComplex 3 K) c hz).symm
  obtain ⟨P, f, a, δ, hP, hf, hfmap, hfbd, hδ, hhom⟩ :=
    exists_isPiecewiseAffineOn_fill_of_nullhomotopic K (boundaryComplex 3 K)
      (boundaryComplex_faces_subset 3 K) hVB hsub hVcomp γ hnull
  have hδess : ¬ δ.Nullhomotopic := fun hd =>
    hess (show γ.Nullhomotopic from FreeLoop.nullhomotopic_of_homotopic hhom hd)
  obtain ⟨O, hO, hOV⟩ :=
    exists_isOpen_inter_eq_connectedComponentComplex_space (boundaryComplex 3 K) c
  have hnbhd : (connectedComponentComplex (boundaryComplex 3 K) c).space ∈
      𝓝ˢ[(boundaryComplex 3 K).space] (f '' frontier P) := by
    refine mem_nhdsSetWithin.mpr ⟨O, hO, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (hOV.symm.subset (hfbd hz)).1
    · exact hOV.subset
  obtain ⟨S, hsource, hsubdiv, -, -, -, hproperS, hSB, β, hbase, hβ, -, hNcomap⟩ :=
    exists_normalSystem_of_isPiecewiseAffineOn K hK hP hf hfmap (hfbd.mono_right hVB) hnbhd a δ hδ
      (⊥ : Subgroup (FundamentalGroup
        (connectedComponentComplex (boundaryComplex 3 K) c).space (δ 0)))
      (fun hmeet => hδess ((conjugacyClassMeets_bot_iff_nullhomotopic δ _).mp hmeet))
  have hSK : S.manifoldComplex.space ⊆ K.space := by
    rw [S.manifold_space]
    exact (derivedNeighborhood_space_subset S.ambientComplex S.imageComplex).trans
      hsubdiv.space_eq.subset
  have hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space := hproperS.trans (congrArg frontier hsource.symm)
  have horS : S.IsOrientableManifold := S.isOrientableManifold_of_isSubdivision hK hsubdiv hor
  exact exists_polyhedralDisk_of_embeddedDisk K hK (Classical.choice (hdisk S horS hproper)) hSK
    (fun z hz => (hSB hz).1) β hβ hbase hNcomap

theorem orientable_loop_theorem_of_lemma_two_buffered_orientable
    (coverStep : OrientableCoverReductionStatement)
    (lemmaTwo : LemmaTwoBufferedOrientableStatement) : OrientableLoopTheorem :=
  orientable_loop_theorem_of_normal_system_disk_orientable fun S hor hproper =>
    exists_embeddedDisk_of_stallings_induction_general_orientable_buffered coverStep lemmaTwo S
      hor hproper

theorem spherical_shell_contains_separating_pl_sphere_of_lemma_two_buffered_orientable
    (coverStep : OrientableCoverReductionStatement)
    (lemmaTwo : LemmaTwoBufferedOrientableStatement) : SphericalShellContainsSeparatingPLSphere :=
  spherical_shell_contains_separating_pl_sphere_of_orientable_loop_theorem (orientable_loop_theorem_of_lemma_two_buffered_orientable coverStep lemmaTwo)

theorem bicollared_nested_cells_contain_pl_ball_of_lemma_two_buffered_orientable
    (coverStep : OrientableCoverReductionStatement)
    (lemmaTwo : LemmaTwoBufferedOrientableStatement) : BicollaredNestedCellsContainPLBall :=
  bicollared_nested_cells_contain_pl_ball_of_spherical_shell (spherical_shell_contains_separating_pl_sphere_of_lemma_two_buffered_orientable coverStep lemmaTwo)

theorem spherical_shell_contains_separating_pl_sphere_of_general_position_and_descent
    (coverStep : OrientableCoverReductionStatement)
    (generalPosition : GeneralPositionInDoubleBufferedStatement)
    (descentStep : DescentStepOrientableStatement) : SphericalShellContainsSeparatingPLSphere :=
  spherical_shell_contains_separating_pl_sphere_of_lemma_two_buffered_orientable coverStep
    (lemmaTwoBufferedOrientableStatement_of_generalPosition_of_descentStepOrientable
      generalPosition descentStep)

end DifferentialGeometry.Topology.PiecewiseLinear
