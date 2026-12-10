module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.Terminal
public import DifferentialGeometry.Geometry.Metric.Distance.ProperEscape
public import DifferentialGeometry.Topology.Compactness.CompactSections

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Function Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {D : OneStepIncoming.{u}}

theorem halfNeckCylinder_eq_prod :
    (Set.univ ×ˢ Set.Ici (0 : ℝ) : Set DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder) = {x : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder | 0 ≤ x.2} := by
  ext x
  simp

theorem TerminalCorePresentation.continuousOn_horn {ε Λ : ℝ}
    (P : TerminalCorePresentation D ε Λ)
    (c : ConnectedComponents ↥D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    ContinuousOn (fun x : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder => P.horn c e x) {x : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder | 0 ≤ x.2} := by
  have h := (P.horn_smooth c e).continuousOn
  rwa [halfNeckCylinder_eq_prod] at h

theorem TerminalCorePresentation.continuousOn_horn_scalar {ε Λ : ℝ}
    (P : TerminalCorePresentation D ε Λ)
    (c : ConnectedComponents ↥D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    ContinuousOn (fun x : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder => metricScalarAt D.terminal.metric (P.horn c e x))
      {x : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder | 0 ≤ x.2} :=
  (metricScalar_smooth D.terminal.metric).continuous.comp_continuousOn
    (P.continuousOn_horn c e)

theorem isCompact_neckCylinder_slab (U : ℝ) :
    IsCompact {x : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder | 0 ≤ x.2 ∧ x.2 ≤ U} := by
  have h : IsCompact ((Set.univ : Set (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)) ×ˢ Set.Icc (0 : ℝ) U) :=
    isCompact_univ.prod isCompact_Icc
  have hset : ((Set.univ : Set (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)) ×ˢ Set.Icc (0 : ℝ) U) =
      {x : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder | 0 ≤ x.2 ∧ x.2 ≤ U} := by
    ext x
    simp
  rwa [hset] at h

theorem tendsto_axial_of_tendsto_scalar_atTop {ε Λ : ℝ}
    (P : TerminalCorePresentation D ε Λ)
    (c : ConnectedComponents ↥D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (f : ℕ → DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder) (hf : ∀ n, 0 ≤ (f n).2)
    (hR : Tendsto (fun n => metricScalarAt D.terminal.metric (P.horn c e (f n))) atTop atTop) :
    Tendsto (fun n => (f n).2) atTop atTop := by
  let g : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ℝ → ℝ := fun p =>
    if hp : 0 ≤ p.2 then metricScalarAt D.terminal.metric (P.horn c e p) else 0
  have hg : ContinuousOn g (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
    rw [halfNeckCylinder_eq_prod]
    refine (P.continuousOn_horn_scalar c e).congr ?_
    intro p hp
    simp only [g]
    exact dite_eq_left hp
  have hcomp : Tendsto (fun n => g ((f n).1, (f n).2)) atTop atTop := by
    refine hR.congr' ?_
    filter_upwards with n
    simp [g, hf n]
  exact DifferentialGeometry.Topology.tendsto_snd_atTop_of_tendsto_comp_atTop
    (X := DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (g := g) hg (x := fun n => (f n).1) (t := fun n => (f n).2) hf hcomp

theorem TerminalCorePresentation.tendsto_axial_of_tendsto_scalar_atTop {ε Λ : ℝ}
    (P : TerminalCorePresentation D ε Λ)
    (c : ConnectedComponents ↥D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (p : ℕ → HalfNeckCylinder)
    (hR : Tendsto (fun n : ℕ => metricScalarAt D.terminal.metric (P.horn c e (p n).1)) atTop atTop) :
    Tendsto (fun n : ℕ => (p n).1.2) atTop atTop :=
  DifferentialGeometry.RicciFlow.Surgery.Contract.tendsto_axial_of_tendsto_scalar_atTop
    P c e (fun n : ℕ => (p n).1) (fun n : ℕ => (p n).2) hR

theorem TerminalCorePresentation.exists_horn_scalar_gt {ε Λ : ℝ}
    (P : TerminalCorePresentation D ε Λ)
    (c : ConnectedComponents ↥D.slab.terminalRegularOpen) (e : P.hornIndex c) (B : ℝ) :
    ∃ p : HalfNeckCylinder, B < metricScalarAt D.terminal.metric (P.horn c e p.1) := by
  obtain ⟨uL, hu⟩ := P.horn_scalar_diverges c e B
  refine ⟨⟨(DifferentialGeometry.Topology.sphereTwoNorth, max uL 0 + 1), ?_⟩, ?_⟩
  · exact le_trans (le_max_right uL 0) (le_add_of_nonneg_right zero_le_one)
  · exact hu _ _ (le_trans (le_max_left uL 0) (le_add_of_nonneg_right zero_le_one))

theorem not_tendsto_scalar_atTop_of_axial_bounded {ε Λ : ℝ}
    (P : TerminalCorePresentation D ε Λ)
    (c : ConnectedComponents ↥D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (f : ℕ → DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder) (hf_nonneg : ∀ n, 0 ≤ (f n).2) (U : ℝ)
    (hf_le : ∀ n, (f n).2 ≤ U) :
    ¬ Tendsto (fun n => metricScalarAt D.terminal.metric (P.horn c e (f n))) atTop atTop := by
  intro hR
  let g : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ℝ → ℝ := fun p =>
    if hp : 0 ≤ p.2 then metricScalarAt D.terminal.metric (P.horn c e p) else 0
  have hg : ContinuousOn g (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
    rw [halfNeckCylinder_eq_prod]
    refine (P.continuousOn_horn_scalar c e).congr ?_
    intro p hp
    simp only [g]
    exact dite_eq_left hp
  have htrend : Tendsto (fun n => (f n).2) atTop atTop := by
    refine DifferentialGeometry.Topology.tendsto_snd_atTop_of_tendsto_comp_atTop
      (X := DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (g := g) hg (x := fun n => (f n).1) (t := fun n => (f n).2)
      hf_nonneg ?_
    refine hR.congr' ?_
    filter_upwards with n
    simp [g, hf_nonneg n]
  obtain ⟨n, hn⟩ := tendsto_atTop_atTop.mp htrend (U + 1)
  linarith [hn n le_rfl, hf_le n]

theorem TerminalCorePresentation.not_bddAbove_horn_scalar {ε Λ : ℝ}
    (P : TerminalCorePresentation D ε Λ)
    (c : ConnectedComponents ↥D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    ¬ BddAbove (Set.range fun p : HalfNeckCylinder =>
      metricScalarAt D.terminal.metric (P.horn c e p.1)) := by
  intro h
  obtain ⟨B, hB⟩ := h
  obtain ⟨p, hp⟩ := P.exists_horn_scalar_gt c e B
  exact absurd (hB ⟨p, rfl⟩) (not_le.mpr hp)

end DifferentialGeometry.RicciFlow.Surgery.Contract

set_option autoImplicit false
noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Contract.TerminalCorePresentation
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {D : OneStepIncoming.{u}} {eps Lambda : ℝ} (P : TerminalCorePresentation D eps Lambda)

theorem exists_horn_point_outside_compact
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (K : Set D.slab.terminalRegularOpen) (hK : IsCompact K) (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (T : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ T < t ∧ P.horn c e (y, t) ∉ K := by
  have hpre : IsCompact ((fun p : HalfNeckCylinder => P.horn c e p.val) ⁻¹' K) :=
    (P.horn_proper c e).isCompact_preimage hK
  obtain ⟨B, hB⟩ := hpre.bddAbove_image continuous_subtype_val.snd.continuousOn
  let t := max (max B T) 0 + 1
  have ht : 0 ≤ t := by dsimp only [t]; linarith [le_max_right (max B T) 0]
  have hBt : B < t := by
    dsimp only [t]
    linarith [le_max_left B T, le_max_left (max B T) 0]
  have hTt : T < t := by
    dsimp only [t]
    linarith [le_max_right B T, le_max_left (max B T) 0]
  refine ⟨t, ht, hTt, ?_⟩
  intro hmem
  exact hBt.not_ge (hB ⟨⟨(y, t), ht⟩, hmem, rfl⟩)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_horn_point_distance_gt_of_isCompact_closedBall
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) {s : ℝ} (hs : 0 ≤ s) (R T : ℝ)
    (hcompact : IsCompact (riemannianClosedBallOf D.terminal.metric (P.horn c e (y, s)) R)) :
    ∃ t : ℝ, 0 ≤ t ∧ T < t ∧
      ENNReal.ofReal R < riemannianEDistOf D.terminal.metric
        (P.horn c e (y, s)) (P.horn c e (y, t)) ∧
      riemannianEDistOf D.terminal.metric (P.horn c e (y, s)) (P.horn c e (y, t)) ≠ ⊤ := by
  let : RiemannianBundle (fun x : D.slab.terminalRegularOpen => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :=
    ⟨D.terminal.metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace
      (fun x : D.slab.terminalRegularOpen => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :=
    ⟨D.terminal.metric.inner, D.terminal.metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace D.slab.terminalRegularOpen :=
    PseudoEMetricSpace.ofRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel D.slab.terminalRegularOpen
  let C : Set HalfNeckCylinder := {p | (p : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder).1 = y}
  have hC : IsClosed C := by
    exact isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  let eC : ℝ≥0 ≃ₜ C :=
  { toFun := fun u => ⟨⟨(y, (u : ℝ)), u.2⟩, rfl⟩
    invFun := fun p => ⟨p.1.1.2, p.1.2⟩
    left_inv := by
      intro u
      rfl
    right_inv := by
      intro p
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · exact p.2.symm
      · rfl
    continuous_toFun := by
      exact Continuous.subtype_mk
        (Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) (fun u => u.2))
        (fun _ => rfl)
    continuous_invFun := by
      exact Continuous.subtype_mk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
        (fun p => p.1.2)
  }
  have hproper : IsProperMap fun u : ℝ≥0 => P.horn c e (y, (u : ℝ)) := by
    have hres : IsProperMap fun p : C => P.horn c e (p : HalfNeckCylinder).1 :=
      (P.horn_proper c e).restrict hC
    exact hres.comp eC.isProperMap
  have hball : IsCompact (Metric.closedEBall (P.horn c e (y, s)) (ENNReal.ofReal R)) := by
    convert hcompact using 1
    ext z
    rw [Metric.mem_closedEBall']
    rfl
  obtain ⟨t, htT, hgt, hfin⟩ :=
    DifferentialGeometry.exists_edist_gt_of_isProperMap hproper ⟨s, hs⟩ hball (T + 1)
  refine ⟨(t : ℝ), t.2, ?_, hgt, hfin⟩
  linarith

end DifferentialGeometry.RicciFlow.Surgery.Contract.TerminalCorePresentation
