module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import DifferentialGeometry.Topology.Morse.RegularLevel.VectorField
public import DifferentialGeometry.Topology.VectorField.OpenPatch
public import DifferentialGeometry.Topology.VectorField.OpenRestriction

@[expose] public section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DifferentialGeometry.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [SigmaCompactSpace M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]

theorem exists_contMDiffOn_vectorField_mfderiv_eq_neg_one
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {U : Set M} (hU : IsOpen U)
    (hdf : ∀ x ∈ U, mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ W : (x : M) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle I M)) U ∧
      ∀ x ∈ U, (NormedSpace.fromTangentSpace (f x)) (mfderiv I 𝓘(ℝ, ℝ) f x (W x)) = -1 := by
  classical
  let Uo : TopologicalSpace.Opens M := ⟨U, hU⟩
  let t : ∀ x : Uo, Set (TangentSpace I x) := fun x =>
    {v | (NormedSpace.fromTangentSpace (f x.val))
      (mfderiv I 𝓘(ℝ, ℝ) f x.val v) = -1}
  have ht_conv : ∀ x : Uo, Convex ℝ (t x) := by
    intro x v hv w hw a b ha hb hab
    let v' : TangentSpace I x.val := v
    let w' : TangentSpace I x.val := w
    let L : TangentSpace I x.val →L[ℝ] ℝ :=
      (NormedSpace.fromTangentSpace (f x.val)).toContinuousLinearMap.comp
        (mfderiv I 𝓘(ℝ, ℝ) f x.val)
    have hv' : L v' = -1 := hv
    have hw' : L w' = -1 := hw
    change L (a • v' + b • w') = -1
    rw [map_add, map_smul, map_smul, hv', hw']
    have hab' : a * (-1 : ℝ) + b * (-1) = -1 := by
      nlinarith
    simpa [smul_eq_mul] using hab'
  have hloc : ∀ x : Uo, ∃ Ux ∈ 𝓝 x, ∃ s_loc : (y : Uo) → TangentSpace I y,
      ContMDiffOn I I.tangent ∞
        (fun y : Uo => (⟨y, s_loc y⟩ : TangentBundle I Uo)) Ux ∧
      ∀ y ∈ Ux, s_loc y ∈ t y := by
    intro x
    have hxU : x.val ∈ U := x.property
    have hcrit : ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x.val := by
      change mfderiv I 𝓘(ℝ, ℝ) f x.val ≠ 0
      exact hdf x.val hxU
    obtain ⟨N, hxN, hNopen, W, hWdf, hWsec⟩ :=
      DifferentialGeometry.Topology.Morse.exists_open_unitSpeedVectorField_at_noncritical I f hf hcrit
    obtain ⟨φ, hφsupp⟩ :=
      (SmoothBumpFunction.nhds_basis_support (I := I) (c := x.val)
        (hNopen.mem_nhds hxN)).ex_mem
    have hWsec' : ContMDiffOn I I.tangent ∞
        (fun y : M => (⟨y, W y⟩ : TangentBundle I M)) N := by
      simpa only [ModelWithCorners.tangent] using hWsec
    let sM : (y : M) → TangentSpace I y := fun y => (φ y : ℝ) • W y
    have hsM : ContMDiff I I.tangent ∞
        (fun y : M => (⟨y, sM y⟩ : TangentBundle I M)) := by
      exact ContMDiffOn.smul_section_of_tsupport (u := N) (s := W)
        (ψ := (φ : M → ℝ)) φ.contMDiff.contMDiffOn hNopen hφsupp hWsec'
    let s_loc : (y : Uo) → TangentSpace I y := fun y => sM y.val
    have hs_loc : ContMDiff I I.tangent ∞
        (fun y : Uo => (⟨y, s_loc y⟩ : TangentBundle I Uo)) := by
      exact DifferentialGeometry.VectorField.contMDiff_restrict Uo hsM.contMDiffOn
    obtain ⟨O, hOeq, hOopen, hxO⟩ := eventually_nhds_iff.1 φ.eventuallyEq_one
    let Ux : Set Uo := {y | y.val ∈ O}
    have hxUx : x ∈ Ux := hxO
    have hUxopen : IsOpen Ux := hOopen.preimage continuous_subtype_val
    refine ⟨Ux, hUxopen.mem_nhds hxUx, s_loc, hs_loc.contMDiffOn, ?_⟩
    intro y hy
    have hyO : y.val ∈ O := hy
    have hyN : y.val ∈ N := by
      apply hφsupp
      apply subset_closure
      simp [hOeq y.val hyO]
    change (NormedSpace.fromTangentSpace (f y.val))
      (mfderiv I 𝓘(ℝ, ℝ) f y.val (s_loc y)) = -1
    change (NormedSpace.fromTangentSpace (f y.val))
      (mfderiv I 𝓘(ℝ, ℝ) f y.val (sM y.val)) = -1
    simp only [sM, hOeq y.val hyO, Pi.one_apply, one_smul]
    exact hWdf y.val hyN
  have hSecondE : SecondCountableTopology E := inferInstance
  have hSecondH : SecondCountableTopology H :=
    @Topology.IsEmbedding.secondCountableTopology H E inferInstance
      (fun x => I.toHomeomorph x) inferInstance hSecondE I.toHomeomorph.isEmbedding
  have hSecondM : SecondCountableTopology M :=
    @ChartedSpace.secondCountable_of_sigmaCompact H M inferInstance inferInstance
      inferInstance hSecondH inferInstance
  have hLocH : LocallyCompactSpace H := I.locallyCompactSpace
  have hLocM : LocallyCompactSpace M :=
    @ChartedSpace.locallyCompactSpace H M inferInstance inferInstance inferInstance hLocH
  have hLocU : LocallyCompactSpace Uo :=
    @IsOpen.locallyCompactSpace M inferInstance hLocM Uo Uo.isOpen
  have hSecondU : SecondCountableTopology Uo :=
    @Topology.IsEmbedding.secondCountableTopology Uo M inferInstance
      (fun x => (x : M)) inferInstance hSecondM Topology.IsEmbedding.subtypeVal
  have hSigmaU : SigmaCompactSpace Uo :=
    @sigmaCompactSpace_of_locallyCompact_secondCountable Uo inferInstance hLocU hSecondU
  obtain ⟨s, hs⟩ :=
    @exists_contMDiffSection_forall_mem_convex_of_local E _ _ H _ I Uo _ _ _ _
      hSigmaU _ (⊤ : ℕ∞) E _ _ (TangentSpace I) _ _ _ _ _ _ t ht_conv hloc
  let W : (x : M) → TangentSpace I x :=
    DifferentialGeometry.VectorField.patchOnOpen Uo 0 (fun y => s y)
  have hWsec : ContMDiffOn I I.tangent ∞
      (fun x : M => (⟨x, W x⟩ : TangentBundle I M)) U := by
    have hsec : ContMDiff I I.tangent ∞
        (fun y : Uo => (⟨y, W y.val⟩ : TangentBundle I Uo)) := by
      refine s.contMDiff.congr ?_
      intro y
      exact congrArg (fun v => (⟨y, v⟩ : TangentBundle I Uo))
        (DifferentialGeometry.VectorField.patchOnOpen_of_mem Uo 0 (fun y => s y) y.property)
    exact (DifferentialGeometry.VectorField.contMDiff_tangentSection_restrict_opens_iff Uo W).mp hsec
  refine ⟨W, hWsec, ?_⟩
  intro x hx
  have hxU : x ∈ Uo := hx
  have hWx : W x = s ⟨x, hxU⟩ :=
    DifferentialGeometry.VectorField.patchOnOpen_of_mem Uo 0 (fun y => s y) hxU
  rw [hWx]
  exact hs ⟨x, hxU⟩

end DifferentialGeometry.Topology
