module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import DifferentialGeometry.Geometry.Connection.OperatorField.Calculus.Covariant
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.UnitModel
public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Lowering
public import DifferentialGeometry.Analysis.Calculus.ParametricIntegral.ParametricIntegral
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.Basic
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CoefficientFields
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.ParametricSmoothness

@[expose] public section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators Interval

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

universe u

section ModelKernel

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

private theorem tube_bound {W : Type*} [NormedAddCommGroup W] (Φ : H × ℝ → W) (U : Set H)
    (hU : IsOpen U) (a b : ℝ) (S : Set ℝ) (hSI : Set.uIcc a b ⊆ S) (y₀ : H) (hy₀ : y₀ ∈ U)
    (hΦ : ContinuousOn Φ (U ×ˢ S)) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 y₀, ∀ t ∈ Ι a b, ‖Φ (y, t)‖ ≤ C := by
  obtain ⟨K, ⟨hKnhds, hKcomp⟩, hKU⟩ := (compact_basis_nhds y₀).mem_iff.1 (hU.mem_nhds hy₀)
  have hcompact : IsCompact (K ×ˢ Set.uIcc a b) := hKcomp.prod isCompact_uIcc
  have hsub : K ×ˢ Set.uIcc a b ⊆ U ×ˢ S := fun p hp => ⟨hKU hp.1, hSI hp.2⟩
  obtain ⟨C, hC⟩ := (hcompact.image_of_continuousOn (hΦ.mono hsub).norm).bddAbove
  exact ⟨C, by filter_upwards [hKnhds] with y hyK t ht
                  using hC ⟨(y,t), ⟨hyK, uIoc_subset_uIcc ht⟩, rfl⟩⟩

omit [NormedSpace ℝ H] [FiniteDimensional ℝ H] in
private theorem slice_continuousOn {F : Type u} [NormedAddCommGroup F]
    (G : H × ℝ → F) (U : Set H) (hU : IsOpen U) (S : Set ℝ) (hS : IsOpen S)
    (hGc : ContinuousOn G (U ×ˢ S)) (y' : H) (hy' : y' ∈ U) :
    ContinuousOn (fun t : ℝ => G (y', t)) S := by
  intro t ht
  refine (hGc.continuousAt ((hU.prod hS).mem_nhds ⟨hy', ht⟩)).comp_continuousWithinAt ?_
  exact (continuousWithinAt_const.prodMk continuousWithinAt_id)

omit [FiniteDimensional ℝ H] in
private theorem fderiv_fst_contDiffOn {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : H × ℝ → F) (U : Set H) (hU : IsOpen U) (S : Set ℝ) (hS : IsOpen S)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ S)) :
    ContDiffOn ℝ ∞ (fun p : H × ℝ => fderiv ℝ (fun z => G (z, p.2)) p.1) (U ×ˢ S) := by
  have hopen : IsOpen (U ×ˢ S) := hU.prod hS
  rw [hopen.contDiffOn_iff] at hG ⊢
  intro p hp
  apply ContDiffAt.fderiv (n := (∞ : WithTop ℕ∞)) (m := (∞ : WithTop ℕ∞))
  · exact (hG hp).comp _
      (by fun_prop : ContDiffAt ℝ ∞ (fun w : (H × ℝ) × H => (w.2, w.1.2)) (p, p.1))
  · fun_prop
  · exact le_refl _

omit [FiniteDimensional ℝ H] in
private theorem contDiffAt_param_aux :
    ∀ (n : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (G : H × ℝ → F) (U : Set H) (_hU : IsOpen U) (a b : ℝ) (S : Set ℝ) (_hS : IsOpen S)
      (_hSI : Set.uIcc a b ⊆ S) (y₀ : H) (_hy₀ : y₀ ∈ U)
      (_hG : ContDiffOn ℝ ∞ G (U ×ˢ S)),
    ContDiffAt ℝ (n : WithTop ℕ∞) (fun y => ∫ t in a..b, G (y, t)) y₀ := by
  intro n F _ _ G U hU a b S hS hSI y₀ hy₀ hG
  exact (DifferentialGeometry.Analysis.contDiffOn_intervalIntegral hU hS hSI hG).contDiffAt
    (hU.mem_nhds hy₀) |>.of_le (by simp)

omit [FiniteDimensional ℝ H] in
private theorem contDiffAt_param {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : H × ℝ → F) (U : Set H) (hU : IsOpen U)
    (a b : ℝ) (S : Set ℝ) (hS : IsOpen S) (hSI : Set.uIcc a b ⊆ S) (y₀ : H) (hy₀ : y₀ ∈ U)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ S)) :
    ContDiffAt ℝ ∞ (fun y => ∫ t in a..b, G (y, t)) y₀ := by
  rw [contDiffAt_infty]
  exact fun n => contDiffAt_param_aux n G U hU a b S hS hSI y₀ hy₀ hG

end ModelKernel

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem contMDiffAt_manifold_param {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : M × ℝ → F) (a b : ℝ) (S : Set ℝ) (hS : IsOpen S)
    (hSI : Set.uIcc a b ⊆ S) (V : Set M) (hV : IsOpen V) (x₀ : M) (hx₀ : x₀ ∈ V)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ∞ g (V ×ˢ S)) :
    ContMDiffAt I 𝓘(ℝ, F) ∞ (fun x => ∫ t in a..b, g (x, t)) x₀ := by
  rw [contMDiffAt_iff_source, I.range_eq_univ, contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
  set chart := extChartAt I x₀ with hchart
  set U' : Set E := chart.target ∩ chart.symm ⁻¹' V with hU'def
  have hsymmCont : ContinuousOn chart.symm chart.target := continuousOn_extChartAt_symm x₀
  have hU'open : IsOpen U' := hsymmCont.isOpen_inter_preimage (isOpen_extChartAt_target x₀) hV
  have hy₀mem : chart x₀ ∈ U' := by
    refine ⟨mem_extChartAt_target x₀, ?_⟩
    simp only [Set.mem_preimage]
    rw [hchart, extChartAt_to_inv]
    exact hx₀
  have hG : ContDiffOn ℝ ∞ (fun p : E × ℝ => g (chart.symm p.1, p.2)) (U' ×ˢ S) := by
    have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ chart.symm chart.target := contMDiffOn_extChartAt_symm x₀
    have hsymmU' : ContMDiffOn 𝓘(ℝ, E) I ∞ chart.symm U' := hsymm.mono Set.inter_subset_left
    have hfst : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) ∞ (Prod.fst : E × ℝ → E)
        (U' ×ˢ S) := contDiff_fst.contMDiff.contMDiffOn
    have hsnd : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℝ) ∞ (Prod.snd : E × ℝ → ℝ)
        (U' ×ˢ S) := contDiff_snd.contMDiff.contMDiffOn
    have hφ : ContMDiffOn 𝓘(ℝ, E × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun p : E × ℝ => (chart.symm p.1, p.2)) (U' ×ˢ S) :=
      (hsymmU'.comp hfst (fun p hp => hp.1)).prodMk hsnd
    have hφmaps : Set.MapsTo (fun p : E × ℝ => (chart.symm p.1, p.2)) (U' ×ˢ S)
        (V ×ˢ S) := by
      rintro ⟨y, t⟩ ⟨hy, ht⟩; exact ⟨hy.2, ht⟩
    exact (hg.comp hφ hφmaps).contDiffOn
  have hkey := contDiffAt_param (H := E) (F := F)
    (fun p : E × ℝ => g (chart.symm p.1, p.2)) U' hU'open a b S hS hSI (chart x₀) hy₀mem hG
  refine hkey.congr_of_eventuallyEq ?_
  filter_upwards [hU'open.mem_nhds hy₀mem] with y hy
  rfl

def pathIntegralFib (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r s) (x : M) : TensorRSSpace r s I x :=
  TensorRSSpace.ofModel (∫ t in (0 : ℝ)..1, (TensorRSSpace.toModel ((Φ t).toSection x)))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma pathIntegralFib_toModel (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r s) (x : M) :
    TensorRSSpace.toModel (pathIntegralFib (I := I) (M := M) g₀ r s Φ x) =
      ∫ t in (0 : ℝ)..1, (TensorRSSpace.toModel ((Φ t).toSection x)) := by
  have hof : ∀ f : TensorRSModel r s ℝ E,
      TensorRSSpace.toModel (TensorRSSpace.ofModel (I := I) (x := x) f) = f :=
    fun f => (tensorRSSpaceContinuousLinearEquiv (I := I) r s x).apply_symm_apply f
  rw [pathIntegralFib, hof]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem contMDiff_pathIntegralFib_of_jointContMDiff
    (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r s) (S : Set ℝ) (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) p.1 ((Φ p.2).toSection p.1))
      ((univ : Set M) ×ˢ S)) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) x
        (pathIntegralFib (I := I) (M := M) g₀ r s Φ x)) := by
  intro x₀
  rw [Bundle.contMDiffAt_section_iff]
  set e := trivializationAt (TensorRSModel r s ℝ E) (fun z : M => TensorRSSpace r s I z) x₀ with
    hedef
  set g : M × ℝ → TensorRSModel r s ℝ E :=
    fun p : M × ℝ => (e ⟨p.1, (Φ p.2).toSection p.1⟩).2 with hgdef
  have hbase : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hbaseOpen : IsOpen e.baseSet := e.open_baseSet
  have hgContMDiffOn : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, TensorRSModel r s ℝ E) ∞ g
      (e.baseSet ×ˢ S) := by
    intro p hp
    have hsource : (TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) p.1 ((Φ p.2).toSection p.1)) ∈ e.source := by
      rw [Trivialization.mem_source]; exact hp.1
    have hjp : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
        (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun z : M => TensorRSSpace r s I z) q.1 ((Φ q.2).toSection q.1))
        ((univ : Set M) ×ˢ S) p := hjoint p ⟨mem_univ _, hp.2⟩
    have hjpAt : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
        (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun z : M => TensorRSSpace r s I z) q.1 ((Φ q.2).toSection q.1)) p :=
      hjp.contMDiffAt ((isOpen_univ.prod hS).mem_nhds ⟨mem_univ _, hp.2⟩)
    exact ((e.contMDiffAt_iff (f := fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun z : M => TensorRSSpace r s I z) q.1 ((Φ q.2).toSection q.1))
          (x₀ := p) hsource).1 hjpAt).2.contMDiffWithinAt
  have hintegral : ContMDiffAt I 𝓘(ℝ, TensorRSModel r s ℝ E) ∞
      (fun x => ∫ t in (0:ℝ)..1, g (x, t)) x₀ :=
    contMDiffAt_manifold_param g 0 1 S hS hSI e.baseSet hbaseOpen x₀ hbase hgContMDiffOn
  refine hintegral.congr_of_eventuallyEq ?_
  filter_upwards [hbaseOpen.mem_nhds hbase] with x hx
  have hgx_cont : ContinuousOn (fun t : ℝ => g (x, t)) S := by
    intro t ht
    have hgAt : ContinuousAt g (x, t) :=
      (hgContMDiffOn (x, t) ⟨hx, ht⟩).continuousWithinAt.continuousAt
        ((hbaseOpen.prod hS).mem_nhds ⟨hx, ht⟩)
    exact (hgAt.comp (by fun_prop : ContinuousAt (fun t : ℝ => (x, t)) t)).continuousWithinAt
  set Lx := e.continuousLinearEquivAt ℝ x hx with hLx
  have hreadoff : ∀ T : TensorRSSpace r s I x, (e ⟨x, T⟩).2 = Lx T := fun T => rfl
  have hgx_eq : (fun t : ℝ => g (x, t)) = (fun t : ℝ => Lx ((Φ t).toSection x)) := by
    funext t
    change (e ⟨x, (Φ t).toSection x⟩).2 = Lx ((Φ t).toSection x)
    rw [hreadoff]
  have hslice_cont : ContinuousOn (fun t : ℝ => TensorRSSpace.toModel ((Φ t).toSection x)) S := by
    have hLxslice : ContinuousOn (fun t : ℝ => Lx ((Φ t).toSection x)) S := hgx_eq ▸ hgx_cont
    have hfibre : ContinuousOn (fun t : ℝ => ((Φ t).toSection x : TensorRSSpace r s I x)) S := by
      refine (Lx.symm.continuous.comp_continuousOn hLxslice).congr (fun t _ => ?_)
      exact (Lx.symm_apply_apply _).symm
    exact (tensorRSSpaceContinuousLinearEquiv (I := I) r s x).continuous.comp_continuousOn hfibre
  have hIIm : IntervalIntegrable (fun t : ℝ => TensorRSSpace.toModel ((Φ t).toSection x))
      volume 0 1 := (hslice_cont.mono hSI).intervalIntegrable
  change (e ⟨x, pathIntegralFib (I := I) (M := M) g₀ r s Φ x⟩).2 = ∫ t in (0:ℝ)..1, g (x, t)
  rw [hreadoff]
  set K : TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E :=
    (Lx.toContinuousLinearMap).comp
      (tensorRSSpaceContinuousLinearEquiv (I := I) r s x).symm.toContinuousLinearMap with hK
  rw [pathIntegralFib]
  have hLxofM : Lx (TensorRSSpace.ofModel (I := I) (x := x)
      (∫ t in (0:ℝ)..1, TensorRSSpace.toModel ((Φ t).toSection x)))
      = K (∫ t in (0:ℝ)..1, TensorRSSpace.toModel ((Φ t).toSection x)) := rfl
  rw [hLxofM]
  have hRHS : (fun t : ℝ => g (x, t))
      = (fun t : ℝ => K (TensorRSSpace.toModel ((Φ t).toSection x))) := by
    funext t
    change (e ⟨x, (Φ t).toSection x⟩).2 = K (TensorRSSpace.toModel ((Φ t).toSection x))
    rw [hreadoff, hK, ContinuousLinearMap.comp_apply]
    change Lx ((Φ t).toSection x) = Lx _
    rw [show (tensorRSSpaceContinuousLinearEquiv (I := I) r s x).symm.toContinuousLinearMap
          (TensorRSSpace.toModel ((Φ t).toSection x)) = (Φ t).toSection x from
        (tensorRSSpaceContinuousLinearEquiv (I := I) r s x).symm_apply_apply _]
  rw [hRHS, ContinuousLinearMap.intervalIntegral_comp_comm K hIIm]

def pathIntegralCoeffField (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r s) (S : Set ℝ) (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) p.1 ((Φ p.2).toSection p.1))
      ((univ : Set M) ×ˢ S)) :
    SmoothCcTensor g₀ r s where
  toSection :=
    { toFun := fun x : M => pathIntegralFib (I := I) (M := M) g₀ r s Φ x
      contMDiff_toFun :=
        contMDiff_pathIntegralFib_of_jointContMDiff (I := I) (M := M) g₀ r s Φ S hS hSI hjoint }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma pathIntegralCoeffField_toSection (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r s) (S : Set ℝ) (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) p.1 ((Φ p.2).toSection p.1))
      ((univ : Set M) ×ˢ S))
    (x : M) :
    (pathIntegralCoeffField (I := I) (M := M) g₀ r s Φ S hS hSI hjoint).toSection x =
      pathIntegralFib (I := I) (M := M) g₀ r s Φ x := rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma pathIntegralCoeffField_toModel (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r s) (S : Set ℝ) (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) p.1 ((Φ p.2).toSection p.1))
      ((univ : Set M) ×ˢ S))
    (x : M) :
    TensorRSSpace.toModel
        ((pathIntegralCoeffField (I := I) (M := M) g₀ r s Φ S hS hSI hjoint).toSection x) =
      ∫ t in (0 : ℝ)..1, (TensorRSSpace.toModel ((Φ t).toSection x)) := by
  rw [pathIntegralCoeffField_toSection, pathIntegralFib_toModel]

section PathIntegralCoeffFieldAlgebra

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [NeZero (Module.finrank ℝ E')]
variable {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  [CompactSpace M'] [I'.Boundaryless] [BoundarylessManifold I' M'] [T2Space M']
  [SigmaCompactSpace M']

open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath in
omit [NeZero (Module.finrank ℝ E')] [BoundarylessManifold I' M'] [T2Space M']
    [SigmaCompactSpace M'] in
theorem path_sub_eq
    (g : SmoothRiemannianMetric I' M') (r : ℕ)
    {δ δ' : ℝ}
    (hSI : Set.uIcc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (Φ Ψ : ℝ → SmoothCcTensor g r 2)
    (hΦ : Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I') (M := M') g r Φ
      (δ := δ) (δ' := δ'))
    (hΨ : Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I') (M := M') g r Ψ
      (δ := δ) (δ' := δ'))
    (hD : Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I') (M := M') g r
      (fun t => Φ t - Ψ t) (δ := δ) (δ' := δ')) :
    pathIntegralCoeffField (I := I') (M := M') g r 2 Φ
          (metricPerturbationPathDomain (δ := δ) (δ' := δ'))
          metricPerturbationPathDomain_isOpen hSI hΦ -
        pathIntegralCoeffField (I := I') (M := M') g r 2 Ψ
          (metricPerturbationPathDomain (δ := δ) (δ' := δ'))
          metricPerturbationPathDomain_isOpen hSI hΨ =
      pathIntegralCoeffField (I := I') (M := M') g r 2
        (fun t => Φ t - Ψ t)
        (metricPerturbationPathDomain (δ := δ) (δ' := δ'))
        metricPerturbationPathDomain_isOpen hSI hD := by
  rw [Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness] at hΦ hΨ hD
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro y
  have hsub : ∀ a b : TensorRSSpace r 2 I' y,
      TensorRSSpace.toModel (a - b) =
        TensorRSSpace.toModel a - TensorRSSpace.toModel b :=
    fun a b => (tensorRSSpaceContinuousLinearEquiv (I := I') r 2 y).map_sub a b
  apply (show Function.Injective (fun T : TensorRSSpace _ _ I' _ => TensorRSSpace.toModel T) from
    (tensorRSSpaceContinuousLinearEquiv (I := I') _ _ _).injective)
  have hcΦ := jointContMDiff_toModel_continuous_slice
    (I := I') g r 2 Φ (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hΦ y
  have hcΨ := jointContMDiff_toModel_continuous_slice
    (I := I') g r 2 Ψ (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hΨ y
  have hIΦ : IntervalIntegrable (fun t : ℝ =>
      TensorRSSpace.toModel ((Φ t).toSection y))
      MeasureTheory.volume 0 1 :=
    (hcΦ.mono hSI).intervalIntegrable
  have hIΨ : IntervalIntegrable (fun t : ℝ =>
      TensorRSSpace.toModel ((Ψ t).toSection y))
      MeasureTheory.volume 0 1 :=
    (hcΨ.mono hSI).intervalIntegrable
  have hΦmodel := pathIntegralCoeffField_toModel (I := I') (M := M') g r 2 Φ
    (metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    metricPerturbationPathDomain_isOpen hSI hΦ y
  have hΨmodel := pathIntegralCoeffField_toModel (I := I') (M := M') g r 2 Ψ
    (metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    metricPerturbationPathDomain_isOpen hSI hΨ y
  have hDmodel := pathIntegralCoeffField_toModel (I := I') (M := M') g r 2
    (fun t => Φ t - Ψ t) (metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    metricPerturbationPathDomain_isOpen hSI hD y
  simp only [SmoothCcTensor.toSection_sub,
    ContMDiffSection.coe_sub, Pi.sub_apply, hsub]
  rw [hΦmodel, hΨmodel, hDmodel]
  simp only [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub,
    Pi.sub_apply, hsub]
  rw [intervalIntegral.integral_sub hIΦ hIΨ]

open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath in
omit [NeZero (Module.finrank ℝ E')] [BoundarylessManifold I' M'] [T2Space M']
    [SigmaCompactSpace M'] in
theorem path_add_sub_eq
    (g : SmoothRiemannianMetric I' M') (r : ℕ)
    {δ δ' : ℝ}
    (hSI : Set.uIcc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (Φ Ψ : ℝ → SmoothCcTensor g r 2) (C : SmoothCcTensor g r 2)
    (hΦ : Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I') (M := M') g r Φ
      (δ := δ) (δ' := δ'))
    (hΨ : Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I') (M := M') g r Ψ
      (δ := δ) (δ' := δ'))
    (hK : Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I') (M := M') g r
      (fun t => Φ t + Ψ t - C) (δ := δ) (δ' := δ')) :
    pathIntegralCoeffField (I := I') (M := M') g r 2 Φ
          (metricPerturbationPathDomain (δ := δ) (δ' := δ'))
          metricPerturbationPathDomain_isOpen hSI hΦ +
        pathIntegralCoeffField (I := I') (M := M') g r 2 Ψ
          (metricPerturbationPathDomain (δ := δ) (δ' := δ'))
          metricPerturbationPathDomain_isOpen hSI hΨ -
        C =
      pathIntegralCoeffField (I := I') (M := M') g r 2
        (fun t => Φ t + Ψ t - C)
        (metricPerturbationPathDomain (δ := δ) (δ' := δ'))
        metricPerturbationPathDomain_isOpen hSI hK := by
  rw [Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness] at hΦ hΨ hK
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro y
  have hsub : ∀ a b : TensorRSSpace r 2 I' y,
      TensorRSSpace.toModel (a - b) =
        TensorRSSpace.toModel a - TensorRSSpace.toModel b :=
    fun a b => (tensorRSSpaceContinuousLinearEquiv (I := I') r 2 y).map_sub a b
  apply (show Function.Injective (fun T : TensorRSSpace _ _ I' _ => TensorRSSpace.toModel T) from
    (tensorRSSpaceContinuousLinearEquiv (I := I') _ _ _).injective)
  have hcΦ := jointContMDiff_toModel_continuous_slice
    (I := I') g r 2 Φ (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hΦ y
  have hcΨ := jointContMDiff_toModel_continuous_slice
    (I := I') g r 2 Ψ (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hΨ y
  have hIΦ : IntervalIntegrable (fun t : ℝ =>
      TensorRSSpace.toModel ((Φ t).toSection y))
      MeasureTheory.volume 0 1 :=
    (hcΦ.mono hSI).intervalIntegrable
  have hIΨ : IntervalIntegrable (fun t : ℝ =>
      TensorRSSpace.toModel ((Ψ t).toSection y))
      MeasureTheory.volume 0 1 :=
    (hcΨ.mono hSI).intervalIntegrable
  have hΦmodel := pathIntegralCoeffField_toModel (I := I') (M := M') g r 2 Φ
    (metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    metricPerturbationPathDomain_isOpen hSI hΦ y
  have hΨmodel := pathIntegralCoeffField_toModel (I := I') (M := M') g r 2 Ψ
    (metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    metricPerturbationPathDomain_isOpen hSI hΨ y
  have hKmodel := pathIntegralCoeffField_toModel (I := I') (M := M') g r 2
    (fun t => Φ t + Ψ t - C) (metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    metricPerturbationPathDomain_isOpen hSI hK y
  simp only [SmoothCcTensor.toSection_add,
    SmoothCcTensor.toSection_sub, ContMDiffSection.coe_add,
    ContMDiffSection.coe_sub, Pi.add_apply, Pi.sub_apply,
    TensorRSSpace.toModel_add, hsub]
  rw [hΦmodel, hΨmodel, hKmodel]
  simp only [SmoothCcTensor.toSection_add, SmoothCcTensor.toSection_sub,
    ContMDiffSection.coe_add, ContMDiffSection.coe_sub, Pi.add_apply,
    Pi.sub_apply, TensorRSSpace.toModel_add, hsub]
  rw [intervalIntegral.integral_sub (hIΦ.add hIΨ) intervalIntegrable_const,
    intervalIntegral.integral_add hIΦ hIΨ, intervalIntegral.integral_const]
  norm_num

end PathIntegralCoeffFieldAlgebra

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem pathIntegralCoeffField_operatorFieldApplication_eq (g₀ : SmoothRiemannianMetric I M) (r s' : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r s') (W : SmoothCcTensor g₀ 0 r)
    (S : Set ℝ) (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r s' ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel r s' ℝ E)
        (E := fun z : M => TensorRSSpace r s' I z) p.1 ((Φ p.2).toSection p.1))
      ((univ : Set M) ×ˢ S))
    (hcont : ∀ x : M, ContinuousOn (fun t : ℝ => TensorRSSpace.toModel ((Φ t).toSection x)) S)
    (x : M) (v : Fin s' → E) :
    UnitModel.unitModel (I := I) (M := M) g₀ s'
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ r s'
          (pathIntegralCoeffField (I := I) (M := M) g₀ r s' Φ S hS hSI hjoint) W) x v =
      ∫ t in (0 : ℝ)..1,
        UnitModel.unitModel (I := I) (M := M) g₀ s' (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ r s' (Φ t) W) x
          v := by
  let u : Tensor0SSpace r I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W.toSection x)
      (UnitModel.unitTensor (I := I) (M := M) x)
  let L : TensorRSModel r s' ℝ E →L[ℝ] ℝ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin s' => E) ℝ v).comp
      (ContinuousLinearMap.apply ℝ (Tensor0SModel s' ℝ E) (Tensor0SSpace.toModel u))
  have key : ∀ Ψ : SmoothCcTensor g₀ r s',
      UnitModel.unitModel (I := I) (M := M) g₀ s' (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ r s' Ψ W) x v =
        L (TensorRSSpace.toModel (Ψ.toSection x)) := by
    intro Ψ
    change UnitModel.unitModel (I := I) (M := M) g₀ s'
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ r s' Ψ W) x v =
      ((TensorRSSpace.toModel (Ψ.toSection x)) (Tensor0SSpace.toModel u)) v
    rw [UnitModel.unitModel, OperatorField.Defs.Spectral.operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply,
      toModel_tensorRS_apply (I := I) r s' x (Ψ.toSection x) u]
  have hIIm : IntervalIntegrable (fun t : ℝ => TensorRSSpace.toModel ((Φ t).toSection x))
      volume 0 1 := ((hcont x).mono hSI).intervalIntegrable
  calc
    _ = L (TensorRSSpace.toModel
        ((pathIntegralCoeffField (I := I) (M := M) g₀ r s' Φ S hS hSI hjoint).toSection x)) :=
      key _
    _ = L (∫ t in (0 : ℝ)..1, TensorRSSpace.toModel ((Φ t).toSection x)) :=
      congrArg L (pathIntegralCoeffField_toModel g₀ r s' Φ S hS hSI hjoint x)
    _ = ∫ t in (0 : ℝ)..1, L (TensorRSSpace.toModel ((Φ t).toSection x)) :=
      (L.intervalIntegral_comp_comm hIIm).symm
    _ = _ := intervalIntegral.integral_congr (fun t _ => (key (Φ t)).symm)
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem coeffApp_integrable
    (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r s) (W : SmoothCcTensor g₀ 0 r)
    (S : Set ℝ) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hcont : ∀ x : M, ContinuousOn
      (fun t : ℝ => TensorRSSpace.toModel ((Φ t).toSection x)) S)
    (x : M) (v : Fin s → TangentSpace I x) :
    IntervalIntegrable
      (fun t : ℝ => UnitModel.unitModel (I := I) (M := M) g₀ s
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ r s (Φ t) W) x v)
      volume 0 1 := by
  let u : Tensor0SSpace r I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W.toSection x)
      (UnitModel.unitTensor (I := I) (M := M) x)
  let L : TensorRSModel r s ℝ E →L[ℝ] ℝ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin s => E) ℝ v).comp
      (ContinuousLinearMap.apply ℝ (Tensor0SModel s ℝ E) (Tensor0SSpace.toModel u))
  have hkey : (fun t : ℝ => UnitModel.unitModel (I := I) (M := M) g₀ s
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ r s (Φ t) W) x v) =
      (fun t : ℝ => L (TensorRSSpace.toModel ((Φ t).toSection x))) := by
    funext t
    change UnitModel.unitModel (I := I) (M := M) g₀ s
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ r s (Φ t) W) x v =
      ((TensorRSSpace.toModel ((Φ t).toSection x)) (Tensor0SSpace.toModel u)) v
    rw [UnitModel.unitModel, OperatorField.Defs.Spectral.operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply,
      toModel_tensorRS_apply (I := I) r s x ((Φ t).toSection x) u]
  rw [hkey]
  exact ((L.continuous.comp_continuousOn (hcont x)).mono hSI).intervalIntegrable




end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric

end
