module

public import DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.Formula
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Topology.Metric.CompactUniformity

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow.DeTurck
open DifferentialGeometry.RicciFlow.DeTurck.DeTurckLinearization
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable {n : Type*} [Fintype n] [DecidableEq n]

namespace DeTurckVFSmoothnessKeystone

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma contDiffOn_jointDet {s : Set (ℝ × E)}
    {A : ℝ × E → Matrix n n ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × E => A p i j) s) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => (A p).det) s := by
  classical
  have heq : (fun p : ℝ × E => (A p).det)
      = fun p : ℝ × E =>
        ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℝ) * ∏ i, A p (σ i) i := by
    funext p; rw [Matrix.det_apply']
  rw [heq]
  refine ContDiffOn.sum (fun σ _ => ?_)
  refine (contDiffOn_const).mul ?_
  exact contDiffOn_prod (fun i _ => hA (σ i) i)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma contDiffOn_jointAdjugate {s : Set (ℝ × E)}
    {A : ℝ × E → Matrix n n ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × E => A p i j) s) (a b : n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => (A p).adjugate a b) s := by
  classical
  have heq : (fun p : ℝ × E => (A p).adjugate a b)
      = fun p : ℝ × E => ((A p).updateRow b (Pi.single a 1)).det := by
    funext p; rw [Matrix.adjugate_apply]
  rw [heq]
  refine contDiffOn_jointDet (A := fun p => (A p).updateRow b (Pi.single a 1)) ?_
  intro i j
  by_cases hij : i = b
  · have hcongr : (fun p : ℝ × E =>
          ((A p).updateRow b (Pi.single a 1)) i j)
        = fun _ : ℝ × E => (Pi.single a 1 : n → ℝ) j := by
      funext p; rw [hij, Matrix.updateRow_self]
    rw [hcongr]; exact contDiffOn_const
  · have hcongr : (fun p : ℝ × E =>
          ((A p).updateRow b (Pi.single a 1)) i j)
        = fun p : ℝ × E => A p i j := by
      funext p; rw [Matrix.updateRow_ne hij]
    rw [hcongr]; exact hA i j

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma contDiffOn_jointMatrixInv_entry {s : Set (ℝ × E)}
    {A : ℝ × E → Matrix n n ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × E => A p i j) s)
    (hdet : ∀ p ∈ s, (A p).det ≠ 0) (a b : n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => (A p)⁻¹ a b) s := by
  classical
  have hexp : (fun p : ℝ × E => (A p)⁻¹ a b)
      = fun p : ℝ × E => (A p).det⁻¹ * (A p).adjugate a b := by
    funext p
    rw [Matrix.inv_def]
    simp [Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [hexp]
  have hdet_sm : ContDiffOn ℝ ∞ (fun p : ℝ × E => (A p).det) s :=
    contDiffOn_jointDet hA
  have hinv_sm : ContDiffOn ℝ ∞ (fun p : ℝ × E => (A p).det⁻¹) s :=
    hdet_sm.inv hdet
  exact hinv_sm.mul (contDiffOn_jointAdjugate hA a b)

omit [NeZero (Module.finrank ℝ E)] in
private lemma contDiffOn_jointPartialDeriv {sI : Set ℝ} {U : Set E}
    (hsI : IsOpen sI) (hU : IsOpen U)
    {F : ℝ × E → ℝ} (hF : ContDiffOn ℝ ∞ F (sI ×ˢ U))
    (l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (fun y : E => F (p.1, y)) p.2)
      (sI ×ˢ U) := by
  classical
  have hprod_open : IsOpen (sI ×ˢ U) := hsI.prod hU
  have hF' : ContDiffOn ℝ ∞ (fun p : ℝ × E => fderiv ℝ F p) (sI ×ˢ U) :=
    hF.fderiv_of_isOpen hprod_open (by rw [ENat.coe_top_add_one])
  have hcomp : ContDiffOn ℝ ∞
      (fun p : ℝ × E =>
        (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ E)) (sI ×ˢ U) := by
    have hL : ContDiff ℝ ∞
        (fun M : (ℝ × E) →L[ℝ] ℝ => M.comp (ContinuousLinearMap.inr ℝ ℝ E)) :=
      (ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip
        (ContinuousLinearMap.inr ℝ ℝ E) |>.contDiff
    exact hL.comp_contDiffOn hF'
  have hcomp_apply : ContDiffOn ℝ ∞
      (fun p : ℝ × E =>
        ((fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ E))
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l)) (sI ×ˢ U) :=
    hcomp.clm_apply contDiffOn_const
  refine hcomp_apply.congr ?_
  intro p hp
  have hp_open : (sI ×ˢ U) ∈ 𝓝 p := hprod_open.mem_nhds hp
  have hdiff_joint : DifferentiableAt ℝ F p :=
    (hF.contDiffAt hp_open).differentiableAt (by simp)
  have hcurry : fderiv ℝ (fun y : E => F (p.1, y)) p.2
      = (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    have hg : HasFDerivAt (fun y : E => ((p.1 : ℝ), y))
        (ContinuousLinearMap.inr ℝ ℝ E) p.2 := by
      have h1 : HasFDerivAt (fun _ : E => (p.1 : ℝ)) (0 : E →L[ℝ] ℝ) p.2 :=
        hasFDerivAt_const _ _
      have h2 : HasFDerivAt (fun y : E => y) (ContinuousLinearMap.id ℝ E) p.2 :=
        hasFDerivAt_id _
      have h3 := h1.prodMk h2
      have hcl : (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
          = ContinuousLinearMap.inr ℝ ℝ E := by ext y <;> simp
      rw [hcl] at h3; exact h3
    have hp_eq : ((p.1 : ℝ), p.2) = p := by ext <;> rfl
    have hfd_joint' : HasFDerivAt F (fderiv ℝ F p)
        ((fun y : E => ((p.1 : ℝ), y)) p.2) := by
      change HasFDerivAt F (fderiv ℝ F p) ((p.1, p.2))
      rw [hp_eq]; exact hdiff_joint.hasFDerivAt
    have hcomp_raw : HasFDerivAt ((F) ∘ (fun y : E => ((p.1 : ℝ), y)))
        ((fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ E)) p.2 :=
      HasFDerivAt.comp p.2 hfd_joint' hg
    have huncurry_eq : (F) ∘ (fun y : E => ((p.1 : ℝ), y))
        = fun y : E => F (p.1, y) := by funext y; rfl
    rw [huncurry_eq] at hcomp_raw
    exact hcomp_raw.fderiv
  rw [DifferentialGeometry.Tensor.Coordinates.partialDeriv, hcurry]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
    [T2Space M] [BoundarylessManifold I M] in
private lemma symm_mem_baseSet_of_mem_interior {α : M} {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    (extChartAt I α).symm y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
  have hy_target : y ∈ (extChartAt I α).target := interior_subset hy
  have hsource : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
    (extChartAt I α).map_target hy_target
  rw [extChartAt_source_eq_chartAt_source (I := I)] at hsource
  rw [trivializationAt_baseSet_eq_chartAt_source]
  exact hsource

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma gramOnE_matrix_eq (g : SmoothRiemannianMetric I M) (α : M) (y : E) :
    (Matrix.of fun i j => chartGramOnE (I := I) g α i j y)
      = DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α ((extChartAt I α).symm y) := by
  ext i j; rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma chartInvGramOnE_eq_matrixInv
    (g : SmoothRiemannianMetric I M) (α : M) (a b : Fin (Module.finrank ℝ E)) (y : E) :
    chartInvGramOnE (I := I) g α a b y
      = (Matrix.of fun i j => chartGramOnE (I := I) g α i j y)⁻¹ a b := by
  rw [chartInvGramOnE_def, gramOnE_matrix_eq (I := I) g α y]
  rfl

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartInvGramOnE_joint_contDiffOn
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (T : ℝ)
    (h_gram_E : ∀ i j : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞
        (fun p : ℝ × E => chartGramOnE (I := I) (g_DT p.1) α i j p.2)
        (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (a b : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => chartInvGramOnE (I := I) (g_DT p.1) α a b p.2)
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  classical
  let A : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun p => Matrix.of fun i j => chartGramOnE (I := I) (g_DT p.1) α i j p.2
  have hcongr : (fun p : ℝ × E => chartInvGramOnE (I := I) (g_DT p.1) α a b p.2)
      = fun p : ℝ × E => (A p)⁻¹ a b := by
    funext p
    exact chartInvGramOnE_eq_matrixInv (I := I) (g_DT p.1) α a b p.2
  rw [hcongr]
  refine contDiffOn_jointMatrixInv_entry (A := A) (fun i j => ?_) ?_ a b
  · exact h_gram_E i j
  · intro p hp
    have hy_int : p.2 ∈ interior (extChartAt I α).target := hp.2
    have hbase := symm_mem_baseSet_of_mem_interior (I := I) (α := α) hy_int
    have hpos : 0 < (A p).det := by
      have : (A p) = DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1) α ((extChartAt I α).symm p.2) :=
        gramOnE_matrix_eq (I := I) (g_DT p.1) α p.2
      rw [this]
      exact DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_det_pos (I := I) (g_DT p.1) α hbase
    exact ne_of_gt hpos

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartChristoffel_joint_contDiffOn
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (T : ℝ)
    (h_gram_E : ∀ i j : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞
        (fun p : ℝ × E => chartGramOnE (I := I) (g_DT p.1) α i j p.2)
        (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (i j k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E =>
        chartChristoffel (I := I) (g_DT p.1) α i j k p.2)
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  classical
  have hrewrite : (fun p : ℝ × E =>
        chartChristoffel (I := I) (g_DT p.1) α i j k p.2)
      = fun p : ℝ × E =>
          (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) (g_DT p.1) α k l p.2 *
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) (g_DT p.1) α l j) p.2 +
               DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) (g_DT p.1) α l i) p.2 -
               DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT p.1) α i j) p.2) := by
    funext p
    rw [chartChristoffel_def]
    refine congrArg (fun t => (1 / 2 : ℝ) * t) ?_
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rfl
  rw [hrewrite]
  have hsI : IsOpen (Set.Ioo (0 : ℝ) T) := isOpen_Ioo
  have hU : IsOpen (interior (extChartAt I α).target) := isOpen_interior
  have hpd : ∀ a b c : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞
        (fun p : ℝ × E =>
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (chartGramOnE (I := I) (g_DT p.1) α b c) p.2)
        (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
    intro a b c
    have := contDiffOn_jointPartialDeriv (E := E) hsI hU (h_gram_E b c) a
    exact this
  refine (contDiffOn_const).mul ?_
  refine ContDiffOn.sum (fun l _ => ?_)
  refine ContDiffOn.mul (chartInvGramOnE_joint_contDiffOn (I := I) g_DT α T h_gram_E k l) ?_
  exact ((hpd i l j).add (hpd j l i)).sub (hpd l i j)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma contDiffOn_snd_of_contDiffOn_interior {α : M} (T : ℝ)
    {F : E → ℝ} (hF : ContDiffOn ℝ ∞ F (interior (extChartAt I α).target)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => F p.2)
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  have hsnd : ContDiffOn ℝ ∞ (fun p : ℝ × E => p.2)
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) :=
    contDiffOn_snd
  refine hF.comp hsnd ?_
  intro p hp; exact hp.2

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartDeTurckVFComp_joint_contDiffOn_E
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M)
    (α : M) (T : ℝ)
    (h_gram_E : ∀ i j : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞
        (fun p : ℝ × E => chartGramOnE (I := I) (g_DT p.1) α i j p.2)
        (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => chartDeTurckVFComp (I := I) (g_DT p.1) g_bg α k p.2)
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  classical
  have hrewrite : (fun p : ℝ × E => chartDeTurckVFComp (I := I) (g_DT p.1) g_bg α k p.2)
      = fun p : ℝ × E =>
        ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (g_DT p.1) α a b p.2 *
            (chartChristoffel (I := I) (g_DT p.1) α a b k p.2 -
              chartChristoffel (I := I) g_bg α a b k p.2) := by
    funext p; rw [chartDeTurckVFComp_def]
  rw [hrewrite]
  refine ContDiffOn.sum (fun a _ => ?_)
  refine ContDiffOn.sum (fun b _ => ?_)
  refine ContDiffOn.mul (chartInvGramOnE_joint_contDiffOn (I := I) g_DT α T h_gram_E a b) ?_
  refine ContDiffOn.sub (chartChristoffel_joint_contDiffOn (I := I) g_DT α T h_gram_E a b k) ?_
  exact contDiffOn_snd_of_contDiffOn_interior (I := I) T
    (chartChristoffel_contDiffOn_interior (I := I) g_bg α a b k)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma chartGramOnE_joint_contDiffOn_of_manifold
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (T : ℝ)
    (h_gDT : ∀ (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M =>
          chartGramOnE (I := I) (g_DT q.1) α i j (extChartAt I α q.2))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => chartGramOnE (I := I) (g_DT p.1) α i j p.2)
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  classical
  set Ψ : ℝ × E → ℝ × M := fun p => (p.1, (extChartAt I α).symm p.2) with hΨ
  have hΨ_smooth : ContMDiffOn ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E)) ((𝓘(ℝ, ℝ)).prod I) ∞ Ψ
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
    refine ContMDiffOn.prodMk ?_ ?_
    · exact contMDiffOn_fst
    · have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I α).symm
          (extChartAt I α).target := contMDiffOn_extChartAt_symm (I := I) α
      refine hsymm.comp contMDiffOn_snd ?_
      intro p hp; exact Set.mem_preimage.mpr (interior_subset hp.2)
  have hmaps : Set.MapsTo Ψ
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) := by
    intro p hp
    exact ⟨hp.1, Set.mem_univ _⟩
  have hcomp : ContMDiffOn ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      ((fun q : ℝ × M =>
          chartGramOnE (I := I) (g_DT q.1) α i j (extChartAt I α q.2)) ∘ Ψ)
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) :=
    (h_gDT i j).comp hΨ_smooth hmaps
  have hcongr : Set.EqOn
      (fun p : ℝ × E => chartGramOnE (I := I) (g_DT p.1) α i j p.2)
      ((fun q : ℝ × M =>
          chartGramOnE (I := I) (g_DT q.1) α i j (extChartAt I α q.2)) ∘ Ψ)
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
    intro p hp
    have hy_target : p.2 ∈ (extChartAt I α).target := interior_subset hp.2
    simp only [Function.comp_apply, hΨ]
    rw [(extChartAt I α).right_inv hy_target]
  have hcomp' : ContMDiffOn ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × E => chartGramOnE (I := I) (g_DT p.1) α i j p.2)
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) :=
    hcomp.congr hcongr
  rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hcomp'

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartDeTurckVFComp_joint_contMDiffOn
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M)
    (α : M) (T : ℝ)
    (h_gDT : ∀ (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M =>
          chartGramOnE (I := I) (g_DT q.1) α i j (extChartAt I α q.2))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (p : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M =>
        chartDeTurckVFComp (I := I) (g_DT q.1) g_bg α p (extChartAt I α q.2))
      (Set.Ioo (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
  classical
  have h_gram_E := chartGramOnE_joint_contDiffOn_of_manifold (I := I) g_DT α T h_gDT
  have hE := chartDeTurckVFComp_joint_contDiffOn_E (I := I) g_DT g_bg α T h_gram_E p
  have hE' : ContMDiffOn ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × E => chartDeTurckVFComp (I := I) (g_DT q.1) g_bg α p q.2)
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
    rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod] at hE
    exact hE
  set Φ : ℝ × M → ℝ × E := fun q => (q.1, extChartAt I α q.2) with hΦ
  have hΦ_smooth : ContMDiffOn ((𝓘(ℝ, ℝ)).prod I) ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E)) ∞ Φ
      (Set.Ioo (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
    refine ContMDiffOn.prodMk contMDiffOn_fst ?_
    have hext : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I α) (chartAt H α).source :=
      contMDiffOn_extChartAt (I := I) (x := α)
    refine hext.comp contMDiffOn_snd ?_
    intro q hq
    exact Set.mem_preimage.mpr (chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hq.2)
  have hmaps : Set.MapsTo Φ
      (Set.Ioo (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α)
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
    intro q hq
    exact ⟨hq.1, chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hq.2⟩
  have hcomp := hE'.comp hΦ_smooth hmaps
  exact hcomp

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
private lemma deTurckVF_trivSnd_eq_chartModelBasis_sum
    (g g_bg : SmoothRiemannianMetric I M) (α : M)
    {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    (trivializationAt E (TangentSpace I) α
        ⟨x, (deTurckVF (I := I) g g_bg :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x⟩).2
      = ∑ p : Fin (Module.finrank ℝ E),
          chartDeTurckVFComp (I := I) g g_bg α p (extChartAt I α x) •
            (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p := by
  classical
  have hbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
  set L : TangentSpace I x ≃L[ℝ] E :=
    (trivializationAt E (TangentSpace I) α).continuousLinearEquivAt ℝ x hbase with hL
  have hL_apply : ∀ v : TangentSpace I x,
      (trivializationAt E (TangentSpace I) α ⟨x, v⟩).2 = L v := fun _ => rfl
  rw [deTurckVF_apply_eq_chartDeTurckVFComp_sum (I := I) g g_bg α hx]
  rw [hL_apply, map_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [map_smul]
  congr 1
  rw [← hL_apply (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x)]
  exact DifferentialGeometry.Tensor.Coordinates.trivializationAt_chartBasisVec_snd (I := I) α p hbase

end DeTurckVFSmoothnessKeystone

omit [CompactSpace M] in
omit [NeZero (Module.finrank Real E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem deTurckVF_joint_contMDiffOn
    (g_bg : SmoothRiemannianMetric I M)
    (g_DT : Real → SmoothRiemannianMetric I M) (T : Real)
    (h_gDT : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun q : Real × M =>
          DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT q.1) x₀ i j
            (extChartAt I x₀ q.2))
        (Set.Ioo (0 : Real) T ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(Real, Real).prod I) (I.prod 𝓘(Real, E)) ∞
      (fun q : Real × M => (TotalSpace.mk' E q.2 (deTurckVF (I := I) (g_DT q.1) g_bg q.2)
        : TangentBundle I M))
      (Set.Ioo (0 : Real) T ×ˢ Set.univ) := by
  classical
  intro q₀ hq₀
  set α : M := q₀.2 with hα
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  simp only [← hα]
  have hgood_open : IsOpen (chartLeviCivitaGoodSet (I := I) α) :=
    chartLeviCivitaGoodSet_isOpen (I := I) α
  have hα_mem : α ∈ chartLeviCivitaGoodSet (I := I) α :=
    self_mem_chartLeviCivitaGoodSet (I := I) α
  have hcoeff := fun p =>
    DeTurckVFSmoothnessKeystone.chartDeTurckVFComp_joint_contMDiffOn
      (I := I) g_DT g_bg α T (h_gDT α) p
  set F : ℝ × M → E := fun q : ℝ × M =>
    ∑ p : Fin (Module.finrank ℝ E),
      chartDeTurckVFComp (I := I) (g_DT q.1) g_bg α p (extChartAt I α q.2) •
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p : E) with hF
  set G : ℝ × M → E := fun q : ℝ × M =>
    (trivializationAt E (TangentSpace I) α
      ⟨q.2, (deTurckVF (I := I) (g_DT q.1) g_bg) q.2⟩).2 with hG
  have hsum_within : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ F
      (Set.Ioo (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α) q₀ := by
    rw [hF]
    refine contMDiffWithinAt_finsetSum (fun p _ => ?_)
    have hq₀_mem : q₀ ∈ Set.Ioo (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α :=
      ⟨hq₀.1, hα ▸ hα_mem⟩
    have hconst : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞
        (fun _ : ℝ × M => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p : E))
        (Set.Ioo (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α) q₀ :=
      contMDiffWithinAt_const
    exact ((hcoeff p) q₀ hq₀_mem).smul hconst
  have hnhds : Set.Ioo (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α
      ∈ nhdsWithin q₀ (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) := by
    have hsub : Set.Ioo (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α
        ⊆ Set.Ioo (0 : ℝ) T ×ˢ Set.univ :=
      Set.prod_mono_right (Set.subset_univ _)
    have hopen : IsOpen (Set.Ioo (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α) :=
      isOpen_Ioo.prod hgood_open
    have hmemq₀ : q₀ ∈ Set.Ioo (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α :=
      ⟨hq₀.1, hα ▸ hα_mem⟩
    exact Filter.mem_of_superset
      (nhdsWithin_le_nhds (hopen.mem_nhds hmemq₀)) (by intro x hx; exact hx)
  have hsum_within' : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ F
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) q₀ :=
    hsum_within.mono_of_mem_nhdsWithin hnhds
  have heqOn : Set.EqOn G F
      (Set.Ioo (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
    intro q hq
    exact DeTurckVFSmoothnessKeystone.deTurckVF_trivSnd_eq_chartModelBasis_sum
      (I := I) (g_DT q.1) g_bg α hq.2
  have hev : G =ᶠ[nhdsWithin q₀ (Set.Ioo (0 : ℝ) T ×ˢ Set.univ)] F := by
    filter_upwards [hnhds] with q hq using heqOn hq
  have hxeq : G q₀ = F q₀ :=
    heqOn (by exact ⟨hq₀.1, hα ▸ hα_mem⟩)
  exact hsum_within'.congr_of_eventuallyEq hev hxeq

omit [CompactSpace M] [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [SigmaCompactSpace M] in
theorem contMDiffOn_chartChristoffel_and_inverseGram
    (g : Real → SmoothRiemannianMetric I M)
    (g_bg : SmoothRiemannianMetric I M) (α : M) (T : Real)
    (hgram : ∀ x₀ : M, ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun q : Real × M =>
          DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g q.1) x₀ i j
            (extChartAt I x₀ q.2))
        (Set.Ioo (0 : Real) T ×ˢ Set.univ)) :
    (∀ a b : Fin (Module.finrank Real E),
      ContDiffOn Real ∞
        (fun p : Real × E =>
          DifferentialGeometry.Geometry.Operator.chartInvGramOnE (I := I) (g p.1) α a b p.2)
        (Set.Ioo (0 : Real) T ×ˢ interior (extChartAt I α).target)) ∧
    (∀ i j k : Fin (Module.finrank Real E),
      ContDiffOn Real ∞
        (fun p : Real × E =>
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) (g p.1) α i j k p.2)
        (Set.Ioo (0 : Real) T ×ˢ interior (extChartAt I α).target)) ∧
    ContMDiffOn (𝓘(Real, Real).prod I) (I.prod 𝓘(Real, E)) ∞
      (fun q : Real × M =>
        (TotalSpace.mk' E q.2 (deTurckVF (I := I) (g q.1) g_bg q.2) :
          TangentBundle I M))
      (Set.Ioo (0 : Real) T ×ˢ Set.univ) := by
  classical
  have hgramE : ∀ i j : Fin (Module.finrank Real E),
      ContDiffOn Real ∞
        (fun p : Real × E =>
          DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g p.1) α i j p.2)
        (Set.Ioo (0 : Real) T ×ˢ interior (extChartAt I α).target) := by
    intro i j
    exact DeTurckVFSmoothnessKeystone.chartGramOnE_joint_contDiffOn_of_manifold
      (I := I) g α T (hgram α) i j
  exact ⟨fun a b => DeTurckVFSmoothnessKeystone.chartInvGramOnE_joint_contDiffOn
      (I := I) g α T hgramE a b,
    fun i j k => DeTurckVFSmoothnessKeystone.chartChristoffel_joint_contDiffOn
      (I := I) g α T hgramE i j k,
    deTurckVF_joint_contMDiffOn (I := I) g_bg g T hgram⟩

end Curvature
end Geometry
end DifferentialGeometry

end
