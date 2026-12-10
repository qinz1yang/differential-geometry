module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Divergence.Leibniz

public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Chart

theorem divergence_g_smoothSmul [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∀ x : M, Local.Formula.divergenceG (I := I) g (DifferentialGeometry.Geometry.Connection.sectionSmul (I := I) φ hφ X) x =
      φ x * Local.Formula.divergenceG (I := I) g X x +
        DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X φ x := by
  intro x
  have hρ : ContMDiffOn I 𝓘(ℝ) ∞ (chartDensity (I := I) g x) (chartAt H x).source := by
    simpa [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source] using
      chartDensity_contMDiffOn (I := I) g x
  have hρpos : 0 < chartDensity (I := I) g x x :=
    chartDensity_pos (I := I) g x (by
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source]
      exact mem_chart_source H x)
  rw [show Local.Formula.divergenceG (I := I) g (DifferentialGeometry.Geometry.Connection.sectionSmul (I := I) φ hφ X) x =
      DifferentialGeometry.Geometry.Connection.divergenceDensity (I := I)
        (chartDensity (I := I) g x) (DifferentialGeometry.Geometry.Connection.sectionSmul (I := I) φ hφ X) x from rfl]
  rw [DifferentialGeometry.Geometry.Connection.divergenceDensity_smul
    (I := I) (chartDensity (I := I) g x) x hρ hρpos φ hφ X]
  rw [show DifferentialGeometry.Geometry.Connection.divergenceDensity (I := I)
      (chartDensity (I := I) g x) X x = Local.Formula.divergenceG (I := I) g X x from rfl]

omit [Module.Finite ℝ E] in
theorem tangentSectionAction_finset_sum
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {ι : Type*} (s : Finset ι) (f : ι → M → ℝ) (x : M)
    (hf : ∀ α ∈ s, MDifferentiableAt I 𝓘(ℝ) (f α) x) :
    DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X (∑ α ∈ s, f α) x =
      ∑ α ∈ s, DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X (f α) x := by
  classical
  have heq : ∀ g : M → ℝ, ∀ y : M, ∀ v : TangentSpace I y,
      (mfderiv I 𝓘(ℝ, ℝ) g y) v = mvfderiv (I := I) g y v := by
    intro g y v
    rfl
  simp only [DifferentialGeometry.Geometry.Operator.tangentSectionAction_def, heq]
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change (mvfderiv (I := I) (fun _ : M => (0 : ℝ)) x) (X x) = 0
    change (((NormedSpace.fromTangentSpace ((fun _ : M => (0 : ℝ)) x)).toContinuousLinearMap ∘L
        (mfderiv I 𝓘(ℝ, ℝ) (fun _ : M => (0 : ℝ)) x)) (X x) : ℝ) = 0
    rw [mfderiv_const]
    rfl
  | insert α s hα ih =>
    have hmem_α : α ∈ insert α s := Finset.mem_insert_self α s
    have hmem_rest : ∀ β ∈ s, MDifferentiableAt I 𝓘(ℝ) (f β) x := by
      intro β hβ
      exact hf β (Finset.mem_insert_of_mem hβ)
    have ih_eq := ih hmem_rest
    rw [Finset.sum_insert hα, Finset.sum_insert hα]
    have hsum_diff : MDifferentiableAt I 𝓘(ℝ, ℝ) (∑ β ∈ s, f β) x := by
      have aux : ∀ (t : Finset ι), (∀ β ∈ t, MDifferentiableAt I 𝓘(ℝ) (f β) x) →
          MDifferentiableAt I 𝓘(ℝ, ℝ) (∑ β ∈ t, f β) x := by
        intro t ht
        induction t using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact mdifferentiable_const ..
        | insert γ t' hγ ih' =>
          have hmem_γ : γ ∈ insert γ t' := Finset.mem_insert_self γ t'
          have ht_rest : ∀ β ∈ t', MDifferentiableAt I 𝓘(ℝ) (f β) x := by
            intro β hβ
            exact ht β (Finset.mem_insert_of_mem hβ)
          rw [Finset.sum_insert hγ]
          exact (ht γ hmem_γ).add (ih' ht_rest)
      exact aux s hmem_rest
    rw [mvfderiv_add (hf α hmem_α) hsum_diff]
    rw [add_apply]
    rw [ih_eq]

omit [Module.Finite ℝ E] in
theorem sum_tangentSectionAction_partitionOfUnity_eq_zero
    {ι : Type*} {s : Set M}
    (rho : SmoothPartitionOfUnity ι I M s)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M} (hx : x ∈ interior s) :
    ∑ i ∈ rho.fintsupport x, DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction X (rho i) x = 0 := by
  have hd (i : ι) (_ : i ∈ rho.fintsupport x) : MDifferentiableAt I 𝓘(Real) (rho i) x :=
    (rho i).contMDiff.mdifferentiableAt (by simp)
  rw [← tangentSectionAction_finset_sum X (rho.fintsupport x) (fun i => (rho i : M → Real)) x hd]
  have heq : (∑ i ∈ rho.fintsupport x, (rho i : M → Real)) =ᶠ[𝓝 x]
      (fun _ : M => (1 : Real)) := by
    filter_upwards [rho.eventually_finsupport_subset x, mem_interior_iff_mem_nhds.mp hx] with y hy hys
    simpa only [Finset.sum_apply] using rho.sum_finsupport' y hys hy
  change mfderiv I 𝓘(Real) (∑ i ∈ rho.fintsupport x, (rho i : M → Real)) x (X x) = 0
  rw [heq.mfderiv_eq]
  change mfderiv I 𝓘(Real) (fun _ : M => (1 : Real)) x (X x) = 0
  rw [mfderiv_const]
  rfl

omit [Module.Finite ℝ E] in
theorem tsum_tangentSectionAction_partitionOfUnity_eq_zero
    {ι : Type*} {s : Set M}
    (rho : SmoothPartitionOfUnity ι I M s)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M} (hx : x ∈ interior s) :
    ∑' i, DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction X (rho i) x = 0 := by
  classical
  rw [tsum_eq_sum (s := rho.fintsupport x)]
  · exact sum_tangentSectionAction_partitionOfUnity_eq_zero rho X hx
  · intro i hi
    have hxi : x ∉ tsupport (rho i : M → Real) :=
      fun h => hi ((rho.mem_fintsupport_iff x i).mpr h)
    change mfderiv I 𝓘(Real) (rho i : M → Real) x (X x) = 0
    rw [(notMem_tsupport_iff_eventuallyEq.mp hxi).mfderiv_eq]
    change mfderiv I 𝓘(Real) (fun _ : M => (0 : Real)) x (X x) = 0
    rw [mfderiv_const]
    rfl

omit [Module.Finite ℝ E] in
theorem tangentSectionAction_const
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (c : ℝ) (x : M) :
    DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X (fun _ => c) x = 0 := by
  unfold DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction
  rw [mfderiv_const]
  rfl

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma pou_tsum_eq_finset_sum_eventually
    (ρ : SmoothPartitionOfUnity M I M univ) (x : M) :
    (fun y : M => ∑' α : M, (ρ α : M → ℝ) y) =ᶠ[𝓝 x]
      (fun y : M => ∑ α ∈ ρ.fintsupport x, (ρ α : M → ℝ) y) := by
  classical
  filter_upwards [ρ.eventually_finsupport_subset x] with y hy
  refine tsum_eq_sum ?_
  intro α hα
  by_contra hne
  have hα_finsupp : α ∈ ρ.finsupport y := by
    rw [ρ.mem_finsupport]
    exact hne
  exact hα (hy hα_finsupp)

omit [Module.Finite ℝ E] in
theorem tangentSectionAction_pou_tsum_eq_zero
    (ρ : SmoothPartitionOfUnity M I M univ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X (fun y : M => ∑' α : M, (ρ α : M → ℝ) y) x = 0 := by
  classical
  have h_eq_one_at_x : ∀ᶠ y in 𝓝 x, (∑' α : M, (ρ α : M → ℝ) y) = 1 := by
    classical
    filter_upwards [ρ.eventually_finsupport_subset x] with y hy
    have h1 : (∑' α : M, (ρ α : M → ℝ) y) =
        ∑ α ∈ ρ.fintsupport x, (ρ α : M → ℝ) y := by
      refine tsum_eq_sum ?_
      intro α hα
      by_contra hne
      have hα_finsupp : α ∈ ρ.finsupport y := by
        rw [ρ.mem_finsupport]
        exact hne
      exact hα (hy hα_finsupp)
    rw [h1]
    exact ρ.sum_finsupport' y (mem_univ y) hy
  have h_eq : (fun y : M => ∑' α : M, (ρ α : M → ℝ) y) =ᶠ[𝓝 x]
      (fun _ : M => (1 : ℝ)) := h_eq_one_at_x
  unfold DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction
  rw [Filter.EventuallyEq.mfderiv_eq h_eq]
  rw [mfderiv_const]
  rfl

theorem divergence_g_pou_tsum [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    (ρ : SmoothPartitionOfUnity M I M univ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∀ x : M, Local.Formula.divergenceG (I := I) g X x =
      ∑' α : M, Local.Formula.divergenceG (I := I) g
        (DifferentialGeometry.Geometry.Connection.sectionSmul (I := I) (ρ α : M → ℝ) (ρ α).contMDiff X) x := by
  intro x
  classical
  set S : Finset M := ρ.fintsupport x with hS_def
  have h_tsum_eq_sum :
      (∑' α : M, Local.Formula.divergenceG (I := I) g
          (DifferentialGeometry.Geometry.Connection.sectionSmul (I := I) (ρ α : M → ℝ) (ρ α).contMDiff X) x) =
        ∑ α ∈ S, Local.Formula.divergenceG (I := I) g
          (DifferentialGeometry.Geometry.Connection.sectionSmul (I := I) (ρ α : M → ℝ) (ρ α).contMDiff X) x := by
    refine tsum_eq_sum ?_
    intro α hα
    have hxnotin : x ∉ tsupport (ρ α : M → ℝ) := by
      intro h
      apply hα
      rw [ρ.mem_fintsupport_iff]
      exact h
    rw [divergence_g_smoothSmul (I := I) g (ρ α : M → ℝ) (ρ α).contMDiff X x]
    have hραx : (ρ α : M → ℝ) x = 0 := by
      by_contra hne
      exact hxnotin (subset_tsupport _ hne)
    have htsa_zero : DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X (ρ α : M → ℝ) x = 0 := by
      unfold DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction
      have h_open : IsOpen (tsupport (ρ α : M → ℝ))ᶜ :=
        (isClosed_tsupport _).isOpen_compl
      have hev : (ρ α : M → ℝ) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [h_open.mem_nhds hxnotin] with y hy
        by_contra hne
        exact hy (subset_tsupport _ hne)
      rw [Filter.EventuallyEq.mfderiv_eq hev, mfderiv_const]
      rfl
    rw [hραx, htsa_zero, zero_mul, add_zero]
  rw [h_tsum_eq_sum]
  have h_each : ∀ α ∈ S,
      Local.Formula.divergenceG (I := I) g
        (DifferentialGeometry.Geometry.Connection.sectionSmul (I := I) (ρ α : M → ℝ) (ρ α).contMDiff X) x =
        (ρ α : M → ℝ) x * Local.Formula.divergenceG (I := I) g X x +
          DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X (ρ α : M → ℝ) x := by
    intro α _
    exact divergence_g_smoothSmul (I := I) g (ρ α : M → ℝ) (ρ α).contMDiff X x
  rw [Finset.sum_congr rfl h_each]
  rw [Finset.sum_add_distrib]
  rw [show (∑ α ∈ S, (ρ α : M → ℝ) x * Local.Formula.divergenceG (I := I) g X x) =
        (∑ α ∈ S, (ρ α : M → ℝ) x) * Local.Formula.divergenceG (I := I) g X x from
      (Finset.sum_mul _ _ _).symm]
  rw [ρ.sum_finsupport' x (mem_univ x)
        (ρ.finsupport_subset_fintsupport x)]
  rw [one_mul]
  have hsum_action : ∑ α ∈ S,
      DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X (ρ α : M → ℝ) x = 0 :=
    sum_tangentSectionAction_partitionOfUnity_eq_zero ρ X (by simp)
  rw [hsum_action]
  ring

theorem divergence_g_add [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∀ x : M, Local.Formula.divergenceG (I := I) g (X + Y) x =
      Local.Formula.divergenceG (I := I) g X x + Local.Formula.divergenceG (I := I) g Y x := by
  intro x
  classical
  rw [Local.divergence_g_def, Local.divergence_g_def, Local.divergence_g_def]
  rw [Local.localDivergence_def, Local.localDivergence_def, Local.localDivergence_def]
  set y₀ : E := extChartAt I x x with hy₀_def
  have hxsrc : x ∈ (extChartAt I x).source := by
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]
    exact mem_chart_source H x
  have hy₀_target : y₀ ∈ (extChartAt I x).target :=
    (extChartAt I x).map_source hxsrc
  have htarget_open : IsOpen (extChartAt I x).target := isOpen_extChartAt_target (I := I) x
  have htarget_nhd : (extChartAt I x).target ∈ 𝓝 y₀ := htarget_open.mem_nhds hy₀_target
  have hchartCoeff_add : ∀ z ∈ (trivializationAt E (TangentSpace I) x).baseSet,
      ∀ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) x (X + Y) i z =
          DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) x X i z + DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) x Y i z := by
    intro z hz i
    classical
    set T : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)) :=
      trivializationAt E (TangentSpace I) x
    have hadd : (T ⟨z, (X + Y) z⟩).2 = (T ⟨z, X z⟩).2 + (T ⟨z, Y z⟩).2 := by
      have h := (T.linear ℝ hz).map_add (X z) (Y z)
      change (T ⟨z, X z + Y z⟩).2 = (T ⟨z, X z⟩).2 + (T ⟨z, Y z⟩).2
      exact h
    unfold DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff
    rw [hadd]
    rw [LinearEquiv.map_add]
    rw [Finsupp.add_apply]
  have hchartCoeffOnE_add : ∀ y ∈ (extChartAt I x).target,
      ∀ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x (X + Y) i y =
          DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x X i y + DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x Y i y := by
    intro y hy i
    have hsymm_source : (extChartAt I x).symm y ∈ (extChartAt I x).source :=
      (extChartAt I x).map_target hy
    have hsymm_chart : (extChartAt I x).symm y ∈ (chartAt H x).source := by
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)] at hsymm_source
      exact hsymm_source
    have hsymm_base : (extChartAt I x).symm y ∈
        (trivializationAt E (TangentSpace I) x).baseSet := by
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source]
      exact hsymm_chart
    unfold DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE
    exact hchartCoeff_add ((extChartAt I x).symm y) hsymm_base i
  have hpartial_split : ∀ i : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
        (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x (X + Y) i y *
          chartDensityOnE (I := I) g x y) y₀ =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
        (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x X i y *
          chartDensityOnE (I := I) g x y) y₀ +
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
        (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x Y i y *
          chartDensityOnE (I := I) g x y) y₀ := by
    intro i
    unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
    have hev : (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x (X + Y) i y *
            chartDensityOnE (I := I) g x y) =ᶠ[𝓝 y₀]
        (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x X i y * chartDensityOnE (I := I) g x y +
          DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x Y i y * chartDensityOnE (I := I) g x y) := by
      filter_upwards [htarget_nhd] with y hy
      rw [hchartCoeffOnE_add y hy i]
      ring
    rw [hev.fderiv_eq]
    have hfX : DifferentiableAt ℝ
        (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x X i y * chartDensityOnE (I := I) g x y) y₀ := by
      have hsmooth :=
        (Local.chartCoeffOnE_mul_chartDensityOnE_contDiffOn (I := I) g x X i) y₀ hy₀_target
      exact (hsmooth.contDiffAt htarget_nhd).differentiableAt (by simp)
    have hfY : DifferentiableAt ℝ
        (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x Y i y * chartDensityOnE (I := I) g x y) y₀ := by
      have hsmooth :=
        (Local.chartCoeffOnE_mul_chartDensityOnE_contDiffOn (I := I) g x Y i) y₀ hy₀_target
      exact (hsmooth.contDiffAt htarget_nhd).differentiableAt (by simp)
    rw [fderiv_fun_add hfX hfY]
    rfl
  rw [show (∑ i : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
              (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x (X + Y) i y *
                chartDensityOnE (I := I) g x y) y₀) =
          ∑ i : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
              (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x X i y *
                chartDensityOnE (I := I) g x y) y₀ +
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
              (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x Y i y *
                chartDensityOnE (I := I) g x y) y₀) from
        Finset.sum_congr rfl (fun i _ => hpartial_split i)]
  rw [Finset.sum_add_distrib]
  rw [add_div]

theorem divergence_g_zero [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) :
    ∀ x : M, Local.Formula.divergenceG (I := I) g
      (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x = 0 := by
  intro x
  classical
  rw [Local.divergence_g_def, Local.localDivergence_def]
  have hbase : x ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source]
    exact mem_chart_source H x
  set y₀ : E := extChartAt I x x with hy₀_def
  have hxsrc : x ∈ (extChartAt I x).source := by
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]
    exact mem_chart_source H x
  have hy₀_target : y₀ ∈ (extChartAt I x).target :=
    (extChartAt I x).map_source hxsrc
  have htarget_open : IsOpen (extChartAt I x).target := isOpen_extChartAt_target (I := I) x
  have htarget_nhd : (extChartAt I x).target ∈ 𝓝 y₀ := htarget_open.mem_nhds hy₀_target
  have hchartCoeff_zero : ∀ z ∈ (trivializationAt E (TangentSpace I) x).baseSet,
      ∀ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) x
          (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) i z = 0 := by
    intro z hz i
    classical
    set T : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)) :=
      trivializationAt E (TangentSpace I) x
    have hzero : ((0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) z : E) = 0 := by
      change ((0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) z : E) = (0 : E)
      rfl
    have h0 : (T ⟨z, (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) z⟩).2 = 0 := by
      have h := (T.linear ℝ hz).map_zero
      change (T ⟨z, (0 : TangentSpace I z)⟩).2 = 0
      exact h
    unfold DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff
    rw [h0]
    simp
  have hchartCoeffOnE_zero : ∀ y ∈ (extChartAt I x).target,
      ∀ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x
          (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) i y = 0 := by
    intro y hy i
    have hsymm_source : (extChartAt I x).symm y ∈ (extChartAt I x).source :=
      (extChartAt I x).map_target hy
    have hsymm_chart : (extChartAt I x).symm y ∈ (chartAt H x).source := by
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)] at hsymm_source
      exact hsymm_source
    have hsymm_base : (extChartAt I x).symm y ∈
        (trivializationAt E (TangentSpace I) x).baseSet := by
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source]
      exact hsymm_chart
    unfold DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE
    exact hchartCoeff_zero _ hsymm_base i
  have hpartial_zero : ∀ i : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
        (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x
          (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) i y *
          chartDensityOnE (I := I) g x y) y₀ = 0 := by
    intro i
    unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
    have hev : (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x
            (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) i y *
            chartDensityOnE (I := I) g x y) =ᶠ[𝓝 y₀]
        (fun _ : E => (0 : ℝ)) := by
      filter_upwards [htarget_nhd] with y hy
      rw [hchartCoeffOnE_zero y hy i]
      ring
    rw [hev.fderiv_eq]
    rw [show (fun _ : E => (0 : ℝ)) = Function.const E (0 : ℝ) from rfl, fderiv_const]
    rfl
  rw [show (∑ i : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
              (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x
                (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) i y *
                chartDensityOnE (I := I) g x y) y₀) = 0 from
        Finset.sum_eq_zero (fun i _ => hpartial_zero i)]
  rw [zero_div]



end DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global
