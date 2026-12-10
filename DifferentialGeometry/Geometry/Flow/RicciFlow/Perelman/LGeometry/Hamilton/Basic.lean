module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.TraceDensity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Ray.TerminalVariation
public import DifferentialGeometry.Analysis.Integration.WeightedIdentity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Ricci.Equation.Norm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Estimates.Kinetic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Ray.ActionIntegrability
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.CutLocus.Minimizer.Domain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

section normedSpaceCompatibility

attribute [-instance] InnerProductSpace.toNormedSpace

open _root_.Bundle Set
open scoped _root_.Manifold ContDiff _root_.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open MeasureTheory

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

noncomputable def lHamilton
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T tau : Real)
    (x : M) (X : TangentSpace I x) : Real :=
  let g := S.metric (T - tau)
  laplacian (I := I) (leviCivitaConnection (I := I) g) g
      (S.scalar (T - tau)) x +
    2 * normSq0S (I := I) g x 2 (S.ricci (T - tau) x) -
    S.scalar (T - tau) x / tau -
    2 * g.inner x
      (gradientFun (I := I) g (S.scalar (T - tau)) x) X +
    2 * S.ricciAt (T - tau) x (vec2 X X)

omit [InnerProductSpace Real E] in
omit [SigmaCompactSpace M] in
theorem lHamilton_eq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T tau : Real)
    (ht : T - tau ∈ D.regular) (x : M) (X : TangentSpace I x) :
    lHamilton S T tau x X =
      -deriv (fun r : Real ↦ S.scalar (T - r) x) tau -
        S.scalar (T - tau) x / tau -
        2 * (S.metric (T - tau)).inner x
          (gradientFun (I := I) (S.metric (T - tau))
            (S.scalar (T - tau)) x) X +
        2 * S.ricciAt (T - tau) x (vec2 X X) := by
  let G := DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S
  have hbase :=
    (scalarEvolution_of_isSolution (I := I) S hS G
      (fun _ ↦ rfl) (fun _ ↦ rfl) ⟨T - tau, ht⟩ x).hasDerivAt
      (D.regular_mem_nhds ht)
  have hsub : HasDerivAt (fun r : Real ↦ T - r) (-1) tau := by
    have h :=
      (hasDerivAt_const (x := tau) (c := T)).sub (hasDerivAt_id (x := tau))
    have hfun : (fun _ : Real ↦ T) - id = fun r : Real ↦ T - r := by
      funext r
      rfl
    rw [hfun] at h
    simpa only [zero_sub] using h
  have hrev := hbase.comp tau hsub
  have hderiv :
      deriv (fun r : Real ↦ S.scalar (T - r) x) tau =
        -(laplacian (I := I) (leviCivitaConnection (I := I)
              (S.metric (T - tau))) (S.metric (T - tau))
            (S.scalar (T - tau)) x +
          2 * normSq0S (I := I) (S.metric (T - tau)) x 2
            (S.ricci (T - tau) x)) := by
    have h :
        deriv (fun r : Real ↦ S.scalar (T - r) x) tau =
          (laplacian (I := I) (leviCivitaConnection (I := I)
                (S.metric (T - tau))) (S.metric (T - tau))
              (S.scalar (T - tau)) x +
            2 * normSq0S (I := I) (S.metric (T - tau)) x 2
              (S.ricci (T - tau) x)) * (-1) := by
      have hr := hrev.deriv
      change deriv (fun r : Real ↦ S.scalar (T - r) x) tau = _ at hr
      simpa only [G, Family.laplacianAt, DifferentialGeometry.Geometry.Metric.Family.flowG, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family,
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, leviCivitaConnection] using hr
    calc
      deriv (fun r : Real ↦ S.scalar (T - r) x) tau = _ := h
      _ = _ := by ring
  rw [hderiv]
  unfold lHamilton
  ring

noncomputable def lHamSq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (alpha : Real → M) (s : Real) : Real :=
  let t := T - s ^ 2
  let x := alpha s
  let g := S.metric t
  let A := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s
  s ^ 4 *
      (laplacian (I := I) (leviCivitaConnection (I := I) g) g (S.scalar t) x +
        2 * normSq0S (I := I) g x 2 (S.ricci t x)) -
    s ^ 2 * S.scalar t x -
    s ^ 3 * g.inner x (gradientFun (I := I) g (S.scalar t) x) A +
    (s ^ 2 / 2) * S.ricciAt t x (vec2 A A)

omit [InnerProductSpace Real E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem lHamSq_eq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (alpha : Real → M) (s : Real) (X : TangentSpace I (alpha s))
    (hA : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s = (2 * s) • X) :
    lHamSq S T alpha s =
      s ^ 4 * lHamilton S T (s ^ 2) (alpha s) X := by
  by_cases hs : s = 0
  · subst s
    simp [lHamSq, lHamilton]
  let t := T - s ^ 2
  let x := alpha s
  let g := S.metric t
  have hinner :
      g.inner x (gradientFun (I := I) g (S.scalar t) x) ((2 * s) • X) =
        (2 * s) * g.inner x
          (gradientFun (I := I) g (S.scalar t) x) X := by
    rw [(g.inner x (gradientFun (I := I) g (S.scalar t) x)).map_smul]
    rfl
  have hfun :
      vec2 (I := I) ((2 * s) • X) ((2 * s) • X) =
        fun i : Fin 2 ↦ (2 * s) • vec2 (I := I) X X i := by
    funext i
    fin_cases i <;> simp [vec2]
  have hric :
      S.ricciAt t x (vec2 (I := I) ((2 * s) • X) ((2 * s) • X)) =
        (2 * s) ^ 2 * S.ricciAt t x (vec2 (I := I) X X) := by
    rw [hfun]
    have hmap := (S.ricciAt t x).map_smul_univ
      (fun _ : Fin 2 ↦ 2 * s) (vec2 (I := I) X X)
    simpa [Fin.prod_univ_two, pow_two, smul_eq_mul] using hmap
  simp only [lHamSq, lHamilton]
  rw [hA, show T - s ^ 2 = t from rfl,
    show alpha s = x from rfl, hinner, hric]
  field_simp [hs]
  ring

omit [InnerProductSpace Real E] in
omit [SigmaCompactSpace M] in
theorem lScalar_path_deriv
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real)
    (alpha : Real → M) {s : Real}
    (ht : T - s ^ 2 ∈ D.regular)
    (halpha : MDifferentiableAt (modelWithCornersSelf Real Real) I alpha s) :
    HasDerivAt (fun r : Real ↦ S.scalar (T - r ^ 2) (alpha r))
      (-2 * s *
          (laplacian (I := I) (leviCivitaConnection (I := I)
              (S.metric (T - s ^ 2))) (S.metric (T - s ^ 2))
              (S.scalar (T - s ^ 2)) (alpha s) +
            2 * normSq0S (I := I) (S.metric (T - s ^ 2))
              (alpha s) 2 (S.ricci (T - s ^ 2) (alpha s))) +
        (S.metric (T - s ^ 2)).inner (alpha s)
          (gradientFun (I := I) (S.metric (T - s ^ 2))
            (S.scalar (T - s ^ 2)) (alpha s))
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s)) s := by
  let time : Real → Real := fun r ↦ T - r ^ 2
  let F : Real × M → Real := fun p ↦ S.scalar p.1 p.2
  let J : Real → Real × M := fun r ↦ (time r, alpha r)
  have hFmd : MDifferentiableAt
      ((modelWithCornersSelf Real Real).prod I)
      (modelWithCornersSelf Real Real) F (J s) := by
    have hnh : D.regular ×ˢ (Set.univ : Set M) ∈ nhds (J s) := by
      apply (IsOpen.prod D.regular_isOpen isOpen_univ).mem_nhds
      exact ⟨by simpa only [J, time] using ht, Set.mem_univ _⟩
    exact ((scalar_joint (I := I) S hS).contMDiffAt hnh).mdifferentiableAt
      (by simp)
  have htimeC : ContMDiff (modelWithCornersSelf Real Real)
      (modelWithCornersSelf Real Real) ∞ time := by
    exact contMDiff_const.sub (contMDiff_id.pow 2)
  have htimeM : MDifferentiableAt (modelWithCornersSelf Real Real)
      (modelWithCornersSelf Real Real) time s :=
    htimeC.mdifferentiableAt (x := s) (by simp)
  have hJmd : MDifferentiableAt (modelWithCornersSelf Real Real)
      ((modelWithCornersSelf Real Real).prod I) J s := by
    exact htimeM.prodMk halpha
  have hcurve :=
    DifferentialGeometry.Analysis.Calculus.hasDerivAt_comp_mfderiv_along
      ((modelWithCornersSelf Real Real).prod I) F J s hFmd hJmd
  have htime : HasDerivAt time (-2 * s) s := by
    change HasDerivAt (fun r : Real ↦ T - r ^ 2) (-2 * s) s
    have h := (hasDerivAt_const (x := s) (c := T)).sub
      ((hasDerivAt_id (x := s)).pow 2)
    have hfun : (fun _ : Real ↦ T) - id ^ (2 : Nat) =
        fun r : Real ↦ T - r ^ 2 := by
      funext r
      rfl
    rw [hfun] at h
    exact h.congr_deriv (by simp only [id_eq]; ring)
  have hJderiv :
      (mfderiv (modelWithCornersSelf Real Real)
        ((modelWithCornersSelf Real Real).prod I) J s) 1 =
        ((-2 * s : Real), DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) := by
    have hJhas : HasMFDerivAt (modelWithCornersSelf Real Real)
        ((modelWithCornersSelf Real Real).prod I) J s
        ((mfderiv (modelWithCornersSelf Real Real)
            (modelWithCornersSelf Real Real) time s).prod
          (mfderiv (modelWithCornersSelf Real Real) I alpha s)) :=
      HasMFDerivAt.prodMk htimeM.hasMFDerivAt halpha.hasMFDerivAt
    rw [hJhas.mfderiv]
    change
      ((mfderiv (modelWithCornersSelf Real Real)
          (modelWithCornersSelf Real Real) time s) 1,
        (mfderiv (modelWithCornersSelf Real Real) I alpha s) 1) =
        ((-2 * s : Real), DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s)
    congr 1
    rw [mfderiv_eq_fderiv]
    change (fderiv Real time s) 1 = -2 * s
    rw [fderiv_apply_one_eq_deriv, htime.deriv]
  have hbase :=
    (scalarEvolution_of_isSolution (I := I) S hS (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S)
      (fun _ ↦ rfl) (fun _ ↦ rfl) ⟨T - s ^ 2, ht⟩ (alpha s)).hasDerivAt
      (D.regular_mem_nhds ht)
  apply hcurve.congr_deriv
  change NormedSpace.fromTangentSpace (F (J s))
      ((mfderiv ((modelWithCornersSelf Real Real).prod I)
        (modelWithCornersSelf Real Real) F (J s))
        ((mfderiv (modelWithCornersSelf Real Real)
          ((modelWithCornersSelf Real Real).prod I) J s) 1)) = _
  rw [hJderiv]
  have hsplit := mfderiv_prod_eq_add_apply
    (I := modelWithCornersSelf Real Real) (I' := I)
    (I'' := modelWithCornersSelf Real Real) (f := F)
    (p := J s)
    (v := ((-2 * s : Real), DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s)) hFmd
  have hlin :
      NormedSpace.fromTangentSpace (F (J s))
          (mfderiv (modelWithCornersSelf Real Real)
              (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
              (T - s ^ 2) (-2 * s) +
            mfderiv I (modelWithCornersSelf Real Real)
              (fun x : M ↦ F (T - s ^ 2, x)) (alpha s)
              (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s)) =
        NormedSpace.fromTangentSpace (F (J s))
            (mfderiv (modelWithCornersSelf Real Real)
              (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
              (T - s ^ 2) (-2 * s)) +
          NormedSpace.fromTangentSpace (F (J s))
            (mfderiv I (modelWithCornersSelf Real Real)
              (fun x : M ↦ F (T - s ^ 2, x)) (alpha s)
              (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s)) := by
    simp [NormedSpace.fromTangentSpace, map_add]
  have hsplit0 :
      mfderiv ((modelWithCornersSelf Real Real).prod I)
          (modelWithCornersSelf Real Real) F (J s)
          ((-2 * s : Real), DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) =
        mfderiv (modelWithCornersSelf Real Real)
            (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
            (T - s ^ 2) (-2 * s) +
          mfderiv I (modelWithCornersSelf Real Real)
            (fun x : M ↦ F (T - s ^ 2, x)) (alpha s)
            (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) := by
    exact hsplit
  have hsplitF := congrArg
    (NormedSpace.fromTangentSpace (F (J s))) hsplit0
  refine hsplitF.trans (hlin.trans ?_)
  congr 1
  · have hd :
        deriv (fun r : Real ↦ F (r, alpha s)) (T - s ^ 2) =
          NormedSpace.fromTangentSpace (F (J s))
            (mfderiv (modelWithCornersSelf Real Real)
              (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
              (T - s ^ 2) 1) := by
      rw [mfderiv_eq_fderiv]
      change deriv (fun r : Real ↦ F (r, alpha s)) (T - s ^ 2) =
        (fderiv Real (fun r : Real ↦ F (r, alpha s)) (T - s ^ 2)) 1
      rw [fderiv_apply_one_eq_deriv]
    calc
      NormedSpace.fromTangentSpace (F (J s))
          (mfderiv (modelWithCornersSelf Real Real)
            (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
            (T - s ^ 2) (-2 * s)) =
          (-2 * s) * NormedSpace.fromTangentSpace (F (J s))
            (mfderiv (modelWithCornersSelf Real Real)
              (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
              (T - s ^ 2) 1) := by
        have harg :
            mfderiv (modelWithCornersSelf Real Real)
                (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
                (T - s ^ 2) (-2 * s) =
              (-2 * s) •
                mfderiv (modelWithCornersSelf Real Real)
                  (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
                  (T - s ^ 2) 1 := by
          calc
            mfderiv (modelWithCornersSelf Real Real)
                (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
                (T - s ^ 2) (-2 * s) =
              mfderiv (modelWithCornersSelf Real Real)
                (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
                (T - s ^ 2) ((-2 * s) • (1 : Real)) := by
              exact congrArg
                (mfderiv (modelWithCornersSelf Real Real)
                  (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
                  (T - s ^ 2))
                (show (-2 * s : Real) = (-2 * s) • (1 : Real) by simp)
            _ = (-2 * s) •
                mfderiv (modelWithCornersSelf Real Real)
                  (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
                  (T - s ^ 2) 1 :=
              (mfderiv (modelWithCornersSelf Real Real)
                (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
                (T - s ^ 2)).map_smul (-2 * s) (1 : Real)
        calc
          NormedSpace.fromTangentSpace (F (J s))
              (mfderiv (modelWithCornersSelf Real Real)
                (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
                (T - s ^ 2) (-2 * s)) =
              NormedSpace.fromTangentSpace (F (J s))
                ((-2 * s) •
                  mfderiv (modelWithCornersSelf Real Real)
                    (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
                    (T - s ^ 2) 1) :=
            congrArg (NormedSpace.fromTangentSpace (F (J s))) harg
          _ = (-2 * s) * NormedSpace.fromTangentSpace (F (J s))
              (mfderiv (modelWithCornersSelf Real Real)
                (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
                (T - s ^ 2) 1) := by
            simpa only [smul_eq_mul] using
              (NormedSpace.fromTangentSpace (F (J s))).map_smul
                (-2 * s)
                ((mfderiv (modelWithCornersSelf Real Real)
                  (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
                  (T - s ^ 2)) 1)
      _ = -2 * s *
          (laplacian (I := I) (leviCivitaConnection (I := I)
              (S.metric (T - s ^ 2))) (S.metric (T - s ^ 2))
              (S.scalar (T - s ^ 2)) (alpha s) +
            2 * normSq0S (I := I) (S.metric (T - s ^ 2))
              (alpha s) 2 (S.ricci (T - s ^ 2) (alpha s))) := by
        rw [← hd]
        simpa only [F, Family.laplacianAt, DifferentialGeometry.Geometry.Metric.Family.flowG, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family,
          DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, leviCivitaConnection] using
          congrArg (fun q : Real ↦ (-2 * s) * q) hbase.deriv
  · have hinner := inner_gradientFun (I := I)
        (S.metric (T - s ^ 2)) (S.scalar (T - s ^ 2)) (alpha s)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s)
    symm
    rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv] at hinner
    simpa only [F, J, time] using hinner

omit [InnerProductSpace Real E] in
omit [SigmaCompactSpace M] in
theorem lTrace_deriv
    [NeZero (Module.finrank Real E)]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real)
    (alpha : Real → M)
    (P : Fin (Module.finrank Real E) → ∀ r, TangentSpace I (alpha r))
    (s : Real)
    (ht : T - s ^ 2 ∈ D.regular)
    (halpha : MDifferentiableAt (modelWithCornersSelf Real Real) I alpha s)
    (hDP : ∀ i,
      covDerivAlong (I := I) (S.metric (T - s ^ 2)) alpha (P i) s =
        (-2 * s) • ricciSharp (I := I) (S.metric (T - s ^ 2))
          (alpha s) (P i s))
    (hON : ∀ i j,
      (S.metric (T - s ^ 2)).inner (alpha s) (P i s) (P j s) =
        if i = j then 1 else 0) :
    HasDerivAt
      (fun r : Real ↦ r ^ 3 * S.scalar (T - r ^ 2) (alpha r))
      (-lHamSq S T alpha s -
        (s ^ 2 * ∑ i : Fin (Module.finrank Real E),
            lRegularizedIndexIntegrand S T alpha (P i) (P i) s -
          2 * s ^ 2 * S.scalar (T - s ^ 2) (alpha s))) s := by
  have hR := lScalar_path_deriv S hS T alpha ht halpha
  have hF := (hasDerivAt_pow 3 s).mul hR
  have htrace := lRegularizedIndexIntegrand_trace S T alpha P s hDP hON
  apply hF.congr_deriv
  rw [htrace]
  simp only [lHamSq, DifferentialGeometry.Geometry.Metric.Family.ricciNorm]
  ring

noncomputable def lK
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (alpha : Real → M) (b : Real) : Real :=
  2 * ∫ s in (0 : Real)..b, lHamSq S T alpha s

omit [InnerProductSpace Real E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem lK_sq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (gamma : Real → M) (b : Real) (hb : 0 ≤ b) :
    lK S T (squareReparametrization gamma) b =
      ∫ rho in (0 : Real)..b ^ 2,
        rho * Real.sqrt rho *
          lHamilton S T rho (gamma rho) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma rho) := by
  let k : Real → Real := fun rho ↦
    rho * Real.sqrt rho *
      lHamilton S T rho (gamma rho) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma rho)
  have hsub :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (g := k) (f := fun s : Real ↦ s ^ 2)
      (f' := fun s : Real ↦ 2 * s) (a := (0 : Real)) (b := b)
      (continuous_id.pow 2).continuousOn
      (by
        intro s _hs
        simpa using hasDerivAt_pow 2 s)
      (by
        intro s hs
        rw [min_eq_left hb, max_eq_right hb] at hs
        exact mul_nonneg (by norm_num) hs.1.le)
  have hpoint : ∀ s ∈ Set.uIcc (0 : Real) b,
      2 * lHamSq S T (squareReparametrization gamma) s =
        (k ∘ fun r : Real ↦ r ^ 2) s * (2 * s) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst s
      simp [lHamSq, k]
    · have hsI : s ∈ Set.Icc (0 : Real) b := by
        simpa only [Set.uIcc_of_le hb] using hs
      have hspos : 0 < s := lt_of_le_of_ne hsI.1 (Ne.symm hs0)
      rw [lHamSq_eq S T (squareReparametrization gamma) s
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma (s ^ 2))
        (lVelocity_squareReparametrization_of_pos (I := I) gamma s hspos)]
      simp only [k, Function.comp_apply, squareReparametrization, Real.sqrt_sq hspos.le]
      ring
  rw [lK, ← intervalIntegral.integral_const_mul]
  calc
    (∫ s in (0 : Real)..b, 2 * lHamSq S T (squareReparametrization gamma) s) =
        ∫ s in (0 : Real)..b, (k ∘ fun r : Real ↦ r ^ 2) s * (2 * s) := by
      exact intervalIntegral.integral_congr hpoint
    _ = ∫ rho in (0 : Real)..b ^ 2, k rho := by
      simpa [k] using hsub

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] in
omit [SigmaCompactSpace M] in
theorem lLagMul_deriv
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real)
    {alpha : Real → M} {J : Set Real} {x : M}
    {Z : TangentSpace I x}
    (halpha : IsLRegularizedCurveOn S D T alpha J x Z)
    {s : Real} (hs : s ∈ J) :
    HasDerivAt (fun r ↦ r * lRegularizedLagrangian S T alpha r)
      (lRegularizedLagrangian S T alpha s - 4 * lHamSq S T alpha s) s := by
  let R : Real → Real := fun r ↦ S.scalar (T - r ^ 2) (alpha r)
  let U : Real → Real := lRegularizedSpeedSq S T alpha
  let F : Real → Real := fun r ↦ r ^ 3 * R r + (r / 4) * U r
  have hR := lScalar_path_deriv S hS T alpha
    (halpha.2.2 s hs).1 (halpha.2.2 s hs).2.1
  have hU := hasDerivAt_lRegularizedSpeedSq (I := I) S hS T halpha hs
  have hF : HasDerivAt F (lRegularizedLagrangian S T alpha s / 2 -
      2 * lHamSq S T alpha s) s := by
    have hout := ((hasDerivAt_pow 3 s).mul hR).add
      (((hasDerivAt_id s).div_const 4).mul hU)
    apply hout.congr_deriv
    simp only [id_eq, lRegularizedLagrangian, lRegularizedSpeedSq, lHamSq]
    ring
  have hscaled := hF.const_mul 2
  have hfun : (fun r ↦ 2 * F r) =
      fun r ↦ r * lRegularizedLagrangian S T alpha r := by
    funext r
    simp only [F, R, U, lRegularizedLagrangian, lRegularizedSpeedSq]
    ring
  rw [hfun] at hscaled
  apply hscaled.congr_deriv
  ring

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] in
omit [SigmaCompactSpace M] in
theorem lK_energy_eq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real)
    {alpha : Real → M} {x : M} {Z : TangentSpace I x}
    (b : Real)
    (halpha : IsLRegularizedCurveOn S D T alpha (Set.uIcc (0 : Real) b) x Z)
    (hLag : IntervalIntegrable (lRegularizedLagrangian S T alpha)
      MeasureTheory.volume 0 b)
    (hHam : IntervalIntegrable (lHamSq S T alpha)
      MeasureTheory.volume 0 b) :
    lK S T alpha b =
      (lRegularizedAction S T alpha 0 b - b * lRegularizedLagrangian S T alpha b) / 2 := by
  have hu : ContinuousOn
      (fun s => s * lRegularizedLagrangian S T alpha s) (uIcc 0 b) :=
    HasDerivAt.continuousOn (fun s hs => lLagMul_deriv S hS T halpha hs)
  have hInt :=
    DifferentialGeometry.Analysis.Integration.integral_sub_four_mul_eq_boundary_of_hasDerivAt_mul
      (L := lRegularizedLagrangian S T alpha) (H := lHamSq S T alpha)
      hu hLag hHam (fun s hs => lLagMul_deriv S hS T halpha
        (by simpa only [uIcc] using Ioo_subset_Icc_self hs))
  rw [intervalIntegral.integral_sub hLag (hHam.const_mul 4),
    intervalIntegral.integral_const_mul, zero_mul, sub_zero] at hInt
  rw [lRegularizedAction, lK]
  linarith only [hInt]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] in
omit [SigmaCompactSpace M] in
theorem lRayHam_int
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real)
    (x : M) (Z : TangentSpace I x) {b : Real}
    (hb : 0 < b) (hbdom : b ∈ lRegularizedDomain S D T x Z) :
    IntervalIntegrable
      (lHamSq S T (lRegularizedCurve S D T x Z)) MeasureTheory.volume 0 b := by
  let U : Set Real := lRegularizedDomain S D T x Z
  let alpha : Real → M := lRegularizedCurve S D T x Z
  let z : E := Z
  let F : Real → Real := fun s ↦ s * lRegularizedLagrangian S T alpha s
  have hpair : ContDiff Real ∞ (fun s : Real ↦ (z, s)) :=
    contDiff_const.prodMk contDiff_id
  have hlag : ContDiffOn Real ∞ (lRegularizedLagrangian S T alpha) U := by
    change ContDiffOn Real ∞
      ((fun q : E × Real ↦
        lRegularizedLagrangian S T (fun s ↦ lRegularizedCurve S D T x q.1 s) q.2) ∘
          fun s : Real ↦ (z, s)) U
    exact (contDiffOn_lRegularizedLagrangian_lRegularizedCurve S hS T x).comp hpair.contDiffOn
      (fun s (hs : s ∈ U) ↦ by
        change s ∈ lRegularizedDomain S D T x z
        change s ∈ lRegularizedDomain S D T x Z at hs
        exact hs)
  have hF : ContDiffOn Real ∞ F U := by
    simpa only [F, id_eq] using contDiff_id.contDiffOn.mul hlag
  have hUopen : IsOpen U := by
    simpa only [U] using lRegularizedDomain_isOpen S T x Z
  have hseg : Set.Icc (0 : Real) b ⊆ U := by
    intro s hs
    simpa only [U] using lRegularizedDomain_segment S T x Z hbdom hs.1 hs.2
  have hFdcont : ContinuousOn (deriv F) (Set.Icc (0 : Real) b) :=
    (hF.continuousOn_deriv_of_isOpen hUopen (by simp)).mono hseg
  have hFdint : IntervalIntegrable (deriv F)
      MeasureTheory.volume 0 b :=
    hFdcont.intervalIntegrable_of_Icc hb.le
  have hLagInt : IntervalIntegrable (lRegularizedLagrangian S T alpha)
      MeasureTheory.volume 0 b := by
    simpa only [alpha] using intervalIntegrable_lRegularizedLagrangian_lRegularizedCurve S hS T x Z hb hbdom
  have hright : IntervalIntegrable
      (fun s ↦ (lRegularizedLagrangian S T alpha s - deriv F s) / 4)
      MeasureTheory.volume 0 b := (hLagInt.sub hFdint).div_const 4
  have hgeo := lRegularizedCurve_isLRegularizedCurveOn (I := I) S hS T x Z hb hbdom
  refine hright.congr ?_
  intro s hs
  have hs' : s ∈ Set.Ioc (0 : Real) b := by
    simpa only [Set.uIoc_of_le hb.le] using hs
  have hsIcc : s ∈ Set.Icc (0 : Real) b := ⟨hs'.1.le, hs'.2⟩
  have hpoint := (lLagMul_deriv S hS T hgeo
    (by simpa only [Set.uIcc_of_le hb.le] using hsIcc)).deriv
  have hpoint' : deriv F s =
      lRegularizedLagrangian S T alpha s - 4 * lHamSq S T alpha s := by
    simpa only [F, alpha] using hpoint
  change (lRegularizedLagrangian S T alpha s - deriv F s) / 4 =
    lHamSq S T alpha s
  rw [hpoint']
  ring

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] in
omit [SigmaCompactSpace M] in
theorem lK_ray_energy
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real)
    (x : M) (Z : TangentSpace I x) {b : Real}
    (hb : 0 < b) (hbdom : b ∈ lRegularizedDomain S D T x Z) :
    lK S T (lRegularizedCurve S D T x Z) b =
      (lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 b -
        b * lRegularizedLagrangian S T (lRegularizedCurve S D T x Z) b) / 2 := by
  exact lK_energy_eq S hS T b
    (lRegularizedCurve_isLRegularizedCurveOn (I := I) S hS T x Z hb hbdom)
    (intervalIntegrable_lRegularizedLagrangian_lRegularizedCurve S hS T x Z hb hbdom)
    (lRayHam_int S hS T x Z hb hbdom)

end normedSpaceCompatibility

end DifferentialGeometry.RicciFlow.Perelman

noncomputable section
open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.Perelman

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem integral_lHamSq_eq_boundary_of_geodesic
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (α : ℝ → M) {a b : ℝ} (hab : a ≤ b)
    (hgeo : IsLRegularizedGeodesicOn S D T α (Ioo a b))
    (hcont : ContinuousOn (lRegularizedLagrangian S T α) (Icc a b))
    (hHam : IntervalIntegrable (lHamSq S T α) volume a b) :
    4 * ∫ r in a..b, lHamSq S T α r =
      lRegularizedAction S T α a b -
        (b * lRegularizedLagrangian S T α b - a * lRegularizedLagrangian S T α a) := by
  have hcurve : IsLRegularizedCurveOn S D T α (Ioo a b) (α 0)
      ((1 / 2 : ℝ) • DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) α 0) := by
    refine ⟨rfl, ?_, hgeo⟩
    rw [two_smul, ← add_smul]
    norm_num
  have hu : ContinuousOn (fun s => s * lRegularizedLagrangian S T α s) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_id.mul hcont
  have hLag : IntervalIntegrable (lRegularizedLagrangian S T α) volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hInt :=
    DifferentialGeometry.Analysis.Integration.integral_sub_four_mul_eq_boundary_of_hasDerivAt_mul
      (L := lRegularizedLagrangian S T α) (H := lHamSq S T α)
      hu hLag hHam (fun r hr => by
        rw [min_eq_left hab, max_eq_right hab] at hr
        exact lLagMul_deriv S hS T hcurve hr)
  rw [intervalIntegral.integral_sub hLag (hHam.const_mul 4),
    intervalIntegral.integral_const_mul] at hInt
  rw [lRegularizedAction]
  linarith only [hInt]

end DifferentialGeometry.RicciFlow.Perelman
end

noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.RicciFlow.Perelman

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {D D' : Analysis.TimeInterval.RealTimeInterval}

private theorem lRegularizedLagrangian_eq_of_localPullMetric_of_eventuallyEq
    (g : SmoothRiemannianMetric I M) (Q : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N))
    (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f) (T s : ℝ)
    (hmetric : g = localPullMetric (Q.metric (T - s ^ 2)) f hf)
    {α : ℝ → M} {β : ℝ → N} (hα : MDifferentiableAt 𝓘(ℝ, ℝ) I α s)
    (hmatch : β =ᶠ[𝓝 s] f ∘ α) :
    (1 / 2 : ℝ) * g.inner (α s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) α s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) α s) +
      2 * s ^ 2 * metricScalarAt g (α s) = lRegularizedLagrangian Q T β s := by
  have hpoint := hmatch.self_of_nhds
  have hvel : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) β s = mfderiv I I f (α s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) α s) := by
    unfold DifferentialGeometry.Geometry.Metric.Defs.lVelocity
    rw [hmatch.mfderiv_eq, mfderiv_comp s ((hf _).contMDiffAt.mdifferentiableAt (by simp)) hα]
    rfl
  unfold lRegularizedLagrangian DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar
  rw [hmetric, localPullMetric_inner, metricScalarAt_localPull, hpoint, hvel]
  rfl

private theorem sum_boundary_of_matching {n : ℕ} (left right : Fin (n + 1) → ℝ)
    (hmatch : ∀ i : Fin n, right i.castSucc = left i.succ) :
    (∑ i, (right i - left i)) = right (Fin.last n) - left 0 := by
  let L : ℕ → ℝ := fun k => if h : k < n + 1 then left ⟨k, h⟩ else 0
  have hL0 : L 0 = left 0 := by
    dsimp only [L]
    rw [dite_eq_left (Nat.succ_pos n)]
    rfl
  have hLn : L n = left (Fin.last n) := by
    dsimp only [L]
    rw [dite_eq_left (Nat.lt_succ_self n)]
    rfl
  have hmid : (∑ i : Fin n, (right i.castSucc - left i.castSucc)) =
      ∑ i : Fin n, (L ((i : ℕ) + 1) - L (i : ℕ)) := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [L]
    rw [dite_eq_left (Nat.lt_succ_of_lt i.isLt), dite_eq_left (Nat.succ_lt_succ i.isLt), hmatch i]
    rfl
  rw [Fin.sum_univ_castSucc, hmid,
    Fin.sum_univ_eq_sum_range (fun k => L (k + 1) - L k) n,
    Finset.sum_range_sub L n, hLn, hL0]
  ring

theorem sum_integral_lHamSq_eq_boundary_of_local_isometries
    {n : ℕ} (M : Fin (n + 1) → Type*)
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    (D : Fin (n + 1) → Analysis.TimeInterval.RealTimeInterval)
    (S : (i : Fin (n + 1)) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M i))
    (hS : ∀ i, IsSolutionOn (S i) (D i)) (T : ℝ)
    (t : Fin (n + 2) → ℝ) (ht : Monotone t)
    (α : (i : Fin (n + 1)) → ℝ → M i)
    (hgeo : ∀ i, IsLRegularizedGeodesicOn (S i) (D i) T (α i) (Ioo (t i.castSucc) (t i.succ)))
    (hLag : ∀ i, ContinuousOn (lRegularizedLagrangian (S i) T (α i)) (Icc (t i.castSucc) (t i.succ)))
    (hHam : ∀ i, IntervalIntegrable (lHamSq (S i) T (α i)) volume (t i.castSucc) (t i.succ))
    (X : Fin n → Type*) [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
    [∀ i, IsManifold I ∞ (X i)] [∀ i, T2Space (X i)]
    (g : (i : Fin n) → SmoothRiemannianMetric I (X i))
    (η : (i : Fin n) → ℝ → X i)
    (leftMap : (i : Fin n) → X i → M i.castSucc)
    (rightMap : (i : Fin n) → X i → M i.succ)
    (hleft : ∀ i, IsLocalDiffeomorph I I ∞ (leftMap i))
    (hright : ∀ i, IsLocalDiffeomorph I I ∞ (rightMap i))
    (hmetricLeft : ∀ i : Fin n,
      g i =
        localPullMetric ((S i.castSucc).metric (T - (t i.castSucc.succ) ^ 2)) (leftMap i) (hleft i))
    (hmetricRight : ∀ i : Fin n,
      g i =
        localPullMetric ((S i.succ).metric (T - (t i.castSucc.succ) ^ 2)) (rightMap i) (hright i))
    (hη : ∀ i : Fin n, MDifferentiableAt 𝓘(ℝ, ℝ) I (η i) (t i.castSucc.succ))
    (hmatchLeft : ∀ i : Fin n, α i.castSucc =ᶠ[𝓝 (t i.castSucc.succ)] (leftMap i) ∘ η i)
    (hmatchRight : ∀ i : Fin n, α i.succ =ᶠ[𝓝 (t i.castSucc.succ)] (rightMap i) ∘ η i) :
    4 * (∑ i : Fin (n + 1), ∫ r in t i.castSucc..t i.succ, lHamSq (S i) T (α i) r) =
      (∑ i : Fin (n + 1), lRegularizedAction (S i) T (α i) (t i.castSucc) (t i.succ)) -
        (t (Fin.last (n + 1)) * lRegularizedLagrangian (S (Fin.last n)) T (α (Fin.last n)) (t (Fin.last (n + 1))) -
          t 0 * lRegularizedLagrangian (S 0) T (α 0) (t 0)) := by
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun i _ => integral_lHamSq_eq_boundary_of_geodesic (S i) (hS i) T (α i)
      (ht i.castSucc_le_succ) (hgeo i) (hLag i) (hHam i))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
  have hboundary := sum_boundary_of_matching
    (fun i : Fin (n + 1) => t i.castSucc * lRegularizedLagrangian (S i) T (α i) (t i.castSucc))
    (fun i : Fin (n + 1) => t i.succ * lRegularizedLagrangian (S i) T (α i) (t i.succ)) (by
      intro i
      have hclock : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
      rw [hclock]
      congr 1
      exact (lRegularizedLagrangian_eq_of_localPullMetric_of_eventuallyEq
        (g i) (S i.castSucc) (leftMap i) (hleft i) T (t i.castSucc.succ)
        (hmetricLeft i) (hη i) (hmatchLeft i)).symm.trans
          (lRegularizedLagrangian_eq_of_localPullMetric_of_eventuallyEq
            (g i) (S i.succ) (rightMap i) (hright i) T (t i.castSucc.succ)
            (hmetricRight i) (hη i) (hmatchRight i)))
  rw [hboundary] at hsum
  exact hsum

end DifferentialGeometry.RicciFlow.Perelman
end

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Set
open scoped _root_.Manifold ContDiff _root_.Topology

open DifferentialGeometry.Geometry.Curvature

universe u uE uH

section Attainment

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem lSpeedSq_lExp_eq_of_lLength_eq_lCost
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : Real) (x : M) {Z : TangentSpace I x} {tau : Real}
    (hdom : (Z, tau) ∈ lExpPosDom (I := I) S D T x)
    (hcost : lLength S T (fun r : Real => lExp S D T x Z r) 0 tau =
      lCost S T x (lExp S D T x Z tau) tau) :
    lSpeedSq S T (fun r : Real => lExp S D T x Z r) tau =
      redLength S T x (lExp S D T x Z tau) tau / tau -
        S.scalar (T - tau) (lExp S D T x Z tau) -
        lK S T (lRegularizedCurve S D T x Z) (Real.sqrt tau) /
          (tau * Real.sqrt tau) := by
  have htau : 0 < tau := ((mem_lExpPosDom S T x Z tau).1 hdom).1
  have hExpDom : tau ∈ lExpDomain S D T x Z :=
    ((mem_lExpPosDom S T x Z tau).1 hdom).2
  have hregDom : Real.sqrt tau ∈ lRegularizedDomain S D T x Z := hExpDom.2
  have hs : 0 < Real.sqrt tau := Real.sqrt_pos.2 htau
  have hlen :
      lLength S T (fun r : Real => lExp S D T x Z r) 0 tau =
        lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 (Real.sqrt tau) := by
    change lLength S T (squareRootReparametrization (lRegularizedCurve S D T x Z)) 0 tau = _
    exact lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T (lRegularizedCurve S D T x Z) tau htau.le
  have hact :
      lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 (Real.sqrt tau) =
        (2 * Real.sqrt tau) * redLength S T x (lExp S D T x Z tau) tau := by
    calc
      lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 (Real.sqrt tau) =
          lLength S T (fun r : Real => lExp S D T x Z r) 0 tau := hlen.symm
      _ = lCost S T x (lExp S D T x Z tau) tau := hcost
      _ = (2 * Real.sqrt tau) * redLength S T x (lExp S D T x Z tau) tau :=
        by
          dsimp only [redLength]
          field_simp [hs.ne']
  have hK := lK_ray_energy S hS T x Z hs hregDom
  rw [hact] at hK
  have hvel := lExp_velocity_sqrt (I := I) (D := D) S T x Z htau
  have hmetric :
      (S.metric (T - tau)).inner (lExp S D T x Z tau)
          ((2 * Real.sqrt tau) •
            DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun r : Real => lExp S D T x Z r) tau)
          ((2 * Real.sqrt tau) •
            DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun r : Real => lExp S D T x Z r) tau) =
        4 * tau *
          (S.metric (T - tau)).inner (lExp S D T x Z tau)
            (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun r : Real => lExp S D T x Z r) tau)
            (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun r : Real => lExp S D T x Z r) tau) := by
    calc
      _ = (2 * Real.sqrt tau) * (2 * Real.sqrt tau) *
          (S.metric (T - tau)).inner (lExp S D T x Z tau)
            (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun r : Real => lExp S D T x Z r) tau)
            (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun r : Real => lExp S D T x Z r) tau) :=
        metric_smul2 (I := I) (S.metric (T - tau))
          (2 * Real.sqrt tau)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun r : Real => lExp S D T x Z r) tau)
      _ = 4 * (Real.sqrt tau) ^ 2 *
          (S.metric (T - tau)).inner (lExp S D T x Z tau)
            (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun r : Real => lExp S D T x Z r) tau)
            (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun r : Real => lExp S D T x Z r) tau) := by
        ring
      _ = _ := by rw [Real.sq_sqrt htau.le]
  have hlag :
      lRegularizedLagrangian S T (lRegularizedCurve S D T x Z) (Real.sqrt tau) =
        2 * tau *
          (S.scalar (T - tau) (lExp S D T x Z tau) +
            lSpeedSq S T (fun r : Real => lExp S D T x Z r) tau) := by
    simp only [lRegularizedLagrangian]
    rw [show lRegularizedCurve S D T x Z (Real.sqrt tau) = lExp S D T x Z tau from rfl]
    rw [hvel, Real.sq_sqrt htau.le, hmetric]
    simp only [lSpeedSq]
    ring
  rw [hlag] at hK
  have hs0 : Real.sqrt tau ≠ 0 := hs.ne'
  field_simp [htau.ne', hs0]
  nlinarith [hK, Real.sq_sqrt htau.le]

end Attainment

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

theorem lSpeedSq_lExp_eq_of_mem_lMinDomain
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : Real) (x : M) {Z : TangentSpace I x} {tau : Real}
    (hmin : (Z, tau) ∈ lMinDomain S D T x) :
    lSpeedSq S T (fun r : Real => lExp S D T x Z r) tau =
      redLength S T x (lExp S D T x Z tau) tau / tau -
        S.scalar (T - tau) (lExp S D T x Z tau) -
        lK S T (lRegularizedCurve S D T x Z) (Real.sqrt tau) /
          (tau * Real.sqrt tau) :=
  lSpeedSq_lExp_eq_of_lLength_eq_lCost S hS T x
    ((mem_lMinDomain S T x Z tau).1 hmin).1
    ((mem_lMinDomain S T x Z tau).1 hmin).2

end DifferentialGeometry.RicciFlow.Perelman
end
