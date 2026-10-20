import DifferentialGeometry.Geometry.Curvature.Sphere.ConstCurvature
import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.BlockInterface
import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.CurvatureBlock
import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.MEvolution

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis.Spectral
open scoped Manifold ContDiff Matrix BigOperators

private theorem normalizedWedge_fin_two :
    normalizedWedge
        (ContinuousLinearMap.proj (R := Real) (φ := fun _ : Fin 2 => Real) 0)
        (ContinuousLinearMap.proj (R := Real) (φ := fun _ : Fin 2 => Real) 1)
        ![![1, 0], ![0, 1]] = (1 / 2 : Real) := by
  rw [normalizedWedge_apply]
  change (1 / 2 : Real) * (1 * 1 - 0 * 0) = 1 / 2
  ring

private theorem normalizedWedge_fin_three :
    normalizedWedge
        (ContinuousLinearMap.proj (R := Real) (φ := fun _ : Fin 3 => Real) 0)
        (ContinuousLinearMap.proj (R := Real) (φ := fun _ : Fin 3 => Real) 2)
        ![![1, 0, 0], ![0, 0, 1]] = (1 / 2 : Real) := by
  rw [normalizedWedge_apply]
  change (1 / 2 : Real) * (1 * 1 - 0 * 0) = 1 / 2
  ring

private def rankOneGramY (_ : Fin 1) (a b : Fin 2) : Real :=
  ![![0, 1], ![-1, 0]] a b

private def rankOneGramX (_ : Fin 1) (a : Fin 2) : Real :=
  ![2, 3] a

private def rankOneGramU (a b : Fin 2) : Real :=
  ![![0, 1], ![-1, 0]] a b

private def rankOneGramW (a : Fin 2) : Real :=
  ![5, 7] a

private theorem rank_one_gram_regression :
    hamiltonGramQuadratic rankOneGramY rankOneGramX
        rankOneGramU rankOneGramW = 1089 ∧
      hamiltonGramReaction rankOneGramY rankOneGramX
        rankOneGramU rankOneGramW = 0 ∧
      hamiltonReactionPolynomial
        (hamiltonGramK rankOneGramY)
        (hamiltonGramP rankOneGramY rankOneGramX)
        (hamiltonGramM rankOneGramX)
        rankOneGramU rankOneGramW = 0 := by
  norm_num [hamiltonGramQuadratic, hamiltonGramLinearTerm,
    hamiltonGramReaction, hamiltonReactionPolynomial, hamiltonGramK,
    hamiltonGramP, hamiltonGramM, rankOneGramY, rankOneGramX,
    rankOneGramU, rankOneGramW, Fin.sum_univ_two]

private def rankDeficientGramY (r a b : Fin 2) : Real :=
  ![![![0, 1], ![-1, 0]], ![![0, 2], ![-2, 0]]] r a b

private def rankDeficientGramX (r a : Fin 2) : Real :=
  ![![1, 0], ![0, 1]] r a

private def rankDeficientGramU (a b : Fin 2) : Real :=
  ![![0, 1], ![-1, 0]] a b

private def rankDeficientGramW (a : Fin 2) : Real :=
  ![3, 5] a

private theorem rank_deficient_gram_regression :
    hamiltonGramQuadratic rankDeficientGramY rankDeficientGramX
        rankDeficientGramU rankDeficientGramW = 106 ∧
      hamiltonGramReaction rankDeficientGramY rankDeficientGramX
        rankDeficientGramU rankDeficientGramW = 338 ∧
      hamiltonReactionPolynomial
        (hamiltonGramK rankDeficientGramY)
        (hamiltonGramP rankDeficientGramY rankDeficientGramX)
        (hamiltonGramM rankDeficientGramX)
        rankDeficientGramU rankDeficientGramW = 338 := by
  norm_num [hamiltonGramQuadratic, hamiltonGramLinearTerm,
    hamiltonGramReaction, hamiltonReactionPolynomial, hamiltonGramK,
    hamiltonGramP, hamiltonGramM, rankDeficientGramY, rankDeficientGramX,
    rankDeficientGramU, rankDeficientGramW, Fin.sum_univ_two]

private def kronecker {n : Nat} (a b : Fin n) : Real :=
  if a = b then 1 else 0

private def roundTwoCurvature (k : Real) (a b c d : Fin 2) : Real :=
  k * (kronecker a d * kronecker b c - kronecker a c * kronecker b d)

private def roundTwoRicci (k : Real) (a b : Fin 2) : Real :=
  k * kronecker a b

private def cylinderProjection (a b : Fin 3) : Real :=
  if a = b ∧ a.val < 2 then 1 else 0

private def cylinderCurvature (k : Real) (a b c d : Fin 3) : Real :=
  k * (cylinderProjection a d * cylinderProjection b c -
    cylinderProjection a c * cylinderProjection b d)

private def cylinderRicci (k : Real) (a b : Fin 3) : Real :=
  k * cylinderProjection a b

private theorem flat_hamilton_evolution_regression
    (clock : HarnackClock) (a b c : Fin 2) :
    hamiltonPEvolutionReactionComponent
        (fun _ _ _ _ => 0) (fun _ _ => 0) (fun _ _ _ _ _ => 0)
        (fun _ _ _ => 0) a b c = 0 ∧
      hamiltonMComponent clock (fun _ _ _ _ => 0) (fun _ _ => 0)
        (fun _ _ => 0) a b = 0 ∧
      hamiltonMEvolutionReactionComponent clock
        (fun _ _ _ _ => 0) (fun _ _ => 0) (fun _ _ _ => 0)
        (fun _ _ _ _ => 0) (fun _ _ => 0) a b = 0 := by
  simp [hamiltonPEvolutionReactionComponent, hamiltonPComponent,
    hamiltonMComponent, hamiltonCurvatureRicciComponent,
    hamiltonMEvolutionReactionComponent]

private theorem roundTwo_hamiltonP_evolution_regression
    (k : Real) (a b c : Fin 2) :
    hamiltonPEvolutionReactionComponent
      (roundTwoCurvature k) (roundTwoRicci k) (fun _ _ _ _ _ => 0)
      (fun _ _ _ => 0) a b c = 0 := by
  simp [hamiltonPEvolutionReactionComponent, hamiltonPComponent]

private theorem roundTwo_hamiltonM_component_regression
    (clock : HarnackClock) (k : Real) (a b : Fin 2) :
    hamiltonMComponent clock (roundTwoCurvature k) (roundTwoRicci k)
        (fun _ _ => 0) a b =
      (k ^ 2 + k / (2 * clock.elapsed)) * kronecker a b := by
  fin_cases a <;> fin_cases b <;>
    simp [hamiltonMComponent, hamiltonCurvatureRicciComponent,
      roundTwoCurvature, roundTwoRicci, kronecker, Fin.sum_univ_two] <;>
    ring

private theorem roundTwo_hamiltonM_evolution_regression
    (clock : HarnackClock) (k : Real) (a b : Fin 2) :
    hamiltonMEvolutionReactionComponent clock
        (roundTwoCurvature k) (roundTwoRicci k) (fun _ _ _ => 0)
        (fun _ _ _ _ => 0) (fun _ _ => 0) a b =
      (4 * k ^ 3 + k ^ 2 / clock.elapsed -
        k / (2 * clock.elapsed ^ 2)) * kronecker a b := by
  fin_cases a <;> fin_cases b <;>
    simp [hamiltonMEvolutionReactionComponent, hamiltonMComponent,
      hamiltonCurvatureRicciComponent, hamiltonPComponent,
      roundTwoCurvature, roundTwoRicci, kronecker, Fin.sum_univ_two] <;>
    ring

private theorem cylinder_hamiltonP_evolution_regression
    (k : Real) (a b c : Fin 3) :
    hamiltonPEvolutionReactionComponent
      (cylinderCurvature k) (cylinderRicci k) (fun _ _ _ _ _ => 0)
      (fun _ _ _ => 0) a b c = 0 := by
  simp [hamiltonPEvolutionReactionComponent, hamiltonPComponent]

private theorem cylinder_hamiltonM_component_regression
    (clock : HarnackClock) (k : Real) (a b : Fin 3) :
    hamiltonMComponent clock (cylinderCurvature k) (cylinderRicci k)
        (fun _ _ => 0) a b =
      (k ^ 2 + k / (2 * clock.elapsed)) * cylinderProjection a b := by
  fin_cases a <;> fin_cases b <;>
    simp [hamiltonMComponent, hamiltonCurvatureRicciComponent,
      cylinderCurvature, cylinderRicci, cylinderProjection,
      Fin.sum_univ_three] <;>
    ring

private theorem cylinder_hamiltonM_evolution_regression
    (clock : HarnackClock) (k : Real) (a b : Fin 3) :
    hamiltonMEvolutionReactionComponent clock
        (cylinderCurvature k) (cylinderRicci k) (fun _ _ _ => 0)
        (fun _ _ _ _ => 0) (fun _ _ => 0) a b =
      (4 * k ^ 3 + k ^ 2 / clock.elapsed -
        k / (2 * clock.elapsed ^ 2)) * cylinderProjection a b := by
  rw [hamiltonMEvolutionReactionComponent]
  simp only [hamiltonPComponent, sub_self, add_zero, mul_zero,
    Finset.sum_const_zero]
  have hPsym : ∀ i j : Fin 3,
      cylinderProjection i j = cylinderProjection j i := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [cylinderProjection, eq_comm]
  have hPP : ∀ d e : Fin 3,
      (∑ c : Fin 3, cylinderProjection c d * cylinderProjection c e) =
        cylinderProjection d e := by
    intro d e
    fin_cases d <;> fin_cases e <;>
      simp [cylinderProjection, Fin.sum_univ_three]
  have hPPsum :
      (∑ c : Fin 3, ∑ d : Fin 3,
        cylinderProjection c d * cylinderProjection c d) = 2 := by
    calc
      (∑ c : Fin 3, ∑ d : Fin 3,
          cylinderProjection c d * cylinderProjection c d) =
          ∑ d : Fin 3, ∑ c : Fin 3,
            cylinderProjection c d * cylinderProjection c d :=
        Finset.sum_comm
      _ = ∑ d : Fin 3, cylinderProjection d d := by
        apply Finset.sum_congr rfl
        intro d _
        exact hPP d d
      _ = 2 := by
        rw [Fin.sum_univ_three]
        norm_num [cylinderProjection]
  have hCross : ∀ a b : Fin 3,
      (∑ c : Fin 3, ∑ d : Fin 3,
        cylinderProjection a d * cylinderProjection c b *
          cylinderProjection c d) = cylinderProjection a b := by
    intro a b
    calc
      (∑ c : Fin 3, ∑ d : Fin 3,
          cylinderProjection a d * cylinderProjection c b *
            cylinderProjection c d) =
          ∑ d : Fin 3, ∑ c : Fin 3,
            cylinderProjection a d * cylinderProjection c b *
              cylinderProjection c d := Finset.sum_comm
      _ = ∑ d : Fin 3,
            cylinderProjection a d *
              (∑ c : Fin 3,
                cylinderProjection c b * cylinderProjection c d) := by
        apply Finset.sum_congr rfl
        intro d _
        simp only [mul_assoc]
        rw [← Finset.mul_sum]
      _ = ∑ d : Fin 3,
            cylinderProjection a d * cylinderProjection b d := by
        apply Finset.sum_congr rfl
        intro d _
        rw [hPP b d]
      _ = ∑ d : Fin 3,
            cylinderProjection d a * cylinderProjection d b := by
        apply Finset.sum_congr rfl
        intro d _
        rw [hPsym a d, hPsym b d]
      _ = cylinderProjection a b := by
        simpa using hPP a b
  have hdist : ∀ (C : Real) (X Y : Fin 3 -> Real),
      (∑ i : Fin 3, C * (X i - Y i)) =
        C * ((∑ i : Fin 3, X i) - ∑ i : Fin 3, Y i) := by
    intro C X Y
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have hdist2 : ∀ (C : Real) (X Y : Fin 3 -> Fin 3 -> Real),
      (∑ c : Fin 3, ∑ d : Fin 3, C * (X c d - Y c d)) =
        C * ((∑ c : Fin 3, ∑ d : Fin 3, X c d) -
          ∑ c : Fin 3, ∑ d : Fin 3, Y c d) := by
    intro C X Y
    calc
      (∑ c : Fin 3, ∑ d : Fin 3, C * (X c d - Y c d)) =
          ∑ c : Fin 3,
            C * ((∑ d : Fin 3, X c d) - ∑ d : Fin 3, Y c d) := by
        apply Finset.sum_congr rfl
        intro c _
        exact hdist C (fun d => X c d) (fun d => Y c d)
      _ = C * ((∑ c : Fin 3, ∑ d : Fin 3, X c d) -
            ∑ c : Fin 3, ∑ d : Fin 3, Y c d) := by
        exact hdist C (fun c => ∑ d : Fin 3, X c d)
          (fun c => ∑ d : Fin 3, Y c d)
  have hmulsum : ∀ (C : Real) (X : Fin 3 -> Fin 3 -> Real),
      (∑ c : Fin 3, ∑ d : Fin 3, C * X c d) =
        C * ∑ c : Fin 3, ∑ d : Fin 3, X c d := by
    intro C X
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.mul_sum]
  have hdist3 : ∀ (C : Real)
      (X Y : Fin 3 -> Fin 3 -> Fin 3 -> Real),
      (∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
        C * (X c d e - Y c d e)) =
        C * ((∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, X c d e) -
          ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, Y c d e) := by
    intro C X Y
    calc
      (∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
          C * (X c d e - Y c d e)) =
          ∑ c : Fin 3, ∑ d : Fin 3,
            C * ((∑ e : Fin 3, X c d e) - ∑ e : Fin 3, Y c d e) := by
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro d _
        exact hdist C (fun e => X c d e) (fun e => Y c d e)
      _ = ∑ c : Fin 3,
            C * ((∑ d : Fin 3, ∑ e : Fin 3, X c d e) -
              ∑ d : Fin 3, ∑ e : Fin 3, Y c d e) := by
        apply Finset.sum_congr rfl
        intro c _
        exact hdist C (fun d => ∑ e : Fin 3, X c d e)
          (fun d => ∑ e : Fin 3, Y c d e)
      _ = C * ((∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, X c d e) -
            ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, Y c d e) := by
        exact hdist C (fun c => ∑ d : Fin 3, ∑ e : Fin 3, X c d e)
          (fun c => ∑ d : Fin 3, ∑ e : Fin 3, Y c d e)
  have hmulsum3 : ∀ (C : Real) (X : Fin 3 -> Fin 3 -> Fin 3 -> Real),
      (∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, C * X c d e) =
        C * ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, X c d e := by
    intro C X
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum]
  have hT1 :
      (∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
        cylinderProjection c d * cylinderProjection c e *
          cylinderProjection d e) = 2 := by
    calc
      (∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
          cylinderProjection c d * cylinderProjection c e *
            cylinderProjection d e) =
          ∑ d : Fin 3, ∑ e : Fin 3, ∑ c : Fin 3,
            cylinderProjection c d * cylinderProjection c e *
              cylinderProjection d e := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.sum_comm]
      _ = ∑ d : Fin 3, ∑ e : Fin 3,
            (∑ c : Fin 3,
              cylinderProjection c d * cylinderProjection c e) *
              cylinderProjection d e := by
        apply Finset.sum_congr rfl
        intro d _
        apply Finset.sum_congr rfl
        intro e _
        rw [← Finset.sum_mul]
      _ = ∑ d : Fin 3, ∑ e : Fin 3,
            cylinderProjection d e * cylinderProjection d e := by
        simp only [hPP]
      _ = 2 := hPPsum
  have hT2 : ∀ a b : Fin 3,
      (∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
        cylinderProjection c d * cylinderProjection c e *
          cylinderProjection a e * cylinderProjection d b) =
        cylinderProjection a b := by
    intro a b
    calc
      (∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
          cylinderProjection c d * cylinderProjection c e *
            cylinderProjection a e * cylinderProjection d b) =
          ∑ d : Fin 3, ∑ e : Fin 3, ∑ c : Fin 3,
            cylinderProjection c d * cylinderProjection c e *
              cylinderProjection a e * cylinderProjection d b := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.sum_comm]
      _ = ∑ d : Fin 3, ∑ e : Fin 3,
            (∑ c : Fin 3,
              cylinderProjection c d * cylinderProjection c e) *
              cylinderProjection a e * cylinderProjection d b := by
        apply Finset.sum_congr rfl
        intro d _
        apply Finset.sum_congr rfl
        intro e _
        rw [← Finset.sum_mul]
        rw [← Finset.sum_mul]
      _ = ∑ d : Fin 3, ∑ e : Fin 3,
            cylinderProjection d e * cylinderProjection a e *
              cylinderProjection d b := by
        simp only [hPP]
      _ = ∑ d : Fin 3,
            (∑ e : Fin 3,
              cylinderProjection d e * cylinderProjection a e) *
              cylinderProjection d b := by
        apply Finset.sum_congr rfl
        intro d _
        rw [← Finset.sum_mul]
      _ = ∑ d : Fin 3,
            cylinderProjection d a * cylinderProjection d b := by
        apply Finset.sum_congr rfl
        intro d _
        have hs : (∑ e : Fin 3,
            cylinderProjection d e * cylinderProjection a e) =
            cylinderProjection d a := by
          calc
            (∑ e : Fin 3,
                cylinderProjection d e * cylinderProjection a e) =
                ∑ e : Fin 3,
                  cylinderProjection e d * cylinderProjection e a := by
              apply Finset.sum_congr rfl
              intro e _
              rw [hPsym d e, hPsym a e]
            _ = cylinderProjection d a := hPP d a
        rw [hs]
      _ = cylinderProjection a b := by
        simpa using hPP a b
  have hCurv :
      (∑ c : Fin 3, ∑ d : Fin 3,
        cylinderCurvature k a c d b *
          hamiltonMComponent clock (cylinderCurvature k) (cylinderRicci k)
            (fun _ _ => 0) c d) =
      (k ^ 2 + k / (2 * clock.elapsed)) *
        (k * cylinderProjection a b) := by
    simp only [cylinder_hamiltonM_component_regression]
    calc
      (∑ c : Fin 3, ∑ d : Fin 3,
          cylinderCurvature k a c d b *
            ((k ^ 2 + k / (2 * clock.elapsed)) *
              cylinderProjection c d)) =
          ∑ c : Fin 3, ∑ d : Fin 3,
            ((k ^ 2 + k / (2 * clock.elapsed)) * k) *
              (cylinderProjection a b *
                (cylinderProjection c d * cylinderProjection c d) -
                cylinderProjection a d * cylinderProjection c b *
                  cylinderProjection c d) := by
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro d _
        simp only [cylinderCurvature]
        ring
      _ = ((k ^ 2 + k / (2 * clock.elapsed)) * k) *
            (cylinderProjection a b *
              (∑ c : Fin 3, ∑ d : Fin 3,
                cylinderProjection c d * cylinderProjection c d) -
              ∑ c : Fin 3, ∑ d : Fin 3,
                cylinderProjection a d * cylinderProjection c b *
                  cylinderProjection c d) := by
        rw [hdist2, hmulsum]
      _ = ((k ^ 2 + k / (2 * clock.elapsed)) * k) *
            (cylinderProjection a b * 2 - cylinderProjection a b) := by
        rw [hPPsum, hCross a b]
      _ = (k ^ 2 + k / (2 * clock.elapsed)) *
            (k * cylinderProjection a b) := by
        ring
  have hCubic :
      (∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
        cylinderRicci k c d * cylinderRicci k c e *
          cylinderCurvature k a d e b) =
      k ^ 3 * cylinderProjection a b := by
    simp only [cylinderRicci, cylinderCurvature]
    have hterm : ∀ c d e : Fin 3,
        (k * cylinderProjection c d) *
            (k * cylinderProjection c e) *
            (k * (cylinderProjection a b * cylinderProjection d e -
              cylinderProjection a e * cylinderProjection d b)) =
          k ^ 3 *
            (cylinderProjection a b *
                (cylinderProjection c d * cylinderProjection c e *
                  cylinderProjection d e) -
              cylinderProjection c d * cylinderProjection c e *
                cylinderProjection a e * cylinderProjection d b) := by
      intro c d e
      ring
    simp only [hterm]
    calc
      (∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
          k ^ 3 *
            (cylinderProjection a b *
                (cylinderProjection c d * cylinderProjection c e *
                  cylinderProjection d e) -
              cylinderProjection c d * cylinderProjection c e *
                cylinderProjection a e * cylinderProjection d b)) =
          k ^ 3 *
            ((∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
                cylinderProjection a b *
                  (cylinderProjection c d * cylinderProjection c e *
                    cylinderProjection d e)) -
              ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
                cylinderProjection c d * cylinderProjection c e *
                  cylinderProjection a e * cylinderProjection d b) := by
        rw [hdist3, hmulsum3]
      _ = k ^ 3 *
            (cylinderProjection a b * 2 - cylinderProjection a b) := by
        rw [hmulsum3, hT1, hT2 a b]
      _ = k ^ 3 * cylinderProjection a b := by
        ring
  rw [hCurv, hCubic]
  simp only [cylinderRicci]
  ring


private def formalExpanderP
    (R : Fin 2 -> Fin 2 -> Fin 2 -> Fin 2 -> Real)
    (F : Fin 2 -> Real) (a b c : Fin 2) : Real :=
  ∑ d, R a b c d * F d

private def formalExpanderM
    (R : Fin 2 -> Fin 2 -> Fin 2 -> Fin 2 -> Real)
    (F : Fin 2 -> Real) (a c : Fin 2) : Real :=
  -(∑ b, ∑ d, R a b c d * F b * F d)

private def formalExpanderU
    (F W : Fin 2 -> Real) (a b : Fin 2) : Real :=
  (1 / 2 : Real) * (W a * F b - W b * F a)

private theorem roundTwo_formalExpander_regression
    (k : Real) (F W : Fin 2 -> Real) :
    hamiltonQuadraticForm
        (fun a b c d => roundTwoCurvature k a b d c)
        (formalExpanderP (roundTwoCurvature k) F)
        (formalExpanderM (roundTwoCurvature k) F)
        (formalExpanderU F W) W = 0 ∧
      forall a b,
        hamiltonBlockSigma
          (fun i j l m => roundTwoCurvature k i j m l)
          (formalExpanderP (roundTwoCurvature k) F)
          (formalExpanderU F W) W a b = 0 := by
  constructor
  · simp [hamiltonQuadraticForm, roundTwoCurvature, kronecker,
      formalExpanderP, formalExpanderM, formalExpanderU, Fin.sum_univ_two]
    ring
  · intro a b
    fin_cases a <;> fin_cases b <;>
      simp [hamiltonBlockSigma, roundTwoCurvature, kronecker,
        formalExpanderP, formalExpanderU, Fin.sum_univ_two] <;>
      ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable {n : Nat} [Fact (Module.finrank Real E = n + 1)]

omit [FiniteDimensional Real E] in
private theorem roundMetric_curvature_pos_of_orthonormal
    (x : Metric.sphere (0 : E) 1)
    (X Y : TangentSpace (𝓡 n) x)
    (hXX : (roundMetric (E := E) (n := n)).inner x X X = 1)
    (hYY : (roundMetric (E := E) (n := n)).inner x Y Y = 1)
    (hXY : (roundMetric (E := E) (n := n)).inner x X Y = 0) :
    0 < Geometry.Curvature.metricRm04StandardAt
      (roundMetric (E := E) (n := n)) x X Y Y X := by
  rw [roundMetric_sec_value, hXX, hYY, hXY]
  norm_num

end DifferentialGeometry.PDE.RicciFlow
