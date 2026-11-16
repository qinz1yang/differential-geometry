module

public import DifferentialGeometry.Topology.ThreeManifold.StandardSphere.CliffordCoordinates
public import DifferentialGeometry.Topology.Surface.Recognition.SolidTorusSphereFacePartition

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusBall

def ofCoords (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  a • EuclideanSpace.single 0 (1 : ℝ) + b • EuclideanSpace.single 1 (1 : ℝ) +
    c • EuclideanSpace.single 2 (1 : ℝ)

@[simp] theorem ofCoords_zero (a b c : ℝ) : ofCoords a b c 0 = a := by
  simp [ofCoords]

@[simp] theorem ofCoords_one (a b c : ℝ) : ofCoords a b c 1 = b := by
  simp [ofCoords]

@[simp] theorem ofCoords_two (a b c : ℝ) : ofCoords a b c 2 = c := by
  simp [ofCoords]

def graphFirst (v : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨v 0, v 1⟩

def graphSecond (v : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨√(1 - ‖v‖ ^ 2), v 2⟩

theorem graph_norm {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ^ 2 ≤ 1) :
    ‖graphFirst v‖ ^ 2 + ‖graphSecond v‖ ^ 2 = 1 := by
  have h1 : ‖graphFirst v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [graphFirst, sq]
  have h2 : ‖graphSecond v‖ ^ 2 = (1 - ‖v‖ ^ 2) + v 2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [graphSecond]
    have := Real.sq_sqrt (sub_nonneg.mpr hv)
    nlinarith
  rw [h1, h2, DifferentialGeometry.Topology.Surface.norm_sq_three v]
  ring

theorem graphFirst_re (v : EuclideanSpace ℝ (Fin 3)) : (graphFirst v).re = v 0 := rfl

theorem graphFirst_im (v : EuclideanSpace ℝ (Fin 3)) : (graphFirst v).im = v 1 := rfl

theorem graphSecond_re (v : EuclideanSpace ℝ (Fin 3)) :
    (graphSecond v).re = √(1 - ‖v‖ ^ 2) := rfl

theorem graphSecond_im (v : EuclideanSpace ℝ (Fin 3)) : (graphSecond v).im = v 2 := rfl

def graphDefault : SphereCarrier.{0} := sphereOfPair 0 1 (by simp)

def graphMap (v : EuclideanSpace ℝ (Fin 3)) : SphereCarrier.{0} :=
  if h : ‖v‖ ^ 2 ≤ 1 then sphereOfPair (graphFirst v) (graphSecond v) (graph_norm h)
  else graphDefault

theorem graphMap_of_le {v : EuclideanSpace ℝ (Fin 3)} (h : ‖v‖ ^ 2 ≤ 1) :
    graphMap v = sphereOfPair (graphFirst v) (graphSecond v) (graph_norm h) := by
  rw [graphMap]
  split_ifs
  rfl

theorem sphereFirst_graphMap {v : EuclideanSpace ℝ (Fin 3)} (h : ‖v‖ ^ 2 ≤ 1) :
    sphereFirst (graphMap v) = graphFirst v := by
  rw [graphMap_of_le h, sphereFirst_sphereOfPair]

theorem sphereSecond_graphMap {v : EuclideanSpace ℝ (Fin 3)} (h : ‖v‖ ^ 2 ≤ 1) :
    sphereSecond (graphMap v) = graphSecond v := by
  rw [graphMap_of_le h, sphereSecond_sphereOfPair]

def graphInv (p : SphereCarrier.{0}) : EuclideanSpace ℝ (Fin 3) :=
  ofCoords (sphereFirst p).re (sphereFirst p).im (sphereSecond p).im

theorem norm_sq_graphInv (p : SphereCarrier.{0}) :
    ‖graphInv p‖ ^ 2 = 1 - (sphereSecond p).re ^ 2 := by
  rw [DifferentialGeometry.Topology.Surface.norm_sq_three]
  have h := norm_sphereFirst_sq_add p
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply] at h
  simp only [graphInv, ofCoords_zero, ofCoords_one, ofCoords_two]
  nlinarith

theorem contDiff_ofCoords :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ => ofCoords x.1 x.2.1 x.2.2) := by
  unfold ofCoords
  fun_prop

theorem contMDiff_graphInv :
    ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ graphInv := by
  have hre : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun p : SphereCarrier.{0} => (sphereFirst p).re) :=
    Complex.reCLM.contDiff.contMDiff.comp contMDiff_sphereFirst
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun p : SphereCarrier.{0} => (sphereFirst p).im) :=
    Complex.imCLM.contDiff.contMDiff.comp contMDiff_sphereFirst
  have him2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun p : SphereCarrier.{0} => (sphereSecond p).im) :=
    Complex.imCLM.contDiff.contMDiff.comp contMDiff_sphereSecond
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun p : SphereCarrier.{0} => fun i => graphInv p i) := by
    rw [contMDiff_pi_space]
    intro i
    fin_cases i
    · simpa [graphInv, ofCoords] using hre
    · simpa [graphInv, ofCoords] using him
    · simpa [graphInv, ofCoords] using him2
  have hE := (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contMDiff.comp hF
  rw [show ((EuclideanSpace.equiv (Fin 3) ℝ).symm ∘
      (fun p : SphereCarrier.{0} => fun i => (graphInv p).ofLp i)) = graphInv from by
    funext p
    rfl] at hE
  exact hE

theorem graphFirst_contDiff :
    ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => graphFirst v) := by
  have h : (fun v : EuclideanSpace ℝ (Fin 3) => graphFirst v) =
      fun v => (v 0 : ℝ) • (1 : ℂ) + (v 1 : ℝ) • Complex.I := by
    funext v
    apply Complex.ext <;> simp [graphFirst]
  rw [h]
  have h0 : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => v 0) :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => v 1) :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact (h0.smul contDiff_const).add (h1.smul contDiff_const)

theorem graphSecond_contDiffOn :
    ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => graphSecond v) (Metric.ball 0 1) := by
  have h : (fun v : EuclideanSpace ℝ (Fin 3) => graphSecond v) =
      fun v => (√(1 - ‖v‖ ^ 2) : ℝ) • (1 : ℂ) + (v 2 : ℝ) • Complex.I := by
    funext v
    apply Complex.ext <;> simp [graphSecond]
  rw [h]
  have h2 : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => v 2) :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hs : ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => √(1 - ‖v‖ ^ 2))
      (Metric.ball 0 1) := by
    intro v hv
    have hpos : 0 < 1 - ‖v‖ ^ 2 := by
      have : ‖v‖ < 1 := by simpa using hv
      nlinarith [norm_nonneg v]
    have hin : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => 1 - ‖v‖ ^ 2) v :=
      (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffAt
    exact ((Real.contDiffAt_sqrt hpos.ne').comp v hin).contDiffWithinAt
  exact (hs.smul contDiffOn_const).add (h2.contDiffOn.smul contDiffOn_const)

def graphChart :
    PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) SphereCarrier.{0} ∞ where
  toFun := graphMap
  invFun := graphInv
  source := Metric.ball 0 1
  target := {p | 0 < (sphereSecond p).re}
  map_source' := by
    intro v hv
    have hv1 : ‖v‖ < 1 := by simpa using hv
    have hle : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    change 0 < (sphereSecond (graphMap v)).re
    rw [sphereSecond_graphMap hle, graphSecond_re]
    exact Real.sqrt_pos.mpr (by nlinarith [norm_nonneg v])
  map_target' := by
    intro p hp
    change 0 < (sphereSecond p).re at hp
    have h := norm_sq_graphInv p
    have : ‖graphInv p‖ < 1 := by
      by_contra hcon
      replace hcon := not_lt.mp hcon
      nlinarith [norm_nonneg (graphInv p)]
    simpa using this
  left_inv' := by
    intro v hv
    have hv1 : ‖v‖ < 1 := by simpa using hv
    have hle : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    change graphInv (graphMap v) = v
    ext i
    fin_cases i
    · simp [graphInv, sphereFirst_graphMap hle]
      rfl
    · simp [graphInv, sphereFirst_graphMap hle]
      rfl
    · simp [graphInv, sphereSecond_graphMap hle]
      rfl
  right_inv' := by
    intro p hp
    change 0 < (sphereSecond p).re at hp
    have hsq := norm_sq_graphInv p
    have hle : ‖graphInv p‖ ^ 2 ≤ 1 := by nlinarith
    change graphMap (graphInv p) = p
    apply sphere_ext
    · rw [sphereFirst_graphMap hle]
      apply Complex.ext <;> simp [graphFirst, graphInv]
    · rw [sphereSecond_graphMap hle]
      apply Complex.ext
      · simp only [graphSecond_re, hsq]
        rw [show 1 - (1 - (sphereSecond p).re ^ 2) = (sphereSecond p).re ^ 2 by ring]
        exact Real.sqrt_sq hp.le
      · simp [graphSecond, graphInv]
  open_source := Metric.isOpen_ball
  open_target := isOpen_lt continuous_const
    (Complex.continuous_re.comp contMDiff_sphereSecond.continuous)
  contMDiffOn_toFun := by
    refine contMDiffOn_of_sphereFirst_sphereSecond Metric.isOpen_ball ?_ ?_
    · refine (graphFirst_contDiff.contMDiff.contMDiffOn).congr ?_
      intro v hv
      have hv1 : ‖v‖ < 1 := by simpa using hv
      exact sphereFirst_graphMap (by nlinarith [norm_nonneg v])
    · refine (graphSecond_contDiffOn.contMDiffOn).congr ?_
      intro v hv
      have hv1 : ‖v‖ < 1 := by simpa using hv
      exact sphereSecond_graphMap (by nlinarith [norm_nonneg v])
  contMDiffOn_invFun := contMDiff_graphInv.contMDiffOn

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusBall
