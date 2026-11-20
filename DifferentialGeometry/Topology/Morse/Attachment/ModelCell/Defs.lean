module

public import DifferentialGeometry.Topology.Morse.NormalForm.Local
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

public section

namespace DifferentialGeometry.Topology.Morse

open Filter

open scoped _root_.Topology

noncomputable section

namespace CellAttachment

@[expose] def negIdx {n k : ℕ} (hk : k ≤ n) (i : Fin k) : Fin n :=
  Fin.castLE hk i

@[expose] def posIdx {n k : ℕ} (hk : k ≤ n) (j : Fin (n - k)) : Fin n :=
  ⟨k + j, by omega⟩

@[expose] def morseNormalForm {n k : ℕ} (hk : k ≤ n) (c : ℝ) (y : MorseModel n) : ℝ :=
  c + (1 / 2) * (∑ i : Fin k, - (y (negIdx hk i)) ^ 2 +
    ∑ j : Fin (n - k), (y (posIdx hk j)) ^ 2)

@[expose] def cellMap {n k : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    MorseModel n :=
  fun i => if h : i.val < k then r * x ⟨i.val, h⟩ else 0

@[expose] def negPart {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i : Fin k => y (negIdx hk i))

@[expose] def posPart {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) : EuclideanSpace ℝ (Fin (n - k)) :=
  WithLp.toLp 2 (fun j : Fin (n - k) => y (posIdx hk j))

@[expose] def recombine {n k : ℕ} (hk : k ≤ n) (a : EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin (n - k))) : MorseModel n :=
  fun i => if h : i.val < k then a ⟨i.val, h⟩ else b ⟨i.val - k, by
    have hkle : k ≤ i.val := le_of_not_gt h
    have hi : i.val < n := i.isLt
    omega⟩

abbrev morseNorm (n : ℕ) (y : MorseModel n) : ℝ :=
  ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖

end CellAttachment

end
end DifferentialGeometry.Topology.Morse
