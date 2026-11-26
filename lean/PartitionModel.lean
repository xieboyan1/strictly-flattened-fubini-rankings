import Layers
import Mathlib.Data.Finset.Sort

namespace Ranking.PartitionModel
open Finset Layers
noncomputable section

abbrev Family := Finset (Finset ℕ)
def candidates (d : ℕ) := (range d).powerset.filter (fun A => 2 ≤ A.card)
def free (d : ℕ) (C : Family) := range d \ C.biUnion id
def singletonCount (d : ℕ) (C : Family) := (free d C).card
def Compatible (C : Family) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, A ≠ B → Disjoint A B

/-- Value labels are 0,...,d-1. Sort each block, move its minimum to the
    end, and read the blocks by increasing minimum. -/
def permWord (d : ℕ) (C : Family) : List ℕ :=
  let filled := C ∪ (free d C).image (fun i => {i})
  let words := filled.toList.map (fun b => b.sort (· ≤ ·))
  let ordered := words.mergeSort (fun x y => (x.head?.getD 0) ≤ (y.head?.getD 0))
  ordered.flatMap (fun b => match b with | [] => [] | z::zs => zs++[z])

def partitionWeight (d : ℕ) (C : Family) : ℝ := by
  classical
  exact if Compatible C then
    (2:ℝ)^((range (d-1)).filter (fun i =>
      (permWord d C).idxOf (i+1) < (permWord d C).idxOf i)).card else 0

theorem invalid_superfamily (d : ℕ) (C D : Family) (h : C ⊆ D)
    (hz : partitionWeight d C = 0) : partitionWeight d D = 0 := by
  classical
  by_cases hd : Compatible D
  · have hc : Compatible C := fun A hA B hB he => hd A (h hA) B (h hB) he
    simp [partitionWeight,hc] at hz
  · simp [partitionWeight,hd]

def entry (d k : ℕ) := mass (candidates d) k (partitionWeight d)
def marked (d k : ℕ) (w : Family → ℝ) := birth (candidates d) k w
def layer (d k : ℕ) (w : Family → ℝ) := stratum (candidates d) k (singletonCount d) w

theorem partition_signed_sum (d k : ℕ) :
    (∑ s ∈ ((candidates d).powersetCard k).image (singletonCount d),
       ((k+2:ℝ)*layer d k (marked d k (partitionWeight d)) s -
        layer d k (marked d k (marked d (k+1) (partitionWeight d))) s)) =
      (k+1:ℝ)*(k+2)*(entry d (k+1)-entry d (k+2)) :=
  signed_layers _ _ _ _

theorem partition_variance_iff (d k : ℕ) (hp : 0 < entry d k) :
    let w := partitionWeight d
    let E := fun f : Family → ℝ =>
      (∑ C ∈ (candidates d).powersetCard k, w C*f C)/entry d k
    let G := fun C => marked d k w C / w C
    let H := fun C => marked d k (marked d (k+1) w) C / w C
    E (fun C => (G C-E G)^2) ≤ E (fun C => G C^2-H C) + (E G)^2/(k+1) ↔
      entry d k * entry d (k+2) ≤ (entry d (k+1))^2 :=
  variance_test _ _ _ (invalid_superfamily d) hp

#print axioms partition_signed_sum
#print axioms partition_variance_iff
end
end Ranking.PartitionModel
