import RankCount
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Ranking.Rows
open Content Finset
noncomputable section

def size : List ℕ → ℕ
  | [] => 0
  | a::ns => (a+1)+size ns

/-- Each possible first multiplicity is i+1; the finset representation
also makes the coefficient of each composition exactly one. -/
def contents : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n+1 => (univ : Finset (Fin (n+1))).biUnion
      (fun i => (contents (n-i.val)).image (List.cons i.val))
termination_by n => n
decreasing_by omega

theorem mem_contents (ns : List ℕ) (d : ℕ) : ns ∈ contents d ↔ size ns = d := by
  induction d using Nat.strong_induction_on generalizing ns with
  | h d ih =>
    cases d with
    | zero => cases ns <;> simp [contents,size]
    | succ n =>
      rw [contents]
      simp only [mem_biUnion,mem_univ,true_and,mem_image]
      constructor
      · rintro ⟨i,tail,h,rfl⟩
        have ht := (ih (n-i.val) (by omega) tail).mp h
        simp only [size]; omega
      · intro he
        cases ns with
        | nil => simp [size] at he
        | cons a tail =>
          simp only [size] at he
          let i : Fin (n+1) := ⟨a,by omega⟩
          refine ⟨i,tail,(ih _ (by dsimp [i]; omega) _).mpr ?_,rfl⟩
          dsimp [i]; omega

variable {R : Type} [CommRing R]
def row (t : R) (d b : ℕ) := ∑ ns ∈ contents d, backward t ns b

theorem row_zero (t : R) (b : ℕ) : row t 0 b = 1 := by simp [row,contents,backward]

/-- Auxiliary-variable recurrence of Theorem 6.1. This is an identity of
polynomials when R = ℤ[t] and t is its indeterminate. -/
theorem length_recurrence (t : R) (n b : ℕ) :
    row t (n+1) b = ∑ i : Fin (n+1),
      (((b+1).choose (i.val+1):R)*row t (n-i.val) b +
       t*(((b+1).choose i.val:R)*row t (n-i.val) (b+1) -
         (b.choose i.val:R)*row t (n-i.val) b)) := by
  unfold row
  rw [contents,Finset.sum_biUnion]
  · apply sum_congr rfl
    intro i _
    rw [sum_image (fun a _ b _ h => (List.cons.inj h).2)]
    simp only [backward,Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_sub]
  · intro i _ j _ h
    apply Finset.disjoint_left.mpr
    intro q hi hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,he⟩ := mem_image.mp hj
    exact h (Fin.ext (List.cons.inj he).1.symm)

#print axioms mem_contents
#print axioms length_recurrence
end
end Ranking.Rows
