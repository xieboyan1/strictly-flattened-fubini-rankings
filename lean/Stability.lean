import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The local complex-variable argument in Theorem 4.2, before taking its
real specialization. The input g'/g is represented by the scalar L. -/
namespace Ranking.Stability
open Complex

private theorem ne_of_upper {z : ℂ} (h : 0 < z.im) : z ≠ 0 := by
  rintro rfl
  simp at h

theorem inv_neg_im {z : ℂ} (h : 0 < z.im) : z⁻¹.im < 0 := by
  rw [Complex.inv_im]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos h) (Complex.normSq_pos.mpr (ne_of_upper h))

theorem log_sum_im {ι : Type*} (s : Finset ι) (r : ι → ℂ) (x : ℂ)
    (hx : 0 < x.im) (hr : ∀ i ∈ s, (r i).im ≤ 0) :
    (∑ i ∈ s, (x-r i)⁻¹).im ≤ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Complex.add_im]
    have hi' := hr i (by simp)
    have hxi : 0 < (x-r i).im := by rw [Complex.sub_im]; linarith
    exact add_nonpos (inv_neg_im hxi).le (ih (fun j hj => hr j (by simp [hj])))

theorem shift_nonzero {z L : ℂ} (hz : 0 < z.im) (hL : L.im ≤ 0) :
    1 + z*L ≠ 0 := by
  intro h
  have hzn := ne_of_upper hz
  have e : L = -z⁻¹ := by
    apply mul_left_cancel₀ hzn
    rw [mul_neg, mul_inv_cancel₀ hzn]
    exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h)
  rw [e,Complex.neg_im] at hL
  linarith [inv_neg_im hz]

private theorem shifted_upper (a : ℝ) (ha : 0 ≤ a) {x z : ℂ}
    (hx : 0 < x.im) (hz : 0 < z.im) : 0 < (x - (a:ℂ)/z).im := by
  rw [div_eq_mul_inv, Complex.sub_im, Complex.im_ofReal_mul]
  linarith [mul_nonpos_of_nonneg_of_nonpos ha (inv_neg_im hz).le]

/-- The expression in the manuscript after logarithmic differentiation and
division by x^(a-1)g. The full differential step is this expression times
that nonzero factor, for L = g'/g. -/
theorem differential_factor_nonzero (a : ℝ) (ha : 1 ≤ a) {x z L : ℂ}
    (hx : 0 < x.im) (hz : 0 < z.im) (hL : L.im ≤ 0) :
    x*(1+z*L) + (a:ℂ)*(z-(((a:ℂ)-1)/x+L)) ≠ 0 := by
  have hxn := ne_of_upper hx
  have hzn := ne_of_upper hz
  have h1 := shifted_upper a (by linarith) hx hz
  have h2 := shifted_upper a (by linarith) hz hx
  have hprod : x*z-(a:ℂ) ≠ 0 := by
    intro h
    apply ne_of_upper h1
    field_simp
    exact h
  have him : (L + (((a:ℂ)-1)/x) + (x-(a:ℂ)/z)⁻¹ + (z-(a:ℂ)/x)⁻¹).im < 0 := by
    have hr : (((a:ℂ)-1)/x).im ≤ 0 := by
      have eq : (a:ℂ)-1 = ((a-1:ℝ):ℂ) := by simp
      rw [eq,div_eq_mul_inv,Complex.im_ofReal_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (inv_neg_im hx).le
    simp only [Complex.add_im]
    linarith [inv_neg_im h1, inv_neg_im h2]
  have fac : x*(1+z*L) + (a:ℂ)*(z-(((a:ℂ)-1)/x+L)) =
      (x*z-(a:ℂ))*(L+(((a:ℂ)-1)/x)+(x-(a:ℂ)/z)⁻¹+(z-(a:ℂ)/x)⁻¹) := by
    have hzx : z*x-(a:ℂ) ≠ 0 := by simpa [mul_comm z x] using hprod
    field_simp
    ring
  rw [fac]
  apply mul_ne_zero hprod
  intro h
  rw [h,Complex.zero_im] at him
  exact (lt_irrefl 0) him

#print axioms log_sum_im
#print axioms shift_nonzero
#print axioms differential_factor_nonzero
end Ranking.Stability
