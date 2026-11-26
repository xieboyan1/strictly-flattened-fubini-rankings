import Alphabet
import Content

namespace Ranking.RankCount
open Blocks Alphabet Content Polynomial
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S]

def coord (R : Type) [CommRing R] (a : ℕ) : (n : ℕ) → ℕ → Tower R n
  | 0, _ => (1:R)
  | n+1, z => if z = a then X else C (coord R (a+1) n z)

private theorem mapped_prod (f : R →+* S) (v : ℕ → R) (ys : List ℕ) :
    (ys.map (fun z => 1 + f (v z))).prod = f ((ys.map (fun z => 1 + v z)).prod) := by
  induction ys with
  | nil => simp
  | cons y ys ih => simp [ih]

private theorem natural_product (f : R →+* S) (u : ℕ → R) (t : R) (ys : List ℕ) :
    productForm (fun z => f (u z)) (f t) ys = f (productForm u t ys) := by
  induction ys with
  | nil => simp [productForm]
  | cons y ys ih =>
    simp only [productForm,List.map_cons,List.prod_cons,ih,mapped_prod,map_mul,map_add,map_one,map_sub]

private theorem product_congr (ys : List ℕ) (u v : ℕ → R) (t : R)
    (h : ∀ z ∈ ys, u z = v z) : productForm u t ys = productForm v t ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have hm : (y::ys).map (fun z => 1+u z) = (y::ys).map (fun z => 1+v z) :=
      List.map_congr_left (fun z hz => by rw [h z hz])
    simp only [productForm,hm,h y (by simp),ih (fun z hz => h z (by simp [hz]))]

private theorem coords_tail (a n : ℕ) {z : ℕ} (h : z ∈ List.range' (a+1) n) :
    coord R a (n+1) z = C (coord R (a+1) n z) := by
  have hz := (List.mem_range'_1.mp h).1
  simp [coord,show z ≠ a by omega]

private theorem slot_identity (a n : ℕ) :
    ((List.range' a n).map (fun z => 1 + coord R a n z)).prod = slots R n := by
  induction n generalizing a with
  | zero => change (1:R) = 1; rfl
  | succ n ih =>
    change (1+coord R a (n+1) a) *
      ((List.range' (a+1) n).map (fun z => 1+coord R a (n+1) z)).prod = _
    have ht : (List.range' (a+1) n).map (fun z => 1+coord R a (n+1) z) =
        (List.range' (a+1) n).map (fun z => 1+C (coord R (a+1) n z)) :=
      List.map_congr_left (fun _ hz => by rw [coords_tail a n hz])
    rw [ht,mapped_prod (C : Tower R n →+* Polynomial (Tower R n)) (coord R (a+1) n),ih]
    simp [coord,slots]

private theorem product_identity (a n : ℕ) (t : R) :
    productForm (coord R a n) (lift t n) (List.range' a n) = blockProduct t n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have htail := product_congr (List.range' (a+1) n) _ _ (lift t (n+1))
      (fun z hz => coords_tail (R:=R) a n hz)
    change (1+coord R a (n+1) a*(1+lift t (n+1)*
      (((List.range' a (n+1)).map (fun z => 1+coord R a (n+1) z)).prod-1))) *
      productForm (coord R a (n+1)) (lift t (n+1)) (List.range' (a+1) n) = _
    rw [htail,slot_identity]
    change (_ : Polynomial (Tower R n)) *
      productForm (fun z => C (coord R (a+1) n z)) (C (lift t n)) _ = _
    rw [natural_product,ih]
    simp [coord,slots,blockProduct,lift,map_sub,map_mul,map_one]
    ring

/-- Literal multiplicity test, with no shift on the word counts. -/
def hasContent : List ℕ → ℕ → List ℕ → Bool
  | [], _, _ => true
  | e::ns, a, w => (w.count a == e+1) && hasContent ns (a+1) w

private theorem ignore_earlier (a n : ℕ) {z : ℕ} (h : z < a) :
    coord R a n z = 1 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have hh : z ≠ a := by omega
    simp only [coord,if_neg hh,ih (a+1) (by omega),map_one]

private theorem word_monomial (a n : ℕ) (w : List ℕ) :
    mon (coord R a (n+1)) w =
      C (mon (coord R (a+1) n) w) * X^(w.count a) := by
  induction w with
  | nil => simp [mon]
  | cons z w ih =>
    change coord R a (n+1) z * mon (coord R a (n+1)) w =
      C (coord R (a+1) n z * mon (coord R (a+1) n) w) * X^((z::w).count a)
    rw [ih]
    by_cases hz : z=a
    · subst z
      simp [coord, ignore_earlier (R:=R) (a+1) n (Nat.lt_succ_self a),pow_succ]
      ring
    · simp [coord,hz,Ne.symm hz,List.count_cons]
      ring

private theorem extract_word (ns : List ℕ) (a : ℕ) (w : List ℕ) (t : R) (r : ℕ) :
    extract ns (mon (coord R a ns.length) w * (lift t ns.length)^r) =
      if hasContent ns a w then t^r else 0 := by
  induction ns generalizing a with
  | nil =>
    have hm : mon (coord R a 0) w = (1:R) := by induction w <;> simp_all [mon,coord]
    change mon (coord R a 0) w * (lift t 0)^r = t^r
    rw [hm,one_mul]
    rfl
  | cons e ns ih =>
    let n := ns.length
    change extract ns (Polynomial.coeff (R := Tower R n)
      (mon (coord R a (n+1)) w * (lift t (n+1))^r) (e+1)) = _
    rw [word_monomial]
    change extract ns ((C (mon (coord R (a+1) n) w) * X^(w.count a) *
      C (lift t n)^r).coeff (e+1)) = _
    have rearr : C (mon (coord R (a+1) n) w) * X^(w.count a) * C (lift t n)^r =
        C (mon (coord R (a+1) n) w * (lift t n)^r)*X^(w.count a) := by
      simp only [map_mul,map_pow]; ring
    rw [rearr,coeff_C_mul,coeff_X_pow]
    by_cases h : w.count a = e+1
    · simp [h,ih,hasContent,n]
    · have ez (xs : List ℕ) : extract xs (0 : Tower R xs.length) = 0 := by
        induction xs with
        | nil => rfl
        | cons e xs ih =>
          change extract xs ((0 : Polynomial (Tower R xs.length)).coeff (e+1)) = _
          rw [coeff_zero,ih]
      simp [h,Ne.symm h,ez,hasContent]

private theorem extract_sum {β : Type} (ns : List ℕ) (xs : List β) (f : β → Tower R ns.length) :
    extract ns (xs.map f).sum = (xs.map (fun w => extract ns (f w))).sum := by
  induction xs with
  | nil =>
    have h := extract_add ns (0 : Tower R ns.length) 0
    simp only [add_zero] at h
    exact (add_right_inj (extract ns (0 : Tower R ns.length))).mp (by simpa using h)
  | cons w ws ih => simp [extract_add,ih]

theorem fixed_content_count (ns : List ℕ) (t : R) :
    let words := (layouts (List.range' 1 ns.length)).map word
    (words.map (fun w => if hasContent ns 1 w then t^(heads 0 w).length else 0)).sum =
      backward t ns 0 := by
  dsimp only
  have sorted (a n : ℕ) : (List.range' a n).Pairwise (· < ·) := by
    induction n generalizing a with
    | zero => exact .nil
    | succ n ih =>
      exact List.pairwise_cons.mpr ⟨fun z hz => by
        have := (List.mem_range'_1.mp hz).1; omega,ih (a+1)⟩
  have pos : ∀ z ∈ List.range' 1 ns.length, 0 < z :=
    fun _ hz => (List.mem_range'_1.mp hz).1
  have h := congrArg (extract ns) (word_inventory (coord R 1 ns.length)
    (lift t ns.length) (List.range' 1 ns.length) (sorted _ _) pos)
  rw [extract_sum,product_identity] at h
  simp only [extract_word] at h
  rw [h]
  simpa using (product_recurrence ns t 0)

#print axioms fixed_content_count

/-- The worked example in Section 4 as a polynomial identity, not values at
sample points. The run statistic records the number of runs after the first. -/
theorem worked_polynomial (t : R) :
    backward t [1,2,3,0,0,0,0] 0 = 256*t^3+113*t^4+3*t^5 := by
  norm_num [backward,Nat.choose]
  ring

#print axioms worked_polynomial
end
end Ranking.RankCount
