import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

/-! Iterated univariate polynomials implement multivariate coefficient
extraction without evaluating at sample points. The list ns represents
positive multiplicities ns[i]+1; the initial unique minimum is implicit. -/
namespace Ranking.Content
open Polynomial
noncomputable section

structure RingData where
  carrier : Type
  algebra : CommRing carrier

private def adjoining (S : RingData) : RingData :=
  letI := S.algebra
  ⟨Polynomial S.carrier, inferInstance⟩

def towerData (R : Type) [CommRing R] : ℕ → RingData
  | 0 => ⟨R,inferInstance⟩
  | n+1 => adjoining (towerData R n)

abbrev Tower (R : Type) [CommRing R] (n : ℕ) := (towerData R n).carrier
instance towerRing {R : Type} [CommRing R] (n : ℕ) : CommRing (Tower R n) :=
  (towerData R n).algebra

variable {R : Type} [CommRing R]

def lift (t : R) : (n : ℕ) → Tower R n
  | 0 => t
  | n+1 => C (lift t n)

/-- Product of (1+uᵢ) over the remaining alphabet. -/
def slots (R : Type) [CommRing R] : (n : ℕ) → Tower R n
  | 0 => (1:R)
  | n+1 => (1+X) * C (slots R n)

def blockProduct (t : R) : (n : ℕ) → Tower R n
  | 0 => (1:R)
  | n+1 =>
    let v := lift t n
    (1 + C (1-v)*X + C (v*slots R n)*X*(1+X)) * C (blockProduct t n)

def extract (ns : List ℕ) : Tower R ns.length → R :=
  match ns with
  | [] => id
  | a::rest => fun f => extract rest (Polynomial.coeff (R := Tower R rest.length) f (a+1))

theorem extract_add (ns : List ℕ) (f g : Tower R ns.length) :
    extract ns (f+g) = extract ns f + extract ns g := by
  induction ns with
  | nil => rfl
  | cons a rest ih =>
    change extract rest ((f+g : Polynomial _).coeff (a+1)) = _
    rw [coeff_add,ih]; rfl

theorem extract_smul (ns : List ℕ) (c : R) (f : Tower R ns.length) :
    extract ns (lift c ns.length * f) = c * extract ns f := by
  induction ns with
  | nil => rfl
  | cons a rest ih =>
    change Polynomial (Tower R rest.length) at f
    change extract rest ((C (lift c rest.length) * f).coeff (a+1)) = _
    rw [coeff_C_mul,ih]; rfl

private theorem lift_nat (c : ℕ) (n : ℕ) : lift (c:R) n = (c : Tower R n) := by
  induction n with
  | zero => rfl
  | succ n ih => change C (lift (c:R) n) = _; rw [ih]; exact map_natCast _ _

private theorem lift_sub (c e : R) (n : ℕ) : lift (c-e) n = lift c n - lift e n := by
  induction n with
  | zero => rfl
  | succ n ih => change C (lift (c-e) n) = _; rw [ih,map_sub]; rfl

private theorem lift_mul (c e : R) (n : ℕ) : lift (c*e) n = lift c n * lift e n := by
  induction n with
  | zero => rfl
  | succ n ih => change C (lift (c*e) n) = _; rw [ih,map_mul]; rfl

def backward (t : R) : List ℕ → ℕ → R
  | [], _ => 1
  | a::rest, b =>
    let same := backward t rest b
    (b+1).choose (a+1) * same +
      t * ((b+1).choose a * backward t rest (b+1) - b.choose a * same)

private theorem strip {A : Type} [CommRing A] (v s P : A) (a b : ℕ) :
    (((1+X)*C s)^b * ((1+C (1-v)*X+C (v*s)*X*(1+X))*C P)).coeff (a+1) =
      (b.choose (a+1):A)*(s^b*P) + ((1-v)*b.choose a)*(s^b*P) +
      (v*(b+1).choose a)*(s^(b+1)*P) := by
  have h : (((1+X)*C s)^b * ((1+C (1-v)*X+C (v*s)*X*(1+X))*C P)) =
      C (s^b*P)*(1+X)^b + C ((1-v)*(s^b*P))*((1+X)^b*X) +
      C (v*(s^(b+1)*P))*((1+X)^(b+1)*X) := by
    simp only [mul_pow, pow_succ, map_mul, map_pow]
    ring
  rw [h]
  simp only [coeff_add,coeff_C_mul,coeff_mul_X,coeff_one_add_X_pow]
  ring

/-- The coefficient of the full product is the backward recurrence, for
every list of positive multiplicities, auxiliary slot count, and parameter
in any commutative ring (in particular the polynomial ring ℤ[t]). -/
theorem product_recurrence (ns : List ℕ) (t : R) (b : ℕ) :
    extract ns (slots R ns.length ^ b * blockProduct t ns.length) = backward t ns b := by
  induction ns generalizing b with
  | nil =>
    change (1:R)^b * 1 = 1
    simp
  | cons a rest ih =>
    let n := rest.length
    change extract rest (((((1+X)*C (slots R n))^b) *
      ((1+C (1-lift t n)*X+C (lift t n*slots R n)*X*(1+X))*C (blockProduct t n))).coeff (a+1)) = _
    rw [strip,extract_add,extract_add]
    have one : lift (1:R) n = 1 := by simpa using (lift_nat (R:=R) 1 n)
    rw [← lift_nat (R:=R) (b.choose (a+1)) n, ← lift_nat (R:=R) (b.choose a) n,
      ← lift_nat (R:=R) ((b+1).choose a) n, ← one, ← lift_sub, ← lift_mul, ← lift_mul]
    rw [extract_smul,extract_smul,extract_smul,ih,ih]
    simp only [backward,Nat.choose_succ_succ,Nat.cast_add]
    ring

#print axioms product_recurrence
end
end Ranking.Content
