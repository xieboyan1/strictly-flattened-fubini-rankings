import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Count one or two ordered additions of blocks with the weight of the final
family. Incompatible families can be assigned weight zero. A predecessor of
a disjoint family is disjoint, so no nonzero path can pass through an
incompatible predecessor. The layer statistic can be any natural number. -/
namespace Ranking.Layers
open Finset
variable {α : Type*} [DecidableEq α]

def mass (U : Finset α) (k : ℕ) (w : Finset α → ℝ) :=
  ∑ C ∈ U.powersetCard k, w C

def birth (U : Finset α) (k : ℕ) (w : Finset α → ℝ) (C : Finset α) :=
  ∑ D ∈ U.powersetCard (k+1), if C ⊆ D then w D else 0

theorem one_birth (U : Finset α) (k : ℕ) (w : Finset α → ℝ) :
    mass U k (birth U k w) = (k+1 : ℝ) * mass U (k+1) w := by
  unfold mass birth
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro D hD
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hD
  have sets : (U.powersetCard k).filter (· ⊆ D) = D.powersetCard k := by
    ext C
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun ⟨⟨_,h⟩,hc⟩ => ⟨hc,h⟩,fun ⟨hc,h⟩ => ⟨⟨hc.trans hsub,h⟩,hc⟩⟩
  rw [← sum_filter,sets,sum_const,card_powersetCard,hcard,Nat.choose_succ_self_right]
  simp

def stratum (U : Finset α) (k : ℕ) (p : Finset α → ℕ)
    (w : Finset α → ℝ) (s : ℕ) :=
  ∑ C ∈ (U.powersetCard k).filter (fun C => p C = s), w C

omit [DecidableEq α] in
theorem strata_total (U : Finset α) (k : ℕ) (p : Finset α → ℕ) (w : Finset α → ℝ) :
    ∑ s ∈ (U.powersetCard k).image p, stratum U k p w s = mass U k w :=
  sum_fiberwise_of_maps_to (fun _ h => mem_image_of_mem _ h) _

/-- An exact identity, including empty levels and zero masses. -/
theorem signed_layers (U : Finset α) (k : ℕ) (p : Finset α → ℕ) (w : Finset α → ℝ) :
    (∑ s ∈ (U.powersetCard k).image p,
      ((k+2 : ℝ) * stratum U k p (birth U k w) s -
       stratum U k p (birth U k (birth U (k+1) w)) s)) =
    (k+1 : ℝ)*(k+2)*(mass U (k+1) w - mass U (k+2) w) := by
  rw [sum_sub_distrib,← mul_sum,strata_total,strata_total,one_birth,one_birth,one_birth]
  push_cast
  ring

theorem next_step_iff (U : Finset α) (k : ℕ) (p : Finset α → ℕ) (w : Finset α → ℝ) :
    (0 ≤ ∑ s ∈ (U.powersetCard k).image p,
      ((k+2 : ℝ) * stratum U k p (birth U k w) s -
       stratum U k p (birth U k (birth U (k+1) w)) s)) ↔
      mass U (k+2) w ≤ mass U (k+1) w := by
  rw [signed_layers]
  have hp : 0 < (k+1 : ℝ)*(k+2) := by positivity
  simpa using (mul_nonneg_iff_of_pos_left hp :
    0 ≤ (k+1 : ℝ)*(k+2)*(mass U (k+1) w - mass U (k+2) w) ↔ _)

/-- Last identity of section 6. Given the three normalized masses, the
finite prefactor is exact. No upper bound on the correction is assumed. -/
theorem normalized_curvature (k d : ℕ) (hk : 0 < k)
    (B u v w : ℝ) (hB : B ≠ 0) (hv : v ≠ 0) :
    let T := fun (j : ℕ) (q : ℝ) => B*(1+(j+1 : ℝ)/k)^d*q
    (T 2 w / ((k+2)*T 1 v)) / (T 1 v / ((k+1)*T 0 u)) =
      ((k+1 : ℝ)/(k+2))*(1-1/(k+2 : ℝ)^2)^d*(u*w/v^2) := by
  dsimp
  push_cast
  have ka : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have ka1 : (k : ℝ)+1 ≠ 0 := by positivity
  have ka2 : (k : ℝ)+2 ≠ 0 := by positivity
  have b1 : (1+(1:ℝ)/k) ≠ 0 := by positivity
  have b2 : (1+(2:ℝ)/k) ≠ 0 := by positivity
  have aux : (1 - 1/((k:ℝ)+2)^2) =
      ((1+3/(k:ℝ))*(1+1/(k:ℝ)))/(1+2/(k:ℝ))^2 := by
    field_simp
    ring
  norm_num only [Nat.cast_ofNat, Nat.cast_zero, zero_add,
    show (1:ℝ)+1 = 2 by norm_num, show (2:ℝ)+1 = 3 by norm_num]
  rw [aux,div_pow,mul_pow,← pow_mul,Nat.mul_comm 2 d,pow_mul]
  generalize hx : (1 + 1 / (k:ℝ)) ^ d = X at *
  generalize hy : (1 + 2 / (k:ℝ)) ^ d = Y at *
  generalize hz : (1 + 3 / (k:ℝ)) ^ d = Z at *
  have hX : X ≠ 0 := hx ▸ pow_ne_zero d b1
  have hY : Y ≠ 0 := hy ▸ pow_ne_zero d b2
  field_simp
  ring

#print axioms signed_layers
#print axioms next_step_iff
#print axioms normalized_curvature

/-- Weighted variance test (13), using unnormalized moment sums. A family
with zero weight has zero-weight extensions. This includes overlapping
candidate blocks when the compatible families have positive weight. -/
theorem variance_test (U : Finset α) (k : ℕ) (w : Finset α → ℝ)
    (hered : ∀ C D, C ⊆ D → w C = 0 → w D = 0)
    (hpos : 0 < mass U k w) :
    let E := fun f : Finset α → ℝ => (∑ C ∈ U.powersetCard k, w C*f C)/mass U k w
    let G := fun C => birth U k w C / w C
    let H := fun C => birth U k (birth U (k+1) w) C / w C
    let μ := E G
    E (fun C => (G C-μ)^2) ≤ E (fun C => G C^2-H C) + μ^2/(k+1) ↔
      mass U k w * mass U (k+2) w ≤ (mass U (k+1) w)^2 := by
  dsimp only
  let f := birth U k w
  let g := birth U k (birth U (k+1) w)
  let m := mass U k w
  let μ := (∑ C ∈ U.powersetCard k, w C*(f C/w C))/m
  have hz {i : ℕ} {C : Finset α} (hw : w C = 0) : birth U i w C = 0 := by
    apply sum_eq_zero
    intro D _
    by_cases h : C ⊆ D
    · simp [h,hered C D h hw]
    · simp [h]
  have htwo {C : Finset α} (hw : w C = 0) : g C = 0 := by
    apply sum_eq_zero
    intro D _
    by_cases h : C ⊆ D
    · simp [h,hz (hered C D h hw)]
    · simp [h]
  have hf (C) : w C*(f C/w C) = f C := by
    by_cases h : w C = 0
    · simp [f,h,hz h]
    · field_simp
  have hg (C) : w C*(g C/w C) = g C := by
    by_cases h : w C = 0
    · simp [h,htwo h]
    · field_simp
  have mne : m ≠ 0 := hpos.ne'
  have hμ : μ*m = (k+1 : ℝ)*mass U (k+1) w := by
    calc
      μ*m = ∑ C ∈ U.powersetCard k, w C*(f C/w C) := div_mul_cancel₀ _ mne
      _ = mass U k f := by simp [mass,hf]
      _ = _ := one_birth _ _ _
  have hsum : (∑ C ∈ U.powersetCard k, w C * (f C / w C)) = μ*m := by
    dsimp [μ]; rw [div_mul_cancel₀ _ mne]
  have hH : (∑ C ∈ U.powersetCard k, w C*(g C/w C)) =
      (k+1 : ℝ)*(k+2)*mass U (k+2) w := by
    simp only [hg]
    change mass U k (birth U k (birth U (k+1) w)) = _
    rw [one_birth,one_birth]; push_cast; ring
  change (∑ C ∈ U.powersetCard k, w C*(f C/w C-μ)^2)/m ≤
    (∑ C ∈ U.powersetCard k, w C*((f C/w C)^2-g C/w C))/m + μ^2/(k+1) ↔ _
  have decomp (C) : w C*(f C/w C-μ)^2 =
      w C*(f C/w C)^2 - (w C*(f C/w C))*(2*μ) + w C*μ^2 := by ring
  simp only [decomp,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,hsum,hH]
  change ((_ - μ*m*(2*μ) + m*μ^2)/m ≤ _/m + μ^2/(k+1)) ↔ _
  let V := ∑ C ∈ U.powersetCard k, w C*(f C/w C)^2
  let B := mass U (k+1) w
  let D := mass U (k+2) w
  let A := (k+1 : ℝ)*(k+2)/m^2
  have hm : 0 < m := hpos
  have hA : 0 < A := by dsimp [A]; positivity
  have heq : μ = ((k+1:ℝ)*mass U (k+1) w)/m := (eq_div_iff mne).mpr hμ
  have gap : ((V-(k+1:ℝ)*(k+2)*D)/m+μ^2/(k+1)) -
      (V-μ*m*(2*μ)+m*μ^2)/m = A*(B^2-m*D) := by
    rw [heq]
    change ((V-(k+1:ℝ)*(k+2)*D)/m+(((k+1)*B)/m)^2/(k+1)) -
       (V-((k+1)*B/m)*m*(2*((k+1)*B/m))+m*((k+1)*B/m)^2)/m =
       ((k+1)*(k+2)/m^2)*(B^2-m*D)
    have hn : (k+1:ℝ) ≠ 0 := by positivity
    field_simp; ring
  rw [← sub_nonneg,gap,mul_nonneg_iff_of_pos_left hA,sub_nonneg]

#print axioms variance_test
end Ranking.Layers
