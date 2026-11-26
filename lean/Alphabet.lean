import Blocks
import Mathlib.Data.List.Sublists
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

namespace Ranking.Alphabet
open Ranking.Blocks

def layouts : List ℕ → List (List Block)
  | [] => [[]]
  | y::ys =>
    let rest := layouts ys
    rest ++ (y::ys).sublists'.flatMap (fun p => rest.map (List.cons (y,p)))

private theorem sorted_sublist (p a : List ℕ) (hp : p.Pairwise (· < ·))
    (ha : a.Pairwise (· < ·)) (hm : ∀ z ∈ p, z ∈ a) : p.Sublist a := by
  induction a generalizing p with
  | nil =>
    cases p with
    | nil => exact .slnil
    | cons x p => simpa using hm x (by simp)
  | cons y ys ih =>
    have hy := List.pairwise_cons.mp ha
    cases p with
    | nil => simp
    | cons x xs =>
      have hh := List.pairwise_cons.mp hp
      by_cases he : x = y
      · subst x
        apply List.Sublist.cons₂
        apply ih _ hh.2 hy.2
        intro z hz
        rcases List.mem_cons.mp (hm z (by simp [hz])) with rfl | h
        · exact False.elim ((Nat.lt_irrefl _) (hh.1 _ hz))
        · exact h
      · apply List.Sublist.cons
        apply ih _ hp hy.2
        intro z hz
        rcases List.mem_cons.mp (hm z hz) with heq | h
        · subst z
          have hxy : y < x := hy.1 x ((List.mem_cons.mp (hm x (by simp))).resolve_left he)
          rcases List.mem_cons.mp hz with h | h
          · omega
          · have := hh.1 y h; omega
        · exact h

theorem mem_layouts (a : List ℕ) (ha : a.Pairwise (· < ·)) (bs : List Block) :
    bs ∈ layouts a ↔ Valid bs ∧ ∀ z ∈ word bs, z ∈ a := by
  induction a generalizing bs with
  | nil =>
    cases bs with
    | nil => simp [layouts,Valid,word]
    | cons b bs =>
      obtain ⟨t,p⟩ := b
      constructor
      · simp [layouts]
      · rintro ⟨_,hm⟩
        exact False.elim (List.not_mem_nil (hm t (by simp [word])))
  | cons y ys ih =>
    have hy := List.pairwise_cons.mp ha
    simp only [layouts,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_sublists']
    constructor
    · rintro (h | ⟨p,hp,cs,hcs,rfl⟩)
      · obtain ⟨v,m⟩ := (ih hy.2 bs).mp h
        exact ⟨v,fun z hz => List.mem_cons_of_mem _ (m z hz)⟩
      · obtain ⟨v,m⟩ := (ih hy.2 cs).mp hcs
        refine ⟨⟨ha.sublist hp,?_,fun z hz => hy.1 z (m z hz),v⟩,?_⟩
        · intro z hz
          rcases List.mem_cons.mp (hp.subset hz) with rfl | h
          · exact Nat.le_refl _
          · exact (hy.1 z h).le
        · intro z hz
          simp [word] at hz
          rcases hz with h | rfl | h
          · exact hp.subset h
          · simp
          · exact List.mem_cons_of_mem _ (m z h)
    · rintro ⟨hv,hm⟩
      cases bs with
      | nil => exact Or.inl ((ih hy.2 []).mpr ⟨trivial,by simp [word]⟩)
      | cons b bs =>
        obtain ⟨t,p⟩ := b
        obtain ⟨hs,hp,ht,hr⟩ := hv
        have htm := hm t (by simp [word])
        rcases List.mem_cons.mp htm with rfl | hty
        · right
          refine ⟨p, sorted_sublist p _ hs ha (fun z hz => hm z (by simp [word,hz])),bs,
            (ih hy.2 bs).mpr ⟨hr,?_⟩,rfl⟩
          intro z hz
          exact (List.mem_cons.mp (hm z (by simp [word,hz]))).resolve_left
            (Nat.ne_of_gt (ht z hz))
        · left
          apply (ih hy.2 _).mpr
          refine ⟨⟨hs,hp,ht,hr⟩,?_⟩
          intro z hz
          apply (List.mem_cons.mp (hm z hz)).resolve_left
          have hzt : t ≤ z := by
            simp [word] at hz
            rcases hz with h | rfl | h
            · exact hp _ h
            · exact Nat.le_refl _
            · exact (ht _ h).le
          have := hy.1 t hty
          omega

theorem nodup_layouts (a : List ℕ) (ha : a.Pairwise (· < ·)) : (layouts a).Nodup := by
  induction a with
  | nil => simp [layouts]
  | cons y ys ih =>
    have hy := List.pairwise_cons.mp ha
    have nd := ih hy.2
    let f := fun (p : List ℕ) => (layouts ys).map (List.cons (y,p))
    change (layouts ys ++ (y::ys).sublists'.flatMap f).Nodup
    apply List.nodup_append.mpr
    refine ⟨nd,List.nodup_flatMap.mpr ⟨fun p _ => nd.map (by intro x z h; exact List.cons.inj h |>.2),?_⟩,?_⟩
    · have np := List.nodup_sublists'.mpr (ha.imp Nat.ne_of_lt)
      apply np.imp
      intro p q hp
      apply List.disjoint_left.mpr
      intro bs h1 h2
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h1
      obtain ⟨_,_,he⟩ := List.mem_map.mp h2
      exact hp (congrArg Prod.snd (List.cons.inj he).1).symm
    · apply List.disjoint_left.mpr
      intro bs hb hm
      obtain ⟨p,_,hf⟩ := List.mem_flatMap.mp hm
      obtain ⟨cs,_,rfl⟩ := List.mem_map.mp hf
      have bad := ((mem_layouts ys hy.2 _).mp hb).2 y (by simp [word])
      exact (Nat.lt_irrefl y) (hy.1 y bad)

variable {R : Type} [CommRing R]
def mon (u : ℕ → R) (p : List ℕ) := (p.map u).prod
def prefixWeight (u : ℕ → R) (t : R) (p : List ℕ) :=
  if p.isEmpty then 1 else t*mon u p
def weight (u : ℕ → R) (t : R) : List Block → R
  | [] => 1
  | (y,p)::bs => u y * prefixWeight u t p * weight u t bs
def productForm (u : ℕ → R) (t : R) : List ℕ → R
  | [] => 1
  | y::ys => (1+u y*(1+t*((((y::ys).map (fun z => 1+u z)).prod)-1)))*productForm u t ys

private theorem subset_sum (u : ℕ → R) (a : List ℕ) :
    (a.sublists'.map (mon u)).sum = (a.map (fun z => 1+u z)).prod := by
  induction a with
  | nil => simp [mon]
  | cons y ys ih =>
    simp only [List.sublists'_cons,List.map_append,List.sum_append,List.map_map,
      List.map_cons,List.prod_cons]
    change _ + (ys.sublists'.map (fun p => u y * mon u p)).sum = _
    rw [List.sum_map_mul_left,ih]; ring

private theorem prefix_sum (u : ℕ → R) (t : R) (a : List ℕ) :
    (a.sublists'.map (prefixWeight u t)).sum = 1+t*((a.map (fun z => 1+u z)).prod-1) := by
  induction a with
  | nil => simp [prefixWeight]
  | cons y ys ih =>
    simp only [List.sublists'_cons,List.map_append,List.sum_append,List.map_map,List.map_cons,List.prod_cons]
    rw [ih]
    have step : (ys.sublists'.map (prefixWeight u t ∘ List.cons y)).sum =
        (t*u y)*(ys.sublists'.map (mon u)).sum := by
      rw [← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro p _
      simp [prefixWeight,mon,mul_assoc]
    rw [step,subset_sum]; ring

theorem alphabet_product (u : ℕ → R) (t : R) (a : List ℕ) :
    ((layouts a).map (weight u t)).sum = productForm u t a := by
  induction a with
  | nil => simp [layouts,weight,productForm]
  | cons y ys ih =>
    let tail := layouts ys
    have H (ps : List (List ℕ)) :
        ((ps.flatMap (fun p => tail.map (List.cons (y,p)))).map (weight u t)).sum =
        u y * (ps.map (prefixWeight u t)).sum * (tail.map (weight u t)).sum := by
      induction ps with
      | nil => simp
      | cons p ps hp =>
        simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_map,List.map_cons,List.sum_cons]
        change (tail.map (fun bs => (u y * prefixWeight u t p) * weight u t bs)).sum + _ = _
        rw [List.sum_map_mul_left,hp]; ring
    simp only [layouts,List.map_append,List.sum_append]
    rw [H,prefix_sum]
    dsimp [tail]; rw [ih]
    simp only [productForm,List.map_cons,List.prod_cons]; ring

theorem weight_word (u : ℕ → R) (t : R) (bs : List Block) :
    weight u t bs = mon u (word bs) * t^(active bs).length := by
  induction bs with
  | nil => simp [weight,mon,word,active]
  | cons b bs ih =>
    obtain ⟨y,p⟩ := b
    cases p <;> simp [weight,word,active,mon,prefixWeight,ih,pow_succ] <;> ring

/-- Directly weights words by letters and by their literal run breaks. -/
theorem word_inventory (u : ℕ → R) (t : R) (a : List ℕ)
    (ha : a.Pairwise (· < ·)) (hpos : ∀ z ∈ a, 0 < z) :
    (((layouts a).map word).map (fun w => mon u w * t^(heads 0 w).length)).sum =
      productForm u t a := by
  rw [← alphabet_product,List.map_map]
  congr 1
  apply List.map_congr_left
  intro bs hb
  obtain ⟨hv,hm⟩ := (mem_layouts a ha bs).mp hb
  simp only [Function.comp_apply,weight_word]
  rw [heads_word bs hv 0 (fun z hz => hpos z (hm z hz))]

/-- The enumerated suffixes are exactly the strictly flattened words with
    letters in the alphabet, and each occurs once. -/
theorem rank_words (a : List ℕ) (ha : a.Pairwise (· < ·)) (hp : ∀ z ∈ a, 0 < z) :
    ((layouts a).map word).Nodup ∧ ∀ w, w ∈ (layouts a).map word ↔
      (0 :: heads 0 w).Pairwise (· < ·) ∧ ∀ z ∈ w, z ∈ a := by
  constructor
  · apply List.Nodup.map_on _ (nodup_layouts a ha)
    intro bs hb cs hc he
    rw [← parse_word bs ((mem_layouts a ha _).mp hb).1,
      ← parse_word cs ((mem_layouts a ha _).mp hc).1,he]
  · intro w
    constructor
    · intro hw
      obtain ⟨bs,hb,rfl⟩ := List.mem_map.mp hw
      obtain ⟨hv,hm⟩ := (mem_layouts a ha _).mp hb
      refine ⟨(unique_blocks_iff _ (fun z hz => hp z (hm z hz))).mpr
        ⟨bs,hv,rfl,?_⟩,hm⟩
      intro cs hc he
      rw [← parse_word cs hc,← parse_word bs hv,he]
    · rintro ⟨hf,hm⟩
      obtain ⟨bs,hv,he,_⟩ := (unique_blocks_iff w (fun z hz => hp z (hm z hz))).mp hf
      exact List.mem_map.mpr ⟨bs,(mem_layouts a ha _).mpr ⟨hv,he ▸ hm⟩,he⟩

#print axioms mem_layouts
#print axioms nodup_layouts
#print axioms alphabet_product
#print axioms word_inventory
#print axioms rank_words
end Ranking.Alphabet
