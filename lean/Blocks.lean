import Std

/-! Canonical blocks of a word. Letters of a packed suffix are positive;
    the structural equivalence below permits arbitrary natural labels. -/
namespace Ranking.Blocks

abbrev Block := Nat × List Nat -- terminal, increasing prefix

def word : List Block → List Nat
  | [] => []
  | (t,p) :: bs => p ++ t :: word bs

def Valid : List Block → Prop
  | [] => True
  | (t,p) :: bs => p.Pairwise (· < ·) ∧ (∀ y ∈ p, t ≤ y) ∧
      (∀ y ∈ word bs, t < y) ∧ Valid bs

def push (x : Nat) : List Block → List Block
  | [] => [(x,[])]
  | (t,p) :: bs => if x < t then (x,[]) :: (t,p) :: bs else (t,x::p) :: bs

def parse (w : List Nat) := w.foldr push []

@[simp] theorem word_push (x : Nat) (bs : List Block) :
    word (push x bs) = x :: word bs := by
  cases bs with
  | nil => rfl
  | cons b bs => obtain ⟨t,p⟩ := b; by_cases h : x < t <;> simp [push,h,word]

@[simp] theorem word_parse (w : List Nat) : word (parse w) = w := by
  induction w with
  | nil => rfl
  | cons x w ih => change word (push x (parse w)) = _; simp [ih]

private theorem insertPrefix (p q : List Nat) (t : Nat) (bs : List Block)
    (h : ∀ x ∈ p, t ≤ x) :
    p.foldr push ((t,q)::bs) = (t,p++q)::bs := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    have hx := h x (by simp)
    have hp : ∀ y ∈ p, t ≤ y := fun y hy => h y (by simp [hy])
    simp [List.foldr, ih hp, push, Nat.not_lt_of_ge hx]

theorem parse_word (bs : List Block) (h : Valid bs) : parse (word bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨t,p⟩ := b
    obtain ⟨_, hp, ht, hv⟩ := h
    have root : push t bs = (t,[])::bs := by
      cases bs with
      | nil => rfl
      | cons b bs =>
        obtain ⟨u,q⟩ := b
        have htu := ht u (by simp [word])
        simp [push,htu]
    change (p ++ t :: word bs).foldr push [] = _
    rw [List.foldr_append]
    change p.foldr push (push t (parse (word bs))) = _
    rw [ih hv, root, insertPrefix p [] t bs hp, List.append_nil]

-- The heads after the initial letter of a word.
def heads (x : Nat) : List Nat → List Nat
  | [] => []
  | y::ys => if x < y then heads y ys else y :: heads y ys

def FlatFrom (x : Nat) : List Nat → Prop
  | [] => True
  | y::ys => (y ≤ x → ∀ z ∈ ys, y < z) ∧ FlatFrom y ys

private theorem heads_mem (x : Nat) (w : List Nat) :
    ∀ z ∈ heads x w, z ∈ w := by
  induction w generalizing x with
  | nil => simp [heads]
  | cons y ys ih =>
    intro z hz
    by_cases h : x < y
    · exact List.mem_cons_of_mem y (ih y z (by simpa [heads,h] using hz))
    · simp [heads,h] at hz
      rcases hz with rfl | hz
      · simp
      · exact List.mem_cons_of_mem y (ih y z hz)

private theorem floor_letters {a x : Nat} (w : List Nat) (hx : a < x)
    (h : ∀ z ∈ heads x w, a < z) : ∀ z ∈ w, a < z := by
  induction w generalizing x with
  | nil => simp
  | cons y ys ih =>
    by_cases hxy : x < y
    · simpa using And.intro (Nat.lt_trans hx hxy)
        (ih (Nat.lt_trans hx hxy) (by simpa [heads,hxy] using h))
    · simp [heads,hxy] at h
      simpa using And.intro h.1 (ih h.1 h.2)

private theorem head_above {x : Nat} (w : List Nat)
    (hp : ∀ z ∈ heads x w, x < z) : ∀ z ∈ w, x < z := by
  cases w with
  | nil => simp
  | cons y ys =>
    by_cases h : x < y
    · simpa using And.intro h (floor_letters ys h (by simpa [heads,h] using hp))
    · exact False.elim ((Nat.not_lt_of_ge (Nat.le_of_not_lt h)) (hp y (by simp [heads,h])))

theorem flatFrom_iff_heads (x : Nat) (w : List Nat) :
    FlatFrom x w ↔ (heads x w).Pairwise (· < ·) := by
  induction w generalizing x with
  | nil => simp [FlatFrom,heads]
  | cons y ys ih =>
    by_cases h : x < y
    · simp [heads,FlatFrom,h,Nat.not_le_of_lt h,ih]
    · simp only [heads,if_neg h,FlatFrom,List.pairwise_cons,ih,
        Nat.le_of_not_lt h,true_implies]
      exact ⟨fun ⟨ha,hb⟩ => ⟨fun z hz => ha z (heads_mem y ys z hz),hb⟩,
        fun ⟨ha,hb⟩ => ⟨head_above ys ha,hb⟩⟩

def Flat : List Nat → Prop
  | [] => True
  | x::xs => FlatFrom x xs

theorem valid_parse (w : List Nat) (hf : Flat w) : Valid (parse w) := by
  induction w with
  | nil => trivial
  | cons x xs ih =>
    have tail : Flat xs := by cases xs with
                              | nil => trivial
                              | cons y ys => exact hf.2
    have hv := ih tail
    change Valid (push x (parse xs))
    generalize he : parse xs = bs at hv ⊢
    have hw : xs = word bs := by rw [← he, word_parse]
    cases bs with
    | nil => simp [push, Valid, word]
    | cons b rest =>
      obtain ⟨t,p⟩ := b
      obtain ⟨hs,hp,ht,hr⟩ := hv
      by_cases h : x < t
      · simp only [push,if_pos h,Valid]
        refine ⟨.nil, by simp, ?_,hs,hp,ht,hr⟩
        intro z hz
        simp [word] at hz
        rcases hz with Hz | rfl | Hz
        · exact Nat.lt_of_lt_of_le h (hp _ Hz)
        · exact h
        · exact Nat.lt_trans h (ht _ Hz)
      · simp only [push,if_neg h,Valid,List.pairwise_cons]
        refine ⟨⟨?_,hs⟩,?_,ht,hr⟩
        · cases p with
          | nil => simp
          | cons y ys =>
            have hxy : x < y := by
              apply Nat.lt_of_not_ge
              intro hy
              rw [hw] at hf
              have hyt := hf.1 hy t (by simp [word])
              have hty := hp y (by simp)
              omega
            simpa using And.intro hxy (fun z hz => Nat.lt_trans hxy ((List.pairwise_cons.mp hs).1 z hz))
        · simpa using And.intro (Nat.le_of_not_lt h) hp

def active : List Block → List Nat
  | [] => []
  | (t,p)::bs => if p.isEmpty then active bs else t::active bs

private theorem prefix_heads (p : List Nat) (x t : Nat) (tail : List Nat)
    (hs : p.Pairwise (· < ·)) (hx : ∀ y ∈ p, x < y) (ht : ∀ y ∈ p, t ≤ y) :
    heads x (p ++ t::tail) =
      (if p.isEmpty then heads x (t::tail) else t::heads t tail) := by
  induction p generalizing x with
  | nil => simp
  | cons y ys ih =>
    have hxy := hx y (by simp)
    have hty := ht y (by simp)
    simp only [List.cons_append,heads,if_pos hxy,List.isEmpty_cons,Bool.false_eq_true,if_false]
    rw [ih y (List.pairwise_cons.mp hs).2 (List.pairwise_cons.mp hs).1
      (fun z hz => ht z (by simp [hz]))]
    cases ys <;> simp [heads,Nat.not_lt_of_ge hty]

theorem heads_word (bs : List Block) (h : Valid bs) (x : Nat)
    (hx : ∀ z ∈ word bs, x < z) : heads x (word bs) = active bs := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨t,p⟩ := b
    obtain ⟨hs,hp,ht,hr⟩ := h
    have hxt := hx t (by simp [word])
    change heads x (p ++ t::word bs) = _
    rw [prefix_heads p x t _ hs (fun z hz => hx z (by simp [word,hz])) hp]
    simp [heads,hxt,ih hr t ht,active]

private theorem active_spec (bs : List Block) (hv : Valid bs) :
    (active bs).Pairwise (· < ·) ∧ ∀ z ∈ active bs, z ∈ word bs := by
  induction bs with
  | nil => simp [active, word]
  | cons b bs ih =>
    obtain ⟨t,p⟩ := b
    obtain ⟨_,_,ht,hr⟩ := hv
    obtain ⟨hs,hm⟩ := ih hr
    cases p with
    | nil =>
      exact ⟨hs,fun z hz => List.mem_cons_of_mem t (hm z hz)⟩
    | cons y ys =>
      constructor
      · exact List.pairwise_cons.mpr ⟨fun z hz => ht z (hm z hz),hs⟩
      · intro z hz
        change z ∈ t :: active bs at hz
        rcases List.mem_cons.mp hz with rfl | h
        · simp [word]
        · simp [word, hm z h]

/-- For a positive suffix, the canonical blocks exist uniquely exactly when
    the run heads of the full word starting with zero increase strictly. -/
theorem unique_blocks_iff (w : List Nat) (pos : ∀ z ∈ w, 0 < z) :
    (0 :: heads 0 w).Pairwise (· < ·) ↔
    ∃ bs, Valid bs ∧ word bs = w ∧ ∀ cs, Valid cs → word cs = w → cs = bs := by
  constructor
  · intro h
    have hf := (flatFrom_iff_heads 0 w).2 (List.pairwise_cons.mp h).2
    have hw : Flat w := by cases w with
                            | nil => trivial
                            | cons y ys => exact hf.2
    exact ⟨parse w,valid_parse w hw,word_parse w,fun cs hv hc => by rw [← hc,parse_word cs hv]⟩
  · rintro ⟨bs,hv,rfl,_⟩
    rw [heads_word bs hv 0 pos,List.pairwise_cons]
    exact ⟨fun z hz => pos z ((active_spec bs hv).2 z hz),(active_spec bs hv).1⟩

#print axioms unique_blocks_iff
#print axioms heads_word

theorem active_length_bound (bs : List Block) :
    2*(active bs).length ≤ (word bs).length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    obtain ⟨t,p⟩ := b
    cases p <;> simp [active,word] <;> omega

/-- k doubletons followed by s singletons, on consecutive labels above a. -/
def witness (a : Nat) : Nat → Nat → List Block
  | 0, s => (List.range s).map (fun i => (a+i+1,[]))
  | k+1, s => (a+1,[a+1]) :: witness (a+1) k s

private def singles : Nat → Nat → List Block
  | _, 0 => []
  | a, s+1 => (a+1,[]) :: singles (a+1) s

private theorem witness_zero (a s : Nat) : witness a 0 s = singles a s := by
  induction s generalizing a with
  | zero => rfl
  | succ s ih =>
    simp only [witness,singles,List.range_succ_eq_map,List.map_cons,List.map_map]
    rw [← ih (a+1)]
    simp [witness,Function.comp_def,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private theorem singles_spec (a s : Nat) :
    Valid (singles a s) ∧ (word (singles a s)).length = s ∧ active (singles a s) = [] ∧
    ∀ z, z ∈ word (singles a s) ↔ a < z ∧ z ≤ a+s := by
  induction s generalizing a with
  | zero => simp [singles,word,Valid,active]
  | succ s ih =>
    obtain ⟨v,l,ac,m⟩ := ih (a+1)
    simp [singles,Valid,word,active,l,ac,v,m]
    exact ⟨fun _ h _ => h, fun _ => by omega⟩

private theorem witness_spec (a k s : Nat) :
    Valid (witness a k s) ∧ (word (witness a k s)).length = 2*k+s ∧
    (active (witness a k s)).length = k ∧
    ∀ z, z ∈ word (witness a k s) ↔ a < z ∧ z ≤ a+k+s := by
  induction k generalizing a with
  | zero =>
    obtain ⟨v,l,ac,m⟩ := singles_spec a s
    simp [witness_zero,v,l,ac,m]
  | succ k ih =>
    obtain ⟨v,l,ac,m⟩ := ih (a+1)
    simp [witness,Valid,word,active,l,ac,v,m]
    exact ⟨fun _ h _ => h, by omega, fun _ => by omega⟩

/-- Exact full-row support, from the literal word definition. Full support
on [1,h] means that each letter in the interval occurs and no other does. -/
theorem packed_support (d k : Nat) :
    (∃ (w : List Nat) (h : Nat), w.length = d ∧ (heads 0 w).length = k ∧
      (0::heads 0 w).Pairwise (· < ·) ∧
      ∀ z, z ∈ w ↔ 0 < z ∧ z ≤ h) ↔ 2*k ≤ d := by
  constructor
  · rintro ⟨w,h,hw,hk,hf,hm⟩
    have pos : ∀ z ∈ w, 0 < z := fun z hz => ((hm z).mp hz).1
    obtain ⟨bs,hv,he,_⟩ := (unique_blocks_iff w pos).mp hf
    have hb := active_length_bound bs
    have hh := heads_word bs hv 0 (by simpa [he] using pos)
    rw [he] at hh hb
    rw [← hh,hk,hw] at hb
    exact hb
  · intro hl
    let s := d-2*k
    obtain ⟨hv,hw,hk,hm⟩ := witness_spec 0 k s
    have ht : 2*k+s=d := by dsimp [s]; omega
    have pos : ∀ z ∈ word (witness 0 k s), 0 < z := fun z hz => ((hm z).mp hz).1
    refine ⟨word (witness 0 k s), k+s,hw.trans ht,?_,?_,by simpa using hm⟩
    · rw [heads_word _ hv 0 pos,hk]
    · rw [heads_word _ hv 0 pos,List.pairwise_cons]
      exact ⟨fun z hz => pos z ((active_spec _ hv).2 z hz),(active_spec _ hv).1⟩

#print axioms packed_support
end Ranking.Blocks
