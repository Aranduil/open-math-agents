import OMAStatements.S_oeis_a026364

-- Credit: @RiverMint78

/-!
Give each zero weight 1 + sqrt(3) and each one weight -1. Substitution
multiplies the weight of a full word by 1 - sqrt(3). The possible initial
segments of a substituted letter preserve separate weight intervals at
positions immediately before a zero and before a one.
-/

open OMA.S_oeis_a026364
noncomputable def r := Real.sqrt 3

lemma bounds : 5/3 < r ∧ r < 7/4 ∧ r^2 = 3 := by
  have e : r^2=3 := Real.sq_sqrt (by norm_num)
  have u : 0 ≤ r := Real.sqrt_nonneg _
  exact ⟨by nlinarith,by nlinarith,e⟩

-- z is the weight of the prefix immediately before b.
def ok (b : Bool) (z : ℝ) : Prop :=
  if b then -(1+r) < z ∧ z < 2+r else -(2+r) < z ∧ z < 1

def scan (z : ℝ) : List Bool → Prop
  | [] => True
  | b::w => ok b z ∧ scan (if b then z-1 else z+(1+r)) w

lemma scale (w : List Bool) (z : ℝ) (h : scan z w) : scan ((1-r)*z) (morphStep w) := by
  obtain ⟨lo,hi,sq⟩ := bounds
  have neg : 1-r < 0 := by linarith
  induction w generalizing z with
  | nil => trivial
  | cons b w ih =>
    obtain ⟨p,q⟩ := h
    have u := ih _ q
    cases b <;> simp [ok] at p u
    · have l := mul_lt_mul_of_neg_left p.1 neg
      have g := mul_lt_mul_of_neg_left p.2 neg
      rw [show (1-r)*(z+(1+r)) = (1-r)*z - 1 - 1 by nlinarith] at u
      change scan _ (true::true::morphStep w)
      simp [scan,ok,u]
      constructor <;> constructor <;> nlinarith
    · have l := mul_lt_mul_of_neg_left p.1 neg
      have g := mul_lt_mul_of_neg_left p.2 neg
      rw [show (1-r)*(z-1) = (1-r)*z - 1 + (1+r) - 1 by ring] at u
      change scan _ (true :: false :: true :: morphStep w)
      simp [scan,ok,u]
      repeat' apply And.intro
      all_goals nlinarith

lemma read (w : List Bool) (z : ℝ) (h : scan z w) (k : ℕ) (hk : k<w.length) :
    ok (w.getD k true) (z + ((w.take k).count false : ℝ)*(2+r)-k) := by
  induction w generalizing z k with
  | nil => simp at hk
  | cons b w ih =>
    obtain ⟨p,q⟩ := h
    cases k with
    | zero => simpa using p
    | succ k =>
      have u := ih _ q k (by simp at hk; omega)
      cases b <;> simp [List.getD_eq_getElem?_getD] at u ⊢ <;> convert u using 1 <;> ring

def word (n : ℕ) := morphStep^[n] [true]
lemma step (n : ℕ) : word (n+1) = morphStep (word n) := Function.iterate_succ_apply' _ _ _

lemma scanned (n : ℕ) : scan 0 (word n) := by
  induction n with
  | zero =>
    change scan 0 [true]
    obtain ⟨l,_,_⟩ := bounds
    norm_num [scan,ok] <;> constructor <;> linarith
  | succ n ih => rw [step]; simpa using scale _ _ ih

lemma long (n : ℕ) : n+1 ≤ (word n).length := by
  have g (w : List Bool) : 2*w.length ≤ (morphStep w).length := by
    induction w with
    | nil => simp
    | cons b w ih => cases b <;> simp [morphStep] at ih ⊢ <;> omega
  induction n with
  | zero => decide
  | succ n ih => rw [step]; have := g (word n); omega

lemma pref {i j : ℕ} (h : i≤j) : (word i).IsPrefix (word j) := by
  have p (n : ℕ) : (word n).IsPrefix (word (n+1)) := by
    induction n with
    | zero => exact ⟨[false,true],rfl⟩
    | succ n ih =>
      obtain ⟨v,e⟩ := ih
      refine ⟨morphStep v,?_⟩
      conv_rhs => rw [step (n+1),← e]
      rw [step n]
      simp [morphStep]
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (p _)

abbrev Z (k : ℕ) := fixedPoint k = false

lemma mark (k : ℕ) : ok (fixedPoint k) ((Nat.count Z k:ℝ)*(2+r)-k) := by
  let w := word (k+1)
  have e : k<w.length := by have := long (k+1); unfold w; omega
  have c (i : ℕ) (hi : i ≤ k) : (w.take i).count false = Nat.count Z i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e' : i<w.length := by omega
      have a : w[i] = fixedPoint i := by
        have u : i < (word (i+1)).length := by have := long (i+1); omega
        change _ = (word (i+1)).getD i true
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem u]
        exact ((pref (show i+1≤k+1 by omega)).getElem u).symm
      rw [List.take_succ_eq_append_getElem e',List.count_append,ih (by omega),a,Nat.count_succ]
      rcases Bool.eq_false_or_eq_true (fixedPoint i) with v|v <;> simp [Z,v]
  have v := read w _ (scanned _) k e
  rw [c k le_rfl,zero_add] at v
  exact v

lemma inf : (Set.ofPred Z).Infinite := by
  classical
  intro h
  let m := h.toFinset.card
  let k := 4*m+6
  have b : (Nat.count Z k : ℝ) ≤ m := by exact_mod_cast Nat.count_le_card h k
  have p := mark k
  have u := bounds.2.1
  have t := Nat.cast_nonneg (α:=ℝ) (Nat.count Z k)
  unfold ok at p
  split at p <;> dsimp [k] at * <;> push_cast at * <;> nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a026364.main := by
  rintro (_|n) hn
  · omega
  let k := Nat.nth Z n
  have b : fixedPoint k = false := Nat.nth_mem_of_infinite inf n
  have p := mark k
  have e : Nat.count Z k = n := Nat.count_nth_of_infinite inf n
  simp only [ok,b,Bool.false_eq_true,if_false,e] at p
  rw [show a (n+1) = k+1 from rfl]
  push_cast
  obtain ⟨lo,hi,_⟩ := bounds
  unfold r at *
  constructor <;> linarith
