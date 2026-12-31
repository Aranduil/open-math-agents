import OMAStatements.S_oeis_a266471
-- Source: OEIS A266471, https://oeis.org/A266471.
-- As in the existing proof, keep a flag for each pending comparison.
-- The previous row determines which rows can follow.

open OMA.S_oeis_a266471 Finset PowerSeries
abbrev R := Fin 4 → Fin 2

lemma lexle (r s : R) : toLex r ≤ toLex s ↔ (r 0 < s 0 ∨ (r 0 = s 0 ∧ (r 1 < s 1 ∨ (r 1 = s 1 ∧ (r 2 < s 2 ∨ (r 2 = s 2 ∧ r 3 ≤ s 3)))))) := by
  rw [le_iff_lt_or_eq]
  change (∃ i, (∀ j, j < i → r j = s j) ∧ r i < s i) ∨ r = s ↔ _
  rw [funext_iff]
  simp only [Fin.exists_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one, IsEmpty.exists_iff,
    IsEmpty.forall_iff]
  simp +decide only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue, lt_self_iff_false, false_imp_iff, true_imp_iff, and_true, true_and, or_false]
  rw [le_iff_lt_or_eq (a := r 3)]
  tauto

lemma lcons (a b : Fin 2) (l m : List (Fin 2)) : a :: l ≤ b :: m ↔ a < b ∨ (a = b ∧ l ≤ m) := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
  change (List.Lex (· < ·) _ _ ∨ _) ↔ (_ ∨ _ ∧ (List.Lex (· < ·) _ _ ∨ _))
  rw [List.cons_lex_cons_iff, List.cons.injEq]
  tauto

def LL : ℕ → Finset (List R)
  | 0 => {[]}
  | n + 1 => ((Finset.univ : Finset R) ×ˢ LL n).image (fun p => p.1 :: p.2)

lemma mem_LL (n : ℕ) (l : List R) : l ∈ LL n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [LL]
  | succ n ih =>
    cases l with
    | nil => simp [LL]
    | cons x m => simp [LL, ih]

lemma splitCount (n : ℕ) (Q : List R → Prop) [DecidablePred Q] :
    ((LL (n + 1)).filter Q).card = ∑ s : R, ((LL n).filter (fun m => Q (s :: m))).card := by
  rw [LL, Finset.filter_image, Finset.card_image_of_injective _ (by
    intro p q h; simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2)]
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.card_filter]

abbrev E (r s : R) := (r 0 < s 0 ∨ (r 0 = s 0 ∧ (r 1 < s 1 ∨ (r 1 = s 1 ∧ (r 2 < s 2 ∨ (r 2 = s 2 ∧ r 3 ≤ s 3)))))) ∧ ∑ i, (s i : ℕ) ≤ ∑ i, (r i : ℕ)

def pre : Option R → R → Prop
  | none, _ => True
  | some r, s => E r s

instance (t r) : Decidable (pre t r) := by cases t <;> simp only [pre] <;> infer_instance

def Q (t : Option R) (p q u : Bool) (l : List R) :=
  (∀ r ∈ l.head?, pre t r) ∧ l.IsChain E ∧
  (p → l.map (· 0) ≤ l.map (· 1)) ∧ (q → l.map (· 1) ≤ l.map (· 2)) ∧ (u → l.map (· 2) ≤ l.map (· 3))

abbrev test (t : Option R) (p q u : Bool) (r : R) :=
  pre t r ∧ (p → r 0 ≤ r 1) ∧ (q → r 1 ≤ r 2) ∧ (u → r 2 ≤ r 3)

def run (f : Bool → Bool → Bool → ℕ) (p q u : Bool) :=
  let g a b := if u then f a b true else f a b false
  if p then (if q then g true true else g true false)
  else (if q then g false true else g false false)

lemma re (f p q u) : run f p q u = f p q u := by cases p <;> cases q <;> cases u <;> rfl

def F : ℕ → Option R → Bool → Bool → Bool → ℕ
  | 0,_,_,_,_ => 1
  | n+1,t,p,q,u => ∑ r : R, if test t p q u r then
      run (F n (some r)) (p && decide (r 0 = r 1)) (q && decide (r 1 = r 2)) (u && decide (r 2 = r 3)) else 0

open Classical in
set_option maxHeartbeats 1000000 in
lemma corr (n : ℕ) (t : Option R) (p q u) : ((LL n).filter (Q t p q u)).card = F n t p q u := by
  induction n generalizing t p q u with
  | zero => simp [LL,Q,F,card_filter,-sum_boole]
  | succ n ih =>
    rw [splitCount,F]
    simp only [re]
    refine sum_congr rfl fun r _ => ?_
    have h (l) : Q t p q u (r :: l) ↔ test t p q u r ∧
        Q (some r) (p && decide (r 0 = r 1)) (q && decide (r 1 = r 2)) (u && decide (r 2 = r 3)) l := by
      simp [Q,test,List.isChain_cons,lcons,pre]
      grind (splits := 24)
    split
    · rename_i e; rw [← ih]; exact congrArg Finset.card (filter_congr fun l _ => (h l).trans (and_iff_right e))
    · rename_i e; simp [h,e]

open Classical in
lemma eq (n : ℕ) : a n = F n none true true true := by
  have m : (fun c d : R => toLex c ≤ toLex d ∧ ∑ i, (d i : ℕ) ≤ ∑ i, (c i : ℕ)) = E := by
    funext c d; simp [E,lexle]
  have e : {l : List R // l.length = n ∧ IsSolution l} ≃
      {l // l ∈ (LL n).filter (Q none true true true)} :=
    Equiv.subtypeEquivRight (fun l => by
      simp [mem_LL,Q,IsSolution,pre,m,Fin.forall_fin_succ])
  rw [a,Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,corr]

set_option maxHeartbeats 2500000 in
lemma vanish (n : ℕ) : ∀ t ∈ (univ : Finset (Option R)), ∀ p q u,
    F (n+7) t p q u + 15*F (n+5) t p q u + 15*F (n+3) t p q u + F (n+1) t p q u =
    6*F (n+6) t p q u + 20*F (n+4) t p q u + 6*F (n+2) t p q u := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    intro t ht p q u
    simp only [add_right_comm n 1,F.eq_2 t p q u,re,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    split
    · exact ih _ (mem_univ _) _ _ _ 
    · simp

set_option maxHeartbeats 2500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a266471.main := by
  have recA (n) : (a (n+7) : ℤ) = 6*a (n+6) - 15*a (n+5) + 20*a (n+4) - 15*a (n+3) + 6*a (n+2) - a (n+1) := by
    have := vanish n none (mem_univ _) true true true
    simp only [eq]
    omega
  have ini : a 1=5 ∧ a 2=12 ∧ a 3=29 ∧ a 4=66 ∧ a 5=137 ∧ a 6=261 := by
    simp only [eq]
    decide +kernel
  obtain ⟨v1,v2,v3,v4,v5,v6⟩ := ini
  generalize a = f at *
  refine ⟨fun n h => ?_,?_,fun n h => ?_⟩
  · induction n using Nat.strong_induction_on with | h n ih =>
    rcases n with _|_|_|_|_|_|_|n
    all_goals try solve | omega | norm_num [v1,v2,v3,v4,v5,v6]
    have e := recA n
    qify at e
    rw [e]
    repeat rw [ih _ (by omega) (by omega)]
    push_cast
    ring
  · ring_nf
    ext (_|_|_|_|_|_|n) <;>
      simp [← map_ofNat C,coeff_X_pow,coeff_X,coeff_mul_X_pow',v1,v2,v3,v4,v5,v6] <;> try norm_num
    have e := recA n
    qify at e
    simp only [Nat.add_comm 1]
    linear_combination e
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h
    simpa using recA n
