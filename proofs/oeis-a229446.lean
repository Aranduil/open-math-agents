import OMAStatements.S_oeis_a229446
-- Source: OEIS A229446, https://oeis.org/A229446.
-- As in the existing proof, keep a flag for each pending comparison.
-- The previous row determines which rows can follow.

open OMA.S_oeis_a229446 Finset PowerSeries
abbrev R := Fin 3 → Fin 3

lemma lexle (r s : R) : toLex r ≤ toLex s ↔ (r 0 < s 0 ∨ (r 0 = s 0 ∧ (r 1 < s 1 ∨ (r 1 = s 1 ∧ r 2 ≤ s 2)))) := by
  rw [le_iff_lt_or_eq]
  change (∃ i, (∀ j, j < i → r j = s j) ∧ r i < s i) ∨ r = s ↔ _
  rw [funext_iff]
  simp only [Fin.exists_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one, IsEmpty.exists_iff,
    IsEmpty.forall_iff]
  simp +decide only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue, lt_self_iff_false, false_imp_iff, true_imp_iff, and_true, true_and, or_false]
  rw [le_iff_lt_or_eq (a := r 2)]
  tauto

lemma lcons (a b : Fin 3) (l m : List (Fin 3)) : a :: l ≤ b :: m ↔ a < b ∨ (a = b ∧ l ≤ m) := by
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

abbrev rowOK (r : R) := ∀ j : Fin 2, ((r j.succ : ℤ) - r j.castSucc) % 3 ≠ 2
abbrev E (r s : R) := (∀ j, ((s j : ℤ) - r j) % 3 ≠ 1) ∧
  (r 0 < s 0 ∨ (r 0 = s 0 ∧ (r 1 < s 1 ∨ (r 1 = s 1 ∧ r 2 ≤ s 2))))

def pre : Option R → R → Prop
  | none, _ => True
  | some r, s => E r s

instance (t r) : Decidable (pre t r) := by cases t <;> simp only [pre] <;> infer_instance

def Q (t : Option R) (p q : Bool) (l : List R) :=
  (∀ r ∈ l, rowOK r) ∧ (∀ r ∈ l.head?, pre t r) ∧ l.IsChain E ∧
  (p → l.map (· 0) ≤ l.map (· 1)) ∧ (q → l.map (· 1) ≤ l.map (· 2))

abbrev test (t : Option R) (p q : Bool) (r : R) :=
  rowOK r ∧ pre t r ∧ (p → r 0 ≤ r 1) ∧ (q → r 1 ≤ r 2)

def run (f : Bool → Bool → ℕ) (p q : Bool) :=
  if p then (if q then f true true else f true false)
  else (if q then f false true else f false false)

lemma re (f p q) : run f p q = f p q := by cases p <;> cases q <;> rfl

def F : ℕ → Option R → Bool → Bool → ℕ
  | 0,_,_,_ => 1
  | n+1,t,p,q => ∑ r : R, if test t p q r then
      run (F n (some r)) (p && decide (r 0 = r 1)) (q && decide (r 1 = r 2)) else 0

open Classical in
lemma corr (n : ℕ) (t : Option R) (p q) : ((LL n).filter (Q t p q)).card = F n t p q := by
  induction n generalizing t p q with
  | zero => simp [LL,Q,F,card_filter,-sum_boole]
  | succ n ih =>
    rw [splitCount,F]
    simp only [re]
    refine sum_congr rfl fun r _ => ?_
    have h (l) : Q t p q (r :: l) ↔ test t p q r ∧
        Q (some r) (p && decide (r 0 = r 1)) (q && decide (r 1 = r 2)) l := by
      simp [Q,test,List.isChain_cons,lcons,pre]
      grind (splits := 18)
    split
    · rename_i e; rw [← ih]; exact congrArg Finset.card (filter_congr fun l _ => (h l).trans (and_iff_right e))
    · rename_i e; simp [h,e]

open Classical in
lemma eq (n : ℕ) : a n = F n none true true := by
  have m : (fun c d : R => (∀ j, ((d j : ℤ) - c j) % 3 ≠ 1) ∧ toLex c ≤ toLex d) = E := by
    funext c d; simp [E,lexle]
  have e : {l : List R // l.length = n ∧ IsSolution l} ≃
      {l // l ∈ (LL n).filter (Q none true true)} :=
    Equiv.subtypeEquivRight (fun l => by
      simp only [IsSolution,m]
      simp [mem_LL,Q,pre,rowOK,Fin.forall_fin_succ])
  rw [a,Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,corr]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4600 in
lemma vanish (n : ℕ) : ∀ t ∈ (univ : Finset (Option R)), ∀ p q,
    F (n+5) t p q + 6*F (n+3) t p q + F (n+1) t p q =
    4*F (n+4) t p q + 4*F (n+2) t p q := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    intro t ht p q
    simp only [add_right_comm n 1,F.eq_2 t p q,re,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    split
    · exact ih _ (mem_univ _) _ _ 
    · simp

set_option maxHeartbeats 2500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a229446.main := by
  have recA (n) : (a (n+5) : ℤ) = 4*a (n+4) - 6*a (n+3) + 4*a (n+2) - a (n+1) := by
    have := vanish n none (mem_univ _) true true
    simp only [eq]
    omega
  have ini : a 1=8 ∧ a 2=13 ∧ a 3=22 ∧ a 4=37 := by
    simp only [eq]
    decide +kernel
  obtain ⟨v1,v2,v3,v4⟩ := ini
  generalize a = f at *
  refine ⟨fun n h => ?_,?_,fun n h => ?_⟩
  · induction n using Nat.strong_induction_on with | h n ih =>
    rcases n with _|_|_|_|_|n
    all_goals try solve | omega | norm_num [v1,v2,v3,v4]
    have e := recA n
    qify at e
    rw [e]
    repeat rw [ih _ (by omega) (by omega)]
    push_cast
    ring
  · ring_nf
    ext (_|_|_|_|n) <;>
      simp [← map_ofNat C,coeff_X_pow,coeff_X,coeff_mul_X_pow',v1,v2,v3,v4] <;> try norm_num
    have e := recA n
    qify at e
    simp only [Nat.add_comm 1]
    linear_combination e
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h
    simpa using recA n
