import OMAStatements.S_oeis_a229422
import Mathlib
-- Source: OEIS A229422, https://oeis.org/A229422.
-- Adapt the comparison flag used for A229446 to a single pair of columns.
open OMA.S_oeis_a229422 Finset PowerSeries
abbrev R := Fin 3 × Fin 3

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

abbrev rowOK (r : R) := ((r.2 : ℤ) - r.1) % 3 ≠ 1
abbrev E (r s : R) := ((s.1 : ℤ) - r.1) % 3 ≠ 2 ∧ ((s.2 : ℤ) - r.2) % 3 ≠ 2 ∧ toLex r ≤ toLex s

def pre : Option R → R → Prop
  | none, _ => True
  | some r, s => E r s

instance (t r) : Decidable (pre t r) := by cases t <;> simp only [pre] <;> infer_instance

def Q (t : Option R) (p : Bool) (l : List R) :=
  (∀ r ∈ l, rowOK r) ∧ (∀ r ∈ l.head?, pre t r) ∧ l.IsChain E ∧
  (p → l.map Prod.snd ≤ l.map Prod.fst)

abbrev test (t : Option R) (p : Bool) (r : R) :=
  rowOK r ∧ pre t r ∧ (p → r.2 ≤ r.1)

def F : ℕ → Option R → Bool → ℕ
  | 0,_,_ => 1
  | n+1,t,p => ∑ r : R, if test t p r then
      F n (some r) (p && decide (r.2 = r.1)) else 0

open Classical in
lemma corr (n : ℕ) (t : Option R) (p) : ((LL n).filter (Q t p)).card = F n t p := by
  induction n generalizing t p with
  | zero => simp [LL,Q,F,card_filter,-sum_boole]
  | succ n ih =>
    rw [splitCount,F]
    refine sum_congr rfl fun r _ => ?_
    have h (l) : Q t p (r :: l) ↔ test t p r ∧ Q (some r) (p && decide (r.2 = r.1)) l := by
      simp [Q,test,List.isChain_cons,lcons,pre]
      grind
    split
    · rename_i e; rw [← ih]; exact congrArg Finset.card (filter_congr fun l _ => (h l).trans (and_iff_right e))
    · rename_i e; simp [h,e]

open Classical in
lemma eq (n : ℕ) : a n = F n none true := by
  have e : {l : List R // l.length = n ∧ IsSolution l} ≃
      {l // l ∈ (LL n).filter (Q none true)} :=
    Equiv.subtypeEquivRight (fun l => by simp [mem_LL,Q,pre,IsSolution,E,rowOK])
  rw [a,Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,corr]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4600 in
lemma vanish (n : ℕ) : ∀ t ∈ (univ : Finset (Option R)), ∀ p,
    F (n+6) t p + 10*F (n+4) t p + 5*F (n+2) t p =
    5*F (n+5) t p + 10*F (n+3) t p + F (n+1) t p := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    intro t ht p
    simp only [add_right_comm n 1,F.eq_2 t p,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    split
    · exact ih _ (mem_univ _) _
    · simp

set_option maxHeartbeats 2500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a229422.main := by
  have recA (n) : (a (n+6) : ℤ) = 5*a (n+5) - 10*a (n+4) + 10*a (n+3) - 5*a (n+2) + a (n+1) := by
    have := vanish n none (mem_univ _) true
    simp only [eq]
    omega
  have ini : a 1=5 ∧ a 2=12 ∧ a 3=27 ∧ a 4=55 ∧ a 5=102 := by
    simp only [eq]
    decide +kernel
  obtain ⟨v1,v2,v3,v4,v5⟩ := ini
  generalize a = f at *
  refine ⟨fun n h => ?_,?_,fun n h => ?_⟩
  · induction n using Nat.strong_induction_on with | h n ih =>
    rcases n with _|_|_|_|_|_|n
    all_goals try solve | omega | norm_num [v1,v2,v3,v4,v5]
    have e := recA n
    qify at e
    rw [e]
    repeat rw [ih _ (by omega) (by omega)]
    push_cast
    ring
  · ring_nf
    ext (_|_|_|_|_|n) <;>
      simp [← map_ofNat C,coeff_X_pow,coeff_X,coeff_mul_X_pow',v1,v2,v3,v4,v5] <;> try norm_num
    have e := recA n
    qify at e
    simp only [Nat.add_comm 1]
    linear_combination e
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h
    simpa using recA n
