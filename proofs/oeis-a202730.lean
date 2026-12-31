import OMAStatements.S_oeis_a202730
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset OMA.S_oeis_a202730 PowerSeries

-- After the first ascent in column three, every remaining row is allowed.
def mark (o : Option Row) := decide (o.map (·.2.2) = some 2)

def hits (b : Bool) (l : List Row) : ℤ :=
  ((b || follows 0 0 (l.map (·.2.2))) && mark l.getLast?).toNat

def count (b : Bool) (n : ℕ) := ∑ l ∈ words (n+1), hits b l

theorem small {n l} (h : l ∈ words n) (f : Row → ℕ) (p d : ℕ)
    (b : ∀ r ∈ rows, f r ≤ d+1) : follows p d (l.map f) = true := by
  induction n generalizing l p d with
  | zero => simp [words] at h; simp [h,follows]
  | succ n ih =>
    obtain ⟨⟨r,t⟩,u,rfl⟩ := mem_map.mp h
    obtain ⟨v,w⟩ := mem_product.mp u
    change follows p d ((r :: t).map f) = true
    simp only [List.map_cons, follows,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨b r v,ih w _ _ fun x e => (b x e).trans (by omega)⟩

theorem ne {n l} (h : l ∈ words (n+1)) : l ≠ [] := by
  obtain ⟨⟨r,t⟩,_,rfl⟩ := mem_map.mp h
  exact List.cons_ne_nil _ _

theorem splitSum (n) (f : List Row → ℤ) :
    (∑ l ∈ words (n+1), f l) = ∑ l ∈ words n, ∑ r ∈ rows, f (r :: l) := by
  rw [words, sum_map, sum_product, sum_comm]
  rfl

theorem five (f : Row → ℤ) : (∑ r ∈ rows, f r) =
    f (0,0,0)+ (f (0,0,1)+ (f (0,1,0)+ (f (0,1,1)+ f (0,1,2)))) := by simp [rows]

theorem counts (n) : count true n = 5^n ∧ 3 * count false n = 2 * (5^n-2^n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have H (b) : count b (n+1) = if b then 5*count true n else
        2*count false n + 2*count true n := by
      unfold count
      rw [splitSum]
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true, mul_sum, ← sum_add_distrib] <;>
        refine sum_congr rfl fun l hl => ?_ <;>
        rw [five] <;> simp [hits, follows,List.getLast?_cons_of_ne_nil (ne hl),
          small hl (·.2.2) 1 1 (by simp [rows])] <;>
        ring
    rw [H,H]
    simp only [if_true,Bool.false_eq_true,if_false,pow_succ]
    constructor <;> linarith

theorem closed (n : ℕ) (h : 2 < n) :
    (150 : ℤ) * a n = 4*5^n - 25*2^n := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
  have e : (a (k+3) : ℤ) = count false (k+1) := by
    rw [a, arrays, card_filter]
    push_cast
    rw [splitSum]
    refine sum_congr rfl fun l hl => ?_
    have bit (b : Bool) : (if b then (1:ℤ) else 0) = b.toNat := by cases b <;> rfl
    rw [five]
    simp only [bit]
    have last (r : Row) : decide ((r :: l).getLast?.map (·.2.2) = some (min (k+3) 3 - 1)) = mark l.getLast? := by
      rw [List.getLast?_cons_of_ne_nil (ne hl),min_eq_right (by omega)]; rfl
    simp [condition, isAscent, hits, last,
      small hl (·.1) 0 0 (by simp [rows]), small hl (·.2.1) 0 0 (by simp [rows])]
  rw [e]
  have t := (counts (k+1)).2
  simp only [pow_add] at *
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a202730.main := by
  refine ⟨closed,?_⟩
  rw [show ((1-2*X)*(1-5*X) : ℤ⟦X⟧) = 1-C 7*X^1+C 10*X^2 by simp; ring,
    show (X*(1-5*X-2*X^2+20*X^3) : ℤ⟦X⟧) = X^1-C 5*X^2-C 2*X^3+C 20*X^4 by simp; ring]
  ext n
  simp only [sub_mul,add_mul,one_mul,mul_assoc,map_add,map_sub,coeff_C_mul,
    coeff_X_pow_mul',coeff_mk,coeff_X_pow]
  rcases n with _|_|_|_|_|k
  · decide
  · decide
  · decide
  all_goals try
    norm_num [show a 1=1 by decide,show a 2=2 by decide]
    have u := closed 3 (by decide)
    have v := closed 4 (by decide)
    norm_num at u v
    omega
  have v := closed (k+5) (by omega)
  have u := closed (k+4) (by omega)
  have t := closed (k+3) (by omega)
  simp only [pow_add] at v u t
  simp [show k+5-2=k+3 by omega,show k+5-1=k+4 by omega,show k+5≠2 by omega,show k+5≠3 by omega,show k+5≠4 by omega]
  linarith
