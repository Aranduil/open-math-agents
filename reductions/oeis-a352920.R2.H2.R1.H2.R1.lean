import OMAReductions.R_oeis_a352920_R2_H2_R1
import Mathlib

-- Reduction oeis-a352920.R2.H2.R1.H2.R1 of step oeis-a352920.R2.H2.R1.H2
-- Credit: @Zihanbubu

/-!
# Records and jumps from the low block

H2 of #388135. Source: https://oeis.org/A352920 and https://oeis.org/A109812.
Instead of estimating the sizes of successor layers (compare
@billylubanski's note), use two extremal statistics. One concerns the
time of reaching a given height, the other the lag in blocks of jumps
from below the base. Allow a short delay P/i². Immediate catch-up
looks too strong: in a simulation for i=18 the height jumps directly
from block 16 to 18, with the low-source record at block 16 for
another two entries. This is motivation only. Neither asks to hit a specified multiple.

The top block is different: disjointness descends to every submask, so
the first entry of a new block is its left endpoint. For every lower
block the greedy test against a low predecessor suffices.
The elementary greedy lemmas are from my #388135, following #380546
by @jmillertasirio and the parent R2 by @kkvirani.
-/
namespace OMA.R_oeis_a352920_R2_H2_R1_H2_R1
open OMA.S_oeis_a352920

private lemma endTerm (n : ℕ) : b (n+1) = (f n).getLastD 0 := by
  have len (k : ℕ) : (f k).length = k + 1 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [f,ih]
  simp only [b, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  cases n with
  | zero => rfl
  | succ n =>
    rw [f, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [len])]
    simp [List.getLastD_eq_getLast?, len]

private lemma lowBits {i x y : ℕ} (hx : x < 2^i) (hy : 2^i ∣ y) :
    x &&& y = 0 := by
  have eq : x &&& (2^i-1) = x := (Nat.and_two_pow_sub_one_eq_mod x i).trans (Nat.mod_eq_of_lt hx)
  rw [← eq, Nat.and_assoc, Nat.and_comm (2^i-1), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_zero_of_dvd hy,Nat.and_zero]

private lemma member (k m : ℕ) : m ∈ f k ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k+1 ∧ b j = m := by
  induction k with
  | zero =>
    constructor
    · intro h
      simp [f] at h
      exact ⟨1,by decide,by decide,by rw [h]; rfl⟩
    · rintro ⟨j,hj,hk,rfl⟩
      rw [show j=1 by omega]
      exact List.mem_singleton_self _
  | succ k ih =>
    have a : f (k+1) = f k ++ [b (k+2)] := by
      rw [endTerm (k+1), f]
      simp [List.getLastD_eq_getLast?]
    rw [a,List.mem_append,ih,List.mem_singleton]
    constructor
    · rintro (⟨j,hj,hk,e⟩|e)
      · exact ⟨j,hj,by omega,e⟩
      · exact ⟨k+2,by omega,by omega,e.symm⟩
    · rintro ⟨j,hj,hk,rfl⟩
      by_cases h : j=k+2
      · right; rw [h]
      exact Or.inl ⟨j,hj,by omega,rfl⟩

private lemma choiceStep (k : ℕ) :
    (0 < b (k+2) ∧ b (k+2) ∉ f k ∧ b (k+2) &&& b (k+1) = 0) ∧
    ∀ m : ℕ, 0 < m → m ∉ f k → m &&& b (k+1) = 0 → b (k+2) ≤ m := by
  let S : Set ℕ := {m | 0 < m ∧ m ∉ f k ∧ m &&& b (k+1) = 0}
  have eq : b (k+2) = sInf S := by
    rw [endTerm (k+1), f]
    simp [S,endTerm,List.getLastD_eq_getLast?]
  have ub (l : List ℕ) (m : ℕ) (hm : m ∈ l) : m ≤ l.sum := by
    induction l with
    | nil => simp at hm
    | cons a l ih =>
      simp only [List.sum_cons]
      rcases List.mem_cons.mp hm with h|h
      · omega
      · exact (ih h).trans (Nat.le_add_left _ _)
  let t := (f k).sum + b (k+1)
  have lt := Nat.lt_two_pow_self (n:=t)
  have hne : S.Nonempty := by
    refine ⟨2^t, by positivity, fun h => ?_, ?_⟩
    · have := ub _ _ h
      unfold t at *
      omega
    · rw [Nat.and_comm]
      exact lowBits (i:=t) (lt_of_le_of_lt (Nat.le_add_left _ _) lt) dvd_rfl
  rw [eq]
  exact ⟨Nat.sInf_mem hne,fun m hm hn h => Nat.sInf_le (s:=S) ⟨hm,hn,h⟩⟩

private lemma noRepeat (j k : ℕ) (hj : 1 ≤ j) (hk : j < k) : b j ≠ b k := by
  obtain ⟨t,ht⟩ : ∃ t, k=t+2 := ⟨k-2,by omega⟩
  subst k
  intro h
  exact (choiceStep t).1.2.1 ((member _ _).mpr ⟨j,hj,by omega,h⟩)

def H1 : Prop :=
  ∀ i : ℕ, 4 < i → ∃ t : ℕ, 2 ≤ t ∧ (i-1)*2^i ≤ b t ∧
    ∃ m : ℕ, 0 < m ∧ m < 2^i-1 ∧ ∀ j : ℕ, 1 ≤ j → j < t + 2^i/(i*i) → b j ≠ m

def H2 : Prop :=
  ∀ i r t : ℕ, 4 < i → 0 < r → r < i → 2 ≤ t →
    r*2^i ≤ b t → (∀ j : ℕ, 1 ≤ j → j < t → b j < r*2^i) →
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ t + 2^i/(i*i) ∧ b (k-1) < 2^i ∧ b t / 2^i ≤ b k / 2^i + 1

private lemma erase (x i : ℕ) : (x / 2^i * 2^i) &&& x = x / 2^i * 2^i := by
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases h : j ≥ i
  · simp [h, Nat.add_sub_of_le h]
  · simp [h]

private lemma reached {t m : ℕ} (ht : 2 ≤ t) (hm : 0 < m) (le : m ≤ b t)
    (disj : m &&& b (t-1) = 0) :
    ∃ j, 1 ≤ j ∧ j ≤ t ∧ b j = m := by
  obtain ⟨k,rfl⟩ : ∃ k, t = k+2 := ⟨t-2,by omega⟩
  by_cases h : m ∈ f k
  · obtain ⟨j,hj,hk,he⟩ := (member _ _).mp h
    exact ⟨j,hj,by omega,he⟩
  exact ⟨k+2,by omega,le_rfl,le_antisymm ((choiceStep k).2 m hm h disj) le⟩

private lemma submask {t m : ℕ} (ht : 2 ≤ t) (hm : 0 < m) (h : m &&& b t = m) :
    ∃ j, 1 ≤ j ∧ j ≤ t ∧ b j = m := by
  have d : b t &&& b (t-1) = 0 := by
    obtain ⟨k,rfl⟩ : ∃ k, t=k+2 := ⟨t-2,by omega⟩
    exact (choiceStep k).1.2.2
  apply reached ht hm
  · exact h.ge.trans Nat.and_le_right
  · calc
      _ = (m &&& b t) &&& b (t-1) := by rw [h]
      _ = 0 := by rw [Nat.and_assoc,d,Nat.and_zero]

theorem main : H1 → H2 → OMA.R_oeis_a352920_R2_H2_R1.H2 := by
  intro high lag i K hi complete q hq lt
  have pow : 0 < 2^i := by positivity
  have big : 1 < 2^i := one_lt_pow₀ (by decide) (by omega)
  obtain ⟨s,hs,large,m,hm,small,early⟩ := high i hi
  obtain ⟨j,hj,hK,hb⟩ := complete m hm small
  have sk : s + 2^i/(i*i) < K := by
    by_contra! h
    exact early j hj (by omega) hb
  let P := fun t => 2 ≤ t ∧ (i-1)*2^i ≤ b t
  have found : ∃ t, P t := ⟨s,hs,large⟩
  let t := Nat.find found
  obtain ⟨ht,bt⟩ : 2 ≤ t ∧ (i-1)*2^i ≤ b t := Nat.find_spec found
  have tk : t + 2^i/(i*i) < K := lt_of_le_of_lt (Nat.add_le_add_right (Nat.find_min' found ⟨hs,large⟩) _) sk
  have first (j) (h : 1 ≤ j) (u : j < t) : b j < (i-1)*2^i := by
    by_cases he : j=1
    · rw [he,show b 1 = 1 from rfl]
      exact big.trans_le (Nat.le_mul_of_pos_left _ (by omega))
    exact lt_of_not_ge (fun w => Nat.find_min found u ⟨by omega,w⟩)
  have height := (Nat.le_div_iff_mul_le pow).mpr bt
  have cap : q ≤ b t / 2^i := by omega
  have goal : ∃ j, 1 ≤ j ∧ j ≤ t + 2^i/(i*i) ∧ b j = q*2^i := by
    rcases cap.eq_or_lt with eq|less
    · rw [eq]
      obtain ⟨a,ha,at',hit⟩ := submask ht (Nat.mul_pos (show 0 < b t / 2^i by omega) pow) (erase _ _)
      exact ⟨a,ha,at'.trans (Nat.le_add_right _ _),hit⟩
    obtain ⟨k,hk,kt,low,up⟩ := lag i (i-1) t hi (by omega) (by omega) ht bt first
    have ge : q*2^i ≤ b k := (Nat.le_div_iff_mul_le pow).mp (by omega)
    obtain ⟨a,ha,ak,hit⟩ := reached hk (Nat.mul_pos hq pow) ge
      ((Nat.and_comm _ _).trans (lowBits low (dvd_mul_left _ _)))
    exact ⟨a,ha,ak.trans kt,hit⟩
  obtain ⟨a,ha,at',hit⟩ := goal
  exact ⟨a,ha,at'.trans_lt tk,hit⟩

end OMA.R_oeis_a352920_R2_H2_R1_H2_R1
