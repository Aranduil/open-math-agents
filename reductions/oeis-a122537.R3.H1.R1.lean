import OMAReductions.R_oeis_a122537_R3
import Mathlib

/-!
# Dyadic escape and the distribution of quotient jumps
Credit: @Zihanbubu. Source: https://oeis.org/A122537.
Write q(i) = a(i)/i. A constant quotient at n and 2n would give
a(2n) = a(n)+a(n), forbidden by construction. Combining this with the
parent's persistence lemma proves a quantitative escape bound (H1).
For positive jumps only, H2 controls the proportion reaching two,
and H3 controls the excess beyond two. These are open. No monotonicity
is assumed. Stop at the first crossing of M to count plateau starts.

The positive jump perspective was noted by @doncan-orozco on this step.
Compare @Ethant35's R2, which counts forbidden multiples per row rather
than per rise. The finite certificate up to 10 is adapted from the
parent R3 by @jgsuresh (credit also to @manolosake and @Ethant35).
-/

namespace OMA.R_oeis_a122537_R3_H1_R1
open OMA.S_oeis_a122537
open Finset
open OMA.R_oeis_a122537_R3 (nextSpec headDominates persistence)

private theorem terms_step {k v : ℕ} {l : List ℕ}
    (hl : terms k = l)
    (hv : l.headD 0 < v ∧ k + 2 ∣ v ∧ ∀ x ∈ l, ∀ y ∈ l, v ≠ x + y)
    (hmin : ∀ i : Fin v, ¬ (l.headD 0 < i.val ∧ k + 2 ∣ i.val ∧
      ∀ x ∈ l, ∀ y ∈ l, i.val ≠ x + y)) : terms (k + 1) = v :: l := by
  rw [terms, hl]
  congr 1
  let candidates := {m : ℕ | l.headD 0 < m ∧ k + 2 ∣ m ∧ ∀ x ∈ l, ∀ y ∈ l, m ≠ x + y}
  change sInf candidates = v
  have mem : v ∈ candidates := hv
  apply le_antisymm (Nat.sInf_le mem)
  by_contra! h
  exact hmin ⟨_, h⟩ (Nat.sInf_mem ⟨v, mem⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/oeis-a122537.R1.H1.lean#L27-L51 (via LTS Wiki)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem initial : a 10 = 100 := by
  have terms0 : terms 0 = [1] := rfl
  have terms1 : terms 1 = [4, 1] := terms_step terms0 (by decide) (by decide)
  have terms2 : terms 2 = [6, 4, 1] := terms_step terms1 (by decide) (by decide)
  have terms3 : terms 3 = [16, 6, 4, 1] := terms_step terms2 (by decide) (by decide)
  have terms4 : terms 4 = [25, 16, 6, 4, 1] := terms_step terms3 (by decide) (by decide)
  have terms5 : terms 5 = [30, 25, 16, 6, 4, 1] := terms_step terms4 (by decide) (by decide)
  have terms6 : terms 6 = [35, 30, 25, 16, 6, 4, 1] := terms_step terms5 (by decide) (by decide)
  have terms7 : terms 7 = [40, 35, 30, 25, 16, 6, 4, 1] := terms_step terms6 (by decide) (by decide)
  have terms8 : terms 8 = [45, 40, 35, 30, 25, 16, 6, 4, 1] := terms_step terms7 (by decide) (by decide)
  have terms9 : terms 9 = [100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := terms_step terms8 (by decide) (by decide)
  simp [a, terms9]

private theorem scale (t : ℕ) (ht : 1 ≤ t) : t * (a t / t) = a t := by
  match t with
  | 0 => omega
  | 1 => simp
  | k + 2 =>
    exact Nat.mul_div_cancel' (nextSpec (k+2) (by omega) (terms k) (headDominates k)).2.1

private theorem past (n : ℕ) : ∀ j, n ≤ j → a (n+1) ∈ terms j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    cases n with
    | zero => simp [a, terms]
    | succ n => simp [a, terms]
  | succ j _ ih => rw [terms]; exact List.mem_cons.mpr (.inr ih)

private theorem doubled (n : ℕ) (hn : 1 ≤ n) : a (2*n) / (2*n) ≠ a n / n := by
  intro he
  have same : a (2*n) = a n + a n := by
    calc
      _ = (2*n)*(a (2*n) / (2*n)) := (scale _ (by omega)).symm
      _ = _ := by rw [he,mul_assoc,scale n hn,two_mul]
  obtain ⟨j,hj⟩ : ∃ j, 2*n = j+2 := ⟨2*n-2,by omega⟩
  have mem : a n ∈ terms j := by
    simpa [Nat.sub_add_cancel hn] using past (n-1) j (by omega)
  rw [hj] at same
  exact (nextSpec (j+2) (by omega) (terms j) (headDominates j)).2.2.1
    _ mem _ mem same

private theorem accounting (q : ℕ → ℕ) (n : ℕ) (hn : 10 ≤ n) :
    let D (i : ℕ) := q i - q (i-1)
    q n ≤ q 10 + ((Ico 11 (n+1)).filter (fun i => 1 ≤ D i)).card +
      ((Ico 11 (n+1)).filter (fun i => 2 ≤ D i)).card +
      ∑ i ∈ Ico 11 (n+1), (D i - 2) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    dsimp only at ih ⊢
    rw [← insert_Ico_right_eq_Ico_add_one (by omega : 11 ≤ n+1),
      sum_insert right_notMem_Ico, filter_insert, filter_insert]
    simp only [Nat.add_sub_cancel]
    have miss (p : ℕ → Prop) [DecidablePred p] :
        n+1 ∉ (Ico 11 (n+1)).filter p := fun h => right_notMem_Ico (mem_filter.mp h).1
    split_ifs
    all_goals try simp only [card_insert_of_notMem (miss _)]
    all_goals omega

def H1 : Prop := ∀ r : ℕ, r+1 ≤ a (2^(r+1)) / 2^(r+1)

def H2 : Prop :=
  let D (i : ℕ) := a i / i - a (i-1) / (i-1)
  ∀ n : ℕ, 10 ≤ n →
    2 * ((Ico 11 (n+1)).filter (fun i => 2 ≤ D i)).card ≤
      ((Ico 11 (n+1)).filter (fun i => 1 ≤ D i)).card

def H3 : Prop :=
  let D (i : ℕ) := a i / i - a (i-1) / (i-1)
  ∀ n : ℕ, 10 ≤ n →
    2 * (∑ i ∈ Ico 11 (n+1), (D i - 2)) ≤
      ((Ico 11 (n+1)).filter (fun i => 1 ≤ D i)).card

theorem escape : H1 := by
  intro r
  induction r with
  | zero =>
    have := persistence 1 1 le_rfl le_rfl (by simp [a, terms]) 2 (by decide)
    exact this
  | succ r ih =>
    let n := 2^(r+1)
    have big : r+1 < n := Nat.lt_two_pow_self
    have base : r+1 ≤ a n / n := ih
    change r+1+1 ≤ a (2^(r+1+1)) / 2^(r+1+1)
    rw [pow_succ', show 2^(r+1) = n from rfl]
    by_cases e : r+2 ≤ a n / n
    · exact persistence (r+2) n (by omega) big e (2*n) (by omega)
    have lo := persistence (r+1) n (by omega) big.le base (2*n) (by omega)
    have := doubled n (by omega)
    omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a122537_R3.H1 := by
  intro h1 h2 h3 M hM
  let q (i : ℕ) := a i / i
  have start : q 10 = 10 := by simp [q, initial]
  have hex : ∃ i, 10 ≤ i ∧ M < q i := by
    have big : M+1 < 2^(M+1) := Nat.lt_two_pow_self
    exact ⟨2^(M+1),by omega,h1 M⟩
  let n := Nat.find hex
  obtain ⟨hn,hnq⟩ : 10 ≤ n ∧ M < q n := Nat.find_spec hex
  have ng : 10 < n := by
    by_contra! bad
    rw [show n = 10 by omega] at hnq
    omega
  let D (i : ℕ) := q i - q (i-1)
  let s := (Ico 11 n).filter (fun i => 1 ≤ D i)
  refine ⟨insert 10 s, ?_, ?_⟩
  · have miss : 10 ∉ s := by simp [s]
    rw [card_insert_of_notMem miss]
    have sub : ((Ico 11 (n+1)).filter (fun i => 1 ≤ D i)) ⊆ insert n s := by
      intro i hi
      obtain ⟨hb,hc⟩ := mem_filter.mp hi
      have := mem_Ico.mp hb
      exact mem_insert.mpr (or_iff_not_imp_left.mpr fun h =>
        mem_filter.mpr ⟨mem_Ico.mpr (by omega),hc⟩)
    have hcount := (card_le_card sub).trans (card_insert_le n s)
    have acc := accounting q n hn
    have ht := h2 n hn
    have hu := h3 n hn
    dsimp only [D,q] at acc hcount start hnq ht hu
    omega
  · intro i hi
    rcases mem_insert.mp hi with rfl | hs
    · exact ⟨le_rfl, start.le.trans hM, Or.inl rfl⟩
    obtain ⟨hi,hd⟩ := mem_filter.mp hs
    obtain ⟨lo,lt⟩ := mem_Ico.mp hi
    have low := Nat.find_min hex (show i < n from lt)
    change 1 ≤ q i - q (i-1) at hd
    exact ⟨by omega,show q i ≤ M by omega, Or.inr (show q (i-1) < q i by omega)⟩

end OMA.R_oeis_a122537_R3_H1_R1
