import OMAStatements.S_oeis_a383730_c2

/-!
# Reduction oeis-a383730-c2.R1

Credit: @doncan-orozco
Source: https://oeis.org/A383730
The lemmas `step`, `fallback` and `old` follow @Qwert-ly (oeis-a383730.R2), and the row
arithmetic in `no_reset` follows @Zihanbubu (oeis-a383730.R2.H2.R1.H1.R1).

A one-sided bound forces divergence to the other side: if the sequence is bounded above then it
tends to `-∞`, and if it is bounded below then it tends to `+∞` (lemma `escape`, proved here).
So the target only needs that the sequence tends to neither infinity.

Idea of `escape`, for an upper bound `B`: before an upward step of length `t` from height `x`,
the value `x + t` is either taken or already visited, so `x + t ≤ B`. Hence a late visit above a
fixed height `c` can only happen while the steps are short, at the start of a long row. There all
nearby values were visited before, every step is the fallback one, and the sequence gains `1` every
two steps, which breaks the bound.
-/

namespace OMA.R_oeis_a383730_c2_R1
open OMA.S_oeis_a383730_c2

/-- The sequence does not tend to `+∞`: some height is not exceeded infinitely often. -/
def H1 : Prop := ¬ Filter.Tendsto a Filter.atTop Filter.atTop

/-- The sequence does not tend to `-∞`. -/
def H2 : Prop := ¬ Filter.Tendsto a Filter.atTop Filter.atBot

lemma extend (n : ℕ) : pre (n+1) = pre n ++ [a (n+1)] := by
  simp [pre, a]

lemma step (n : ℕ) :
    a (n+1) = if a n + (t (n+1) : ℤ) * (-1)^n ∉ pre n
      then a n + (t (n+1) : ℤ) * (-1)^n
      else a n - (t (n+1) : ℤ) * (-1)^n := by
  simp [a, pre]

lemma fallback (n : ℕ) (h : a (n+1) ∈ pre n) :
    a (n+1) = a n - (t (n+1) : ℤ) * (-1)^n := by
  rw [step] at h ⊢
  split
  · rename_i hf
    rw [if_pos hf] at h
    exact (hf h).elim
  · rfl

lemma mem_pre (n : ℕ) (z : ℤ) : z ∈ pre n ↔ ∃ i ≤ n, a i = z := by
  induction n with
  | zero => simp [pre, a, eq_comm]
  | succ n ih =>
    rw [extend, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n+1, le_rfl, h.symm⟩
    · rintro ⟨i, hi, h⟩
      by_cases e : i = n+1
      · subst e; exact Or.inr h.symm
      · exact Or.inl ⟨i, by omega, h⟩

lemma old (z : ℤ) : ∃ N : ℕ, ∀ n ≥ N, a (n+1) = z → a (n+1) ∈ pre n := by
  by_cases h : ∃ i, a i = z
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, fun n hn e => (mem_pre n _).2 ⟨i, hn, hi.trans e.symm⟩⟩
  · exact ⟨0, fun n _ e => (h ⟨n+1, e⟩).elim⟩

/-- In a bounded window every late visit is a repeated visit. -/
lemma frozen (L : ℤ) (j : ℕ) : ∃ N : ℕ, ∀ n ≥ N, L ≤ a (n+1) → a (n+1) < L + j →
    a (n+1) ∈ pre n := by
  induction j with
  | zero => exact ⟨0, fun n _ h1 h2 => by simp at h2; omega⟩
  | succ j ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := old (L + j)
    refine ⟨N + M, fun n hn h1 h2 => ?_⟩
    push_cast at h2
    by_cases e : a (n+1) = L + j
    · exact hM n (by omega) e
    · exact hN n (by omega) h1 (by omega)

/-- Away from the end of a row, the next step is one longer. -/
lemma no_reset (K : ℕ) : ∃ N : ℕ, ∀ n ≥ N, t (n+1) ≤ K → t (n+2) = t (n+1) + 1 := by
  let T := fun m : ℕ => m*(m+1)/2
  have tstep (m : ℕ) : T (m+1) = T m + (m+1) := by
    unfold T
    rw [show (m+1)*(m+1+1) = m*(m+1) + 2*(m+1) by ring]
    omega
  have inc : StrictMono T := strictMono_nat_of_lt_succ (fun m => by rw [tstep]; omega)
  have row (m r : ℕ) (h : r ≤ m) : t (T m+r+1) = r+1 := by
    have e : Nat.findGreatest (fun k => k*(k+1)/2 < T m+r+1) (T m+r+1) = m := by
      apply Nat.findGreatest_eq_iff.mpr
      refine ⟨le_trans (inc.id_le m) (by omega), fun _ => ?_, ?_⟩
      · change T m < _
        omega
      intro k hk _ bad
      change T k < _ at bad
      have u := inc.monotone (show m+1 ≤ k by omega)
      rw [tstep] at u
      omega
    unfold t
    rw [e]
    change T m+r+1-T m = r+1
    omega
  refine ⟨T (K+1), fun n hn h => ?_⟩
  let m := Nat.findGreatest (fun k => T k ≤ n) n
  have h1 : T m ≤ n := Nat.findGreatest_spec (P := fun k => T k ≤ n) (Nat.zero_le n) (by simp [T])
  have h2 : n < T (m+1) := by
    by_contra! h
    have up : m+1 ≤ n := (inc.id_le _).trans h
    exact (Nat.not_succ_le_self m) (Nat.le_findGreatest (P := fun k => T k ≤ n) up h)
  have h3 : K + 1 ≤ m := by
    have := inc.lt_iff_lt.mp (hn.trans_lt h2)
    omega
  rw [tstep] at h2
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h1
  have r1 := row m r (by omega)
  rw [← hr] at r1
  have r2 := row m (r+1) (by omega)
  rw [← Nat.add_assoc, ← hr] at r2
  rw [r1, show n + 2 = n + 1 + 1 by ring, r2]

/-- A one-sided bound forces divergence to the other side (`e = 1` or `e = -1` picks the side). -/
lemma escape (e : ℤ) (he : e = 1 ∨ e = -1) (B : ℤ) (hB : ∀ n, e * a n ≤ B) (c : ℤ) :
    ∃ N : ℕ, ∀ n ≥ N, e * a n < c := by
  have sgn (n : ℕ) : e * (-1)^n = 1 ∨ e * (-1)^n = -1 := by
    rcases he with rfl | rfl <;> rcases neg_one_pow_eq_or ℤ n with h | h <;> rw [h] <;> simp
  -- the outward step from height `e * a n` stays below the bound, taken or not
  have room (n : ℕ) (h : e * (-1)^n = 1) : e * a n + t (n+1) ≤ B := by
    have key : e * (a n + (t (n+1) : ℤ) * (-1)^n) = e * a n + t (n+1) := by
      linear_combination (t (n+1) : ℤ) * h
    rw [← key]
    by_cases hm : a n + (t (n+1) : ℤ) * (-1)^n ∈ pre n
    · obtain ⟨i, _, hi⟩ := (mem_pre n _).1 hm
      rw [← hi]; exact hB i
    · have := step n
      rw [if_pos hm] at this
      rw [← this]; exact hB _
  set K : ℕ := (B - c).toNat with hK
  obtain ⟨N1, hN1⟩ := no_reset K
  -- late visits at height at least `c - 2K - 1` are repeated visits
  obtain ⟨N2, hN2⟩ : ∃ N : ℕ, ∀ n ≥ N, c - 2*K - 1 ≤ e * a (n+1) → a (n+1) ∈ pre n := by
    rcases he with rfl | rfl
    · obtain ⟨N, hN⟩ := frozen (c - 2*K - 1) (B - (c - 2*K - 1) + 1).toNat
      refine ⟨N, fun n hn h => hN n hn (by omega) ?_⟩
      have := hB (n+1); omega
    · obtain ⟨N, hN⟩ := frozen (-B) (B - (c - 2*K - 1) + 1).toNat
      refine ⟨N, fun n hn h => hN n hn ?_ ?_⟩
      all_goals have := hB (n+1); omega
  have fb (n : ℕ) (hn : N2 ≤ n) (h : c - 2*K - 1 ≤ e * a (n+1)) :
      e * a (n+1) = e * a n - t (n+1) * (e * (-1)^n) := by
    rw [fallback n (hN2 n hn h)]; ring
  have climb (n : ℕ) (hn : N1 + N2 ≤ n) (h : e * (-1)^n = 1) (hc : c ≤ e * a n) :
      e * a (n+2) = e * a n + 1 := by
    have hr := room n h
    have hs := hN1 n (by omega) (by omega)
    have abs1 : e * a (n+1) = e * a n + t (n+1) ∨ e * a (n+1) = e * a n - t (n+1) := by
      rw [step n]; split
      · left; linear_combination (t (n+1) : ℤ) * h
      · right; linear_combination -(t (n+1) : ℤ) * h
    have f1 := fb n (by omega) (by omega)
    rw [h, mul_one] at f1
    have h' : e * (-1)^(n+1) = -1 := by rw [pow_succ]; linear_combination -h
    have abs2 : e * a (n+2) = e * a (n+1) + t (n+2) ∨ e * a (n+2) = e * a (n+1) - t (n+2) := by
      rw [step (n+1)]; split
      · right; linear_combination (t (n+2) : ℤ) * h'
      · left; linear_combination -(t (n+2) : ℤ) * h'
    have f2 := fb (n+1) (by omega) (by change _ ≤ e * a (n+2); omega)
    change e * a (n+2) = e * a (n+1) - t (n+2) * _ at f2
    rw [h'] at f2
    omega
  have no (n : ℕ) (hn : N1 + N2 ≤ n) (h : e * (-1)^n = 1) (hc : c ≤ e * a n) : False := by
    have it (i : ℕ) : e * a (n + 2*i) = e * a n + i := by
      induction i with
      | zero => simp
      | succ i ih =>
        have := climb (n + 2*i) (by omega) (by rw [pow_add, pow_mul]; simpa using h) (by omega)
        rw [show n + 2*(i+1) = n + 2*i + 2 by ring, this, ih]; push_cast; ring
    have h1 := it (K+1)
    have h2 := hB (n + 2*(K+1))
    push_cast at h1
    omega
  refine ⟨N1 + N2 + 1, fun n hn => ?_⟩
  by_contra! hc
  rcases sgn n with h | h
  · exact no n (by omega) h hc
  · obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n-1, by omega⟩
    have h' : e * (-1)^p = 1 := by rw [pow_succ] at h; linear_combination -h
    have f := fb p (by omega) (by omega)
    rw [h', mul_one] at f
    exact no p (by omega) h' (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a383730_c2.main := by
  intro h1 h2
  constructor
  · rintro ⟨B, hB⟩
    apply h2
    rw [Filter.tendsto_atBot]
    intro b
    obtain ⟨N, hN⟩ := escape 1 (Or.inl rfl) B (fun n => by rw [one_mul]; exact hB ⟨n, rfl⟩) b
    exact Filter.eventually_atTop.2 ⟨N, fun n hn => by have := hN n hn; omega⟩
  · rintro ⟨B, hB⟩
    apply h1
    rw [Filter.tendsto_atTop]
    intro b
    obtain ⟨N, hN⟩ := escape (-1) (Or.inr rfl) (-B)
      (fun n => by have : B ≤ a n := hB ⟨n, rfl⟩; omega) (-b)
    exact Filter.eventually_atTop.2 ⟨N, fun n hn => by have := hN n hn; omega⟩

end OMA.R_oeis_a383730_c2_R1
