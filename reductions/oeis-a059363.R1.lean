import OMAStatements.S_oeis_a059363

/-!
# A059363: no accepted term has three prime factors

`a(n) = Nat.nth accepted (n - 1)`, so the statement needs two things:

* `H1` — **the sequence is infinite.**  Without it `Nat.nth` returns `0` past the
  last term and `Ω 0 = 0 ≠ 2`, so this is a genuine obligation, not bookkeeping.
* `H2` — **no accepted `k ≥ 3` has `Ω(k) ≥ 3`.**  This is the heart.

**Ruling out `Ω(k) = 0` and `Ω(k) = 1` is proved below, not assumed.**  Since
`1` is accepted, every later accepted `k` must satisfy `Ω(1 + k) = Ω(1) + Ω(k) =
Ω(k)`.  If `Ω(k) = 1` then `k` and `k + 1` would both be prime, impossible for
`k ≥ 3` because one of them is even and exceeds `2`.  If `Ω(k) = 0` then `k ≤ 1`.
The glue does the list bookkeeping that this needs from the statement's
definition: every member of `acceptedThrough b` is at most `b`, members persist
as `b` grows, so `1 ∈ acceptedThrough (k - 1)`, and acceptance of `k` means the
`List.all` test held against that list.  It also shows `a n ≥ 3` for `n > 2`: `0`
is not accepted, so `Nat.nth accepted j ≥ j + 1` by strict monotonicity.

**Data** (exact sieve of `Ω` to `4·10⁷`, every `k ≤ 2·10⁷` tested).  The terms are
`1, 2, 25, 745, 2306, 7081, 31945, 435866, 716881, 733442, 4106917`, all with
`Ω = 2` from the third on: `25 = 5²`, `745 = 5·149`, `2306 = 2·1153`,
`7081 = 73·97`, and so on.  `H2` is a *race*, which is what makes it hard:
347,561 integers with `Ω(k) ≥ 3` pass the tests against both `a(1) = 1` and
`a(2) = 2` and are then killed only by a later term.  The number killed by each
term is a(3): 313,328; a(4): 26,924; a(5): 6,167; a(6): 894; a(7): 207;
a(8): 33; a(9): 7; a(10): 1.  So each new term thins the surviving candidates,
but nothing in sight forces every one of them to die before it would be
accepted.  That uniform statement is `H2`.

Source: https://oeis.org/A059363
-/

namespace OMA.R_oeis_a059363_R1

open OMA.S_oeis_a059363
open scoped ArithmeticFunction.Omega

/-- **The sequence is infinite.** -/
def H1 : Prop := {k : ℕ | accepted k}.Infinite

/-- **No accepted term beyond `2` has three or more prime factors.** -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → accepted k → Ω k ≤ 2

private lemma mem_le : ∀ b x, x ∈ acceptedThrough b → x ≤ b := by
  intro b
  induction b with
  | zero => intro x hx; simp [acceptedThrough] at hx
  | succ b ih =>
    intro x hx
    simp only [acceptedThrough] at hx
    split_ifs at hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact le_rfl
      · exact (ih x hx).trans (Nat.le_succ b)
    · exact (ih x hx).trans (Nat.le_succ b)

private lemma mem_succ {b x : ℕ} (hx : x ∈ acceptedThrough b) :
    x ∈ acceptedThrough (b + 1) := by
  simp only [acceptedThrough]
  split_ifs
  · exact List.mem_cons_of_mem _ hx
  · exact hx

private lemma mem_mono {b x : ℕ} (hx : x ∈ acceptedThrough b) :
    ∀ c, b ≤ c → x ∈ acceptedThrough c := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base => exact hx
  | succ c _ ih => exact mem_succ ih

private lemma cond {k : ℕ} (hk : accepted k) (hk1 : 1 ≤ k) :
    ∀ x ∈ acceptedThrough (k - 1), Ω (x + k) = Ω x + Ω k := by
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
  unfold accepted at hk
  simp only [acceptedThrough] at hk
  split_ifs at hk with h
  · intro x hx
    simp only [Nat.add_sub_cancel] at hx
    have := List.all_eq_true.mp h x hx
    simpa using this
  · exact absurd (mem_le b _ hk) (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a059363.main := by
  intro h1 h2 n hn
  have hmem : accepted (a n) := Nat.nth_mem_of_infinite (p := accepted) h1 _
  have h0 : ¬ accepted 0 := by simp [accepted, acceptedThrough]
  have hge : ∀ j, j + 1 ≤ Nat.nth accepted j := by
    intro j
    induction j with
    | zero =>
      have hm := Nat.nth_mem_of_infinite (p := accepted) h1 0
      rcases Nat.eq_zero_or_pos (Nat.nth accepted 0) with h | h
      · rw [h] at hm; exact absurd hm h0
      · omega
    | succ j ih =>
      have := Nat.nth_strictMono (p := accepted) h1 (by omega : j < j + 1)
      omega
  have hk3 : 3 ≤ a n := by
    have := hge (n - 1)
    show 3 ≤ Nat.nth accepted (n - 1)
    omega
  have hle := h2 (a n) hk3 hmem
  have hc := cond hmem (by omega)
  have h1mem : 1 ∈ acceptedThrough (a n - 1) :=
    mem_mono (b := 1) (by simp [acceptedThrough]) _ (by omega)
  have hΩ := hc 1 h1mem
  rw [ArithmeticFunction.cardFactors_one, zero_add] at hΩ
  rcases (by omega : Ω (a n) = 0 ∨ Ω (a n) = 1 ∨ Ω (a n) = 2) with h | h | h
  · exfalso
    simp [ArithmeticFunction.cardFactors_apply] at h
    omega
  · exfalso
    have hkp : (a n).Prime := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h
    rw [h] at hΩ
    have hk1p : (1 + a n).Prime := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hΩ
    rcases hkp.eq_two_or_odd with h2' | h2' <;>
      rcases hk1p.eq_two_or_odd with h3 | h3 <;> omega
  · exact h

end OMA.R_oeis_a059363_R1
