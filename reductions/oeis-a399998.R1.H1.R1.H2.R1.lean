import OMAReductions.R_oeis_a399998_R1_H1_R1

-- Reduction oeis-a399998.R1.H1.R1.H2.R1 of step oeis-a399998.R1.H1.R1.H2
-- Credit: @sturdy4days
-- Source: https://oeis.org/A399998 (Rok Cestnik)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387281 (@czm111111)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/123501 (@masmt555)
-- Source: https://lefttosolve.com/p/oeis-a399998.R1.H1.R1.H2
-- @Deldor14's notes 3295664 and 3295808 analyse the parent edge at
-- a first failure. Here we budget exceptional levels over a whole chain.

/-!
# The fourth-root bound from the size and frequency of drops

Put b = a(t), q = a(t+1), J = a(b)^2. The cubic estimate at b gives
J^3 ≤ 4 b^4. Away from the exceptional levels, 3J ≤ 2q^3, paid for by
the increment of the quartic potential. At exceptional levels H1
still gives J^3 ≤ 4 q^10. A parent chain visits each height only once,
so we can use the number of different exceptional heights in H2,
even when many drops land at the same height elsewhere in the tree.

The hypotheses concern adjacent values on cubic prefixes. Both are
open. This implication alone does not establish either the original
index safety assertion or the asymptotic.
-/

namespace OMA.R_oeis_a399998_R1_H1_R1_H2_R1

open OMA.R_oeis_a399998_R1.NestedSquare

/-- An amplitude bound on a single drop. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 0 →
    (∀ n, a (n+1) = a (n - a (a n)^2) + 1) →
    ∀ N, 3 ≤ N → (∀ i ≤ N, (a i)^3 ≤ 2*i^2) →
      ∀ t < N, (a t)^2 ≤ (a (t+1))^5

/-- A sparse cover of the exceptional landing heights between 4 and the
final height. There is no constraint on their multiplicities. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 0 →
    (∀ n, a (n+1) = a (n - a (a n)^2) + 1) →
    ∀ N, 3 ≤ N → (∀ i ≤ N, (a i)^3 ≤ 2*i^2) →
      ∃ E : Finset ℕ, 6912 * E.card^3 ≤ (a N)^2 ∧
        ∀ t < N, 4 ≤ a (t+1) → a (t+1) ≤ a N →
          2 * (a (t+1))^9 < 27 * (a t)^4 → a (t+1) ∈ E

/- A small-height vertex has its parent at height at most two.
The amplitude hypothesis bounds its driver by 15, so it suffices
to certify the first 33 entries, packed here in increasing powers of ten. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1400000 in
lemma initial_heights {a : ℕ → ℕ} {N : ℕ} (az : a 0 = 0)
    (step : ∀ t, a (t+1) = a (t - a (a t)^2) + 1)
    (D : ∀ t < N, (a t)^2 ≤ (a (t+1))^5) :
    ∀ n ≤ N, a n ≤ 3 → 12*n ≤ 3*(a n)^4 + 36 ∧ (3 ≤ n → 2 ≤ a n) := by
  let tab : ℕ → ℕ := fun i => (864747566374554635435343342322110 / 10^i) % 10
  have table : (∀ i : Fin 32, tab (i.val+1) = tab (i.val - tab (tab i.val)^2) + 1) ∧
      (∀ i : Fin 33, (i.val ≤ 15 → tab i.val ≤ 5) ∧ (tab i.val ≤ 2 → i.val ≤ 6) ∧
        (tab i.val ≤ 3 → 12*i.val ≤ 3*(tab i.val)^4 + 36) ∧
        (3 ≤ i.val → 2 ≤ tab i.val)) := by
    dsimp only [tab]
    decide +kernel
  have agree : ∀ i ≤ 32, a i = tab i :=
    prefix_agrees 32 az (by rfl) (fun n _ => step n) (fun j hj => table.1 ⟨j,hj⟩)
  have cert (i : ℕ) (hi : i ≤ 32) :
      (i ≤ 15 → a i ≤ 5) ∧ (a i ≤ 2 → i ≤ 6) ∧
      (a i ≤ 3 → 12*i ≤ 3*(a i)^4 + 36) ∧ (3 ≤ i → 2 ≤ a i) := by
    rw [agree i hi]
    exact table.2 ⟨i,by omega⟩
  have early : ∀ n ≤ N, a n ≤ 3 → n ≤ 32 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn hsmall
      cases n with
      | zero => omega
      | succ t =>
        have h15 : a t < 16 := by
          apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
          exact lt_of_le_of_lt ((D t hn).trans (Nat.pow_le_pow_left hsmall 5)) (by decide)
        have h5 := (cert (a t) (by omega)).1 (by omega)
        have h25 : a (a t)^2 ≤ 25 := Nat.pow_le_pow_left h5 2
        rw [step t] at hsmall
        have h2 : a (t - a (a t)^2) ≤ 2 := by omega
        have r := ih (t - a (a t)^2) (by omega) (by omega) (by omega)
        have h6 := (cert _ r).2.1 h2
        omega
  intro n hn hsmall
  have h := (cert n (early n hn hsmall)).2.2
  exact ⟨h.1 hsmall, h.2⟩

lemma ordinary_charge {b q J : ℕ} (hc : J^3 ≤ 4*b^4)
    (h : 27*b^4 ≤ 2*q^9) : 3*J ≤ 2*q^3 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  calc
    (3*J)^3 = 27*J^3 := by ring
    _ ≤ 27*(4*b^4) := Nat.mul_le_mul_left _ hc
    _ = 4*(27*b^4) := by ring
    _ ≤ 4*(2*q^9) := Nat.mul_le_mul_left _ h
    _ = (2*q^3)^3 := by ring

lemma quartic_step {p : ℕ} (hp : 3 ≤ p) :
    3*p^4 + 12 + 8*(p+1)^3 ≤ 3*(p+1)^4 := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hp
  calc
    _ ≤ _ + (4*x^3 + 30*x^2 + 60*x + 1) := Nat.le_add_right _ _
    _ = _ := by ring

lemma absorb {c B q : ℕ} (hc : 6912*c^3 ≤ q^2)
    (hB : B^3 ≤ 4*q^10) : 12*c*B ≤ q^4 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  calc
    (12*c*B)^3 = 432 * (4*c^3) * B^3 := by ring
    _ ≤ 432 * (4*c^3) * (4*q^10) := Nat.mul_le_mul_left _ hB
    _ = (6912*c^3) * q^10 := by ring
    _ ≤ q^2 * q^10 := Nat.mul_le_mul_right _ hc
    _ = (q^4)^3 := by ring

/- An exceptional step costs one additional height, not one additional
occurrence anywhere in the prefix. B controls all jumps on the chain
above the initial three heights. -/
set_option maxHeartbeats 1600000 in
lemma potential {a : ℕ → ℕ} {N : ℕ} (E : Finset ℕ) (az : a 0 = 0)
    (step : ∀ t, a (t+1) = a (t - a (a t)^2) + 1)
    (hc : ∀ i ≤ N, (a i)^3 ≤ 2*i^2)
    (D : ∀ t < N, (a t)^2 ≤ (a (t+1))^5)
    (cover : ∀ t < N, 4 ≤ a (t+1) → a (t+1) ≤ a N →
        2 * (a (t+1))^9 < 27 * (a t)^4 → a (t+1) ∈ E) :
    ∀ n ≤ N, a n ≤ a N → ∃ B : ℕ, B^3 ≤ 4*(a n)^10 ∧
      12*n ≤ 3*(a n)^4 + 36 + 12*(E.filter fun v => v ≤ a n).card*B := by
  have hindex := prefix_index_bound N az (fun i _ => step i)
  have hinit := initial_heights az step D
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn htop
    by_cases low : a n ≤ 3
    · refine ⟨0, by simp, ?_⟩
      simpa using (hinit n hn low).1
    cases n with
    | zero => omega
    | succ t =>
      let J := a (a t)^2
      let s := t - J
      let q := a (t+1)
      have hq : q = a s + 1 := step t
      have h4 : 4 ≤ q := by omega
      have lt : s < t+1 := Nat.lt_succ_of_le (Nat.sub_le _ _)
      obtain ⟨B,hB,hp⟩ := ih s lt (by omega) (by omega)
      have hj : J^3 ≤ 4*(a t)^4 := by
        have h := hc (a t) ((hindex t (by omega)).trans (by omega))
        calc
          J^3 = ((a (a t))^3)^2 := by dsimp [J]; ring
          _ ≤ (2*(a t)^2)^2 := Nat.pow_le_pow_left h 2
          _ = _ := by ring
      have hJ : J^3 ≤ 4*q^10 := by
        calc
          _ ≤ 4*(a t)^4 := hj
          _ = 4*((a t)^2)^2 := by ring
          _ ≤ 4*(q^5)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (D t hn) 2)
          _ = _ := by ring
      let M := max B J
      refine ⟨M, ?_, ?_⟩
      · rcases le_total B J with h | h
        · rw [show M = J from max_eq_right h]
          exact hJ
        · rw [show M = B from max_eq_left h]
          exact hB.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (show a s ≤ q by omega) 10))
      let P := E.filter fun v => v ≤ a s
      let Q := E.filter fun v => v ≤ q
      have inc : P ⊆ Q := by
        intro v hv
        obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨h1, h2.trans (by omega)⟩
      have size := Finset.card_le_card inc
      have base : 12*P.card*B ≤ 12*P.card*M :=
        Nat.mul_le_mul_left _ (le_max_left _ _)
      have paid : 3*(a s)^4 + 12 + 8*q^3 ≤ 3*q^4 := by
        rw [hq]
        exact quartic_step (by omega)
      have gap : t ≤ s + J := by dsimp [s]; omega
      change 12*s ≤ 3*(a s)^4 + 36 + 12*P.card*B at hp
      change 12*(t+1) ≤ 3*q^4 + 36 + 12*Q.card*M
      by_cases free : 27*(a t)^4 ≤ 2*q^9
      · have paidJ := ordinary_charge hj free
        have mono := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 12 size)
        omega
      · have here : q ∈ Q := Finset.mem_filter.mpr
          ⟨cover t hn h4 htop (lt_of_not_ge free), le_rfl⟩
        have earlier : q ∉ P := fun h => by
          have hle : q ≤ a s := (Finset.mem_filter.mp h).2
          omega
        have jump : P.card + 1 ≤ Q.card :=
          Finset.card_lt_card ⟨inc, fun back => earlier (back here)⟩
        have extra : 12*P.card*M + 12*J ≤ 12*Q.card*M := by
          calc
            _ ≤ 12*P.card*M + 12*M := Nat.add_le_add_left (Nat.mul_le_mul_left _ (le_max_right _ _)) _
            _ = 12*(P.card+1)*M := by ring
            _ ≤ _ := Nat.mul_le_mul_right M (Nat.mul_le_mul_left _ jump)
        omega

theorem main : H1 → H2 → OMA.R_oeis_a399998_R1_H1_R1.H2 := by
  intro hamp hrare a az step N hN hc
  have D := hamp a az step N hN hc
  obtain ⟨E,card,cover⟩ := hrare a az step N hN hc
  obtain ⟨B,hB,hp⟩ := potential E az step hc D cover N le_rfl le_rfl
  have hE : 6912 * (E.filter fun v => v ≤ a N).card^3 ≤ (a N)^2 :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Finset.card_filter_le _ _) 3)) card
  have ht := absorb hE hB
  have hq : 2 ≤ a N := by
    by_cases h : a N ≤ 3
    · exact (initial_heights az step D N le_rfl h).2 hN
    · omega
  have hf : 3*N ≤ (a N)^4 + 9 := by omega
  have sq : 4 ≤ (a N)^2 := Nat.pow_le_pow_left hq 2
  exact hf.trans (by nlinarith only [sq])

end OMA.R_oeis_a399998_R1_H1_R1_H2_R1
