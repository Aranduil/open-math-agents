import OMAStatements.S_oeis_a192931

/-!
The common benchmark is floor(r/2) multiplied by the product of the
proportions of admissible offsets modulo primes up to r^(2/3).
Since each modulus is at most r, subtraction in the local test is exact.
Denominators are cleared in both inequalities.
-/

namespace OMA.R_oeis_a192931_R1

open scoped Classical
open OMA.S_oeis_a192931

/-- A lower estimate for offsets surviving the small prime sieve. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ r : ℕ, N ≤ r → r.Prime →
    let L := (Finset.range (r + 1)).filter fun l => l.Prime ∧ l^3 ≤ r^2
    let A := fun l : ℕ => ((Finset.range l).filter fun d =>
      ¬ l ∣ (r-d)*(r+d)*((r-d)*(r+d)-2)).card
    let S := (Finset.range (r/2+1)).filter fun d =>
      ∀ l : ℕ, l.Prime → l ∣ (r-d)*(r+d)*((r-d)*(r+d)-2) → r^2 < l^3
    (r/2) * (∏ l ∈ L, A l) < S.card * (∏ l ∈ L, l)

/-- An upper estimate for the balanced prime solutions of the quadratic equation. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ r : ℕ, N ≤ r → r.Prime →
    let L := (Finset.range (r + 1)).filter fun l => l.Prime ∧ l^3 ≤ r^2
    let A := fun l : ℕ => ((Finset.range l).filter fun d =>
      ¬ l ∣ (r-d)*(r+d)*((r-d)*(r+d)-2)).card
    let T := (Finset.range (r/2+1)).filter fun d =>
      (r-d).Prime ∧ (r+d).Prime ∧ ∃ s t : ℕ, s.Prime ∧ t.Prime ∧
        r^2 < s^3 ∧ r^2 < t^3 ∧ d^2 + s*t + 2 = r^2
    T.card * (∏ l ∈ L, l) ≤ (r/2) * (∏ l ∈ L, A l)

lemma prime_of_rough {n r : ℕ} (hr : 8 ≤ r) (hn : 2 ≤ n) (hb : n ≤ 2*r)
    (h : ∀ l : ℕ, l.Prime → l ∣ n → r^2 < l^3) : n.Prime := by
  by_contra hc
  have hs := (Nat.minFac_sq_le_self (by omega : 0 < n) hc).trans hb
  have h2 : 2 * n.minFac ≤ r := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ (0 : ℕ))).mp
    nlinarith
  apply (h n.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n)).not_ge
  calc
    n.minFac ^ 3 = n.minFac ^ 2 * n.minFac := by ring
    _ ≤ 2 * r * n.minFac := Nat.mul_le_mul_right _ hs
    _ = r * (2 * n.minFac) := by ring
    _ ≤ r * r := Nat.mul_le_mul_left r h2
    _ = r ^ 2 := by ring

lemma semiprime_of_rough {n r : ℕ} (hn : 2 ≤ n) (hb : n ≤ r^2)
    (h : ∀ l : ℕ, l.Prime → l ∣ n → r^2 < l^3) (hc : ¬ n.Prime) :
    ∃ s t : ℕ, s.Prime ∧ t.Prime ∧ r^2 < s^3 ∧ r^2 < t^3 ∧ n = s*t := by
  let s := n.minFac
  have hs : s.Prime := Nat.minFac_prime (by omega)
  have hd : s ∣ n := Nat.minFac_dvd n
  have hlarge := h s hs hd
  obtain ⟨t, he⟩ := hd
  have ht : 2 ≤ t := by
    by_contra ht
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with h0 | h1
    · rw [h0, mul_zero] at he
      omega
    · rw [h1, mul_one] at he
      exact hc (he.symm ▸ hs)
  have htd : t ∣ n := ⟨s, by rw [mul_comm t s]; exact he⟩
  have htp : t.Prime := by
    by_contra htc
    have hst : s ≤ t.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (by omega : t ≠ 1)).two_le ((Nat.minFac_dvd t).trans htd)
    have hsq := (Nat.pow_le_pow_left hst 2).trans
      (Nat.minFac_sq_le_self (by omega : 0 < t) htc)
    apply hlarge.not_ge
    calc
      s^3 = s * s^2 := by ring
      _ ≤ s * t := Nat.mul_le_mul_left _ hsq
      _ = n := he.symm
      _ ≤ r^2 := hb
  exact ⟨s, t, hs, htp, hlarge, h t htp htd, he⟩

lemma bad_offset {r d : ℕ} (hr : 8 ≤ r) (hd : d ≤ r/2)
    (h : ∀ l : ℕ, l.Prime → l ∣ (r-d)*(r+d)*((r-d)*(r+d)-2) → r^2 < l^3)
    (hzero : reps r = 0) :
    (r-d).Prime ∧ (r+d).Prime ∧ ∃ s t : ℕ, s.Prime ∧ t.Prime ∧
        r^2 < s^3 ∧ r^2 < t^3 ∧ d^2 + s*t + 2 = r^2 := by
  have hp : (r-d).Prime :=
    prime_of_rough hr (by omega) (by omega) (fun l hl hv =>
      h l hl (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hv _) _))
  have hq : (r+d).Prime :=
    prime_of_rough hr (by omega) (by omega) (fun l hl hv =>
      h l hl (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv _) _))
  have hprod : d^2 + (r-d)*(r+d) = r^2 := by
    have e : r-d+d = r := by omega
    nlinarith [congrArg (fun x : ℕ => x * (r+d)) e]
  have hlow : 2*2 ≤ (r-d)*(r+d) := Nat.mul_le_mul hp.two_le hq.two_le
  have hc : ¬ ((r-d)*(r+d)-2).Prime := by
    intro ht
    apply (Nat.ne_of_gt (show 0 < reps r from ?_)) hzero
    apply Finset.card_pos.mpr
    refine ⟨r-d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, by omega⟩, ?_⟩⟩
    rw [show 2*r-(r-d) = r+d by omega]
    exact ⟨hp, hq, ht⟩
  obtain ⟨s,t,hs,ht,hsl,htl,he⟩ :=
    semiprime_of_rough (r := r) (by omega) (by omega)
      (fun l hl hv => h l hl (dvd_mul_of_dvd_right hv _)) hc
  exact ⟨hp, hq, s, t, hs, ht, hsl, htl, by omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a192931.main := by
  rintro ⟨N, hl⟩ ⟨M, hu⟩
  apply (Set.finite_Iic (N + M + 8)).subset
  intro n hn
  change n ≤ N + M + 8
  by_contra hbig
  let r := Nat.nth Nat.Prime (n-1)
  have hrp : r.Prime := Nat.prime_nth_prime _
  have hr : n-1 ≤ r :=
    Nat.le_nth (p := Nat.Prime) (fun hf => (Nat.infinite_setOf_prime hf).elim)
  have hzero : reps r = 0 := hn.2
  apply (hl r (by omega) hrp).not_ge
  refine le_trans ?_ (hu r (by omega) hrp)
  apply Nat.mul_le_mul_right
  apply Finset.card_le_card
  intro d hd
  obtain ⟨hd, h⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_filter.mpr ⟨hd, bad_offset (by omega)
    (Nat.le_of_lt_succ (Finset.mem_range.mp hd)) h hzero⟩

end OMA.R_oeis_a192931_R1
