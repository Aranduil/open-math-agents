import OMAReductions.R_oeis_a187808_R1_H2_R1

-- Credit: @kumagi
-- Source: Zhi-Wei Sun, https://oeis.org/A187808
/-!
The cutoff admits primes and products of two primes p ≤ q with 2q < 3p.
The parity bias and pair estimates below are conjectural. The common
threshold 1/3 separates the two statistics in experiments on even n
from 402 to 5000. No finite computation is used in the proof.
-/
namespace OMA.R_oeis_a187808_R1_H2_R1_H2_R2

open Finset ArithmeticFunction

/-- Lower bound on the even parity class of the sifted product. -/
def H1 : Prop := ∀ n : ℕ, 400 < n → n % 2 = 0 →
    let a := fun k : ℕ => 2*k-3
    let b := fun k : ℕ => 2*k+3
    let c := fun k : ℕ => n*(n-k)-1
    let d := fun k : ℕ => n*(n+k)-1
    let rough := fun x : ℕ => 2*x < 3*x.minFac^2
    let S := (Ico 4 n).filter fun k => k % 3 ≠ 0 ∧ rough (a k) ∧ rough (b k) ∧
      rough (c k) ∧ rough (d k)
    S.card < 3 * (S.filter fun k => liouville (a k * b k * c k * d k) = 1).card

/-- Upper bound on collisions of short factors, counted by pairs of positions. -/
def H2 : Prop := ∀ n : ℕ, 400 < n → n % 2 = 0 →
    let a := fun k : ℕ => 2*k-3
    let b := fun k : ℕ => 2*k+3
    let c := fun k : ℕ => n*(n-k)-1
    let d := fun k : ℕ => n*(n+k)-1
    let rough := fun x : ℕ => 2*x < 3*x.minFac^2
    let S := (Ico 4 n).filter fun k => k % 3 ≠ 0 ∧ rough (a k) ∧ rough (b k) ∧
      rough (c k) ∧ rough (d k)
    let hit := fun x : ℕ => if x.minFac^2 ≤ x then (1 : ℕ) else 0
    3 * (∑ k ∈ S, Nat.choose (hit (a k) + hit (b k) + hit (c k) + hit (d k)) 2) ≤ S.card

lemma prime_sign {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp, pow_one]

lemma balanced {x : ℕ} (hx : 1 < x) (hs : 2*x < 3*x.minFac^2) (hc : ¬ x.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ x = p*q ∧ p ≤ q ∧ 2*q < 3*p := by
  let p := x.minFac
  let q := x / p
  have hp : p.Prime := Nat.minFac_prime hx.ne'
  have e : p * q = x := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hle : p ≤ q := Nat.minFac_le_div (by omega) hc
  have hq : 2*q < 3*p := by
    apply lt_of_mul_lt_mul_left _ hp.pos.le
    change 2*x < 3*p^2 at hs
    nlinarith only [hs, e]
  refine ⟨p, q, hp, ?_, e.symm, hle, hq⟩
  by_contra h
  have h2 := hp.two_le
  have hm : p ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd q).trans (by rw [← e]; exact dvd_mul_left q p))
  have hm' := Nat.minFac_sq_le_self (show 0 < q by omega) h
  nlinarith only [hq, hm', hm, h2]

lemma sign_rule {x : ℕ} (hx : 1 < x) (hs : 2*x < 3*x.minFac^2) :
    liouville x = -((-1 : ℤ) ^ (if x.minFac^2 ≤ x then 1 else 0 : ℕ)) := by
  by_cases h : x.Prime
  · rw [prime_sign h, h.minFac_eq, if_neg (by nlinarith), pow_zero]
  · have hle := Nat.minFac_sq_le_self (show 0 < x by omega) h
    rw [if_pos hle]
    obtain ⟨p,q,hp,hq,e,_⟩ := balanced hx hs h
    rw [e, liouville_apply_mul, prime_sign hp, prime_sign hq]
    norm_num

lemma parity_test (a b c d : ℕ) (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hd : 1 < d)
    (sa : 2*a < 3*a.minFac^2) (sb : 2*b < 3*b.minFac^2)
    (sc : 2*c < 3*c.minFac^2) (sd : 2*d < 3*d.minFac^2)
    (h : liouville (a*b*c*d) = 1) :
    let hit := fun x : ℕ => if x.minFac^2 ≤ x then (1 : ℕ) else 0
    (a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime) ∨
      0 < Nat.choose (hit a + hit b + hit c + hit d) 2 := by
  intro hit
  let j := hit a + hit b + hit c + hit d
  have he : (-1 : ℤ)^j = 1 := by
    refine Eq.trans ?_ h
    rw [liouville_apply_mul, liouville_apply_mul, liouville_apply_mul,
      sign_rule ha sa, sign_rule hb sb, sign_rule hc sc, sign_rule hd sd]
    unfold j hit
    rw [pow_add, pow_add, pow_add]
    rw [neg_mul_neg, mul_neg, mul_neg, neg_mul, neg_neg]
  by_cases hj : 2 ≤ j
  · exact Or.inr (Nat.choose_pos hj)
  have hz : j = 0 := by
    by_contra hn
    rw [show j = 1 by omega] at he
    norm_num at he
  have aux (x : ℕ) (hx : 1 < x) (ht : hit x = 0) : x.Prime := by
    by_contra hn
    have hu := Nat.minFac_sq_le_self (show 0 < x by omega) hn
    simp [hit, hu] at ht
  unfold j at hz
  exact Or.inl ⟨aux a ha (by omega), aux b hb (by omega),
    aux c hc (by omega), aux d hd (by omega)⟩

/-- Divisibility obstruction at n congruent to 2 modulo the second form. -/
lemma obstruction (n k : ℕ) (hn : 5 < n) (hk : 2*k+3 ∣ n-2) :
    ¬ (n*(n+k)-1).Prime := by
  have h : n ≡ 2 [MOD 2*k+3] := by
    obtain ⟨m, hm⟩ := hk
    rw [show n = 2 + (2*k+3)*m by omega]
    simp [Nat.ModEq]
  have hi : 2*k+3 < n*(n+k)-1 := by
    have hh := Nat.mul_le_mul_right (n+k) (show 6 ≤ n by omega)
    omega
  have e : n*(n+k)-1 ≡ 2*(2+k)-1 [MOD 2*k+3] :=
    Nat.ModEq.sub (by omega) (by omega) (h.mul (h.add_right k)) (Nat.ModEq.refl 1)
  have hd : 2*k+3 ∣ n*(n+k)-1 := (e.dvd_iff (dvd_refl _)).mpr (by
    rw [show 2*(2+k)-1 = 2*k+3 by omega])
  intro hp
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega

/-- A whole progression of even n evades any prescribed initial list of k. -/
theorem avoids_initial (B : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ t : ℕ, 400 < t →
    let n := M*t+2
    400 < n ∧ n % 2 = 0 ∧ ∀ k ≤ B, ¬ (n*(n+k)-1).Prime := by
  let M := (2*B+3).factorial
  have hm : 0 < M := Nat.factorial_pos _
  refine ⟨M, hm, ?_⟩
  intro t ht n
  have hn : 400 < n := by
    have := Nat.le_mul_of_pos_left t hm
    unfold n
    omega
  refine ⟨hn, Nat.dvd_iff_mod_eq_zero.mp ?_, ?_⟩
  · exact dvd_add (dvd_mul_of_dvd_left (Nat.dvd_factorial (by decide)
      (show 2 ≤ 2*B+3 by omega)) t) (dvd_refl _)
  · intro k hk
    apply obstruction _ _ (by omega)
    unfold n
    rw [Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_left (Nat.dvd_factorial (by omega) (by omega)) t

/-- In particular the even tail by itself forces unbounded prime pairs at distance six. -/
theorem forces_pairs (h : OMA.R_oeis_a187808_R1_H2_R1.H2) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ (p+6).Prime := by
  obtain ⟨M, _, hm⟩ := avoids_initial (B+3)
  obtain ⟨hn, he, hbad⟩ := hm 401 (by decide)
  obtain ⟨k, _, _, _, ha, hb, _, hd⟩ := h (M*401+2) (by omega) he hn
  have hk : B+3 < k := lt_of_not_ge fun hle => hbad k hle hd
  exact ⟨2*k-3, by omega, ha, by rw [show 2*k-3+6 = 2*k+3 by omega]; exact hb⟩

/-- The threshold argument gives a lower bound on the full witness count. -/
lemma count_bound (S : Finset ℕ) (E W : ℕ → Prop) [DecidablePred E] [DecidablePred W]
    (pairs : ℕ → ℕ) (test : ∀ k ∈ S, E k → W k ∨ 0 < pairs k) :
    (S.filter E).card ≤ (S.filter W).card + ∑ k ∈ S, pairs k := by
  have h : ∑ k ∈ S, (if E k then 1 else 0 : ℕ) ≤
      ∑ k ∈ S, ((if W k then 1 else 0 : ℕ) + pairs k) := by
    refine sum_le_sum fun k hk => ?_
    split
    · next he =>
      rcases test k hk he with hw | hp
      · simp [hw]
      · omega
    · exact Nat.zero_le _
  rw [sum_add_distrib, sum_boole, sum_boole] at h
  exact h

theorem main : H1 → H2 → OMA.R_oeis_a187808_R1_H2_R1.H2 := by
  intro h₁ h₂ n _ hn h4
  let a := fun k : ℕ => 2*k-3
  let b := fun k : ℕ => 2*k+3
  let c := fun k : ℕ => n*(n-k)-1
  let d := fun k : ℕ => n*(n+k)-1
  let rough := fun x : ℕ => 2*x < 3*x.minFac^2
  let S := (Ico 4 n).filter fun k => k % 3 ≠ 0 ∧ rough (a k) ∧ rough (b k) ∧
    rough (c k) ∧ rough (d k)
  let E := fun k => liouville (a k * b k * c k * d k) = 1
  let W := fun k => (a k).Prime ∧ (b k).Prime ∧ (c k).Prime ∧ (d k).Prime
  let hit := fun x : ℕ => if x.minFac^2 ≤ x then (1 : ℕ) else 0
  let pairs := fun k => Nat.choose (hit (a k) + hit (b k) + hit (c k) + hit (d k)) 2
  have he : S.card < 3 * (S.filter E).card := h₁ n h4 hn
  have hp : 3 * (∑ k ∈ S, pairs k) ≤ S.card := h₂ n h4 hn
  have hb : (S.filter E).card ≤ (S.filter W).card + ∑ k ∈ S, pairs k := by
    refine count_bound S E W pairs ?_
    intro k hk
    obtain ⟨hi, _, sa, sb, sc, sd⟩ := mem_filter.mp hk
    obtain ⟨hl, hu⟩ := mem_Ico.mp hi
    have hmin := Nat.le_mul_of_pos_right n (show 0 < n-k by omega)
    have hmax := Nat.le_mul_of_pos_right n (show 0 < n+k by omega)
    exact parity_test (a k) (b k) (c k) (d k) (by unfold a; omega)
      (by unfold b; omega) (by unfold c; omega) (by unfold d; omega) sa sb sc sd
  obtain ⟨k, hk⟩ := card_pos.mp (show 0 < (S.filter W).card by omega)
  obtain ⟨hs, hw⟩ := mem_filter.mp hk
  obtain ⟨hi, h3, _⟩ := mem_filter.mp hs
  obtain ⟨hl, hu⟩ := mem_Ico.mp hi
  exact ⟨k, by omega, hu, h3, hw⟩


end OMA.R_oeis_a187808_R1_H2_R1_H2_R2
