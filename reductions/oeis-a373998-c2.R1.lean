import OMAStatements.S_oeis_a373998_c2
import Mathlib

-- Reduction oeis-a373998-c2.R1
-- Credit: @thatoneguy006
/-!
Scott R. Shannon's A373998 permutation question. @Misty-Finity and
@TheWaler studied blocking by finite sets of primes. @huynd2210 and
@vavo studied frequency estimates. @vavo's exact_criterion (research
file Equivalent.lean at 9b90e12c) uses a single sufficiently large
unblocked pair. Here we obtain arbitrarily late pairs by induction on
the modulus, counting the two positions at distance two from a multiple.
-/

namespace OMA.R_oeis_a373998_c2_R1

open OMA.S_oeis_a373998_c2 (terms a)

/-- Among multiples of r, fewer than half eventually see p two places before. -/
def H1 : Prop := ∀ r p : ℕ, 1 < r → p.Prime → (∀ q : ℕ, q.Prime → q ∣ r → q < p) →
    (∀ N : ℕ, ∃ i ≥ N, r ∣ a (i + 5)) → ∀ L : ℕ, ∃ B : ℕ, ∀ K ≥ B,
      let M := (Finset.Ico L K).filter fun i => r ∣ a (i + 7)
      2 * (M.filter fun i => p ∣ a (i + 5)).card < M.card

/-- The corresponding bound for p two places after the multiple of r. -/
def H2 : Prop := ∀ r p : ℕ, 1 < r → p.Prime → (∀ q : ℕ, q.Prime → q ∣ r → q < p) →
    (∀ N : ℕ, ∃ i ≥ N, r ∣ a (i + 5)) → ∀ L : ℕ, ∃ B : ℕ, ∀ K ≥ B,
      let M := (Finset.Ico L K).filter fun i => r ∣ a (i + 7)
      2 * (M.filter fun i => p ∣ a (i + 9)).card < M.card

lemma index_x (i : ℕ) : a (i + 5) = OMA.S_oeis_a373998_c2.next (terms i) := by
  rw [a, if_neg (by omega), if_neg (by omega), show i + 5 - 4 = i + 1 by omega, terms]
  rfl

lemma grow (i : ℕ) : terms (i + 1) = a (i + 5) :: terms i := by
  rw [index_x, terms]

lemma in_history (i z : ℕ) :
    z ∈ terms i ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ i + 4 ∧ a j = z := by
  induction i with
  | zero =>
    constructor
    · simp only [terms, List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl | rfl)
      · exact ⟨4, by decide, by decide, by decide⟩
      · exact ⟨3, by decide, by decide, by decide⟩
      · exact ⟨2, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
    · rintro ⟨j, hj, hk, rfl⟩
      interval_cases j <;> decide
  | succ i ih =>
    rw [grow, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, hk, he⟩)
      · exact ⟨i + 5, by omega, by omega, rfl⟩
      · exact ⟨j, hj, by omega, he⟩
    · rintro ⟨j, hj, hk, rfl⟩
      by_cases ht : j ≤ i + 4
      · exact Or.inr ⟨j, hj, ht, rfl⟩
      · left
        rw [show j = i + 5 by omega]

lemma history_mono {i j z : ℕ} (h : i ≤ j) (hz : z ∈ terms i) : z ∈ terms j := by
  obtain ⟨n, hn, hu, he⟩ := (in_history i z).mp hz
  exact (in_history j z).mpr ⟨n, hn, by omega, he⟩

lemma fresh_power (r : ℕ) (hr : 1 < r) (L : List ℕ) :
    ∃ k : ℕ, k ≠ 0 ∧ r ^ k ∉ L := by
  let k := L.sum + 1
  have h : k < r ^ k :=
    (Nat.lt_two_pow_self (n := k)).trans_le (Nat.pow_le_pow_left hr k)
  refine ⟨k, by unfold k; omega, fun ht => ?_⟩
  have hu := List.le_sum_of_mem ht
  unfold k at h hu
  omega

lemma supply {i y z w : ℕ} {tail : List ℕ} (he : terms i = y :: z :: w :: tail)
    (hw : 1 < w) (hyw : y.Coprime w) (hzw : z.Coprime w) :
    0 < a (i + 5) ∧ a (i + 5) ∉ terms i ∧ (a (i + 5)).Coprime ((terms i).getD 0 0) ∧
    (a (i + 5)).Coprime ((terms i).getD 1 0) ∧
    ∃ w ∈ (terms i).drop 2, 1 < (a (i + 5)).gcd w := by
  obtain ⟨k, hk, hu⟩ := fresh_power w hw (terms i)
  have ht : w ^ k ∈ {v : ℕ | 0 < v ∧ v ∉ terms i ∧ v.Coprime ((terms i).getD 0 0) ∧
      v.Coprime ((terms i).getD 1 0) ∧ ∃ w ∈ (terms i).drop 2, 1 < v.gcd w} := by
    rw [he] at hu ⊢
    refine ⟨pow_pos (by omega) _, hu, hyw.symm.pow_left _, hzw.symm.pow_left _,
      w, by simp, ?_⟩
    rwa [Nat.gcd_eq_right (dvd_pow_self w hk)]
  rw [index_x]
  exact Nat.sInf_mem (s := {v : ℕ | 0 < v ∧ v ∉ terms i ∧ v.Coprime ((terms i).getD 0 0) ∧
      v.Coprime ((terms i).getD 1 0) ∧ ∃ w ∈ (terms i).drop 2, 1 < v.gcd w}) ⟨_, ht⟩

lemma steady (i : ℕ) :
    ∃ y z w tail, terms i = y :: z :: w :: tail ∧
      1 < y ∧ 1 < z ∧ 1 < w ∧ y.Coprime z ∧ y.Coprime w ∧ z.Coprime w := by
  induction i with
  | zero =>
    exact ⟨5, 3, 2, [1], by rw [terms], by decide, by decide, by decide,
      by decide, by decide, by decide⟩
  | succ i ih =>
    obtain ⟨y, z, w, tail, he, hy, hz, hw, hyz, hyw, hzw⟩ := ih
    obtain ⟨hpos, _, h1, h2, v, _, hv⟩ := supply he hw hyw hzw
    have hx : 1 < a (i + 5) := hv.trans_le (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _))
    rw [he] at h1 h2
    exact ⟨a (i + 5), y, z, w :: tail, by rw [grow, he], hx, hy, hz, h1, h2, hyz⟩

lemma chosen (i : ℕ) :
    0 < a (i + 5) ∧ a (i + 5) ∉ terms i ∧ (a (i + 5)).Coprime ((terms i).getD 0 0) ∧
    (a (i + 5)).Coprime ((terms i).getD 1 0) ∧
    ∃ w ∈ (terms i).drop 2, 1 < (a (i + 5)).gcd w := by
  obtain ⟨y, z, w, tail, he, _, _, hw, _, hyw, hzw⟩ := steady i
  exact supply he hw hyw hzw

lemma one_apart (i : ℕ) : (a (i + 6)).Coprime (a (i + 5)) := by
  have h : (a (i + 6)).Coprime ((terms (i + 1)).getD 0 0) := (chosen (i + 1)).2.2.1
  rw [grow] at h
  exact h

lemma two_apart (i : ℕ) : (a (i + 7)).Coprime (a (i + 5)) := by
  have h : (a (i + 7)).Coprime ((terms (i + 2)).getD 1 0) := (chosen (i + 2)).2.2.2.1
  rw [show i + 2 = i + 1 + 1 by rfl, grow, grow] at h
  exact h

lemma no_repeat {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  by_cases hj : j ≤ 4
  · have hi' : i ≤ 3 := by omega
    interval_cases i <;> interval_cases j <;> (first | decide | omega)
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 5 := ⟨j - 5, by omega⟩
  intro he
  exact (chosen k).2.1 ((in_history k _).mpr ⟨i, hi, by omega, he⟩)

lemma exceeds (m : ℕ) : ∃ B : ℕ, ∀ i ≥ B, m < a (i + 5) := by
  induction m with
  | zero => exact ⟨0, fun i _ => (chosen i).1⟩
  | succ m ih =>
    obtain ⟨B, hb⟩ := ih
    by_cases h : ∃ j, a (j + 5) = m + 1
    · obtain ⟨j, hj⟩ := h
      refine ⟨B + j + 1, fun i hi => ?_⟩
      have hne := no_repeat (by omega : 1 ≤ j + 5) (by omega : j + 5 < i + 5)
      rw [hj] at hne
      have := hb i (by omega)
      omega
    · refine ⟨B, fun i hi => ?_⟩
      have hne : a (i + 5) ≠ m + 1 := fun he => h ⟨i, he⟩
      have := hb i hi
      omega

lemma active_mul {m v : ℕ} (h : (∃ k z d : ℕ, z ∈ terms k ∧ 1 < d ∧ d ∣ z ∧ d ∣ m)) (hd : m ∣ v) :
    (∃ k z d : ℕ, z ∈ terms k ∧ 1 < d ∧ d ∣ z ∧ d ∣ v) := by
  obtain ⟨k, z, d, hz, hd1, hd2, hd3⟩ := h
  exact ⟨k, z, d, hz, hd1, hd2, hd3.trans hd⟩

lemma forced {m : ℕ} (hm : 1 < m) (ha : (∃ k z d : ℕ, z ∈ terms k ∧ 1 < d ∧ d ∣ z ∧ d ∣ m))
    (hf : (∀ L : ℕ, ∃ i ≥ L, m.Coprime (a (i + 5)) ∧ m.Coprime (a (i + 6)))) :
    ∃ k, m ∈ terms k := by
  obtain ⟨k, z, d, hz, hd, hdz, hdm⟩ := ha
  obtain ⟨B, hb⟩ := exceeds m
  obtain ⟨i, hi, h0, h1⟩ := hf (k + B)
  have hmz : 1 < m.gcd z := hd.trans_le
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd hdm hdz))
  refine ⟨i + 2, ?_⟩
  by_contra hu
  have ht : m ∈ {v : ℕ | 0 < v ∧ v ∉ terms (i + 2) ∧ v.Coprime ((terms (i + 2)).getD 0 0) ∧
      v.Coprime ((terms (i + 2)).getD 1 0) ∧ ∃ w ∈ (terms (i + 2)).drop 2, 1 < v.gcd w} := by
    rw [show i + 2 = i + 1 + 1 by rfl, grow, grow] at hu ⊢
    refine ⟨by omega, hu, h1, h0, z, ?_, hmz⟩
    exact history_mono (by omega : k ≤ i) hz
  have hle : a (i + 7) ≤ m := by
    rw [show i + 7 = i + 2 + 5 by rfl, index_x]
    exact Nat.sInf_le (s := {v : ℕ | 0 < v ∧ v ∉ terms (i + 2) ∧ v.Coprime ((terms (i + 2)).getD 0 0) ∧
      v.Coprime ((terms (i + 2)).getD 1 0) ∧ ∃ w ∈ (terms (i + 2)).drop 2, 1 < v.gcd w}) ht
  exact (hb (i + 2) (by omega)).not_ge hle

lemma prime_free {p : ℕ} (hp : p.Prime) :
    (∀ L : ℕ, ∃ i ≥ L, p.Coprime (a (i + 5)) ∧ p.Coprime (a (i + 6))) := by
  intro L
  by_cases ha : p ∣ a (L + 5)
  · exact ⟨L + 1, by omega, (one_apart L).symm.of_dvd_left ha,
      (two_apart L).symm.of_dvd_left ha⟩
  by_cases hb : p ∣ a (L + 6)
  · exact ⟨L + 2, by omega, (one_apart (L + 1)).symm.of_dvd_left hb,
      (two_apart (L + 1)).symm.of_dvd_left hb⟩
  exact ⟨L, le_rfl, hp.coprime_iff_not_dvd.mpr ha, hp.coprime_iff_not_dvd.mpr hb⟩

lemma prime_active {p : ℕ} (hp : p.Prime) : (∃ k z d : ℕ, z ∈ terms k ∧ 1 < d ∧ d ∣ z ∧ d ∣ p) := by
  by_contra h
  have hc (j : ℕ) : p.Coprime (a (j + 5)) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    exact h ⟨j + 1, a (j + 5), p, by rw [grow]; simp, hp.one_lt, hd, dvd_refl _⟩
  have htwo : (∃ k z d : ℕ, z ∈ terms k ∧ 1 < d ∧ d ∣ z ∧ d ∣ 2) :=
    ⟨0, 2, 2, by decide, by decide, dvd_refl _, dvd_refl _⟩
  have hf : (∀ L : ℕ, ∃ i ≥ L, (2 * p).Coprime (a (i + 5)) ∧ (2 * p).Coprime (a (i + 6))) := by
    intro L
    obtain ⟨i, hi, ha, hb⟩ := prime_free Nat.prime_two L
    exact ⟨i, hi, ha.mul_left (hc _), hb.mul_left (hc _)⟩
  obtain ⟨k, hk⟩ := forced (by have := hp.two_le; omega : 1 < 2 * p)
    (active_mul htwo (dvd_mul_right _ _)) hf
  exact h ⟨k, 2 * p, p, hk, hp.one_lt, dvd_mul_left _ _, dvd_refl _⟩

lemma active_all {m : ℕ} (hm : 1 < m) : (∃ k z d : ℕ, z ∈ terms k ∧ 1 < d ∧ d ∣ z ∧ d ∣ m) := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  exact active_mul (prime_active hp) hd

lemma free_frequent {m : ℕ} (hm : 1 < m)
    (hf : (∀ L : ℕ, ∃ i ≥ L, m.Coprime (a (i + 5)) ∧ m.Coprime (a (i + 6)))) : (∀ N : ℕ, ∃ i ≥ N, m ∣ a (i + 5)) := by
  intro N
  obtain ⟨k, hk, hu⟩ := fresh_power m hm (terms N)
  have hbig : 1 < m ^ k := Nat.one_lt_pow hk hm
  have hfree : (∀ L : ℕ, ∃ i ≥ L, (m ^ k).Coprime (a (i + 5)) ∧ (m ^ k).Coprime (a (i + 6))) := by
    intro L
    obtain ⟨i, hi, h0, h1⟩ := hf L
    exact ⟨i, hi, h0.pow_left _, h1.pow_left _⟩
  obtain ⟨j, hj⟩ := forced hbig (active_all hbig) hfree
  obtain ⟨i, hi, hi', he⟩ := (in_history j _).mp hj
  have hil : N + 4 < i := by
    by_contra! ht
    exact hu ((in_history N _).mpr ⟨i, hi, ht, he⟩)
  refine ⟨i - 5, by omega, ?_⟩
  rw [show i - 5 + 5 = i by omega, he]
  exact dvd_pow_self m hk

lemma outside_both (h1 : H1) (h2 : H2) {r p : ℕ} (hr : 1 < r) (hp : p.Prime)
    (hlt : ∀ q : ℕ, q.Prime → q ∣ r → q < p)
    (hf : (∀ N : ℕ, ∃ i ≥ N, r ∣ a (i + 5))) (L : ℕ) :
    ∃ i ≥ L, r ∣ a (i + 7) ∧ ¬ p ∣ a (i + 5) ∧ ¬ p ∣ a (i + 9) := by
  obtain ⟨B, hb⟩ := h1 r p hr hp hlt hf L
  obtain ⟨C, hc⟩ := h2 r p hr hp hlt hf L
  let K := B + C
  let M := (Finset.Ico L K).filter fun i => r ∣ a (i + 7)
  let U := M.filter fun i => p ∣ a (i + 5)
  let V := M.filter fun i => p ∣ a (i + 9)
  have hu : 2 * U.card < M.card := hb K (by unfold K; omega)
  have hv : 2 * V.card < M.card := hc K (by unfold K; omega)
  by_contra hn
  have hsub : M ⊆ U ∪ V := by
    intro i hi
    have hmark : i ∈ Finset.Ico L K ∧ r ∣ a (i + 7) := Finset.mem_filter.mp hi
    have hlow := (Finset.mem_Ico.mp hmark.1).1
    apply Finset.mem_union.mpr
    by_cases hprev : p ∣ a (i + 5)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hi, hprev⟩)
    right
    apply Finset.mem_filter.mpr
    refine ⟨hi, ?_⟩
    by_contra hnext
    exact hn ⟨i, hlow, hmark.2, hprev, hnext⟩
  have hcount := (Finset.card_le_card hsub).trans (Finset.card_union_le U V)
  omega

/-- If both outer terms avoid p, at least one adjacent pair on either
side of the marker avoids p. The middle two neighbors are coprime. -/
lemma add_prime (h1 : H1) (h2 : H2) {r p : ℕ} (hr : 1 < r) (hp : p.Prime)
    (hlt : ∀ q : ℕ, q.Prime → q ∣ r → q < p)
    (hf : (∀ N : ℕ, ∃ i ≥ N, r ∣ a (i + 5))) :
    (∀ L : ℕ, ∃ i ≥ L, (p * r).Coprime (a (i + 5)) ∧ (p * r).Coprime (a (i + 6))) := by
  intro L
  obtain ⟨i, hi, hmark, hleft, hright⟩ := outside_both h1 h2 hr hp hlt hf L
  by_cases h : p ∣ a (i + 6)
  · have hc : p.Coprime (a (i + 8)) := (two_apart (i + 1)).symm.of_dvd_left h
    have ha : r.Coprime (a (i + 8)) := (one_apart (i + 2)).symm.of_dvd_left hmark
    have hb : r.Coprime (a (i + 9)) := (two_apart (i + 2)).symm.of_dvd_left hmark
    exact ⟨i + 3, by omega, hc.mul_left ha,
      (hp.coprime_iff_not_dvd.mpr hright).mul_left hb⟩
  · have ha : r.Coprime (a (i + 5)) := (two_apart i).of_dvd_left hmark
    have hb : r.Coprime (a (i + 6)) := (one_apart (i + 1)).of_dvd_left hmark
    exact ⟨i, hi, (hp.coprime_iff_not_dvd.mpr hleft).mul_left ha,
      (hp.coprime_iff_not_dvd.mpr h).mul_left hb⟩

lemma free_all (h1 : H1) (h2 : H2) (m : ℕ) (hm : 1 < m) :
    (∀ L : ℕ, ∃ i ≥ L, m.Coprime (a (i + 5)) ∧ m.Coprime (a (i + 6))) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hprime : m.Prime
    · exact prime_free hprime
    have hm0 : m ≠ 0 := by omega
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have hne : m.primeFactors.Nonempty :=
      ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hd, hm0⟩⟩
    let p := m.primeFactors.max' hne
    have hpm : p ∈ m.primeFactors := Finset.max'_mem _ hne
    obtain ⟨hp, hdiv, _⟩ := Nat.mem_primeFactors.mp hpm
    obtain ⟨r, hrp⟩ := hdiv
    have hr0 : 0 < r := by
      by_contra! hz
      have hrz : r = 0 := by omega
      rw [hrz, mul_zero] at hrp
      exact hm0 hrp
    have hr : 1 < r := by
      by_contra! hn
      have he : r = 1 := by omega
      rw [he, mul_one] at hrp
      apply hprime
      rw [hrp]
      exact hp
    have hrlt : r < m := by
      calc
        r = 1 * r := (one_mul _).symm
        _ < p * r := Nat.mul_lt_mul_of_pos_right hp.one_lt hr0
        _ = m := hrp.symm
    have hfree := ih r hrlt hr
    rw [hrp]
    by_cases hpold : p ∣ r
    · intro L
      obtain ⟨i, hi, hu, hv⟩ := hfree L
      exact ⟨i, hi, (hu.of_dvd_left hpold).mul_left hu, (hv.of_dvd_left hpold).mul_left hv⟩
    have hlt : ∀ d : ℕ, d.Prime → d ∣ r → d < p := by
      intro d hd hdr
      have hdm : d ∣ m := by rw [hrp]; exact dvd_mul_of_dvd_right hdr p
      have hmem := Nat.mem_primeFactors.mpr ⟨hd, hdm, hm0⟩
      have hle : d ≤ p := Finset.le_max' _ _ hmem
      exact lt_of_le_of_ne hle (fun he => hpold (he ▸ hdr))
    exact add_prime h1 h2 hr hp hlt (free_frequent hr hfree)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373998_c2.main := by
  intro h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    change 1 ≤ a n
    by_cases h : n ≤ 4
    · interval_cases n <;> decide
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = i + 5 := ⟨n - 5, by omega⟩
    exact (chosen i).1
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    rcases lt_trichotomy i j with h | h | h
    · exact (no_repeat hi h he).elim
    · exact h
    · exact (no_repeat hj h he.symm).elim
  · intro m hm
    change 1 ≤ m at hm
    by_cases he : m = 1
    · subst m
      exact ⟨1, show 1 ≤ 1 by decide, by decide⟩
    have hm1 : 1 < m := by omega
    obtain ⟨k, hk⟩ := forced hm1 (active_all hm1) (free_all h1 h2 m hm1)
    obtain ⟨j, hj, _, h⟩ := (in_history k m).mp hk
    exact ⟨j, hj, h⟩

end OMA.R_oeis_a373998_c2_R1
