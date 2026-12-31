import OMAReductions.R_oeis_a024206_R1_H2_R1_H2_R1_H1_R1

namespace OMA.P_oeis_a024206_H2_H2

private def isPrimeAux (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeAux n (d + 1) fuel

private def isPrimeB (n : ℕ) : Bool :=
  if n < 2 then false else isPrimeAux n 2 n

private theorem isPrimeAux_iff (n : ℕ) : ∀ fuel d, 2 ≤ d → n ≤ d + fuel →
    (isPrimeAux n d fuel = true ↔ ∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n)
  | 0, d, hd, hle => by
    simp only [isPrimeAux, true_iff]
    intro k hk hkk _
    have : d * d ≤ k * k := Nat.mul_le_mul hk hk
    nlinarith
  | fuel + 1, d, hd, hle => by
    simp only [isPrimeAux]
    by_cases hgt : d * d > n
    · simp only [hgt, ↓reduceIte, true_iff]
      intro k hk hkk _
      have : d * d ≤ k * k := Nat.mul_le_mul hk hk
      omega
    · simp only [hgt, ↓reduceIte]
      by_cases hdvd : n % d = 0
      · simp only [hdvd, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hall
        exact hall d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero hdvd)
      · have hbeq : (n % d == 0) = false := beq_false_of_ne hdvd
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [isPrimeAux_iff n fuel (d + 1) (by omega) (by omega)]
        constructor
        · intro h k hk hkk hkd
          rcases eq_or_lt_of_le hk with rfl | hlt
          · exact hdvd (Nat.mod_eq_zero_of_dvd hkd)
          · exact h k (by omega) hkk hkd
        · intro h k hk hkk hkd
          exact h k (by omega) hkk hkd

private theorem isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  unfold isPrimeB
  by_cases h2 : n < 2
  · simp only [h2, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hp
    have := hp.two_le
    omega
  · simp only [h2, ↓reduceIte]
    rw [isPrimeAux_iff n n 2 (by omega) (by omega)]
    rw [Nat.prime_def_lt']
    constructor
    · intro h
      refine ⟨by omega, fun m hm hlt hdvd => ?_⟩
      rcases hdvd with ⟨r, hr⟩
      by_cases hmm : m * m ≤ n
      · exact h m hm hmm ⟨r, hr⟩
      · have hrm : r < m := by nlinarith
        have hr2 : 2 ≤ r := by nlinarith
        have hrr : r * r ≤ n := by nlinarith
        exact h r hr2 hrr ⟨m, by linarith⟩
    · rintro ⟨_, h⟩ k hk hkk hdvd
      have hlt : k < n := by nlinarith
      exact h k hk hlt hdvd

private def prodPrimesMod (p q lo : ℕ) : ℕ → ℕ
  | 0 => if decide (lo ≤ p) && isPrimeB lo then lo % q else 1 % q
  | d + 1 => (prodPrimesMod p q lo d * prodPrimesMod p q (lo + 2 ^ d) d) % q

private theorem prodPrimesMod_eq (p q : ℕ) : ∀ d lo,
    prodPrimesMod p q lo d =
      (∏ x ∈ (Finset.Ico lo (lo + 2 ^ d)).filter (fun x => x ≤ p ∧ x.Prime), x) % q
  | 0, lo => by
    simp only [prodPrimesMod, pow_zero, Nat.Ico_succ_singleton, Finset.filter_singleton]
    by_cases h : lo ≤ p ∧ lo.Prime
    · have hpb : isPrimeB lo = true := (isPrimeB_iff lo).mpr h.2
      simp [h.1, h.2, hpb]
    · have hbf : (decide (lo ≤ p) && isPrimeB lo) = false := by
        cases h1 : decide (lo ≤ p)
        · rfl
        · cases h2 : isPrimeB lo
          · rfl
          · exfalso
            exact h ⟨of_decide_eq_true h1, (isPrimeB_iff lo).mp h2⟩
      simp [h, hbf]
  | d + 1, lo => by
    simp only [prodPrimesMod]
    rw [prodPrimesMod_eq p q d lo, prodPrimesMod_eq p q d (lo + 2 ^ d), ← Nat.mul_mod]
    have hsplit : Finset.Ico lo (lo + 2 ^ (d + 1)) =
        Finset.Ico lo (lo + 2 ^ d) ∪ Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d) := by
      have hle1 : lo ≤ lo + 2 ^ d := Nat.le_add_right _ _
      have hle2 : lo + 2 ^ d ≤ lo + 2 ^ (d + 1) := by rw [pow_succ]; omega
      have heq : lo + 2 ^ d + 2 ^ d = lo + 2 ^ (d + 1) := by rw [pow_succ]; omega
      rw [heq]
      exact (Finset.Ico_union_Ico_eq_Ico hle1 hle2).symm
    have hdisj : Disjoint
        ((Finset.Ico lo (lo + 2 ^ d)).filter (fun x => x ≤ p ∧ x.Prime))
        ((Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d)).filter (fun x => x ≤ p ∧ x.Prime)) := by
      apply Finset.disjoint_filter_filter
      exact Finset.Ico_disjoint_Ico_consecutive lo (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d)
    rw [hsplit, Finset.filter_union, Finset.prod_union hdisj]

private theorem prodPrimesMod_eq_primorial (p q : ℕ) (hp : p < 512) :
    prodPrimesMod p q 0 9 = primorial p % q := by
  rw [prodPrimesMod_eq]
  congr 1
  unfold primorial
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
  constructor
  · rintro ⟨_, hxp, hpr⟩
    exact ⟨by omega, hpr⟩
  · rintro ⟨hxp, hpr⟩
    exact ⟨⟨Nat.zero_le x, by omega⟩, by omega, hpr⟩

private def noSolTree (r q lo : ℕ) : ℕ → Bool
  | 0 => if lo < q then (lo * (lo + 1)) % q != r else true
  | d + 1 => noSolTree r q lo d && noSolTree r q (lo + 2 ^ d) d

private theorem noSolTree_sound (r q : ℕ) : ∀ d lo, noSolTree r q lo d = true →
    ∀ x, lo ≤ x → x < lo + 2 ^ d → x < q → (x * (x + 1)) % q ≠ r
  | 0, lo, h, x, hlo, hhi, hxq => by
    have hx : x = lo := by omega
    subst hx
    simpa [noSolTree, hxq] using h
  | d + 1, lo, h, x, hlo, hhi, hxq => by
    simp only [noSolTree, Bool.and_eq_true] at h
    by_cases hlt : x < lo + 2 ^ d
    · exact noSolTree_sound r q d lo h.1 x hlo hlt hxq
    · exact noSolTree_sound r q d (lo + 2 ^ d) h.2 x (by omega) (by rw [pow_succ] at hhi; omega) hxq

private def witnessQ : ℕ → ℕ
  | 151 => 163
  | 157 => 163
  | 163 => 167
  | 167 => 173
  | 173 => 181
  | 179 => 191
  | 181 => 193
  | 191 => 193
  | 193 => 197
  | 197 => 199
  | 199 => 223
  | 211 => 239
  | 223 => 229
  | 227 => 229
  | 229 => 239
  | 233 => 239
  | 239 => 257
  | 241 => 251
  | 251 => 263
  | 257 => 269
  | 263 => 269
  | 269 => 277
  | 271 => 277
  | 277 => 283
  | 281 => 331
  | 283 => 331
  | 293 => 307
  | _ => 1

private def checkP (hi p : ℕ) : Bool :=
  if p > hi || !isPrimeB p then true
  else
    let q := witnessQ p
    decide (0 < q) && decide (q ≤ 512) && noSolTree (prodPrimesMod p q 0 9) q 0 9

private theorem checkP_sound (hi p m : ℕ) (hhi : p ≤ hi) (hp512 : p < 512)
    (hp : p.Prime) (hm : m * (m + 1) = primorial p) (hchk : checkP hi p = true) : False := by
  unfold checkP at hchk
  have hnotgt : ¬ p > hi := by omega
  have hpb : isPrimeB p = true := (isPrimeB_iff p).mpr hp
  simp only [hnotgt, decide_false, hpb, Bool.not_true, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hqpos, hq512⟩, hnosol⟩
  set q := witnessQ p
  have hlt : m % q < q := Nat.mod_lt m hqpos
  have hbad := noSolTree_sound (prodPrimesMod p q 0 9) q 9 0 hnosol (m % q) (Nat.zero_le _)
    (by omega) hlt
  apply hbad
  rw [prodPrimesMod_eq_primorial p q hp512, ← hm]
  rw [Nat.mul_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod]

private def checkTree (hi lo : ℕ) : ℕ → Bool
  | 0 => checkP hi lo
  | d + 1 => checkTree hi lo d && checkTree hi (lo + 2 ^ d) d

private theorem checkTree_sound (hi : ℕ) : ∀ d lo, checkTree hi lo d = true →
    ∀ p, lo ≤ p → p < lo + 2 ^ d → checkP hi p = true
  | 0, lo, h, p, hlo, hhi => by
    have : p = lo := by omega
    subst this
    exact h
  | d + 1, lo, h, p, hlo, hhi => by
    simp only [checkTree, Bool.and_eq_true] at h
    by_cases hlt : p < lo + 2 ^ d
    · exact checkTree_sound hi d lo h.1 p hlo hlt
    · exact checkTree_sound hi d (lo + 2 ^ d) h.2 p (by omega) (by rw [pow_succ] at hhi; omega)

private theorem h_check : checkTree 300 151 8 = true := by decide

end OMA.P_oeis_a024206_H2_H2

theorem OMA.solution : OMA.R_oeis_a024206_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro p m u v hlo hhi hp _ _ _ _ _ _ hm _ _ _ _ _
  exact OMA.P_oeis_a024206_H2_H2.checkP_sound 300 p m hhi (by omega) hp hm
    (OMA.P_oeis_a024206_H2_H2.checkTree_sound 300 8 151 OMA.P_oeis_a024206_H2_H2.h_check p
      (by omega) (by omega))
