import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
# No prime factor 2 (mod 3) of 2^r + 1 for r = 201, 247, 279

Each `2^r + 1` is the product of the listed primes (Pratt certificates checked by the kernel), and
none of them is 2 modulo 3, so no prime divisor of `2^r + 1` is.

* 201: 3, 3, 2011, 9649, 6324667, 7327657, 6713103182899, 59151549118532676874448563
* 247: 3, 2731, 174763, 207481, 10049443, 355011619, 213379941663827592701819558102368170760508803
* 279: 3, 3, 3, 19, 26227, 529510939, 715827883, 2903110321, 119232435043, 85384915399027, 6444365376140611199022187
-/

namespace VacMod3

private def powMod (a m : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (1 % m) fun b _ r =>
    let square := r * r % m
    if b then square * a % m else square

private theorem powMod_eq (a m e : ℕ) : powMod a m e = a ^ e % m := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod]
  | bit b n hb ih =>
    unfold powMod at ih ⊢
    rw [Nat.binaryRec_eq b n (Or.inr hb), ih]
    cases b
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
      rw [Nat.mul_comm 2 n, pow_mul, pow_two]
      exact (Nat.mul_mod _ _ _).symm
    · simp only [Nat.bit_true, if_true]
      rw [Nat.mul_comm 2 n, pow_succ, pow_mul, pow_two]
      rw [← Nat.mul_mod (a ^ n) (a ^ n) m, Nat.mod_mul_mod]

private theorem powMod_eq_one_iff {a m e : ℕ} (hm : 1 < m) :
    powMod a m e = 1 ↔ (a : ZMod m) ^ e = 1 := by
  rw [powMod_eq, ← Nat.cast_pow]
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 m).symm

private structure Certificate where
  prime : ℕ
  generator : ℕ
  factors : List ℕ

private def check (c : Certificate) (verified : List ℕ) : Bool :=
  decide (1 < c.prime) && decide (c.factors.prod = c.prime - 1) &&
    (c.factors.all (fun q => verified.contains q)) &&
    decide (powMod c.generator c.prime (c.prime - 1) = 1) &&
    c.factors.all (fun q => decide (powMod c.generator c.prime ((c.prime - 1) / q) ≠ 1))

private theorem check_sound {verified : List ℕ} (hv : ∀ p ∈ verified, Nat.Prime p)
    {c : Certificate} (h : check c verified = true) : c.prime.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨hp, hprod⟩, hknown⟩, hg⟩, horder⟩ := h
  apply lucas_primality c.prime (c.generator : ZMod c.prime) ((powMod_eq_one_iff hp).mp hg)
  intro q hq hd
  rw [← hprod] at hd
  have hqmem := mem_list_primes_of_dvd_prod hq.prime
    (fun r hr => (hv r (hknown r hr)).prime) hd
  exact fun heq => horder q hqmem ((powMod_eq_one_iff hp).mpr heq)

private def checkAll : List Certificate → List ℕ → Bool
  | [], _ => true
  | c :: cs, verified => check c verified && checkAll cs (c.prime :: verified)

private theorem checkAll_sound (cs : List Certificate) (verified : List ℕ)
    (hv : ∀ p ∈ verified, Nat.Prime p) (h : checkAll cs verified = true) :
    ∀ p ∈ cs.map Certificate.prime, Nat.Prime p := by
  induction cs generalizing verified with
  | nil => simp
  | cons c cs ih =>
    change (check c verified && checkAll cs (c.prime :: verified)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hc, hs⟩ := h
    have hp := check_sound hv hc
    intro p hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hp
    · refine ih (c.prime :: verified) (fun r hr => ?_) hs p hmem
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hp
      · exact hv r hr

private def certificates : List Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨2011, 3, [2, 3, 5, 67]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨2731, 3, [2, 3, 5, 7, 13]⟩,
  ⟨9649, 7, [2, 2, 2, 2, 3, 3, 67]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨26227, 3, [2, 3, 3, 31, 47]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨174763, 17, [2, 3, 3, 7, 19, 73]⟩,
  ⟨207481, 31, [2, 2, 2, 3, 5, 7, 13, 19]⟩,
  ⟨15733, 6, [2, 2, 3, 3, 19, 23]⟩,
  ⟨6324667, 12, [2, 3, 67, 15733]⟩,
  ⟨7327657, 19, [2, 2, 2, 3, 3, 7, 7, 31, 67]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨6781, 2, [2, 2, 3, 5, 113]⟩,
  ⟨10049443, 3, [2, 3, 13, 19, 6781]⟩,
  ⟨421, 2, [2, 2, 3, 5, 7]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨569, 3, [2, 2, 2, 71]⟩,
  ⟨355011619, 7, [2, 3, 13, 19, 421, 569]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨647, 5, [2, 17, 19]⟩,
  ⟨129401, 3, [2, 2, 2, 5, 5, 647]⟩,
  ⟨258803, 2, [2, 129401]⟩,
  ⟨529510939, 3, [2, 3, 11, 31, 258803]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨331, 3, [2, 3, 5, 11]⟩,
  ⟨715827883, 5, [2, 3, 7, 11, 31, 151, 331]⟩,
  ⟨311, 17, [2, 5, 31]⟩,
  ⟨1867, 2, [2, 3, 311]⟩,
  ⟨2903110321, 7, [2, 2, 2, 2, 3, 5, 11, 19, 31, 1867]⟩,
  ⟨829, 2, [2, 2, 3, 3, 23]⟩,
  ⟨1606603, 3, [2, 3, 17, 19, 829]⟩,
  ⟨119232435043, 3, [2, 3, 3, 7, 19, 31, 1606603]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨991, 6, [2, 3, 3, 5, 11]⟩,
  ⟨1058389, 2, [2, 2, 3, 89, 991]⟩,
  ⟨2385608807, 5, [2, 7, 7, 23, 1058389]⟩,
  ⟨6713103182899, 19, [2, 3, 7, 67, 2385608807]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨229, 6, [2, 2, 3, 19]⟩,
  ⟨2113, 5, [2, 2, 2, 2, 2, 2, 3, 11]⟩,
  ⟨25357, 2, [2, 2, 3, 2113]⟩,
  ⟨23227013, 2, [2, 2, 229, 25357]⟩,
  ⟨51006520549, 6, [2, 2, 3, 3, 61, 23227013]⟩,
  ⟨85384915399027, 3, [2, 3, 3, 3, 31, 51006520549]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨1051, 7, [2, 3, 5, 5, 7]⟩,
  ⟨12613, 2, [2, 2, 3, 1051]⟩,
  ⟨428843, 2, [2, 17, 12613]⟩,
  ⟨330209111, 7, [2, 5, 7, 11, 428843]⟩,
  ⟨967, 5, [2, 3, 7, 23]⟩,
  ⟨1021, 10, [2, 2, 3, 5, 17]⟩,
  ⟨61261, 2, [2, 2, 3, 5, 1021]⟩,
  ⟨8885908051, 10, [2, 3, 5, 5, 967, 61261]⟩,
  ⟨5868415595896905323, 2, [2, 330209111, 8885908051]⟩,
  ⟨3849680630908369891889, 3, [2, 2, 2, 2, 41, 5868415595896905323]⟩,
  ⟨6444365376140611199022187, 3, [2, 3, 3, 3, 31, 3849680630908369891889]⟩,
  ⟨1381, 2, [2, 2, 3, 5, 23]⟩,
  ⟨2861, 2, [2, 2, 5, 11, 13]⟩,
  ⟨34351, 3, [2, 3, 5, 5, 229]⟩,
  ⟨412213, 5, [2, 2, 3, 34351]⟩,
  ⟨147636559229, 2, [2, 2, 17, 23, 229, 412213]⟩,
  ⟨6496008606077, 2, [2, 2, 11, 147636559229]⟩,
  ⟨59151549118532676874448563, 3, [2, 3, 3, 3, 7, 7, 13, 67, 1381, 2861, 6496008606077]⟩,
  ⟨257, 3, [2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨953, 3, [2, 2, 2, 7, 17]⟩,
  ⟨1907, 2, [2, 953]⟩,
  ⟨1960397, 2, [2, 2, 257, 1907]⟩,
  ⟨11762383, 3, [2, 3, 1960397]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨4789, 2, [2, 2, 3, 3, 7, 19]⟩,
  ⟨105359, 7, [2, 11, 4789]⟩,
  ⟨210719, 11, [2, 105359]⟩,
  ⟨109152443, 2, [2, 7, 37, 210719]⟩,
  ⟨1528134203, 2, [2, 7, 109152443]⟩,
  ⟨1481, 3, [2, 2, 2, 5, 37]⟩,
  ⟨2963, 2, [2, 1481]⟩,
  ⟨5927, 5, [2, 2963]⟩,
  ⟨55057, 10, [2, 2, 2, 2, 3, 31, 37]⟩,
  ⟨963305020729, 23, [2, 2, 2, 3, 3, 41, 5927, 55057]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨57131, 2, [2, 5, 29, 197]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨82699, 3, [2, 3, 7, 11, 179]⟩,
  ⟨8315430761441, 3, [2, 2, 2, 2, 2, 5, 11, 57131, 82699]⟩,
  ⟨213379941663827592701819558102368170760508803, 3, [2, 3, 13, 19, 11762383, 1528134203, 963305020729, 8315430761441]⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem certificates_valid : checkAll certificates [] = true := by decide +kernel
theorem certified {factors : List ℕ}
    (h : factors.all (fun p => (certificates.map Certificate.prime).contains p) = true) :
    ∀ p ∈ factors, Nat.Prime p := by
  intro p hp
  apply checkAll_sound certificates [] (by simp) certificates_valid
  simpa only [List.contains_eq_mem, decide_eq_true_eq] using (List.all_eq_true.mp h p hp)


end VacMod3

namespace VacMod3

theorem no_two_mod_three (TL : List ℕ) (N : ℕ) (hTL : ∀ q ∈ TL, q.Prime) (hprod : TL.prod = N)
    (h3 : TL.all (fun q => q % 3 != 2) = true) : ∀ p : ℕ, p.Prime → p ∣ N → p % 3 ≠ 2 := by
  intro p hp hd
  rw [← hprod] at hd
  have hmem := mem_list_primes_of_dvd_prod hp.prime (fun q hq => (hTL q hq).prime) hd
  have := List.all_eq_true.mp h3 p hmem
  simpa using this

private def T201 : List ℕ := [3, 3, 2011, 9649, 6324667, 7327657, 6713103182899, 59151549118532676874448563]
private theorem p201 : T201.prod = 2 ^ 201 + 1 := by decide +kernel
theorem vac201 : ∀ p : ℕ, p.Prime → p ∣ 2 ^ 201 + 1 → p % 3 ≠ 2 :=
  no_two_mod_three T201 _ (certified (by decide)) p201 (by decide)

private def T247 : List ℕ := [3, 2731, 174763, 207481, 10049443, 355011619, 213379941663827592701819558102368170760508803]
private theorem p247 : T247.prod = 2 ^ 247 + 1 := by decide +kernel
theorem vac247 : ∀ p : ℕ, p.Prime → p ∣ 2 ^ 247 + 1 → p % 3 ≠ 2 :=
  no_two_mod_three T247 _ (certified (by decide)) p247 (by decide)

private def T279 : List ℕ := [3, 3, 3, 19, 26227, 529510939, 715827883, 2903110321, 119232435043, 85384915399027, 6444365376140611199022187]
private theorem p279 : T279.prod = 2 ^ 279 + 1 := by decide +kernel
theorem vac279 : ∀ p : ℕ, p.Prime → p ∣ 2 ^ 279 + 1 → p % 3 ≠ 2 :=
  no_two_mod_three T279 _ (certified (by decide)) p279 (by decide)

end VacMod3

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1_H4_R1.H2 := by
  intro r hr p hp hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · exact VacMod3.vac201 p hp hd
  · exact VacMod3.vac247 p hp hd
  · exact VacMod3.vac279 p hp hd
