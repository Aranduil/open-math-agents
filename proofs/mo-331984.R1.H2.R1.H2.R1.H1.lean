import OMAReductions.R_mo_331984_R1_H2_R1_H2_R1

/-!
A finite, distinct-prime representation on both sides of the midpoint.
This supplies an actual cototient preimage by the original reduction,
without needing the two exclusion premises in this particular step.
For b ≤ 8192, a composite b has a prime divisor at most 90.
-/
namespace SunDistinctPairs

def trial (b : ℕ) : Bool :=
  if b ≤ 90 then decide b.Prime else decide (Nat.Coprime b (Nat.factorial 90))

lemma trial_sound (b : ℕ) (hb : b ≤ 8192) (h : trial b = true) : b.Prime := by
  unfold trial at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hl
    have hc : Nat.gcd b (Nat.factorial 90) = 1 := of_decide_eq_true h
    by_contra he
    have hf := Nat.minFac_prime (show b ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < b) he
    have hm : b.minFac ≤ 90 := by
      by_contra hbig
      have hh := Nat.pow_le_pow_left (by omega : 91 ≤ b.minFac) 2
      omega
    have hd := Nat.dvd_gcd (Nat.minFac_dvd b) (Nat.dvd_factorial hf.pos hm)
    rw [hc] at hd
    exact hf.ne_one (Nat.eq_one_of_dvd_one hd)

/-- All entries of this short list are independently checked. -/
def small : List ℕ := [3, 7, 5, 11, 79, 197, 181, 103, 179, 31, 191, 349, 17, 19, 83, 331, 41, 97, 173, 229]

def test (p a : ℕ) : Bool := decide (a < p) && trial (2*p-a)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 30000000 in
theorem checked : small.all (fun a => decide a.Prime) = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 30000000 in
theorem cover : Nat.allLTTR 4093 (fun i _ => small.any (test (i+4))) = true := by
  decide +kernel

theorem representation (p : ℕ) (hlo : 4 ≤ p) (hhi : p ≤ 4096) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ 2*p = a+b := by
  have h := Nat.allLTTR_eq_true.mp cover (p-4) (by omega)
  change small.any (test (p-4+4)) = true at h
  rw [Nat.sub_add_cancel hlo, List.any_eq_true] at h
  obtain ⟨a, ha, hs⟩ := h
  have hpa : a.Prime := of_decide_eq_true (List.all_eq_true.mp checked a ha)
  unfold test at hs
  obtain ⟨hlt,hgood⟩ := Bool.and_eq_true_iff.mp hs
  have hl : a < p := of_decide_eq_true hlt
  have hpb := trial_sound (2*p-a) (by omega) hgood
  exact ⟨a, 2*p-a, hpa, hpb, by omega, by omega⟩

/-- Return an actual preimage for each odd offset from 7 to 8191.
The identity for a product of two distinct primes is imported from R1. -/
theorem odd_preimages (m : ℕ) (hlo : 7 ≤ m) (hhi : m ≤ 8191) (hodd : m % 2 = 1) :
    ∃ x : ℕ, x = m + x.totient := by
  obtain ⟨a,b,ha,hb,hab,hs⟩ := representation ((m+1)/2) (by omega) (by omega)
  exact ⟨a*b, OMA.R_mo_331984_R1.prime_pair_preimage (m := m) ha hb hab.ne (by omega)⟩

end SunDistinctPairs

theorem OMA.solution : OMA.R_mo_331984_R1_H2_R1_H2_R1.H1 := by
  intro p h₀ h₁ _ _ _
  exact SunDistinctPairs.odd_preimages (2*p-1) (by omega) (by omega) (by omega)
