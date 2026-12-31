import OMAReductions.R_oeis_a380414_R2

open OMA.S_oeis_a380414

namespace NestedTotientCertificate

private def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | f+1, d => if n < d*d then n else if d ∣ n then d else trial n f (d+2)

private theorem trial_eq (n f d : ℕ) (h : n < d+f) :
    trial n f d = Nat.minFacAux n d := by
  induction f generalizing d with
  | zero =>
    have hd : n < d*d := by
      simp only [Nat.add_zero] at h
      nlinarith [Nat.le_mul_self d]
    rw [trial, Nat.minFacAux, if_pos hd]
  | succ f ih =>
    rw [trial, Nat.minFacAux]
    split_ifs <;> first | rfl | exact ih _ (by omega)

private def firstFactor (n : ℕ) := if 2 ∣ n then 2 else trial n n 3

private theorem firstFactor_eq (n : ℕ) : firstFactor n = n.minFac := by
  rw [firstFactor, Nat.minFac, trial_eq n n 3 (by omega)]

private def factors : ℕ → ℕ → List ℕ
  | 0, _ => []
  | _+1, 0 => []
  | _+1, 1 => []
  | f+1, k+2 => firstFactor (k+2) :: factors f ((k+2) / firstFactor (k+2))

private theorem factors_eq (f n : ℕ) (h : n ≤ f) : factors f n = n.primeFactorsList := by
  induction f generalizing n with
  | zero => obtain rfl : n = 0 := by omega
            simp [factors]
  | succ f ih =>
    rcases n with _|_|k
    · simp [factors]
    · rw [factors, Nat.primeFactorsList_one]
    · rw [factors, Nat.primeFactorsList, firstFactor_eq]
      congr 1
      apply ih
      have hd := Nat.factors_lemma (k := k)
      omega

private def ps : Array ℕ := #[2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73, 79, 81, 83, 89, 97, 101, 103, 107, 109, 113, 121, 125, 127, 128, 131, 137, 139, 149, 151, 157, 163, 167, 169, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 243, 251, 256, 257, 263, 269, 271, 277, 281, 283, 289, 293, 307, 311, 313, 317, 331, 337, 343]
private def zs : Array ℕ := #[4, 8, 12, 22, 18, 12, 20, 24, 24, 32, 48, 88, 96, 96, 72, 108, 104, 128, 240, 250, 210, 168, 168, 196, 144, 160, 144, 440, 508, 438, 366, 288, 504, 820, 732, 636, 648, 600, 600, 492, 468, 432, 420, 512, 896, 1216, 1080, 1008, 1356, 1438, 1282, 1120, 1428, 1260, 1224, 1660, 1656, 1548, 1356, 1392, 1866, 1656, 1584, 1452, 1224, 1930, 1692, 1740, 1498, 1248, 2272, 2016, 2376, 2790, 2520, 2244, 2088, 2332, 2172, 2968, 3408, 3672, 3360, 3186, 2856, 2520, 2400]
private def fs (m : ℕ) := (factors m m).toFinset
private def P (m : ℕ) : Prop := (fs m).card = 1
private def fast (m : ℕ) := m / (∏ p ∈ fs m, p) * ∏ p ∈ fs m, (p-1)
private instance : DecidablePred P := fun n => inferInstanceAs (Decidable ((fs n).card = 1))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem cert : ∀ i : Fin 86, P ps[i.val]! ∧ Nat.count P ps[i.val]! = i.val ∧
      fast (ps[i.val]! + zs[i.val+1]!) = zs[i.val]! := by
  decide +kernel

end NestedTotientCertificate

open NestedTotientCertificate

/-- Certify the shared checkpoint with prime-power ranks and Euler products. -/
theorem OMA.solution : OMA.R_oeis_a380414_R2.H1 := by
  have heq (m : ℕ) : fs m = m.primeFactors := congrArg List.toFinset (factors_eq m m (by omega))
  have pred : (fun n : ℕ => IsPrimePow n) = P := by
    funext n
    exact propext (isPrimePow_iff_card_primeFactors_eq_one.trans (by rw [show P n = ((fs n).card = 1) from rfl, heq]))
  have chain (k : ℕ) (hk : k ≤ 86) :
      (List.range k).foldr (fun i t => (q i+t).totient) zs[k]! = 4 := by
    induction k with
    | zero => rfl
    | succ i ih =>
      obtain ⟨hp, hc, ht⟩ := cert ⟨i, by omega⟩
      have hq : q i = ps[i]! := by
        change Nat.nth (fun n : ℕ => IsPrimePow n) i = _
        rw [pred]
        exact (congrArg (Nat.nth P) hc.symm).trans (Nat.nth_count hp)
      have hphi : (ps[i]! + zs[i+1]!).totient = zs[i]! := by
        rw [Nat.totient_eq_div_primeFactors_mul, ← heq]
        exact ht
      rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, hq, hphi]
      exact ih (by omega)
  change (List.range' 0 86).foldr _ 2400 = 4
  rw [← List.range_eq_range']
  exact chain 86 (by decide)
