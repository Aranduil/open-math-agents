import OMAReductions.R_oeis_a365938_R2_H1_R1
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Totient

namespace OMA.A365938Finite

open OMA.S_oeis_a365938

-- The same totient implementation used in the A365400 certificate.
private def fastPhi (n : ℕ) : ℕ :=
  if _hn : 1 < n then
    let p := n.minFac
    let q := n / p
    (if p ∣ q then p else p - 1) * fastPhi q
  else n
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt

private theorem fastPhi_eq (n : ℕ) : fastPhi n = n.totient := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [fastPhi]
    split
    next hn =>
      dsimp only
      have hp := Nat.minFac_prime (n := n) (by omega)
      rw [ih _ (Nat.div_lt_self (by omega) hp.one_lt)]
      have heq : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' n.minFac_dvd
      split
      next hd => rw [← Nat.totient_mul_of_prime_of_dvd hp hd, heq]
      next hd => rw [← Nat.totient_mul_of_prime_of_not_dvd hp hd, heq]
    next hn =>
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp

private def delta (a b : ℕ) : ℕ := Int.natAbs ((b : ℤ) - a)

private def nextRow (xs : List ℕ) : List ℕ := xs.zipWith delta xs.tail

private theorem next_length (xs : List ℕ) : (nextRow xs).length = xs.length-1 := by
  simp [nextRow]

private def Correct (r : ℕ) (xs : List ℕ) : Prop :=
  ∀ j (hj : j < xs.length), xs[j] = G r (j+2)

private theorem next_correct {r : ℕ} {xs : List ℕ} (h : Correct r xs) :
    Correct (r+1) (nextRow xs) := by
  intro j hj
  have hj' : j+1 < xs.length := by rw [next_length] at hj; omega
  simp only [nextRow, List.getElem_zipWith, List.getElem_tail]
  rw [h j (by omega), h (j+1) hj']
  change Int.natAbs ((G r (j+1+2) : ℤ) - G r (j+2)) = G (r+1) (j+2)
  rw [G]

private def allSmall (xs : List ℕ) : Bool := xs.all fun x => decide (x ≤ 2)

private theorem head_small {xs : List ℕ} (h : allSmall xs = true) (h0 : 0 < xs.length) :
    xs.getD 0 0 ≤ 2 := by
  rw [List.getD_eq_getElem _ _ h0]
  exact of_decide_eq_true (List.all_eq_true.mp h _ (List.getElem_mem h0))

private theorem next_small {xs : List ℕ} (h : allSmall xs = true) :
    allSmall (nextRow xs) = true := by
  apply List.all_eq_true.mpr
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  have hj' : j+1 < xs.length := by rw [next_length] at hj; omega
  have ha : xs[j]'(by omega) ≤ 2 :=
    of_decide_eq_true (List.all_eq_true.mp h _ (List.getElem_mem (by omega : j < xs.length)))
  have hb : xs[j+1] ≤ 2 := of_decide_eq_true (List.all_eq_true.mp h _ (List.getElem_mem hj'))
  apply decide_eq_true
  simp only [nextRow, List.getElem_zipWith, List.getElem_tail, delta]
  omega

-- The first `fuel` heads are checked, then the whole remaining row must be small.
private def check : ℕ → List ℕ → Bool
  | 0, xs => allSmall xs
  | fuel+1, xs => decide (xs.getD 0 0 ≤ 2) && check fuel (nextRow xs)

private theorem check_sound {r k fuel : ℕ} {xs : List ℕ} (h : Correct r xs)
    (hlen : k < xs.length) (hc : check fuel xs = true) : G (r+k) 2 ≤ 2 := by
  induction k generalizing r fuel xs with
  | zero =>
    have hb : xs.getD 0 0 ≤ 2 := by
      cases fuel with
      | zero => exact head_small hc hlen
      | succ fuel => exact of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
    rw [List.getD_eq_getElem _ _ hlen, h 0 hlen] at hb
    simpa using hb
  | succ k ih =>
    have hc' : check (fuel-1) (nextRow xs) = true := by
      cases fuel with
      | zero => exact next_small hc
      | succ fuel => exact (Bool.and_eq_true_iff.mp hc).2
    have hlen' : k < (nextRow xs).length := by rw [next_length]; omega
    simpa [Nat.add_comm k 1, Nat.add_assoc] using ih (next_correct h) hlen' hc'

private def initial (n : ℕ) : List ℕ := (List.range n).map (fun j => fastPhi (j+3))

private theorem initial_correct (n : ℕ) : Correct 0 (initial n) := by
  intro j hj
  simp [initial, fastPhi_eq, G, Nat.add_assoc]

private theorem check_initial {n fuel : ℕ} (hc : check fuel (initial n) = true) :
    ∀ k < n, G k 2 ≤ 2 := by
  intro k hk
  have hlen : k < (initial n).length := by simpa [initial] using hk
  simpa using check_sound (initial_correct n) hlen hc

end OMA.A365938Finite

namespace OMA.A365938Finite

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem certificate : check 72 (initial 512) = true :=
  by decide +kernel

private theorem bounded : ∀ k < 512, OMA.S_oeis_a365938.G k 2 ≤ 2 :=
  check_initial certificate

end OMA.A365938Finite

theorem OMA.solution : OMA.R_oeis_a365938_R2_H1_R1.H1 := by
  intro k hk _
  exact OMA.A365938Finite.bounded k (Nat.lt_succ_of_le hk)
