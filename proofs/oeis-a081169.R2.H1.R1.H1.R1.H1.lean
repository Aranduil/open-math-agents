import OMAReductions.R_oeis_a081169_R2_H1_R1_H1_R1
import Mathlib

namespace OMA.P_oeis_a081169_R2_H1_R1_H1_R1_H1

open OMA.S_oeis_a081169

private lemma bound_of_periodic {p B x : ℕ} (hp : 0 < p) (hper : (tmap^[p]) x = x)
    (hsmall : ∀ r : Fin p, (tmap^[r.val]) x ≤ B) (k : ℕ) :
    (tmap^[k]) x ≤ B := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < p
    · exact hsmall ⟨k, hk⟩
    · have heq : (tmap^[k]) x = (tmap^[k - p]) ((tmap^[p]) x) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      rw [heq, hper]
      exact ih (k - p) (by omega)

private lemma target_bound {x : ℕ} (hx : x = 1 ∨ x = 5 ∨ x = 17) (k : ℕ) :
    (tmap^[k]) x ≤ 23941820 := by
  rcases hx with rfl | rfl | rfl
  · exact le_trans (bound_of_periodic (p := 2) (B := 2) (by decide) (by decide) (by decide) k) (by decide)
  · exact le_trans (bound_of_periodic (p := 5) (B := 20) (by decide) (by decide) (by decide) k) (by decide)
  · exact le_trans (bound_of_periodic (p := 18) (B := 272) (by decide) (by decide) (by decide) k) (by decide)

private def hitsTarget : ℕ → ℕ → Bool
  | 0, x => Nat.beq x 1 || Nat.beq x 5 || Nat.beq x 17
  | fuel + 1, x =>
    if Nat.beq x 1 || Nat.beq x 5 || Nat.beq x 17 then true
    else if Nat.ble x 23941820 then hitsTarget fuel (tmap x)
    else false

private lemma bound_of_hitsTarget :
    ∀ fuel x : ℕ, hitsTarget fuel x = true → ∀ k : ℕ, (tmap^[k]) x ≤ 23941820
  | 0, x, h, k => by
    simp only [hitsTarget, Bool.or_eq_true, Nat.beq_eq] at h
    exact target_bound (by tauto) k
  | fuel + 1, x, h, k => by
    unfold hitsTarget at h
    split_ifs at h with h1 h2
    · simp only [Bool.or_eq_true, Nat.beq_eq] at h1
      exact target_bound (by tauto) k
    · cases k with
      | zero => exact Nat.le_of_ble_eq_true h2
      | succ k' =>
        rw [Function.iterate_succ_apply]
        exact bound_of_hitsTarget fuel (tmap x) h k'

private def res19 : List ℕ :=
  [1, 5, 17, 25, 33, 49, 65, 89, 97, 101, 129, 145, 153, 165, 185, 193, 209, 225, 229]

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | n, c + 1 =>
    if res19.contains (n % 256) then
      if hitsTarget 234 n then checkRange (n + 1) c else false
    else checkRange (n + 1) c

private lemma mem_of_checkRange :
    ∀ a c : ℕ, checkRange a c = true →
      ∀ n : ℕ, a ≤ n → n < a + c → n % 256 ∈ res19 → hitsTarget 234 n = true
  | _, 0, _, n, h1, h2, _ => by omega
  | a, c + 1, h, n, h1, h2, hres => by
    unfold checkRange at h
    by_cases heq : n = a
    · subst heq
      have hcon : res19.contains (n % 256) = true := List.contains_iff_mem.mpr hres
      rw [if_pos hcon] at h
      split_ifs at h with hh
      · exact hh
    · split_ifs at h
      all_goals exact mem_of_checkRange (a + 1) c h n (by omega) (by omega) hres

set_option maxRecDepth 262144 in
set_option maxHeartbeats 4000000 in
private theorem all_hit : checkRange 20000 1001 = true := by decide +kernel

end OMA.P_oeis_a081169_R2_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a081169_R2_H1_R1_H1_R1.H1 := by
  intro n hlo hhi hmem
  refine ⟨23941820, ?_⟩
  have hhit := OMA.P_oeis_a081169_R2_H1_R1_H1_R1_H1.mem_of_checkRange 20000 1001
    OMA.P_oeis_a081169_R2_H1_R1_H1_R1_H1.all_hit n hlo (by omega) hmem
  exact OMA.P_oeis_a081169_R2_H1_R1_H1_R1_H1.bound_of_hitsTarget 234 n hhit
