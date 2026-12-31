import OMAReductions.R_mse_3897185_R1_H2_R1_H2_R1_H2_R1

-- Credit: @pedestrian6
-- Source: https://math.stackexchange.com/questions/3897185
-- The Fermat check adapts @Alex-Bouchet's proof for the preceding interval.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386500
-- We cover the entire progression 307, 313, ..., 607 without further sieving.
-- For 44 terms a proper divisor suffices. For the other seven, evaluate the
-- base-two Fermat congruence two exponent bits at a time.

namespace Mse3897185Interval

def residue (m k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ prev e => ((prev (e / 4)) ^ 4 * 2 ^ (e % 4)) % m) k

lemma residue_spec (m k e : ℕ) (he : e < 4 ^ k) :
    residue m k e ≡ 2 ^ e [MOD m] := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    subst e
    simp [residue, Nat.ModEq]
  | succ k ih =>
    rw [pow_succ] at he
    have h := ih (e / 4) (by omega)
    change (residue m k (e / 4) ^ 4 * 2 ^ (e % 4)) % m ≡ 2 ^ e [MOD m]
    refine (Nat.mod_modEq _ _).trans (((h.pow 4).mul_right (2 ^ (e % 4))).trans ?_)
    rw [← pow_mul, ← pow_add, show e / 4 * 4 + e % 4 = e by omega]

-- A zero in the table selects the Fermat check.
def divisor (i : ℕ) : ℕ :=
  [157, 5, 7, 0, 127, 673, 43, 0, 83, 7, 463, 5, 769, 347, 11, 13, 7,
   0, 281, 29, 11, 5, 64489, 7, 150583, 47, 0, 937, 859, 31, 7, 5, 41, 11,
   2099, 101, 19, 7, 23, 0, 23, 5, 23, 1129, 7, 1153, 0, 479939, 227, 1201, 0].getD i 0

def cert (x d : ℕ) : Prop :=
  (1 < d ∧ d < x ∧ x % d = 0) ∨
  (x < 4 ^ 2820 ∧ residue x 2820 x % x ≠ 2 % x)

instance (x d : ℕ) : Decidable (cert x d) := by
  unfold cert
  infer_instance

lemma composite {x d : ℕ} (h : cert x d) : ¬ x.Prime := by
  intro hp
  rcases h with ⟨hd, hlt, hm⟩ | ⟨hx, hne⟩
  · have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hm)
    omega
  · have : Fact x.Prime := ⟨hp⟩
    have hf : 2 ^ x ≡ 2 [MOD x] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow]
      exact ZMod.pow_card _
    exact hne ((residue_spec x 2820 x hx).trans hf)

end Mse3897185Interval

open Mse3897185Interval

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mse_3897185_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi h6
  have check : ∀ i : Fin 51, let t := 307 + 6 * i.val
      cert ((t - 1) ^ t + t) (divisor i.val) := by
    decide +kernel
  let i : Fin 51 := ⟨(n - 307) / 6, by omega⟩
  have he : 307 + 6 * i.val = n := by dsimp [i]; omega
  have h := check i
  dsimp only at h
  rw [he] at h
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact composite h
