import OMAReductions.R_mo_45742_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_45742_R1_H1

def modPowNat (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | _ + 1, 0 => 1 % m
  | fuel + 1, k + 1 =>
    let half := modPowNat m a fuel ((k + 1) / 2)
    let sq := (half * half) % m
    if (k + 1) % 2 = 0 then sq else (sq * a) % m

private lemma modPowNat_cast (m a : ℕ) :
    ∀ (fuel e : ℕ), e < 2 ^ fuel → ((modPowNat m a fuel e : ℕ) : ZMod m) = (a : ZMod m) ^ e
  | 0, e, he => by
    have he0 : e = 0 := by omega
    subst he0
    dsimp only [modPowNat]
    rw [ZMod.natCast_mod, Nat.cast_one, pow_zero]
  | fuel + 1, 0, _ => by
    dsimp only [modPowNat]
    rw [ZMod.natCast_mod, Nat.cast_one, pow_zero]
  | fuel + 1, k + 1, he => by
    have he2 : (k + 1) / 2 < 2 ^ fuel := by
      rw [Nat.pow_succ] at he
      omega
    have ih := modPowNat_cast m a fuel ((k + 1) / 2) he2
    dsimp only [modPowNat]
    by_cases hmod : (k + 1) % 2 = 0
    · rw [if_pos hmod, ZMod.natCast_mod, Nat.cast_mul, ih, ← pow_add]
      congr 1
      omega
    · rw [if_neg hmod, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ih,
        ← pow_add, ← pow_succ]
      congr 1
      omega

private lemma mem_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) :
    ∀ {L : List ℕ}, (∀ r ∈ L, r.Prime) → q ∣ L.prod → q ∈ L
  | [], _, hdvd => False.elim (hq.not_dvd_one (by simpa using hdvd))
  | r :: rs, hall, hdvd => by
    rw [List.prod_cons] at hdvd
    rcases hq.dvd_or_dvd hdvd with hqr | hqrs
    · have hr : r.Prime := hall r (by simp)
      rcases (Nat.dvd_prime hr).mp hqr with h1 | h2
      · exact False.elim (hq.ne_one h1)
      · subst h2
        simp
    · exact List.mem_cons_of_mem r
        (mem_of_prime_dvd_prod hq (fun x hx => hall x (by simp [hx])) hqrs)

private def factors11 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

lemma prime_200560490131 : Nat.Prime 200560490131 := by
  apply lucas_primality 200560490131 ((34 : ℕ) : ZMod 200560490131)
  · have hbound : 200560490131 - 1 < 2 ^ 40 := by decide +kernel
    rw [← modPowNat_cast 200560490131 34 40 (200560490131 - 1) hbound]
    have hval : modPowNat 200560490131 34 40 (200560490131 - 1) = 1 := by decide +kernel
    rw [hval, Nat.cast_one]
  · have hprimes : ∀ r ∈ factors11, r.Prime := by decide +kernel
    have hprod : factors11.prod = 200560490131 - 1 := by decide +kernel
    have hbounds : ∀ q ∈ factors11, (200560490131 - 1) / q < 2 ^ 40 := by decide +kernel
    have hneq : ∀ q ∈ factors11,
        modPowNat 200560490131 34 40 ((200560490131 - 1) / q) % 200560490131 ≠
          1 % 200560490131 := by decide +kernel
    intro q hq hdvd heq
    rw [← hprod] at hdvd
    have hmem : q ∈ factors11 := mem_of_prime_dvd_prod hq hprimes hdvd
    rw [← modPowNat_cast 200560490131 34 40 ((200560490131 - 1) / q) (hbounds q hmem)] at heq
    have h1 : ((1 : ℕ) : ZMod 200560490131) = 1 := Nat.cast_one
    rw [← h1] at heq
    have hval := congrArg ZMod.val heq
    simp only [ZMod.val_natCast] at hval
    exact hneq q hmem hval

private lemma nth_prime_eq (i p : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := by
  rw [← hc]
  exact Nat.nth_count hp

lemma euclidNumber_11_eq : OMA.S_mo_45742.euclidNumber 11 = 200560490131 := by
  unfold OMA.S_mo_45742.euclidNumber
  repeat rw [Finset.prod_range_succ]
  rw [Finset.prod_range_zero]
  rw [nth_prime_eq 0 2 (by decide +kernel) (by decide +kernel),
      nth_prime_eq 1 3 (by decide +kernel) (by decide +kernel),
      nth_prime_eq 2 5 (by decide +kernel) (by decide +kernel),
      nth_prime_eq 3 7 (by decide +kernel) (by decide +kernel),
      nth_prime_eq 4 11 (by decide +kernel) (by decide +kernel),
      nth_prime_eq 5 13 (by decide +kernel) (by decide +kernel),
      nth_prime_eq 6 17 (by decide +kernel) (by decide +kernel),
      nth_prime_eq 7 19 (by decide +kernel) (by decide +kernel),
      nth_prime_eq 8 23 (by decide +kernel) (by decide +kernel),
      nth_prime_eq 9 29 (by decide +kernel) (by decide +kernel),
      nth_prime_eq 10 31 (by decide +kernel) (by decide +kernel)]
  norm_num

end OMA.P_mo_45742_R1_H1

theorem OMA.solution : OMA.R_mo_45742_R1.H1 := by
  intro N _ hN11
  refine ⟨11, hN11, ?_⟩
  rw [OMA.P_mo_45742_R1_H1.euclidNumber_11_eq]
  exact OMA.P_mo_45742_R1_H1.prime_200560490131
