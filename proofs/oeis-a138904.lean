import OMAStatements.S_oeis_a138904
import Mathlib

open OMA.S_oeis_a138904

private lemma count_of_iff {l : List ℕ} {p : ℕ} (hp : 0 < p) (hpl : p ∣ l.length)
    (h : ∀ r, l.rotate r = l ↔ p ∣ r) :
    ((Finset.range l.length).filter (fun r => l.rotate r = l)).card = l.length / p := by
  simp_rw [h, ← Nat.modEq_zero_iff_dvd, ← Nat.count_eq_card_filter_range]
  simp [Nat.count_modEq_card _ hp, Nat.mod_eq_zero_of_dvd hpl]

theorem OMA.solution : type_of% @OMA.S_oeis_a138904.main := fun n hn => by
  ext d; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨m, hm, rfl⟩
    let l := Nat.digits 2 m
    let step (w : List ℕ) := w.rotate 1
    have iter (r : ℕ) : step^[r] l = l.rotate r := by
      induction r with | zero => simp | succ r ih => rw [Function.iterate_succ_apply', ih]; exact List.rotate_rotate l r 1
    have fixed (r : ℕ) : l.rotate r = l ↔ Function.minimalPeriod step l ∣ r := by
      rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, ← iter]; rfl
    have full : Function.IsPeriodicPt step l.length l := (iter _).trans (List.rotate_length l)
    have hpl : Function.minimalPeriod step l ∣ l.length := (fixed _).mp (List.rotate_length l)
    have : a m = l.length / Function.minimalPeriod step l := count_of_iff (full.minimalPeriod_pos (by dsimp [l]; omega)) hpl fixed
    rw [this, hm]; rw [hm] at hpl; exact Nat.div_dvd_of_dvd hpl
  · rintro ⟨p, hp⟩
    have hp0 : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at hp; omega)
    have hpn : p ∣ n := ⟨d, by rw [hp, Nat.mul_comm]⟩
    have hpn' : p ≤ n := Nat.le_of_dvd (by omega) hpn
    let w : List ℕ := (List.range n).map fun i => if p ∣ i + 1 then 1 else 0
    have hwlen : w.length = n := by simp [w]
    have hwg (k : ℕ) (hk : k < w.length) : w[k] = if p ∣ k + 1 then 1 else 0 := by simp [w]
    have hdig : Nat.digits 2 (Nat.ofDigits 2 w) = w := by
      refine Nat.digits_ofDigits 2 (by norm_num) w (fun x hx => by simp only [w, List.mem_map] at hx; obtain ⟨_, -, rfl⟩ := hx; split_ifs <;> norm_num) ?_
      intro _; rw [List.getLast_eq_getElem, hwg, hwlen]; simp [show n - 1 + 1 = n by omega, hpn]
    have hrot (r : ℕ) : w.rotate r = w ↔ p ∣ r := by
      have wrap (k : ℕ) : p ∣ (k + r) % n + 1 ↔ p ∣ (k + 1) + r := by
        have h : (k + r) % n ≡ k + r [MOD p] := Nat.mod_mod_of_dvd _ hpn
        simpa only [Nat.add_right_comm k r 1] using (h.add_right 1).dvd_iff dvd_rfl
      constructor
      · intro heq
        have e := List.getElem_of_eq heq (by rw [List.length_rotate, hwlen]; omega : p - 1 < (w.rotate r).length)
        rw [List.getElem_rotate, hwg, hwg, hwlen] at e
        simp only [wrap, show p - 1 + 1 = p by omega, dvd_rfl, if_true] at e
        by_contra hr; simp [hr] at e
      · intro hr; refine List.ext_getElem (by simp) fun k _ _ => ?_
        rw [List.getElem_rotate, hwg, hwg, hwlen]
        exact if_congr ((wrap k).trans (Nat.dvd_add_iff_left hr).symm) rfl rfl
    refine ⟨Nat.ofDigits 2 w, by rw [hdig, hwlen], ?_⟩
    unfold a; rw [hdig, count_of_iff hp0 (hwlen.symm ▸ hpn) hrot, hwlen, hp, Nat.mul_div_cancel _ hp0]
