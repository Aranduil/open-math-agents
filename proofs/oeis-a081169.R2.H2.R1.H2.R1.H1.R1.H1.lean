import OMAReductions.R_oeis_a081169_R2_H2_R1_H2_R1_H1_R1

-- Step oeis-a081169.R2.H2.R1.H2.R1.H1.R1.H1: the loop entries are closed under tmap and every m in 1..300
-- reaches them (kernel-checked), so a periodic m equals tmap^[p*j] m, which lies in the loops.

namespace A081169W
open OMA.S_oeis_a081169

theorem closed : ∀ x ∈ loopEntries, tmap x ∈ loopEntries := by decide

theorem iter_closed (x : ℕ) (hx : x ∈ loopEntries) : ∀ t, (tmap^[t]) x ∈ loopEntries := by
  intro t
  induction t with
  | zero => exact hx
  | succ t ih => rw [Function.iterate_succ_apply']; exact closed _ ih

set_option maxRecDepth 100000 in
theorem reach : ∀ m : Fin 300, (tmap^[(List.range 90).find? (fun j => decide ((tmap^[j]) (m.val + 1) ∈ loopEntries)) |>.getD 0]) (m.val + 1) ∈ loopEntries := by
  decide +kernel

theorem periodic_mem (m p : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ 300) (hp : 0 < p) (h : (tmap^[p]) m = m) : m ∈ loopEntries := by
  have hr := reach ⟨m - 1, by omega⟩
  simp only [Nat.sub_add_cancel hm1] at hr
  generalize ((List.range 90).find? (fun j => decide ((tmap^[j]) m ∈ loopEntries)) |>.getD 0) = j at hr
  have hpow : ∀ c, (tmap^[p * c]) m = m := by
    intro c
    induction c with
    | zero => simp
    | succ c ih => rw [Nat.mul_succ, Function.iterate_add_apply, h, ih]
  have hj : j ≤ p * j := Nat.le_mul_of_pos_left j hp
  have := iter_closed _ hr (p * j - j)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj, hpow] at this
  exact this

end A081169W

open OMA.S_oeis_a081169 in
theorem OMA.solution : OMA.R_oeis_a081169_R2_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a081169_R2_H2_R1_H2_R1_H1_R1.H1
  intro m p hm h1 hp h
  exact A081169W.periodic_mem m p h1 (by omega) hp h
