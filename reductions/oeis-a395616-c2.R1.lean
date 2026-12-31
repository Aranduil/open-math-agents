import OMAStatements.S_oeis_a395616_c2

-- Reduction oeis-a395616-c2.R1 of A395616: Number of cyclic permutations sigma of Z/2^n such that sigma(i+1) is in {2*sigma(i), 2*sigma(i)+1} for all i in Z/2^n.
-- Credit: @PythonProgrammer77
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a395616_c2_R1

-- The two return tests below force a single full orbit on an arbitrary map.
-- In particular we need no separate hypothesis of distinct binary windows.
open Function Equiv Equiv.Perm


lemma period_test {α : Type} (n : ℕ) (f : α → α) (x : α)
    (h : f^[2^(n+1)] x = x) (g : f^[2^n] x ≠ x) :
    minimalPeriod f x = 2^(n+1) := by
  have hperiod : IsPeriodicPt f (2^(n+1)) x := h
  obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hperiod.minimalPeriod_dvd
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact he
  · exfalso
    apply g
    exact (isPeriodicPt_iff_minimalPeriod_dvd).mpr (he ▸ Nat.pow_dvd_pow 2 (Nat.le_of_lt_succ hlt))

lemma orbit_cycle {α : Type} [Fintype α] [DecidableEq α] (n : ℕ) (f : α → α) (x : α)
    (hc : Fintype.card α = 2^(n+1))
    (h : f^[2^(n+1)] x = x) (g : f^[2^n] x ≠ x) :
    ∃ σ : Perm α, (∀ i, σ i = f i) ∧ σ.IsCycle ∧ σ.support = Finset.univ := by
  have hp := period_test n f x h g
  let orbit : Fin (2^(n+1)) → α := fun i => f^[i.val] x
  have ho : Injective orbit := by
    intro i j hij
    apply Fin.ext
    exact iterate_injOn_Iio_minimalPeriod (f := f) (x := x)
      (show i.val < minimalPeriod f x by rw [hp]; exact i.isLt)
      (show j.val < minimalPeriod f x by rw [hp]; exact j.isLt) hij
  have onto := ((Fintype.bijective_iff_injective_and_card orbit).mpr
    ⟨ho, by rw [Fintype.card_fin, hc]⟩).surjective
  have hf : Surjective f := by
    intro y
    obtain ⟨i,rfl⟩ := onto y
    change ∃ a, f a = f^[i.val] x
    cases i.val with
    | zero =>
      refine ⟨f^[2^(n+1)-1] x, ?_⟩
      rw [← iterate_succ_apply' f (2^(n+1)-1) x, show Nat.succ (2^(n+1)-1) = 2^(n+1) from Nat.succ_pred_eq_of_pos (by positivity : 0 < 2^(n+1))]
      exact h
    | succ t => exact ⟨_, (iterate_succ_apply' f t x).symm⟩
  let σ : Perm α := Equiv.ofBijective f
    ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf,rfl⟩)
  have hmove (y : α) : σ y ≠ y := by
    intro hy
    have hfix : f y = y := hy
    obtain ⟨i,hi⟩ := onto y
    have back : f^[2^(n+1) - i.val] y = x := by
      rw [← hi]
      change f^[2^(n+1) - i.val] (f^[i.val] x) = x
      rw [← iterate_add_apply, Nat.sub_add_cancel i.isLt.le, h]
    have fix (k : ℕ) : f^[k] y = y := by
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply', ih, hfix]
    have hxy : x = y := back.symm.trans (fix _)
    exact g (by rw [hxy, fix])
  refine ⟨σ, fun _ => rfl, ⟨x,hmove x,?_⟩, Finset.eq_univ_of_forall (fun y => mem_support.mpr (hmove y))⟩
  intro y _
  obtain ⟨i,hi⟩ := onto y
  refine ⟨(i.val : ℤ), ?_⟩
  rw [zpow_natCast, Equiv.Perm.coe_pow]
  exact hi

lemma window_shift (n : ℕ) (x : ZMod (2^n) → ZMod (2^n)) (i : ZMod (2^n)) :
    (∑ j ∈ Finset.range n, 2^j * x (i+1-j)) =
      2*(∑ j ∈ Finset.range n, 2^j * x (i-j)) + x (i+1) := by
  have hz : (2 : ZMod (2^n))^n = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2^n)
  let a := fun j : ℕ => (2 : ZMod (2^n))^j * x (i+1-j)
  calc
    _ = ∑ j ∈ Finset.range (n+1), a j := by
      rw [Finset.sum_range_succ]
      simp [a,hz]
    _ = _ := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        dsimp [a]
        rw [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub, pow_succ']
        ring
      · simp [a]

open OMA.S_oeis_a395616_c2

lemma certified (k : ℕ) (x : ZMod (2^(k+1)) → Bool)
    (h : let f : ZMod (2^(k+1)) → ZMod (2^(k+1)) := fun i =>
            ∑ j ∈ Finset.range (k+1), 2^j * (if x (i-j) then 1 else 0)
         f^[2^(k+1)] 0 = 0 ∧ f^[2^k] 0 ≠ 0) : 0 < a (k+1) := by
  let b : ZMod (2^(k+1)) → ZMod (2^(k+1)) := fun i => if x i then 1 else 0
  let f : ZMod (2^(k+1)) → ZMod (2^(k+1)) := fun i =>
    ∑ j ∈ Finset.range (k+1), 2^j * b (i-j)
  obtain ⟨σ, hσ, hc, hs⟩ := orbit_cycle k f 0 (ZMod.card _) h.1 h.2
  unfold a
  apply Nat.card_pos_iff.mpr
  refine ⟨⟨⟨σ, hc, hs, ?_⟩⟩, inferInstance⟩
  intro i
  rw [hσ, hσ]
  have ht : f (i+1) = 2 * f i + b (i+1) := window_shift _ b i
  rw [ht]
  cases hbi : x (i+1) <;> simp [b, hbi]

-- Each mask stores the least significant bit of the window at index i in bit i.
-- All the finite tests below reduce in the kernel.
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma width_1 : 0 < a 1 := by
  apply certified 0 (fun i => (1 : ℕ).testBit i.val)
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma width_2 : 0 < a 2 := by
  apply certified 1 (fun i => (9 : ℕ).testBit i.val)
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma width_3 : 0 < a 3 := by
  apply certified 2 (fun i => (23 : ℕ).testBit i.val)
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma width_4 : 0 < a 4 := by
  apply certified 3 (fun i => (3021 : ℕ).testBit i.val)
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma width_5 : 0 < a 5 := by
  apply certified 4 (fun i => (113166961 : ℕ).testBit i.val)
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma width_6 : 0 < a 6 := by
  apply certified 5 (fun i => (284394089244726369 : ℕ).testBit i.val)
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
lemma width_7 : 0 < a 7 := by
  apply certified 6 (fun i => (123374886081061094899539398330994563388 : ℕ).testBit i.val)
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
lemma width_8 : 0 < a 8 := by
  apply certified 7 (fun i => (67666552779718578321489543132705685373285798723772845915563579797816194046876 : ℕ).testBit i.val)
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
lemma width_9 : 0 < a 9 := by
  apply certified 8 (fun i => (6661269817016353111431297942777440656289664773778052420505642669517858856120394731621889443708728068187096359433194778229361088727210388980105293707209429 : ℕ).testBit i.val)
  decide +kernel

-- Exchange two separated bits with identical surroundings of radius n-1:
-- this exchanges n pairs of windows. Its effect on permutation sign depends
-- on the parity of n, hence we separate the two construction problems.
def H1 : Prop :=
  ∀ k : ℕ, 9 ≤ k → Odd k →
    ∃ x : ZMod (2^(k+1)) → Bool,
      let f : ZMod (2^(k+1)) → ZMod (2^(k+1)) := fun i =>
        ∑ j ∈ Finset.range (k+1), 2^j * (if x (i-j) then 1 else 0)
      f^[2^(k+1)] 0 = 0 ∧ f^[2^k] 0 ≠ 0

def H2 : Prop :=
  ∀ k : ℕ, 9 ≤ k → Even k →
    ∃ x : ZMod (2^(k+1)) → Bool,
      let f : ZMod (2^(k+1)) → ZMod (2^(k+1)) := fun i =>
        ∑ j ∈ Finset.range (k+1), 2^j * (if x (i-j) then 1 else 0)
      f^[2^(k+1)] 0 = 0 ∧ f^[2^k] 0 ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395616_c2.main := by
  intro h₁ h₂ n hn
  cases n with
  | zero => omega
  | succ k =>
    by_cases h : 9 ≤ k
    · rcases Nat.even_or_odd k with he | ho
      · obtain ⟨x,hx⟩ := h₂ k h he
        exact certified k x hx
      · obtain ⟨x,hx⟩ := h₁ k h ho
        exact certified k x hx
    · interval_cases k
      · exact width_1
      · exact width_2
      · exact width_3
      · exact width_4
      · exact width_5
      · exact width_6
      · exact width_7
      · exact width_8
      · exact width_9

end OMA.R_oeis_a395616_c2_R1
