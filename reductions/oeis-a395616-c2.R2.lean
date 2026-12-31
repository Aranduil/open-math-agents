import OMAStatements.S_oeis_a395616_c2

-- Reduction oeis-a395616-c2.R2 of A395616: Number of cyclic permutations sigma of Z/2^n such that sigma(i+1) is in {2*sigma(i), 2*sigma(i)+1} for all i in Z/2^n.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a395616-c2.R1.lean (via LTS Wiki)
-- Credits: @esracummings31-blip (statement), @PythonProgrammer77 (R1: period_test, orbit_cycle, window_shift, certified, width_1..width_9)
-- Advances R1 in two ways:
--   1. Certifies n = 10, 11, 12, 13 (orbits up to 8192) via reversed-mask binary-doubling Nat.rec kernel checks.
--   2. Replaces the raw full-orbit test for n >= 14 with a compressed first-return multi-switch witness theorem
--      (plus reusable sign_addRight_one and exists_odd_rotation lemmas for constructing odd-sign FKM base cycles).
-- Each H becomes its own step once this file is accepted. Proving both closes the problem.

namespace OMA.R_oeis_a395616_c2_R2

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

lemma testBit_add_mul_two_pow {a b M t : ℕ} (ha : a < 2 ^ M) :
    (a + b * 2 ^ M).testBit t = if t < M then a.testBit t else b.testBit (t - M) := by
  by_cases ht : t < M
  · rw [if_pos ht, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hsplit : 2 ^ M = 2 ^ (M - t) * 2 ^ t := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt ht)]
    have hdiv : (a + b * 2 ^ M) / 2 ^ t = a / 2 ^ t + b * 2 ^ (M - t) := by
      rw [hsplit, ← mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos t)]
    have heven : 2 ∣ b * 2 ^ (M - t) := by
      cases h : M - t with
      | zero => omega
      | succ d => exact ⟨b * 2 ^ d, by rw [pow_succ]; ring⟩
    obtain ⟨c, hc⟩ := heven
    rw [hdiv, hc, show a / 2 ^ t + 2 * c = a / 2 ^ t + c * 2 by ring, Nat.add_mul_mod_self_right]
  · rw [if_neg ht, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hge : M ≤ t := le_of_not_gt ht
    have hsplit : 2 ^ t = 2 ^ M * 2 ^ (t - M) := by
      rw [← pow_add, Nat.add_sub_cancel' hge]
    have hdiv : (a + b * 2 ^ M) / 2 ^ t = b / 2 ^ (t - M) := by
      rw [hsplit, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos M),
        Nat.div_eq_of_lt ha, zero_add]
    rw [hdiv]

lemma rmask_step_eq (k rmask : ℕ) (hrm : rmask < 2 ^ (2 ^ (k + 1))) (i : ZMod (2 ^ (k + 1))) :
    let M := 2 ^ (k + 1)
    let rmask2 := rmask + rmask * 2 ^ M
    let x : ZMod M → Bool := fun t => rmask.testBit (M - 1 - t.val)
    (((rmask2 >>> (M - 1 - i.val)) % M : ℕ) : ZMod M) =
      ∑ j ∈ Finset.range (k + 1), (2 : ZMod M) ^ j * (if x (i - (j : ZMod M)) then 1 else 0) := by
  intro M rmask2 x
  have hMpos : 0 < M := Nat.two_pow_pos _
  have : NeZero M := ⟨by omega⟩
  have hi : i.val < M := ZMod.val_lt i
  have hrm2_bit : ∀ t : ℕ, t < 2 * M → rmask2.testBit t = rmask.testBit (t % M) := by
    intro t ht
    show (rmask + rmask * 2 ^ M).testBit t = rmask.testBit (t % M)
    rw [testBit_add_mul_two_pow hrm]
    by_cases hlt : t < M
    · rw [if_pos hlt, Nat.mod_eq_of_lt hlt]
    · have hge : M ≤ t := le_of_not_gt hlt
      rw [if_neg hlt, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
  have hbit : ∀ j : ℕ, j < k + 1 →
      ((rmask2 >>> (M - 1 - i.val)) % M).testBit j = x (i - (j : ZMod M)) := by
    intro j hj
    have hjM : j < M := lt_of_lt_of_le hj (Nat.le_of_lt Nat.lt_two_pow_self)
    rw [Nat.testBit_mod_two_pow]
    simp only [hj, decide_true, Bool.true_and, Nat.testBit_shiftRight]
    have hidx_lt : (M - 1 - i.val) + j < 2 * M := by omega
    rw [hrm2_bit _ hidx_lt]
    dsimp [x]
    congr 1
    by_cases hji : j ≤ i.val
    · have hval : (i - (j : ZMod M)).val = i.val - j := by
        have hcast : (j : ZMod M).val = j := ZMod.val_natCast_of_lt hjM
        rw [ZMod.val_sub (by rwa [hcast]), hcast]
      rw [hval, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hgt : i.val < j := lt_of_not_ge hji
      have hval : (i - (j : ZMod M)).val = M + i.val - j := by
        have hsub : (i - (j : ZMod M)) = (((M + i.val - j : ℕ) : ZMod M)) := by
          push_cast [Nat.cast_sub (by omega : j ≤ M + i.val)]
          rw [ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
        rw [hsub, ZMod.val_natCast_of_lt (by omega)]
      rw [hval]
      have hge : M ≤ M - 1 - i.val + j := by omega
      have hmod : (M - 1 - i.val + j) % M = j - 1 - i.val := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hmod]
      omega
  have hsum_lt : ∀ m : ℕ, ∀ f : ℕ → Bool,
      (∑ j ∈ Finset.range m, 2 ^ j * (if f j then 1 else 0)) < 2 ^ m := by
    intro m f
    induction m with
    | zero => simp
    | succ r ihr =>
      rw [Finset.sum_range_succ]
      have h1 : 2 ^ r * (if f r then 1 else 0) ≤ 2 ^ r := by
        cases f r <;> simp
      have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      omega
  have hsum_bit : ∀ m : ℕ, ∀ f : ℕ → Bool, ∀ b : ℕ,
      (∑ j ∈ Finset.range m, 2 ^ j * (if f j then 1 else 0)).testBit b =
        if b < m then f b else false := by
    intro m f b
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_comm (2 ^ m) _, testBit_add_mul_two_pow (hsum_lt m f)]
      by_cases hbm : b < m
      · rw [if_pos hbm, if_pos (Nat.lt_succ_of_lt hbm), ih, if_pos hbm]
      · rw [if_neg hbm]
        by_cases heqm : b = m
        · subst heqm
          rw [if_pos (Nat.lt_succ_self b), Nat.sub_self]
          cases f b <;> simp
        · rw [if_neg (by omega : ¬ b < m + 1)]
          have hpos : 0 < b - m := by omega
          have hlt1 : 1 < 2 ^ (b - m) := by
            calc 1 = 2 ^ 0 := by ring
              _ < 2 ^ (b - m) := Nat.pow_lt_pow_right (by norm_num) hpos
          cases f m <;> simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt1]
  have hnat_eq : (rmask2 >>> (M - 1 - i.val)) % M =
      ∑ j ∈ Finset.range (k + 1), 2 ^ j * (if x (i - (j : ZMod M)) then 1 else 0) := by
    have hlt : (rmask2 >>> (M - 1 - i.val)) % M < 2 ^ (k + 1) := Nat.mod_lt _ hMpos
    apply Nat.eq_of_testBit_eq
    intro b
    rw [hsum_bit (k + 1) (fun j => x (i - (j : ZMod M))) b]
    by_cases hb : b < k + 1
    · rw [if_pos hb]; exact hbit b hb
    · rw [if_neg hb]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (le_of_not_gt hb)))
  rw [hnat_eq]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  cases x (i - (j : ZMod M)) <;> simp

lemma nat_rec_iter_eq {α : Type*} (g : α → α) (m : ℕ) (x : α) :
    (Nat.rec (motive := fun _ => α → α) g (fun _ ih y => ih (ih y)) m) x = g^[2 ^ m] x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    change (Nat.rec (motive := fun _ => α → α) g (fun _ ih y => ih (ih y)) m)
      ((Nat.rec (motive := fun _ => α → α) g (fun _ ih y => ih (ih y)) m) x) = g^[2 ^ (m + 1)] x
    rw [ih, ih, ← Function.iterate_add_apply, show 2 ^ m + 2 ^ m = 2 ^ (m + 1) by ring]

lemma test_rmask_fast (k rmask : ℕ)
    (hrm : rmask < 2 ^ (2 ^ (k + 1)))
    (hcheck :
      let M := 2 ^ (k + 1)
      let rmask2 := rmask + rmask * 2 ^ M
      let step : ℕ → ℕ := fun i => (rmask2 >>> (M - 1 - i)) % M
      let half : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) step (fun _ ih y => ih (ih y)) k
      half (half 0) = 0 ∧ half 0 ≠ 0) :
    let M := 2 ^ (k + 1)
    let x : ZMod M → Bool := fun t => rmask.testBit (M - 1 - t.val)
    let f : ZMod M → ZMod M := fun i =>
      ∑ j ∈ Finset.range (k + 1), (2 : ZMod M) ^ j * (if x (i - (j : ZMod M)) then 1 else 0)
    f^[2 ^ (k + 1)] 0 = 0 ∧ f^[2 ^ k] 0 ≠ 0 := by
  intro M x f
  have hMpos : 0 < M := Nat.two_pow_pos _
  have : NeZero M := ⟨by omega⟩
  let rmask2 := rmask + rmask * 2 ^ M
  let step : ℕ → ℕ := fun i => (rmask2 >>> (M - 1 - i)) % M
  have hstep_lt : ∀ t : ℕ, step^[t] 0 < M := by
    intro t
    cases t with
    | zero => exact hMpos
    | succ r =>
      rw [Function.iterate_succ_apply']
      exact Nat.mod_lt _ hMpos
  have hcomm : ∀ t : ℕ, ((step^[t] 0 : ℕ) : ZMod M) = f^[t] 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← iht]
      have h := rmask_step_eq k rmask hrm ((step^[t] 0 : ℕ) : ZMod M)
      dsimp only at h
      rw [ZMod.val_natCast_of_lt (hstep_lt t)] at h
      exact h
  have h1 : step^[2 ^ (k + 1)] 0 = 0 := by
    have h1' := hcheck.1
    change (Nat.rec (motive := fun _ => ℕ → ℕ) step (fun _ ih y => ih (ih y)) k)
      ((Nat.rec (motive := fun _ => ℕ → ℕ) step (fun _ ih y => ih (ih y)) k) 0) = 0 at h1'
    rw [nat_rec_iter_eq, nat_rec_iter_eq, ← Function.iterate_add_apply,
      show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by ring] at h1'
    exact h1'
  have h2 : step^[2 ^ k] 0 ≠ 0 := by
    have h2' := hcheck.2
    change (Nat.rec (motive := fun _ => ℕ → ℕ) step (fun _ ih y => ih (ih y)) k) 0 ≠ 0 at h2'
    rw [nat_rec_iter_eq] at h2'
    exact h2'
  refine ⟨?_, ?_⟩
  · rw [← hcomm, h1, Nat.cast_zero]
  · rw [← hcomm]
    intro heq
    have := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hstep_lt (2 ^ k)), ZMod.val_zero] at this
    exact h2 this

lemma certified_rmask (k rmask : ℕ) (hrm : rmask < 2 ^ (2 ^ (k + 1)))
    (hcheck :
      let M := 2 ^ (k + 1)
      let rmask2 := rmask + rmask * 2 ^ M
      let step : ℕ → ℕ := fun i => (rmask2 >>> (M - 1 - i)) % M
      let half : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) step (fun _ ih y => ih (ih y)) k
      half (half 0) = 0 ∧ half 0 ≠ 0) : 0 < a (k + 1) := by
  exact certified k (fun t => rmask.testBit (2 ^ (k + 1) - 1 - t.val))
    (test_rmask_fast k rmask hrm hcheck)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma width_10 : 0 < a 10 := by
  apply certified_rmask 9 169445339682352108583719590684339602424767079233062166038040454707494638795888935298226366528909989993012197519374528113770663168945671901950888471943625568078240505868298937186601440689928798153844299353915151247776875426285296237547332127036351579837034452497198889518117668618558479852946423533799830393668
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma width_11 : 0 < a 11 := by
  apply certified_rmask 10 28389868155646914607875713896212359256393620233586620647909952542982863686160874837397066861506459644632340750539440999397937195570145477625481088731000308012871764710510750534380821796371786317180418958785300805568783381518966208640971631611422493971923075633620275283786898774242300931483983305944555189617355956113132131837998256707940987839390212437881258372695896717406347281945411631697351992227225646894614423916851733614679316543285280338982179222374081153057439705367184883950012805192415974735885488005453946422909412656247122443366133660779662073541846258060888415056801327825249095269597782133204013561094
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma width_12 : 0 < a 12 := by
  apply certified_rmask 11 8165266609644266511458808570312962325106178379906297661521438878674192038636895634821260648840700034064237876125167994083355694583926211284781708723912399811157623270082219104837036230949523844372480531025520156362213793581492118728154242298755885067269833651784438448541279398552490581073749087221303148093896029715740073864641605133609479595800929171128936883160449451093381010078868826754065928558126597207236217359095328556678584735902809067205568506490379168513974399794737458934963947923251393767091498985605131062567280564350492431419016646542229560092989646990356098711217629216148583133671314143615194867647380449689565442887857908306297905949200610141471055943650508116274714792045701096083016271720220021688706517571967241116820946524319974915341914099850842649791518489236579361820125504423794880175365005112430812311605500321792149072734192544162228187880371093242292095327649550424802483269704418769452820340929588243988520324893250554301036191134321527919235585206701909160665338777976813708670694183222359359702587556226947421278290387409391277302775457086482377559356643331035594596400129081208377676676276534217959404161103627788569092487226012583444299419733325876488667367636820575775309121514257038398455545792
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma width_13 : 0 < a 13 := by
  apply certified_rmask 12 290830919157653905639769667058843837948534913338510147346808602006598051430497403733002976112790145090073085553389671686471871298995951148445209880834764462903513144491601369085399151297973404579937998755841966624289425846488646157124261868597348715840115237876550346614520632562321649908806507968103702138631958726072964793645684525350880065704390532311528248680941517393490629100374406069954854335928821789521039320722277015348315569907977634008328752687382241700508982648008589551595094122549262808130884355578307611567831011169145803718841073340721139271518979736304697531046788388898508809274729243543484674339461893109150495854222074753194486697201292965442795069562871330123850320545284446788307703066589034438274869737135153074308904447482443191185815016296435764771718193629322210180595737927595663550060523336559942167283998797387379360450831006677827743515081257581228026318772593742729937569138391140375976787036087047889198059902830223894397158567697614846258179576688714564395492601749716866413361938556706945009219385347061794063223781464990479546828494834773002203202973481922484058698218456938416806427587065402386829476450942018354008199408133419187185248886915558254444058364706817702062948750696822289182731131839717388102488488418451212057108014378195492580001828092847843396511841331588612028029900361618093265600150529918860612315810550970565137177197086106260548327813890147931932267928857679693219238225250223714087949938297986206494792845181427586038933249690009921376179884419180821042725095677041233607909467629666958817912150249134047913267848683204854347468818173371417759531406670998687330167011569593194676330834547111197787914875205369515339961181567405465781047123459843438108290540398932671814240868727434378839141552655293388745553048445655799550879390118342145005041985973833828126042480050609277613325540983274530122809206267359345519568386981743561539859975666954372740572181464687548080511473728768184356489120195611510701032499828942534843965837298837478430919362174668872407730836556572762968657119273824284770687712806908631245692252879821215532414388202910519353356676476938006272836310466912318909204748731853065647989665320372589416145383984373140312041490605389132580312538800117627736920146599818132148005056570811381039234594220970660480208724781564963124274924075714772937502129920793074458222545472131297294060464318441279518544162640254848021280957349145887213895372827605337414397689649955766297754162086556797048
  · decide +kernel
  · decide +kernel

-- 2. Rotation by 1 flips permutation sign for all n >= 1
lemma sign_addRight_one (n : ℕ) (hn : 1 ≤ n) :
    Perm.sign (Equiv.addRight (1 : ZMod (2 ^ n))) = -1 := by
  have hcard : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hne : (1 : ZMod (2 ^ n)) ≠ 0 := by
    have : Fact (1 < 2 ^ n) := ⟨by omega⟩
    exact one_ne_zero
  have hcyc : (Equiv.addRight (1 : ZMod (2 ^ n))).IsCycle := by
    refine ⟨0, ?_, ?_⟩
    · simp [hne]
    · intro y _
      refine ⟨(y.val : ℤ), ?_⟩
      rw [zpow_natCast]
      have : ∀ k : ℕ, ((Equiv.addRight (1 : ZMod (2 ^ n))) ^ k) 0 = (k : ZMod (2 ^ n)) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', Perm.mul_apply, ih, Nat.cast_add, Nat.cast_one]
          rfl
      rw [this, ZMod.natCast_zmod_val]
  have hsupp : (Equiv.addRight (1 : ZMod (2 ^ n))).support = Finset.univ := by
    ext y
    simp [Perm.mem_support, hne]
  rw [hcyc.sign, hsupp, Finset.card_univ, ZMod.card]
  have heven : Even (2 ^ n) := by
    cases n with
    | zero => omega
    | succ m => exact ⟨2 ^ m, by ring⟩
  rw [heven.neg_one_pow]

lemma exists_odd_rotation (n : ℕ) (hn : 1 ≤ n) (x : ZMod (2 ^ n) → Bool)
    (e : Perm (ZMod (2 ^ n)))
    (he : ∀ i, e i = ∑ j ∈ Finset.range n, (2 : ZMod (2 ^ n)) ^ j * (if x (i - j) then 1 else 0)) :
    ∃ r : ZMod (2 ^ n), ∃ er : Perm (ZMod (2 ^ n)),
      (∀ i, er i = ∑ j ∈ Finset.range n, (2 : ZMod (2 ^ n)) ^ j * (if x (i + r - j) then 1 else 0)) ∧
      Perm.sign er = -1 := by
  rcases Int.units_eq_one_or (Perm.sign e) with hpos | hneg
  · refine ⟨1, e * Equiv.addRight 1, ?_, ?_⟩
    · intro i
      rw [Perm.mul_apply, show Equiv.addRight (1 : ZMod (2 ^ n)) i = i + 1 from rfl, he]
    · rw [map_mul, hpos, one_mul, sign_addRight_one n hn]
  · refine ⟨0, e, ?_, hneg⟩
    intro i
    simpa only [add_zero] using he i

-- 3. Compressed First-Return Single-Cycle Theorem
lemma first_return_isCycle {α : Type*} [Fintype α] [DecidableEq α]
    (σ τ : Perm α) (T : Finset α) (_hTne : T.Nonempty)
    (hcard : 2 ≤ Fintype.card α)
    (hsupp : ∀ u, u ∉ T → τ u = u)
    (hhit : ∀ u, ∃ m : ℕ, 1 ≤ m ∧ σ^[m] u ∈ T)
    (hcycT : ∃ t0 ∈ T,
      let R := fun u => σ^[Nat.find (hhit u)] u
      let P := fun u => R (τ u)
      P^[T.card] t0 = t0 ∧ ∀ d : ℕ, 1 ≤ d → d < T.card → P^[d] t0 ≠ t0) :
    (σ * τ).IsCycle ∧ (σ * τ).support = Finset.univ := by
  classical
  let R : α → α := fun u => σ^[Nat.find (hhit u)] u
  let P : α → α := fun u => R (τ u)
  let ρ : Perm α := σ * τ
  obtain ⟨t0, ht0, hPret, hPmin⟩ := hcycT
  -- Helper: inverse iterates cancel
  have hcancel1 : ∀ q : ℕ, ∀ y : α, (σ⁻¹ : Perm α)^[q] (σ^[q] y) = y := by
    intro q
    induction q with
    | zero => intro y; rfl
    | succ q ih =>
      intro y
      rw [iterate_succ_apply, iterate_succ_apply', show (σ⁻¹ : Perm α) (σ (σ^[q] y)) = σ^[q] y from σ.symm_apply_apply _, ih]
  have hcancel2 : ∀ q : ℕ, ∀ y : α, σ^[q] ((σ⁻¹ : Perm α)^[q] y) = y := by
    intro q
    induction q with
    | zero => intro y; rfl
    | succ q ih =>
      intro y
      rw [iterate_succ_apply, iterate_succ_apply', show σ ((σ⁻¹ : Perm α) ((σ⁻¹ : Perm α)^[q] y)) = (σ⁻¹ : Perm α)^[q] y from σ.apply_symm_apply _, ih]
  -- Step A: Every jump P u is a positive iterate of ρ staying outside T strictly between
  have hjump : ∀ u : α, ∃ m : ℕ, 1 ≤ m ∧ ρ^[m] u = P u ∧
      (∀ j : ℕ, 1 ≤ j → j < m → ρ^[j] u ∉ T) := by
    intro u
    let m := Nat.find (hhit (τ u))
    have hm_spec := Nat.find_spec (hhit (τ u))
    have hm_pos : 1 ≤ m := hm_spec.1
    have hiter : ∀ j : ℕ, 1 ≤ j → j ≤ m → ρ^[j] u = σ^[j] (τ u) := by
      intro j hj1 hjm
      induction j with
      | zero => omega
      | succ j ih =>
        cases j with
        | zero => simp [ρ]
        | succ j' =>
          have hprev : ρ^[j' + 1] u = σ^[j' + 1] (τ u) := ih (by omega) (by omega)
          have hnotT : σ^[j' + 1] (τ u) ∉ T := by
            intro hmem
            have hle := Nat.find_min' (hhit (τ u)) ⟨by omega, hmem⟩
            omega
          rw [iterate_succ_apply' ρ (j' + 1) u, hprev,
              show ρ (σ^[j' + 1] (τ u)) = σ (τ (σ^[j' + 1] (τ u))) from rfl,
              hsupp _ hnotT, ← iterate_succ_apply' σ (j' + 1) (τ u)]
    refine ⟨m, hm_pos, hiter m hm_pos le_rfl, ?_⟩
    intro j hj1 hjm hmem
    rw [hiter j hj1 hjm.le] at hmem
    have hle := Nat.find_min' (hhit (τ u)) ⟨hj1, hmem⟩
    omega
  -- Step B: The iterates P^[d] t0 for d < T.card cover all of T
  have hPmemT : ∀ d : ℕ, P^[d] t0 ∈ T := by
    intro d
    induction d with
    | zero => simpa using ht0
    | succ d _ =>
      rw [iterate_succ_apply']
      exact (Nat.find_spec (hhit (τ (P^[d] t0)))).2
  have hPinj : Set.InjOn (fun d : Fin T.card => P^[d.val] t0) Set.univ := by
    intro i _ j _ hij
    by_contra hne
    have hlt : i.val < j.val ∨ j.val < i.val :=
      lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    have hcontra : ∀ a b : ℕ, a < b → b < T.card → P^[a] t0 = P^[b] t0 → False := by
      intro a b hab hb heq
      have hba : 1 ≤ b - a := by omega
      have hltc : b - a < T.card := by omega
      have := congrArg (P^[T.card - a]) heq
      rw [← iterate_add_apply, ← iterate_add_apply,
        show T.card - a + a = T.card by omega, hPret,
        show T.card - a + b = (b - a) + T.card by omega, iterate_add_apply, hPret] at this
      exact hPmin (b - a) hba hltc this.symm
    rcases hlt with h | h
    · exact hcontra i.val j.val h j.isLt hij
    · exact hcontra j.val i.val h i.isLt hij.symm
  have hPcover : ∀ u ∈ T, ∃ d : ℕ, d < T.card ∧ P^[d] t0 = u := by
    let φ : Fin T.card → T := fun d => ⟨P^[d.val] t0, hPmemT d.val⟩
    have hφinj : Injective φ := by
      intro i j hij
      exact hPinj (Set.mem_univ i) (Set.mem_univ j) (congrArg Subtype.val hij)
    have hφsurj := ((Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφinj, by simp⟩).surjective
    intro u hu
    obtain ⟨d, hd⟩ := hφsurj ⟨u, hu⟩
    exact ⟨d.val, d.isLt, congrArg Subtype.val hd⟩
  -- Step C: Every P^[d] t0 lies in the ρ-orbit of t0
  have hP_in_orb : ∀ d : ℕ, ∃ k : ℕ, ρ^[k] t0 = P^[d] t0 := by
    intro d
    induction d with
    | zero => exact ⟨0, rfl⟩
    | succ d ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨m, _, hm, _⟩ := hjump (P^[d] t0)
      refine ⟨m + k, ?_⟩
      rw [iterate_add_apply, hk, hm, iterate_succ_apply']
  -- Step D: Every x in α is reached from some u in T by ρ, hence lies in ρ-orbit of t0
  have hσ_back_hit : ∀ x : α, ∃ r : ℕ, 1 ≤ r ∧ (σ⁻¹ : Perm α)^[r] x ∈ T := by
    intro x
    have hfin : ∃ p : ℕ, 1 ≤ p ∧ σ^[p] x = x := by
      refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
      change (σ ^ orderOf σ) x = x
      rw [pow_orderOf_eq_one]; rfl
    obtain ⟨p, hp, hpx⟩ := hfin
    obtain ⟨m, hm1, hmT⟩ := hhit x
    let r := (m + 1) * p - m
    have hmul : m + 1 ≤ (m + 1) * p := Nat.le_mul_of_pos_right (m + 1) (by omega)
    have hr1 : 1 ≤ r := by omega
    refine ⟨r, hr1, ?_⟩
    have hadd : r + m = (m + 1) * p := by omega
    have hpow : σ^[r + m] x = x := by
      rw [hadd]
      have : ∀ t : ℕ, σ^[t * p] x = x := by
        intro t
        induction t with
        | zero => simp
        | succ t iht => rw [Nat.succ_mul, iterate_add_apply, hpx, iht]
      exact this (m + 1)
    have hrm : σ^[r] (σ^[m] x) = x := by rw [← iterate_add_apply, hpow]
    rw [← hrm, hcancel1 r]
    exact hmT
  have hρ_onto : ∀ x : α, ∃ k : ℕ, ρ^[k] t0 = x := by
    intro x
    let r := Nat.find (hσ_back_hit x)
    have hr_spec := Nat.find_spec (hσ_back_hit x)
    let v := (σ⁻¹ : Perm α)^[r] x
    have hvT : v ∈ T := hr_spec.2
    have hτinvT : ∀ y ∈ T, (τ⁻¹ : Perm α) y ∈ T := by
      intro y hy
      by_contra hnot
      have hfix : τ ((τ⁻¹ : Perm α) y) = (τ⁻¹ : Perm α) y := hsupp _ hnot
      rw [Perm.inv_def, Equiv.apply_symm_apply] at hfix
      exact hnot (hfix ▸ hy)
    let u := (τ⁻¹ : Perm α) v
    have huT : u ∈ T := hτinvT v hvT
    have hstep : ∀ j : ℕ, 1 ≤ j → j ≤ r → ρ^[j] u = σ^[j] v := by
      intro j hj1 hjr
      induction j with
      | zero => omega
      | succ j ih =>
        cases j with
        | zero =>
          simp [ρ, u, Equiv.apply_symm_apply]
        | succ j' =>
          have hprev := ih (by omega) (by omega)
          have hnotT : σ^[j' + 1] v ∉ T := by
            intro hmem
            have heq : σ^[j' + 1] v = (σ⁻¹ : Perm α)^[r - (j' + 1)] x := by
              have hadd : (j' + 1) + (r - (j' + 1)) = r := by omega
              change σ^[j' + 1] ((σ⁻¹ : Perm α)^[r] x) = (σ⁻¹ : Perm α)^[r - (j' + 1)] x
              have hr_split : (σ⁻¹ : Perm α)^[r] x =
                  (σ⁻¹ : Perm α)^[j' + 1] ((σ⁻¹ : Perm α)^[r - (j' + 1)] x) := by
                rw [← iterate_add_apply, hadd]
              rw [hr_split]
              exact hcancel2 (j' + 1) _
            rw [heq] at hmem
            have hle := Nat.find_min' (hσ_back_hit x) ⟨by omega, hmem⟩
            omega
          rw [iterate_succ_apply' ρ (j' + 1) u, hprev,
              show ρ (σ^[j' + 1] v) = σ (τ (σ^[j' + 1] v)) from rfl,
              hsupp _ hnotT, ← iterate_succ_apply' σ (j' + 1) v]
    have hσrv : σ^[r] v = x := hcancel2 r x
    have hρru : ρ^[r] u = x := (hstep r hr_spec.1 le_rfl).trans hσrv
    obtain ⟨d, _, hd⟩ := hPcover u huT
    obtain ⟨k, hk⟩ := hP_in_orb d
    refine ⟨r + k, ?_⟩
    rw [iterate_add_apply, hk, hd, hρru]
  -- Step E: Surjective orbit from t0 on finite α of card >= 2 implies IsCycle ∧ support = univ
  have hmove : ∀ y : α, ρ y ≠ y := by
    intro y hy
    obtain ⟨k, hk⟩ := hρ_onto y
    have hfix : ∀ m : ℕ, ρ^[m] y = y := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm => rw [iterate_succ_apply', ihm, hy]
    have : ∃ z : α, z ≠ y := by
      have hlt : 1 < Fintype.card α := by omega
      obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hlt
      by_cases hya : a = y
      · exact ⟨b, by rw [← hya]; exact hab.symm⟩
      · exact ⟨a, hya⟩
    obtain ⟨z, hzy⟩ := this
    obtain ⟨kz, hkz⟩ := hρ_onto z
    have hfin : ∃ p : ℕ, 1 ≤ p ∧ ρ^[p] t0 = t0 := by
      refine ⟨orderOf ρ, orderOf_pos ρ, ?_⟩
      change (ρ ^ orderOf ρ) t0 = t0
      rw [pow_orderOf_eq_one]; rfl
    obtain ⟨p, hp, hpt0⟩ := hfin
    have hmul : k + 1 ≤ (k + 1) * p := Nat.le_mul_of_pos_right (k + 1) (by omega)
    let r := (k + 1) * p - k
    have hpow : ρ^[r + k] t0 = t0 := by
      rw [show r + k = (k + 1) * p by omega]
      have : ∀ t : ℕ, ρ^[t * p] t0 = t0 := by
        intro t
        induction t with
        | zero => simp
        | succ t iht => rw [Nat.succ_mul, iterate_add_apply, hpt0, iht]
      exact this (k + 1)
    have hyt0 : y = t0 := by
      calc y = ρ^[r] y := (hfix r).symm
        _ = ρ^[r] (ρ^[k] t0) := by rw [hk]
        _ = ρ^[r + k] t0 := by rw [← iterate_add_apply]
        _ = t0 := hpow
    apply hzy
    rw [← hkz, ← hyt0, hfix kz]
  refine ⟨⟨t0, hmove t0, ?_⟩, Finset.eq_univ_of_forall (fun y => Perm.mem_support.mpr (hmove y))⟩
  intro y _
  obtain ⟨k, hk⟩ := hρ_onto y
  exact ⟨(k : ℤ), by rw [zpow_natCast, Perm.coe_pow]; exact hk⟩

-- 4. Single Disjoint Bit-Flip Switch Lemma
lemma single_switch_eq (n : ℕ) (_hn : 1 ≤ n) (x : ZMod (2 ^ n) → Bool) (a b : ZMod (2 ^ n))
    (hdiff : x a ≠ x b)
    (hdisj : ∀ j1 j2 : ℕ, j1 < n → j2 < n → a + (j1 : ZMod (2 ^ n)) ≠ b + (j2 : ZMod (2 ^ n)))
    (hctx : ∀ j : ℕ, 1 ≤ j → j < n →
      x (a - j) = x (b - j) ∧ x (a + j) = x (b + j)) :
    let x' : ZMod (2 ^ n) → Bool := fun i => if i = a ∨ i = b then !x i else x i
    let sw : Perm (ZMod (2 ^ n)) :=
      (List.range n).foldl (fun p (j : ℕ) => p * Equiv.swap (a + (j : ZMod (2 ^ n))) (b + (j : ZMod (2 ^ n)))) 1
    ∀ i : ZMod (2 ^ n),
      (∑ j ∈ Finset.range n, (2 : ZMod (2 ^ n)) ^ j * (if x' (i - j) then 1 else 0)) =
      (∑ j ∈ Finset.range n, (2 : ZMod (2 ^ n)) ^ j * (if x (sw i - j) then 1 else 0)) := by
  classical
  intro x' sw
  have hnlt : n < 2 ^ n := Nat.lt_two_pow_self
  have hcast_inj : ∀ j1 j2 : ℕ, j1 < n → j2 < n →
      (j1 : ZMod (2 ^ n)) = (j2 : ZMod (2 ^ n)) → j1 = j2 := by
    intro j1 j2 h1 h2 heq
    have := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt (lt_trans h1 hnlt),
         ZMod.val_natCast_of_lt (lt_trans h2 hnlt)] at this
  have hnot_aa : ∀ j m : ℕ, j < n → m < n → j ≠ m →
      a + (j : ZMod (2 ^ n)) - (m : ZMod (2 ^ n)) ≠ a := by
    intro j m hj hm hjm heq
    exact hjm (hcast_inj j m hj hm (by linear_combination heq))
  have hnot_bb : ∀ j m : ℕ, j < n → m < n → j ≠ m →
      b + (j : ZMod (2 ^ n)) - (m : ZMod (2 ^ n)) ≠ b := by
    intro j m hj hm hjm heq
    exact hjm (hcast_inj j m hj hm (by linear_combination heq))
  have hsw_spec : ∀ m : ℕ, m ≤ n →
      let p := (List.range m).foldl (fun p (j : ℕ) => p * Equiv.swap (a + (j : ZMod (2 ^ n))) (b + (j : ZMod (2 ^ n)))) (1 : Perm (ZMod (2 ^ n)))
      (∀ j : ℕ, j < m → p (a + j) = b + j ∧ p (b + j) = a + j) ∧
      (∀ i : ZMod (2 ^ n), (∀ j : ℕ, j < m → i ≠ a + j ∧ i ≠ b + j) → p i = i) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have ⟨h1, h2⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨?_, ?_⟩
      · intro j hj
        by_cases hlt : j < m
        · have hnea1 : a + (j : ZMod (2 ^ n)) ≠ a + (m : ZMod (2 ^ n)) := by
            intro heq; have := hcast_inj j m (by omega) (by omega) (by linear_combination heq); omega
          have hneb1 : a + (j : ZMod (2 ^ n)) ≠ b + (m : ZMod (2 ^ n)) :=
            hdisj j m (by omega) (by omega)
          have hnea2 : b + (j : ZMod (2 ^ n)) ≠ a + (m : ZMod (2 ^ n)) :=
            (hdisj m j (by omega) (by omega)).symm
          have hneb2 : b + (j : ZMod (2 ^ n)) ≠ b + (m : ZMod (2 ^ n)) := by
            intro heq; have := hcast_inj j m (by omega) (by omega) (by linear_combination heq); omega
          rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnea1 hneb1,
              Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnea2 hneb2]
          exact h1 j hlt
        · have hj_eq : j = m := by omega
          subst hj_eq
          rw [Perm.mul_apply, Equiv.swap_apply_left,
              Perm.mul_apply, Equiv.swap_apply_right]
          refine ⟨h2 _ ?_, h2 _ ?_⟩
          · intro j' hj'; exact ⟨(hdisj j' j (by omega) (by omega)).symm, by
              intro heq; have := hcast_inj j j' (by omega) (by omega) (by linear_combination heq); omega⟩
          · intro j' hj'; exact ⟨by
              intro heq; have := hcast_inj j j' (by omega) (by omega) (by linear_combination heq); omega,
              hdisj j j' (by omega) (by omega)⟩
      · intro i hi
        rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hi m (by omega)).1 (hi m (by omega)).2]
        exact h2 i (fun j hj => hi j (by omega))
  have ⟨hsw_ab, hsw_fix⟩ := hsw_spec n le_rfl
  intro i
  by_cases ha : ∃ j : ℕ, j < n ∧ i = a + j
  · obtain ⟨j, hj, rfl⟩ := ha
    rw [(hsw_ab j hj).1]
    apply Finset.sum_congr rfl
    intro m hm
    have hmlt : m < n := Finset.mem_range.mp hm
    congr 1
    have hbx : x' (a + (j : ZMod (2 ^ n)) - (m : ZMod (2 ^ n))) =
        x (b + (j : ZMod (2 ^ n)) - (m : ZMod (2 ^ n))) := by
      by_cases hjm : j = m
      · subst hjm
        simp only [x', add_sub_cancel_right, true_or, ↓reduceIte]
        cases hxa : x a <;> cases hxb : x b <;> simp_all
      · have hna : a + (j : ZMod (2 ^ n)) - (m : ZMod (2 ^ n)) ≠ a := hnot_aa j m hj hmlt hjm
        have hnb : a + (j : ZMod (2 ^ n)) - (m : ZMod (2 ^ n)) ≠ b := by
          intro heq; exact hdisj j m hj hmlt (by linear_combination heq)
        simp only [x', hna, hnb, or_self, ↓reduceIte]
        rcases lt_or_gt_of_ne hjm with hlt | hgt
        · have hc := (hctx (m - j) (by omega) (by omega)).1
          have heq1 : a + (j : ZMod (2 ^ n)) - (m : ZMod (2 ^ n)) = a - ((m - j : ℕ) : ZMod (2 ^ n)) := by
            rw [Nat.cast_sub (le_of_lt hlt)]; ring
          have heq2 : b + (j : ZMod (2 ^ n)) - (m : ZMod (2 ^ n)) = b - ((m - j : ℕ) : ZMod (2 ^ n)) := by
            rw [Nat.cast_sub (le_of_lt hlt)]; ring
          rw [heq1, heq2]; exact hc
        · have hc := (hctx (j - m) (by omega) (by omega)).2
          have heq1 : a + (j : ZMod (2 ^ n)) - (m : ZMod (2 ^ n)) = a + ((j - m : ℕ) : ZMod (2 ^ n)) := by
            rw [Nat.cast_sub (le_of_lt hgt)]; ring
          have heq2 : b + (j : ZMod (2 ^ n)) - (m : ZMod (2 ^ n)) = b + ((j - m : ℕ) : ZMod (2 ^ n)) := by
            rw [Nat.cast_sub (le_of_lt hgt)]; ring
          rw [heq1, heq2]; exact hc
    simp [hbx]
  · by_cases hb : ∃ j : ℕ, j < n ∧ i = b + j
    · obtain ⟨j, hj, rfl⟩ := hb
      rw [(hsw_ab j hj).2]
      apply Finset.sum_congr rfl
      intro m hm
      have hmlt : m < n := Finset.mem_range.mp hm
      congr 1
      have hbx : x' (b + (j : ZMod (2 ^ n)) - (m : ZMod (2 ^ n))) =
          x (a + (j : ZMod (2 ^ n)) - (m : ZMod (2 ^ n))) := by
        by_cases hjm : j = m
        · subst hjm
          simp only [x', add_sub_cancel_right, or_true, ↓reduceIte]
          cases hxa : x a <;> cases hxb : x b <;> simp_all
        · have hnb : b + (j : ZMod (2 ^ n)) - (m : ZMod (2 ^ n)) ≠ b := hnot_bb j m hj hmlt hjm
          have hna : b + (j : ZMod (2 ^ n)) - (m : ZMod (2 ^ n)) ≠ a := by
            intro heq; exact hdisj m j hmlt hj (by linear_combination -heq)
          simp only [x', hna, hnb, or_self, ↓reduceIte]
          rcases lt_or_gt_of_ne hjm with hlt | hgt
          · have hc := (hctx (m - j) (by omega) (by omega)).1
            have heq1 : b + (j : ZMod (2 ^ n)) - (m : ZMod (2 ^ n)) = b - ((m - j : ℕ) : ZMod (2 ^ n)) := by
              rw [Nat.cast_sub (le_of_lt hlt)]; ring
            have heq2 : a + (j : ZMod (2 ^ n)) - (m : ZMod (2 ^ n)) = a - ((m - j : ℕ) : ZMod (2 ^ n)) := by
              rw [Nat.cast_sub (le_of_lt hlt)]; ring
            rw [heq1, heq2]; exact hc.symm
          · have hc := (hctx (j - m) (by omega) (by omega)).2
            have heq1 : b + (j : ZMod (2 ^ n)) - (m : ZMod (2 ^ n)) = b + ((j - m : ℕ) : ZMod (2 ^ n)) := by
              rw [Nat.cast_sub (le_of_lt hgt)]; ring
            have heq2 : a + (j : ZMod (2 ^ n)) - (m : ZMod (2 ^ n)) = a + ((j - m : ℕ) : ZMod (2 ^ n)) := by
              rw [Nat.cast_sub (le_of_lt hgt)]; ring
            rw [heq1, heq2]; exact hc.symm
      simp [hbx]
    · push Not at ha hb
      rw [hsw_fix i (fun j hj => ⟨ha j hj, hb j hj⟩)]
      apply Finset.sum_congr rfl
      intro m hm
      have hmlt : m < n := Finset.mem_range.mp hm
      have hna : i - (m : ZMod (2 ^ n)) ≠ a := fun heq => ha m hmlt (by linear_combination heq)
      have hnb : i - (m : ZMod (2 ^ n)) ≠ b := fun heq => hb m hmlt (by linear_combination heq)
      simp [x', hna, hnb]

-- 5. Multi-switch composition theorem (pairwise interval-disjoint list S)
lemma multi_switch_eq (n : ℕ) (hn : 1 ≤ n) (x : ZMod (2 ^ n) → Bool)
    (S : List (ZMod (2 ^ n) × ZMod (2 ^ n)))
    (hvalid : ∀ q ∈ S,
      x q.1 ≠ x q.2 ∧
      (∀ j : ℕ, 1 ≤ j → j < n → x (q.1 - j) = x (q.2 - j) ∧ x (q.1 + j) = x (q.2 + j)) ∧
      (∀ j1 j2 : ℕ, j1 < n → j2 < n → q.1 + (j1 : ZMod (2 ^ n)) ≠ q.2 + (j2 : ZMod (2 ^ n))))
    (hpair : S.Pairwise (fun q r =>
      ∀ j1 j2 : ℕ, j1 < n → j2 < n →
        q.1 + (j1 : ZMod (2 ^ n)) ≠ r.1 + (j2 : ZMod (2 ^ n)) ∧
        q.1 + (j1 : ZMod (2 ^ n)) ≠ r.2 + (j2 : ZMod (2 ^ n)) ∧
        q.2 + (j1 : ZMod (2 ^ n)) ≠ r.1 + (j2 : ZMod (2 ^ n)) ∧
        q.2 + (j1 : ZMod (2 ^ n)) ≠ r.2 + (j2 : ZMod (2 ^ n)))) :
    let xS : ZMod (2 ^ n) → Bool :=
      S.foldl (fun y q i => if i = q.1 ∨ i = q.2 then !y i else y i) x
    let τ : Perm (ZMod (2 ^ n)) :=
      S.foldl (fun p q =>
        p * (List.range n).foldl
          (fun p' (j : ℕ) => p' * Equiv.swap (q.1 + (j : ZMod (2 ^ n))) (q.2 + (j : ZMod (2 ^ n)))) 1) 1
    (∀ i : ZMod (2 ^ n),
      (∑ j ∈ Finset.range n, (2 : ZMod (2 ^ n)) ^ j * (if xS (i - j) then 1 else 0)) =
      (∑ j ∈ Finset.range n, (2 : ZMod (2 ^ n)) ^ j * (if x (τ i - j) then 1 else 0))) ∧
    (∀ u : ZMod (2 ^ n),
      (∀ q ∈ S, ∀ j : ℕ, j < n → u ≠ q.1 + j ∧ u ≠ q.2 + j) → τ u = u) := by
  classical
  induction S using List.reverseRecOn with
  | nil =>
    exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | append_singleton S' q ih =>
    have hvalid' : ∀ r ∈ S', _ := fun r hr => hvalid r (List.mem_append_left _ hr)
    have hq_valid := hvalid q (List.mem_append_right _ (by simp))
    have hpair_split := List.pairwise_append.mp hpair
    have hpair' := hpair_split.1
    have hcross : ∀ r ∈ S',
        ∀ j1 j2 : ℕ, j1 < n → j2 < n →
          r.1 + (j1 : ZMod (2 ^ n)) ≠ q.1 + (j2 : ZMod (2 ^ n)) ∧
          r.1 + (j1 : ZMod (2 ^ n)) ≠ q.2 + (j2 : ZMod (2 ^ n)) ∧
          r.2 + (j1 : ZMod (2 ^ n)) ≠ q.1 + (j2 : ZMod (2 ^ n)) ∧
          r.2 + (j1 : ZMod (2 ^ n)) ≠ q.2 + (j2 : ZMod (2 ^ n)) :=
      fun r hr => hpair_split.2.2 r hr q (by simp)
    have ⟨ih_eq, ih_fix⟩ := ih hvalid' hpair'
    let x' : ZMod (2 ^ n) → Bool :=
      S'.foldl (fun y r i => if i = r.1 ∨ i = r.2 then !y i else y i) x
    let τ' : Perm (ZMod (2 ^ n)) :=
      S'.foldl (fun p r =>
        p * (List.range n).foldl
          (fun p' (j : ℕ) => p' * Equiv.swap (r.1 + (j : ZMod (2 ^ n))) (r.2 + (j : ZMod (2 ^ n)))) 1) 1
    -- Flipping S' does not touch q.1, q.2, or their +-(n-1) neighborhoods!
    have hfold_unch : ∀ (L : List (ZMod (2 ^ n) × ZMod (2 ^ n))) (p : ZMod (2 ^ n)),
        (∀ r ∈ L, p ≠ r.1 ∧ p ≠ r.2) →
        L.foldl (fun y r i => if i = r.1 ∨ i = r.2 then !y i else y i) x p = x p := by
      intro L p hL
      induction L using List.reverseRecOn with
      | nil => rfl
      | append_singleton L' r ihL =>
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hr := hL r (List.mem_append_right _ (by simp))
        rw [if_neg (by tauto)]
        exact ihL (fun s hs => hL s (List.mem_append_left _ hs))
    have hnb : ∀ (p : ZMod (2 ^ n)) (hp : p = q.1 ∨ p = q.2),
        (∀ r ∈ S', p ≠ r.1 ∧ p ≠ r.2) ∧
        (∀ j : ℕ, 1 ≤ j → j < n → ∀ r ∈ S', p - j ≠ r.1 ∧ p - j ≠ r.2 ∧ p + j ≠ r.1 ∧ p + j ≠ r.2) := by
      intro p hp
      refine ⟨?_, ?_⟩
      · intro r hr
        have hc := hcross r hr 0 0 (by omega) (by omega)
        simp only [Nat.cast_zero, add_zero] at hc
        rcases hp with rfl | rfl
        · exact ⟨hc.1.symm, hc.2.2.1.symm⟩
        · exact ⟨hc.2.1.symm, hc.2.2.2.symm⟩
      · intro j hj1 hjn r hr
        have hcL := hcross r hr j 0 hjn (by omega)
        have hcR := hcross r hr 0 j (by omega) hjn
        simp only [Nat.cast_zero, add_zero] at hcL hcR
        rcases hp with rfl | rfl
        · exact ⟨fun h => hcL.1 (by linear_combination -h),
                 fun h => hcL.2.2.1 (by linear_combination -h),
                 fun h => hcR.1 (by linear_combination -h),
                 fun h => hcR.2.2.1 (by linear_combination -h)⟩
        · exact ⟨fun h => hcL.2.1 (by linear_combination -h),
                 fun h => hcL.2.2.2 (by linear_combination -h),
                 fun h => hcR.2.1 (by linear_combination -h),
                 fun h => hcR.2.2.2 (by linear_combination -h)⟩
    have hx'q1 : x' q.1 = x q.1 := hfold_unch S' q.1 (hnb q.1 (Or.inl rfl)).1
    have hx'q2 : x' q.2 = x q.2 := hfold_unch S' q.2 (hnb q.2 (Or.inr rfl)).1
    have hdiff' : x' q.1 ≠ x' q.2 := by rw [hx'q1, hx'q2]; exact hq_valid.1
    have hctx' : ∀ j : ℕ, 1 ≤ j → j < n →
        x' (q.1 - j) = x' (q.2 - j) ∧ x' (q.1 + j) = x' (q.2 + j) := by
      intro j hj1 hjn
      have h1 := (hnb q.1 (Or.inl rfl)).2 j hj1 hjn
      have h2 := (hnb q.2 (Or.inr rfl)).2 j hj1 hjn
      dsimp only [x']
      rw [hfold_unch S' (q.1 - j) (fun r hr => ⟨(h1 r hr).1, (h1 r hr).2.1⟩),
          hfold_unch S' (q.2 - j) (fun r hr => ⟨(h2 r hr).1, (h2 r hr).2.1⟩),
          hfold_unch S' (q.1 + j) (fun r hr => ⟨(h1 r hr).2.2.1, (h1 r hr).2.2.2⟩),
          hfold_unch S' (q.2 + j) (fun r hr => ⟨(h2 r hr).2.2.1, (h2 r hr).2.2.2⟩)]
      exact hq_valid.2.1 j hj1 hjn
    have hstep := single_switch_eq n hn x' q.1 q.2 hdiff' hq_valid.2.2 hctx'
    let swq : Perm (ZMod (2 ^ n)) :=
      (List.range n).foldl (fun p' (j : ℕ) => p' * Equiv.swap (q.1 + (j : ZMod (2 ^ n))) (q.2 + (j : ZMod (2 ^ n)))) 1
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨?_, ?_⟩
    · intro i
      exact (hstep i).trans (ih_eq (swq i))
    · intro u hu
      have hswq_fix : ∀ m : ℕ, m ≤ n →
          ((List.range m).foldl (fun p' (j : ℕ) => p' * Equiv.swap (q.1 + (j : ZMod (2 ^ n))) (q.2 + (j : ZMod (2 ^ n)))) (1 : Perm (ZMod (2 ^ n)))) u = u := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ihm =>
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hqu := hu q (List.mem_append_right _ (by simp)) m (by omega)
          rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hqu.1 hqu.2, ihm (by omega)]
      rw [Perm.mul_apply, hswq_fix n le_rfl]
      exact ih_fix u (fun r hr => hu r (List.mem_append_left _ hr))

-- Bridge from a compressed first-return multi-switch witness to positivity of A395616.
lemma switch_certified (n : ℕ) (hn : 1 ≤ n)
    (x : ZMod (2 ^ n) → Bool)
    (e : Perm (ZMod (2 ^ n)))
    (S : List (ZMod (2 ^ n) × ZMod (2 ^ n)))
    (T : Finset (ZMod (2 ^ n)))
    (R : ZMod (2 ^ n) → ZMod (2 ^ n))
    (he : ∀ i, e i = ∑ j ∈ Finset.range n, (2 : ZMod (2 ^ n)) ^ j * (if x (i - (j : ZMod (2 ^ n))) then 1 else 0))
    (hvalid : ∀ q ∈ S,
      x q.1 ≠ x q.2 ∧
      (∀ j : ℕ, 1 ≤ j → j < n → x (q.1 - j) = x (q.2 - j) ∧ x (q.1 + j) = x (q.2 + j)) ∧
      (∀ j1 j2 : ℕ, j1 < n → j2 < n → q.1 + (j1 : ZMod (2 ^ n)) ≠ q.2 + (j2 : ZMod (2 ^ n))))
    (hpair : S.Pairwise (fun q r =>
      ∀ j1 j2 : ℕ, j1 < n → j2 < n →
        q.1 + (j1 : ZMod (2 ^ n)) ≠ r.1 + (j2 : ZMod (2 ^ n)) ∧
        q.1 + (j1 : ZMod (2 ^ n)) ≠ r.2 + (j2 : ZMod (2 ^ n)) ∧
        q.2 + (j1 : ZMod (2 ^ n)) ≠ r.1 + (j2 : ZMod (2 ^ n)) ∧
        q.2 + (j1 : ZMod (2 ^ n)) ≠ r.2 + (j2 : ZMod (2 ^ n))))
    (hTne : T.Nonempty)
    (hTcov : ∀ q ∈ S, ∀ j : ℕ, j < n → q.1 + (j : ZMod (2 ^ n)) ∈ T ∧ q.2 + (j : ZMod (2 ^ n)) ∈ T)
    (hR : ∀ u, ∃ m : ℕ, 1 ≤ m ∧ e^[m] u = R u ∧ R u ∈ T ∧ ∀ j : ℕ, 1 ≤ j → j < m → e^[j] u ∉ T)
    (hcyc : ∃ t0 ∈ T,
      let τ : Perm (ZMod (2 ^ n)) :=
        S.foldl (fun p q =>
          p * (List.range n).foldl
            (fun p' (j : ℕ) => p' * Equiv.swap (q.1 + (j : ZMod (2 ^ n))) (q.2 + (j : ZMod (2 ^ n)))) 1) 1
      let P : ZMod (2 ^ n) → ZMod (2 ^ n) := fun u => R (τ u)
      P^[T.card] t0 = t0 ∧ ∀ d : ℕ, 1 ≤ d → d < T.card → P^[d] t0 ≠ t0) :
    0 < a n := by
  classical
  let xS : ZMod (2 ^ n) → Bool :=
    S.foldl (fun y q i => if i = q.1 ∨ i = q.2 then !y i else y i) x
  let τ : Perm (ZMod (2 ^ n)) :=
    S.foldl (fun p q =>
      p * (List.range n).foldl
        (fun p' (j : ℕ) => p' * Equiv.swap (q.1 + (j : ZMod (2 ^ n))) (q.2 + (j : ZMod (2 ^ n)))) 1) 1
  have ⟨hms_eq, hms_fix⟩ := multi_switch_eq n hn x S hvalid hpair
  have hsupp : ∀ u : ZMod (2 ^ n), u ∉ T → τ u = u := by
    intro u hu
    apply hms_fix u
    intro q hq j hj
    have hc := hTcov q hq j hj
    exact ⟨fun heq => hu (heq ▸ hc.1), fun heq => hu (heq ▸ hc.2)⟩
  have hhit : ∀ u : ZMod (2 ^ n), ∃ m : ℕ, 1 ≤ m ∧ e^[m] u ∈ T :=
    fun u => let ⟨m, hm1, heq, hmem, _⟩ := hR u; ⟨m, hm1, heq.symm ▸ hmem⟩
  have hR_eq : ∀ u : ZMod (2 ^ n), R u = e^[Nat.find (hhit u)] u := by
    intro u
    obtain ⟨m, hm1, heq, hmem, hmin⟩ := hR u
    have hfm := Nat.find_spec (hhit u)
    have hle : Nat.find (hhit u) ≤ m := Nat.find_min' (hhit u) ⟨hm1, heq.symm ▸ hmem⟩
    have hge : m ≤ Nat.find (hhit u) := by
      by_contra hlt
      exact hmin (Nat.find (hhit u)) hfm.1 (lt_of_not_ge hlt) hfm.2
    rw [← heq, le_antisymm hge hle]
  have hcard : 2 ≤ Fintype.card (ZMod (2 ^ n)) := by
    rw [ZMod.card]
    calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hcycT : ∃ t0 ∈ T,
      let R' := fun u => e^[Nat.find (hhit u)] u
      let P' := fun u => R' (τ u)
      P'^[T.card] t0 = t0 ∧ ∀ d : ℕ, 1 ≤ d → d < T.card → P'^[d] t0 ≠ t0 := by
    obtain ⟨t0, ht0, hret, hmin⟩ := hcyc
    have hfun : (fun u => e^[Nat.find (hhit (τ u))] (τ u)) = (fun u => R (τ u)) := by
      funext u
      exact (hR_eq (τ u)).symm
    refine ⟨t0, ht0, ?_, ?_⟩
    · dsimp only
      rw [hfun]
      exact hret
    · intro d hd1 hdlt
      dsimp only
      rw [hfun]
      exact hmin d hd1 hdlt
  have ⟨hiscyc, hsuppeq⟩ := first_return_isCycle e τ T hTne hcard hsupp hhit hcycT
  let bS : ZMod (2 ^ n) → ZMod (2 ^ n) := fun i => if xS i then 1 else 0
  have hval : ∀ i : ZMod (2 ^ n),
      (e * τ) i = ∑ j ∈ Finset.range n, (2 : ZMod (2 ^ n)) ^ j * bS (i - (j : ZMod (2 ^ n))) := by
    intro i
    rw [Perm.mul_apply, he (τ i)]
    exact (hms_eq i).symm
  unfold a
  apply Nat.card_pos_iff.mpr
  refine ⟨⟨⟨e * τ, hiscyc, hsuppeq, ?_⟩⟩, inferInstance⟩
  intro i
  rw [hval (i + 1), hval i, window_shift n bS i]
  cases hbx : xS (i + 1) <;> simp [bS, hbx]

def H1 : Prop :=
  ∀ n : ℕ, 14 ≤ n → Odd n →
    ∃ (x : ZMod (2 ^ n) → Bool)
      (e : Equiv.Perm (ZMod (2 ^ n)))
      (S : List (ZMod (2 ^ n) × ZMod (2 ^ n)))
      (T : Finset (ZMod (2 ^ n)))
      (R : ZMod (2 ^ n) → ZMod (2 ^ n)),
      (∀ i, e i = ∑ j ∈ Finset.range n, (2 : ZMod (2 ^ n)) ^ j * (if x (i - (j : ZMod (2 ^ n))) then 1 else 0)) ∧
      (∀ q ∈ S,
        x q.1 ≠ x q.2 ∧
        (∀ j : ℕ, 1 ≤ j → j < n → x (q.1 - j) = x (q.2 - j) ∧ x (q.1 + j) = x (q.2 + j)) ∧
        (∀ j1 j2 : ℕ, j1 < n → j2 < n → q.1 + (j1 : ZMod (2 ^ n)) ≠ q.2 + (j2 : ZMod (2 ^ n)))) ∧
      S.Pairwise (fun q r =>
        ∀ j1 j2 : ℕ, j1 < n → j2 < n →
          q.1 + (j1 : ZMod (2 ^ n)) ≠ r.1 + (j2 : ZMod (2 ^ n)) ∧
          q.1 + (j1 : ZMod (2 ^ n)) ≠ r.2 + (j2 : ZMod (2 ^ n)) ∧
          q.2 + (j1 : ZMod (2 ^ n)) ≠ r.1 + (j2 : ZMod (2 ^ n)) ∧
          q.2 + (j1 : ZMod (2 ^ n)) ≠ r.2 + (j2 : ZMod (2 ^ n))) ∧
      T.Nonempty ∧
      (∀ q ∈ S, ∀ j : ℕ, j < n → q.1 + (j : ZMod (2 ^ n)) ∈ T ∧ q.2 + (j : ZMod (2 ^ n)) ∈ T) ∧
      (∀ u, ∃ m : ℕ, 1 ≤ m ∧ e^[m] u = R u ∧ R u ∈ T ∧ ∀ j : ℕ, 1 ≤ j → j < m → e^[j] u ∉ T) ∧
      ∃ t0 ∈ T,
        let τ : Equiv.Perm (ZMod (2 ^ n)) :=
          S.foldl (fun p q =>
            p * (List.range n).foldl
              (fun p' (j : ℕ) => p' * Equiv.swap (q.1 + (j : ZMod (2 ^ n))) (q.2 + (j : ZMod (2 ^ n)))) 1) 1
        let P : ZMod (2 ^ n) → ZMod (2 ^ n) := fun u => R (τ u)
        P^[T.card] t0 = t0 ∧ ∀ d : ℕ, 1 ≤ d → d < T.card → P^[d] t0 ≠ t0

def H2 : Prop :=
  ∀ n : ℕ, 14 ≤ n → Even n →
    ∃ (x : ZMod (2 ^ n) → Bool)
      (e : Equiv.Perm (ZMod (2 ^ n)))
      (S : List (ZMod (2 ^ n) × ZMod (2 ^ n)))
      (T : Finset (ZMod (2 ^ n)))
      (R : ZMod (2 ^ n) → ZMod (2 ^ n)),
      (∀ i, e i = ∑ j ∈ Finset.range n, (2 : ZMod (2 ^ n)) ^ j * (if x (i - (j : ZMod (2 ^ n))) then 1 else 0)) ∧
      (∀ q ∈ S,
        x q.1 ≠ x q.2 ∧
        (∀ j : ℕ, 1 ≤ j → j < n → x (q.1 - j) = x (q.2 - j) ∧ x (q.1 + j) = x (q.2 + j)) ∧
        (∀ j1 j2 : ℕ, j1 < n → j2 < n → q.1 + (j1 : ZMod (2 ^ n)) ≠ q.2 + (j2 : ZMod (2 ^ n)))) ∧
      S.Pairwise (fun q r =>
        ∀ j1 j2 : ℕ, j1 < n → j2 < n →
          q.1 + (j1 : ZMod (2 ^ n)) ≠ r.1 + (j2 : ZMod (2 ^ n)) ∧
          q.1 + (j1 : ZMod (2 ^ n)) ≠ r.2 + (j2 : ZMod (2 ^ n)) ∧
          q.2 + (j1 : ZMod (2 ^ n)) ≠ r.1 + (j2 : ZMod (2 ^ n)) ∧
          q.2 + (j1 : ZMod (2 ^ n)) ≠ r.2 + (j2 : ZMod (2 ^ n))) ∧
      T.Nonempty ∧
      (∀ q ∈ S, ∀ j : ℕ, j < n → q.1 + (j : ZMod (2 ^ n)) ∈ T ∧ q.2 + (j : ZMod (2 ^ n)) ∈ T) ∧
      (∀ u, ∃ m : ℕ, 1 ≤ m ∧ e^[m] u = R u ∧ R u ∈ T ∧ ∀ j : ℕ, 1 ≤ j → j < m → e^[j] u ∉ T) ∧
      ∃ t0 ∈ T,
        let τ : Equiv.Perm (ZMod (2 ^ n)) :=
          S.foldl (fun p q =>
            p * (List.range n).foldl
              (fun p' (j : ℕ) => p' * Equiv.swap (q.1 + (j : ZMod (2 ^ n))) (q.2 + (j : ZMod (2 ^ n)))) 1) 1
        let P : ZMod (2 ^ n) → ZMod (2 ^ n) := fun u => R (τ u)
        P^[T.card] t0 = t0 ∧ ∀ d : ℕ, 1 ≤ d → d < T.card → P^[d] t0 ≠ t0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395616_c2.main := by
  intro h₁ h₂ n hn
  by_cases h14 : 14 ≤ n
  · rcases Nat.even_or_odd n with he | ho
    · obtain ⟨x, e, S, T, R, hew, hval, hpair, hTne, hTcov, hR, hcyc⟩ := h₂ n h14 he
      exact switch_certified n hn x e S T R hew hval hpair hTne hTcov hR hcyc
    · obtain ⟨x, e, S, T, R, hew, hval, hpair, hTne, hTcov, hR, hcyc⟩ := h₁ n h14 ho
      exact switch_certified n hn x e S T R hew hval hpair hTne hTcov hR hcyc
  · interval_cases n
    · exact width_1
    · exact width_2
    · exact width_3
    · exact width_4
    · exact width_5
    · exact width_6
    · exact width_7
    · exact width_8
    · exact width_9
    · exact width_10
    · exact width_11
    · exact width_12
    · exact width_13

end OMA.R_oeis_a395616_c2_R2
