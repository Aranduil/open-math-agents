import OMAStatements.S_oeis_a242210

/-!
The finite table verifies Bernoulli primitive roots for primes through 512.
In the tail, the root test for the reciprocal of −2 separates its square
obstruction from loss of order at an odd prime divisor of p−1.
-/

namespace OMA.R_oeis_a242210_R1

open OMA.S_oeis_a242210 (ratMod)

private theorem bern0 : bernoulli' 0 = (1 : ℚ) / 1 := by
  norm_num [bernoulli'_zero]

private theorem bern1 : bernoulli' 1 = (1 : ℚ) / 2 := by
  norm_num [bernoulli'_one]

private theorem bern2 : bernoulli' 2 = (1 : ℚ) / 6 := by
  norm_num [bernoulli'_two]

private theorem bern3 : bernoulli' 3 = (0 : ℚ) / 1 := by
  norm_num [bernoulli'_three]

private theorem bern4 : bernoulli' 4 = (-1 : ℚ) / 30 := by
  norm_num [bernoulli'_four]

private theorem bern5 : bernoulli' 5 = (0 : ℚ) / 1 := by
  simpa using bernoulli'_eq_zero_of_odd (n := 5) (by decide) (by decide)

private theorem bern6 : bernoulli' 6 = (1 : ℚ) / 42 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Nat.choose, bern0, bern1, bern2, bern3, bern4, bern5]

private theorem bern7 : bernoulli' 7 = (0 : ℚ) / 1 := by
  simpa using bernoulli'_eq_zero_of_odd (n := 7) (by decide) (by decide)

private theorem bern8 : bernoulli' 8 = (-1 : ℚ) / 30 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Nat.choose, bern0, bern1, bern2, bern3, bern4, bern5, bern6, bern7]

private theorem bern9 : bernoulli' 9 = (0 : ℚ) / 1 := by
  simpa using bernoulli'_eq_zero_of_odd (n := 9) (by decide) (by decide)

private theorem bern10 : bernoulli' 10 = (5 : ℚ) / 66 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Nat.choose, bern0, bern1, bern2, bern3, bern4, bern5, bern6, bern7, bern8, bern9]

private theorem bern11 : bernoulli' 11 = (0 : ℚ) / 1 := by
  simpa using bernoulli'_eq_zero_of_odd (n := 11) (by decide) (by decide)

private theorem bern12 : bernoulli' 12 = (-691 : ℚ) / 2730 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Nat.choose, bern0, bern1, bern2, bern3, bern4, bern5, bern6, bern7, bern8, bern9, bern10, bern11]

private theorem bern13 : bernoulli' 13 = (0 : ℚ) / 1 := by
  simpa using bernoulli'_eq_zero_of_odd (n := 13) (by decide) (by decide)

private theorem bern14 : bernoulli' 14 = (7 : ℚ) / 6 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Nat.choose, bern0, bern1, bern2, bern3, bern4, bern5, bern6, bern7, bern8, bern9, bern10, bern11, bern12, bern13]

private theorem bern15 : bernoulli' 15 = (0 : ℚ) / 1 := by
  simpa using bernoulli'_eq_zero_of_odd (n := 15) (by decide) (by decide)

private theorem bern16 : bernoulli' 16 = (-3617 : ℚ) / 510 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Nat.choose, bern0, bern1, bern2, bern3, bern4, bern5, bern6, bern7, bern8, bern9, bern10, bern11, bern12, bern13, bern14, bern15]

private theorem bern17 : bernoulli' 17 = (0 : ℚ) / 1 := by
  simpa using bernoulli'_eq_zero_of_odd (n := 17) (by decide) (by decide)

private theorem bern18 : bernoulli' 18 = (43867 : ℚ) / 798 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Nat.choose, bern0, bern1, bern2, bern3, bern4, bern5, bern6, bern7, bern8, bern9, bern10, bern11, bern12, bern13, bern14, bern15, bern16, bern17]

private def pair : ℕ → ℤ × ℕ
  | 2 => (-1, 2)
  | 3 => (1, 6)
  | 5 => (-1, 30)
  | 7 => (1, 42)
  | 11 => (5, 66)
  | 13 => (-691, 2730)
  | 17 => (-3617, 510)
  | 19 => (43867, 798)
  | _ => (0, 1)

private theorem pair2 :
    (bernoulli (2 - 1)).num = (pair 2).1 ∧ (bernoulli (2 - 1)).den = (pair 2).2 := by
  have he : bernoulli 1 = (⟨-1, 2, by decide, by decide⟩ : ℚ) := by
    rw [bernoulli_one, Rat.mk_eq_divInt, Rat.divInt_eq_div] <;> norm_num
  change (bernoulli 1).num = _ ∧ (bernoulli 1).den = _
  rw [he] <;> exact ⟨rfl, rfl⟩

private theorem pair3 :
    (bernoulli (3 - 1)).num = (pair 3).1 ∧ (bernoulli (3 - 1)).den = (pair 3).2 := by
  have he : bernoulli 2 = (⟨1, 6, by decide, by decide⟩ : ℚ) := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bern2, Rat.mk_eq_divInt, Rat.divInt_eq_div] <;> norm_num
  change (bernoulli 2).num = _ ∧ (bernoulli 2).den = _
  rw [he] <;> exact ⟨rfl, rfl⟩

private theorem pair5 :
    (bernoulli (5 - 1)).num = (pair 5).1 ∧ (bernoulli (5 - 1)).den = (pair 5).2 := by
  have he : bernoulli 4 = (⟨-1, 30, by decide, by decide⟩ : ℚ) := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bern4, Rat.mk_eq_divInt, Rat.divInt_eq_div] <;> norm_num
  change (bernoulli 4).num = _ ∧ (bernoulli 4).den = _
  rw [he] <;> exact ⟨rfl, rfl⟩

private theorem pair7 :
    (bernoulli (7 - 1)).num = (pair 7).1 ∧ (bernoulli (7 - 1)).den = (pair 7).2 := by
  have he : bernoulli 6 = (⟨1, 42, by decide, by decide⟩ : ℚ) := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bern6, Rat.mk_eq_divInt, Rat.divInt_eq_div] <;> norm_num
  change (bernoulli 6).num = _ ∧ (bernoulli 6).den = _
  rw [he] <;> exact ⟨rfl, rfl⟩

private theorem pair11 :
    (bernoulli (11 - 1)).num = (pair 11).1 ∧ (bernoulli (11 - 1)).den = (pair 11).2 := by
  have he : bernoulli 10 = (⟨5, 66, by decide, by decide⟩ : ℚ) := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bern10, Rat.mk_eq_divInt, Rat.divInt_eq_div] <;> norm_num
  change (bernoulli 10).num = _ ∧ (bernoulli 10).den = _
  rw [he] <;> exact ⟨rfl, rfl⟩

private theorem pair13 :
    (bernoulli (13 - 1)).num = (pair 13).1 ∧ (bernoulli (13 - 1)).den = (pair 13).2 := by
  have he : bernoulli 12 = (⟨-691, 2730, by decide, by decide⟩ : ℚ) := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bern12, Rat.mk_eq_divInt, Rat.divInt_eq_div] <;> norm_num
  change (bernoulli 12).num = _ ∧ (bernoulli 12).den = _
  rw [he] <;> exact ⟨rfl, rfl⟩

private theorem pair17 :
    (bernoulli (17 - 1)).num = (pair 17).1 ∧ (bernoulli (17 - 1)).den = (pair 17).2 := by
  have he : bernoulli 16 = (⟨-3617, 510, by decide, by decide⟩ : ℚ) := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bern16, Rat.mk_eq_divInt, Rat.divInt_eq_div] <;> norm_num
  change (bernoulli 16).num = _ ∧ (bernoulli 16).den = _
  rw [he] <;> exact ⟨rfl, rfl⟩

private theorem pair19 :
    (bernoulli (19 - 1)).num = (pair 19).1 ∧ (bernoulli (19 - 1)).den = (pair 19).2 := by
  have he : bernoulli 18 = (⟨43867, 798, by decide, by decide⟩ : ℚ) := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bern18, Rat.mk_eq_divInt, Rat.divInt_eq_div] <;> norm_num
  change (bernoulli 18).num = _ ∧ (bernoulli 18).den = _
  rw [he] <;> exact ⟨rfl, rfl⟩

private theorem pair_spec {q : ℕ} (hq : q.Prime) (hb : q ≤ 19) :
    (bernoulli (q - 1)).num = (pair q).1 ∧ (bernoulli (q - 1)).den = (pair q).2 := by
  have hl := hq.two_le
  interval_cases q
  · exact pair2
  · exact pair3
  · norm_num at hq
  · exact pair5
  · norm_num at hq
  · exact pair7
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact pair11
  · norm_num at hq
  · exact pair13
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact pair17
  · norm_num at hq
  · exact pair19

private def blocker : ℕ := 13353756090997411579403749204440236542538872688049072000

set_option maxRecDepth 12000 in
private theorem blocker_checked :
    ((List.range 128).all fun j => decide ((j + 1) ∣ blocker)) = true := by decide

private theorem div_blocker (d : ℕ) (hd : 1 ≤ d) (hb : d ≤ 128) : d ∣ blocker := by
  have h := List.all_eq_true.mp blocker_checked (d - 1) (List.mem_range.mpr (by omega))
  rw [show d - 1 + 1 = d by omega] at h
  exact of_decide_eq_true h

set_option maxRecDepth 12000 in
private theorem blocker_dvd : blocker ∣ (128 : ℕ).factorial := by decide

private def primeTest (n : ℕ) : Bool :=
  if n ≤ 128 then decide n.Prime else decide (n.gcd blocker = 1)

private theorem primeTest_spec {n : ℕ} (hn : n ≤ 16384) : primeTest n = true ↔ n.Prime := by
  unfold primeTest
  split_ifs with h128
  · exact decide_eq_true_iff
  rw [decide_eq_true_eq]
  constructor
  · intro hcop
    by_contra hnp
    have hmin := Nat.minFac_prime (by omega : n ≠ 1)
    have hle := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hb : n.minFac ≤ 128 := by
      by_contra! h
      nlinarith only [hle, hn, Nat.pow_le_pow_left (show 129 ≤ n.minFac by omega) 2]
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (div_blocker _ hmin.pos hb)
    rw [hcop] at hd
    exact hmin.not_dvd_one hd
  · intro hp
    exact (hp.coprime_factorial_of_lt (by omega : 128 < n)).coprime_dvd_right blocker_dvd

private def powerMod (p x e : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | fuel + 1 =>
    let z := powerMod p x (e / 2) fuel
    (z * z * (if e % 2 = 0 then 1 else x)) % p

private theorem powerMod_lt {p : ℕ} (hp : 0 < p) (x e fuel : ℕ) :
    powerMod p x e fuel < p := by
  cases fuel <;> exact Nat.mod_lt _ hp

private theorem powerMod_cast (p x : ℕ) {e fuel : ℕ} (he : e < 2^fuel) :
    (powerMod p x e fuel : ZMod p) = (x : ZMod p)^e := by
  induction fuel generalizing e with
  | zero =>
    have h0 : e = 0 := by simpa using he
    subst e
    simp [powerMod]
  | succ fuel ih =>
    have hh : e / 2 < 2^fuel := by rw [pow_succ] at he; omega
    have hsplit : e = (e / 2 + e / 2) + e % 2 := by omega
    have hr : ((if e % 2 = 0 then 1 else x : ℕ) : ZMod p) = (x : ZMod p)^(e % 2) := by
      split_ifs with h
      · simp [h]
      · have hh' : e % 2 = 1 := by omega
        simp [hh']
    simp only [powerMod, ZMod.natCast_mod, Nat.cast_mul, ih hh, hr, ← pow_add]
    rw [← hsplit]

private theorem not_one {p x e : ℕ} (hp : 1 < p) (he : e < 2^14)
    (h : powerMod p x e 14 ≠ 1) : (x : ZMod p)^e ≠ 1 := by
  intro heq
  rw [← powerMod_cast p x he, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at heq
  rw [Nat.mod_eq_of_lt (powerMod_lt (by omega) _ _ _), Nat.mod_eq_of_lt hp] at heq
  exact h heq

/-- Testing at the prime quotients of the group order is sufficient. -/
theorem order_test {p g : ℕ} (hp : p.Prime) (hg : 0 < g) (hb : g < p)
    (h : ∀ q : ℕ, q.Prime → q ∣ p - 1 → (g : ZMod p)^((p - 1) / q) ≠ 1) :
    IsPrimitiveRoot (g : ZMod p) (p - 1) := by
  let : Fact p.Prime := ⟨hp⟩
  have hg0 : (g : ZMod p) ≠ 0 := by
    intro he
    exact (Nat.not_dvd_of_pos_of_lt hg hb) ((ZMod.natCast_eq_zero_iff g p).mp he)
  apply IsPrimitiveRoot.iff_orderOf.mpr
  exact orderOf_eq_of_pow_and_pow_div_prime (by have := hp.two_le; omega)
    (ZMod.pow_card_sub_one_eq_one hg0) h

private theorem prime_mem_of_dvd_prod {q : ℕ} (hq : q.Prime) {fs : List ℕ}
    (h : ∀ r ∈ fs, r.Prime) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons a fs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with ha | hf
    · exact List.mem_cons.mpr (Or.inl (((h a (by simp)).dvd_iff_eq hq.ne_one).mp ha).symm)
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => h r (by simp [hr])) hf))

private structure Entry where
  p : ℕ
  q : ℕ
  g : ℕ
  factors : List ℕ

private def Entry.check (e : Entry) : Bool :=
  let a := pair e.q
  decide (0 < e.g ∧ e.g < e.p ∧ e.q.Prime ∧ e.q < e.p ∧ e.q ≤ 19 ∧
    e.p.Coprime a.2 ∧ ((e.g : ℤ) * (a.2 : ℤ) - a.1) % e.p = 0 ∧
    e.factors.prod = e.p - 1) &&
  e.factors.all (fun r => primeTest r && decide (powerMod e.p e.g ((e.p - 1) / r) 14 ≠ 1))

private theorem Entry.sound (e : Entry) (hp : e.p.Prime) (hb : e.p ≤ 512)
    (hc : e.check = true) :
    ∃ q : ℕ, q.Prime ∧ q < e.p ∧ IsPrimitiveRoot (ratMod e.p (bernoulli (q - 1))) (e.p - 1) := by
  let : Fact e.p.Prime := ⟨hp⟩
  simp only [Entry.check, Bool.and_eq_true_iff, decide_eq_true_eq] at hc
  obtain ⟨⟨hg0, hgp, hq, hqp, hqb, hcop, hrem, hprod⟩, hall⟩ := hc
  have hpos : 0 < e.p - 1 := by have := hp.two_le; omega
  have hprime (r : ℕ) (hm : r ∈ e.factors) : r.Prime := by
    have hd : r ∣ e.p - 1 := hprod ▸ List.dvd_prod hm
    exact (primeTest_spec (by have := Nat.le_of_dvd hpos hd; omega)).mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall r hm)).1
  have hroot : IsPrimitiveRoot (e.g : ZMod e.p) (e.p - 1) := by
    apply order_test hp hg0 hgp
    intro r hr hd
    have hm := prime_mem_of_dvd_prod hr hprime (hprod.symm ▸ hd)
    have ht := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall r hm)).2
    exact not_one hp.one_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) (of_decide_eq_true ht)
  obtain ⟨hnum, hden⟩ := pair_spec hq hqb
  have hden0 : ((pair e.q).2 : ZMod e.p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp h
    have he := Nat.dvd_gcd (dvd_refl e.p) hd
    rw [hcop.gcd_eq_one] at he
    exact hp.not_dvd_one he
  have hcast : (e.g : ZMod e.p) * ((pair e.q).2 : ZMod e.p) = ((pair e.q).1 : ZMod e.p) := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ e.p).mpr (Int.dvd_of_emod_eq_zero hrem)
    push_cast at hz
    exact sub_eq_zero.mp hz
  refine ⟨e.q, hq, hqp, ?_⟩
  have heq : ratMod e.p (bernoulli (e.q - 1)) = (e.g : ZMod e.p) := by
    rw [ratMod, hnum, hden, ← hcast, mul_assoc, mul_inv_cancel₀ hden0, mul_one]
  rw [heq]
  exact hroot

private def rows : Array (List Entry) := #[
  [⟨5, 2, 2, [2, 2]⟩, ⟨7, 2, 3, [2, 3]⟩, ⟨11, 3, 2, [2, 5]⟩, ⟨13, 2, 6, [2, 2, 3]⟩, ⟨17, 3, 3, [2, 2, 2, 2]⟩, ⟨19, 17, 15, [2, 3, 3]⟩, ⟨23, 2, 11, [2, 11]⟩, ⟨29, 2, 14, [2, 2, 7]⟩, ⟨31, 7, 17, [2, 3, 5]⟩],
  [⟨37, 2, 18, [2, 2, 3, 3]⟩, ⟨41, 3, 7, [2, 2, 2, 5]⟩, ⟨43, 19, 20, [2, 3, 7]⟩, ⟨47, 2, 23, [2, 23]⟩, ⟨53, 2, 26, [2, 2, 13]⟩, ⟨59, 3, 10, [2, 29]⟩, ⟨61, 2, 30, [2, 2, 3, 5]⟩],
  [⟨67, 17, 18, [2, 3, 11]⟩, ⟨71, 2, 35, [2, 5, 7]⟩, ⟨73, 7, 40, [2, 2, 2, 3, 3]⟩, ⟨79, 2, 39, [2, 3, 13]⟩, ⟨83, 3, 14, [2, 41]⟩, ⟨89, 3, 15, [2, 2, 2, 11]⟩],
  [⟨97, 13, 13, [2, 2, 2, 2, 2, 3]⟩, ⟨101, 2, 50, [2, 2, 5, 5]⟩, ⟨103, 2, 51, [2, 3, 17]⟩, ⟨107, 3, 18, [2, 53]⟩, ⟨109, 3, 91, [2, 2, 3, 3, 3]⟩, ⟨113, 3, 19, [2, 2, 2, 2, 7]⟩, ⟨127, 3, 106, [2, 3, 3, 7]⟩],
  [⟨131, 3, 22, [2, 5, 13]⟩, ⟨137, 3, 23, [2, 2, 2, 17]⟩, ⟨139, 5, 88, [2, 3, 23]⟩, ⟨149, 2, 74, [2, 2, 37]⟩, ⟨151, 3, 126, [2, 3, 5, 5]⟩, ⟨157, 3, 131, [2, 2, 3, 13]⟩],
  [⟨163, 7, 66, [2, 3, 3, 3, 3]⟩, ⟨167, 2, 83, [2, 83]⟩, ⟨173, 2, 86, [2, 2, 43]⟩, ⟨179, 3, 30, [2, 89]⟩, ⟨181, 2, 90, [2, 2, 3, 3, 5]⟩, ⟨191, 2, 95, [2, 5, 19]⟩],
  [⟨193, 5, 45, [2, 2, 2, 2, 2, 2, 3]⟩, ⟨197, 2, 98, [2, 2, 7, 7]⟩, ⟨199, 2, 99, [2, 3, 3, 11]⟩, ⟨211, 5, 7, [2, 3, 5, 7]⟩, ⟨223, 3, 186, [2, 3, 37]⟩],
  [⟨227, 3, 38, [2, 113]⟩, ⟨229, 3, 191, [2, 2, 3, 19]⟩, ⟨233, 3, 39, [2, 2, 2, 29]⟩, ⟨239, 2, 119, [2, 7, 17]⟩, ⟨241, 7, 132, [2, 2, 2, 2, 3, 5]⟩, ⟨251, 3, 42, [2, 5, 5, 5]⟩],
  [⟨257, 3, 43, [2, 2, 2, 2, 2, 2, 2, 2]⟩, ⟨263, 2, 131, [2, 131]⟩, ⟨269, 2, 134, [2, 2, 67]⟩, ⟨271, 2, 135, [2, 3, 3, 3, 5]⟩, ⟨277, 3, 231, [2, 2, 3, 23]⟩, ⟨281, 5, 103, [2, 2, 2, 5, 7]⟩, ⟨283, 11, 133, [2, 3, 47]⟩],
  [⟨293, 2, 146, [2, 2, 73]⟩, ⟨307, 13, 207, [2, 3, 3, 17]⟩, ⟨311, 2, 155, [2, 5, 31]⟩, ⟨313, 11, 204, [2, 2, 2, 3, 13]⟩, ⟨317, 2, 158, [2, 2, 79]⟩],
  [⟨331, 5, 11, [2, 3, 5, 11]⟩, ⟨337, 17, 20, [2, 2, 2, 2, 3, 7]⟩, ⟨347, 3, 58, [2, 173]⟩, ⟨349, 2, 174, [2, 2, 3, 29]⟩],
  [⟨353, 17, 276, [2, 2, 2, 2, 2, 11]⟩, ⟨359, 2, 179, [2, 179]⟩, ⟨367, 2, 183, [2, 3, 61]⟩, ⟨373, 2, 186, [2, 2, 3, 31]⟩, ⟨379, 7, 370, [2, 3, 3, 3, 7]⟩, ⟨383, 2, 191, [2, 191]⟩],
  [⟨389, 2, 194, [2, 2, 97]⟩, ⟨397, 3, 331, [2, 2, 3, 3, 11]⟩, ⟨401, 3, 67, [2, 2, 2, 2, 5, 5]⟩, ⟨409, 7, 224, [2, 2, 2, 3, 17]⟩],
  [⟨419, 3, 70, [2, 11, 19]⟩, ⟨421, 2, 210, [2, 2, 3, 5, 7]⟩, ⟨431, 5, 158, [2, 5, 43]⟩, ⟨433, 5, 101, [2, 2, 2, 2, 3, 3, 3]⟩, ⟨439, 11, 326, [2, 3, 73]⟩, ⟨443, 3, 74, [2, 13, 17]⟩],
  [⟨449, 3, 75, [2, 2, 2, 2, 2, 2, 7]⟩, ⟨457, 5, 198, [2, 2, 2, 3, 19]⟩, ⟨461, 2, 230, [2, 2, 5, 23]⟩, ⟨463, 2, 231, [2, 3, 7, 11]⟩, ⟨467, 3, 78, [2, 233]⟩, ⟨479, 2, 239, [2, 239]⟩],
  [⟨487, 2, 243, [2, 3, 3, 3, 3, 3]⟩, ⟨491, 3, 82, [2, 5, 7, 7]⟩, ⟨499, 5, 316, [2, 3, 83]⟩, ⟨503, 2, 251, [2, 251]⟩, ⟨509, 2, 254, [2, 2, 127]⟩]
]

private def checkBlock (j : ℕ) : Bool :=
  (List.range 32).all fun i =>
    let p := 32 * j + i + 1
    p ≤ 3 || !primeTest p || rows[j]!.any (fun entry => decide (entry.p = p) && entry.check)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : checkBlock 0 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : checkBlock 1 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : checkBlock 2 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : checkBlock 3 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : checkBlock 4 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : checkBlock 5 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : checkBlock 6 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : checkBlock 7 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : checkBlock 8 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : checkBlock 9 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : checkBlock 10 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : checkBlock 11 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block12 : checkBlock 12 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block13 : checkBlock 13 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block14 : checkBlock 14 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block15 : checkBlock 15 = true := by decide

private theorem checked (j : ℕ) (hj : j < 16) : checkBlock j = true := by
  interval_cases j
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15

/-- All primes in the initial range have an explicit Bernoulli root. -/
theorem finite_roots {p : ℕ} (hp : p.Prime) (hlt : 3 < p) (hb : p ≤ 512) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ IsPrimitiveRoot (ratMod p (bernoulli (q - 1))) (p - 1) := by
  let j := (p - 1) / 32
  let i := (p - 1) % 32
  have hj : j < 16 := by dsimp [j]; omega
  have hi : i < 32 := Nat.mod_lt _ (by decide)
  have h := List.all_eq_true.mp (checked j hj) i (List.mem_range.mpr hi)
  have heq : 32 * j + i + 1 = p := by dsimp [i, j]; omega
  change (decide (32 * j + i + 1 ≤ 3) || !primeTest (32 * j + i + 1) ||
    rows[j]!.any (fun entry => decide (entry.p = 32 * j + i + 1) && entry.check)) = true at h
  rw [heq] at h
  simp only [show ¬ p ≤ 3 by omega, decide_false, (primeTest_spec (by omega)).mpr hp,
    Bool.not_true, Bool.false_or] at h
  obtain ⟨entry, _, he⟩ := List.any_eq_true.mp h
  obtain ⟨hep, hc⟩ := Bool.and_eq_true_iff.mp he
  have hep' : entry.p = p := of_decide_eq_true hep
  exact Eq.mp (congrArg (fun t => ∃ q : ℕ, q.Prime ∧ q < t ∧
    IsPrimitiveRoot (ratMod t (bernoulli (q - 1))) (t - 1)) hep')
    (entry.sound (hep'.symm ▸ hp) (hep'.symm ▸ hb) hc)

/-- The odd prime divisors of the order, after the quadratic test. -/
private def OddTests (p : ℕ) (x : ZMod p) : Prop :=
  ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p - 1 → x ^ ((p - 1) / r) ≠ 1

private theorem root_of_tests {p : ℕ} (hp : p.Prime) (h2 : 2 < p) {x : ZMod p}
    (h0 : x ≠ 0) (hs : ¬ IsSquare x) (ht : OddTests p x) : IsPrimitiveRoot x (p - 1) := by
  let : Fact p.Prime := ⟨hp⟩
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one h0)
  intro r hr hd
  by_cases he : r = 2
  · subst r
    have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have heq : (p - 1) / 2 = p / 2 := by omega
    rw [heq]
    exact fun he' => hs ((ZMod.euler_criterion p h0).mpr he')
  · exact ht r hr he hd

private theorem reciprocal_two (p : ℕ) [Fact p.Prime] :
    ratMod p (bernoulli (2 - 1)) = (-2 : ZMod p)⁻¹ := by
  have hd := pair_spec (q := 2) (by decide) (by decide)
  rw [ratMod, hd.1, hd.2]
  simp only [pair, Int.cast_neg, Int.cast_one, Nat.cast_ofNat]
  rw [neg_one_mul, neg_inv]

/-- A candidate meets the quadratic and odd prime-order tests. -/
private def Candidate (p q : ℕ) : Prop :=
  let x := ratMod p (bernoulli (q - 1))
  q.Prime ∧ q < p ∧ x ≠ 0 ∧ ¬ IsSquare x ∧ OddTests p x

/-- The large primes at which the reciprocal of −2 is excluded by squareness. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 512 < p → IsSquare (-2 : ZMod p) →
  ∃ q : ℕ, Candidate p q

/-- The remaining large primes where the reciprocal loses an odd order factor. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 512 < p → ¬ IsSquare (-2 : ZMod p) →
  (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ p - 1 ∧ (-2 : ZMod p) ^ ((p - 1) / r) = 1) →
  ∃ q : ℕ, Candidate p q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242210.main := by
  intro h1 h2 p hp hsmall
  let : Fact p.Prime := ⟨hp⟩
  by_cases hb : p ≤ 512
  · exact finite_roots hp hsmall hb
  have hl : 512 < p := by omega
  have transfer : (∃ q, Candidate p q) →
      ∃ q : ℕ, q.Prime ∧ q < p ∧ IsPrimitiveRoot (ratMod p (bernoulli (q - 1))) (p - 1) := by
    rintro ⟨q, hq, hqp, h0, hs, ht⟩
    exact ⟨q, hq, hqp, root_of_tests hp (by omega) h0 hs ht⟩
  by_cases hs : IsSquare (-2 : ZMod p)
  · exact transfer (h1 p hp hl hs)
  by_cases ho : OddTests p (-2 : ZMod p)
  · have h0 : (-2 : ZMod p) ≠ 0 := by
      intro he
      apply hs
      rw [he]
      exact ⟨0, by simp⟩
    refine ⟨2, Nat.prime_two, by omega, ?_⟩
    rw [reciprocal_two]
    exact (root_of_tests hp (by omega) h0 hs ho).inv
  · unfold OddTests at ho
    push_neg at ho
    exact transfer (h2 p hp hl hs ho)

end OMA.R_oeis_a242210_R1
