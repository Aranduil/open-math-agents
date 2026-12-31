import OMAStatements.S_mo_223803_c2

namespace OMA.P_mo_223803_c2

open Polynomial Finset OMA.S_mo_223803_c2

-- Part 1: p-integral rationals and Faulhaber's formula for bernoulliMod

private def pInt (p : ℕ) (q : ℚ) : Prop := ¬ p ∣ q.den

private lemma pInt_of_div {p : ℕ} (a : ℤ) (b : ℕ) (hb : ¬ p ∣ b) (_hp : Nat.Prime p) :
    pInt p ((a : ℚ) / (b : ℚ)) := by
  have hb0 : b ≠ 0 := fun h => hb (h ▸ dvd_zero p)
  have hq : ((a : ℚ) / (b : ℚ)).den ∣ b := by
    have hmul : ((a : ℚ) / (b : ℚ)) * (b : ℚ) = (a : ℚ) := by
      field_simp [show (b : ℚ) ≠ 0 by exact_mod_cast hb0]
    have hrat : (((a : ℚ) / (b : ℚ)).num : ℚ) * (b : ℚ) = (a : ℚ) * (((a : ℚ) / (b : ℚ)).den : ℚ) := by
      have hqd0 : (((a : ℚ) / (b : ℚ)).den : ℚ) ≠ 0 := by exact_mod_cast ((a : ℚ) / (b : ℚ)).den_pos.ne'
      have hnd := Rat.num_div_den ((a : ℚ) / (b : ℚ))
      have h1 := congrArg (fun t => t * (b : ℚ) * (((a : ℚ) / (b : ℚ)).den : ℚ)) hnd
      field_simp [hqd0, show (b : ℚ) ≠ 0 by exact_mod_cast hb0] at h1
      linarith
    have hcast : ((a : ℚ) / (b : ℚ)).num * (b : ℤ) = a * (((a : ℚ) / (b : ℚ)).den : ℤ) := by
      exact_mod_cast hrat
    have hdvd_z : (((a : ℚ) / (b : ℚ)).den : ℤ) ∣ ((a : ℚ) / (b : ℚ)).num * (b : ℤ) :=
      ⟨a, by linarith⟩
    have hcop : IsCoprime (((a : ℚ) / (b : ℚ)).den : ℤ) ((a : ℚ) / (b : ℚ)).num :=
      Int.isCoprime_iff_nat_coprime.mpr ((a : ℚ) / (b : ℚ)).reduced.symm
    have : (((a : ℚ) / (b : ℚ)).den : ℤ) ∣ (b : ℤ) := hcop.dvd_of_dvd_mul_left hdvd_z
    exact_mod_cast this
  intro hdvd
  exact hb (dvd_trans hdvd hq)

private lemma pInt_zero (p : ℕ) (hp : Nat.Prime p) : pInt p 0 := by
  simp only [pInt, Rat.den_zero]; exact hp.not_dvd_one

private lemma pInt_add {p : ℕ} (hp : Nat.Prime p) {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    pInt p (x + y) := by
  have heq : x + y = ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ℚ) /
      ((x.den * y.den : ℕ) : ℚ) := by
    have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
    have hyd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_pos.ne'
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast; field_simp [hxd, hyd]
  rw [heq]
  exact pInt_of_div _ _ (fun h => (hp.dvd_mul.mp h).elim hx hy) hp

private lemma pInt_neg {p : ℕ} {x : ℚ} (hx : pInt p x) : pInt p (-x) := by
  unfold pInt at *; rwa [Rat.neg_den]

private lemma pInt_mul {p : ℕ} (hp : Nat.Prime p) {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    pInt p (x * y) := by
  have heq : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast; ring
  rw [heq]
  exact pInt_of_div _ _ (fun h => (hp.dvd_mul.mp h).elim hx hy) hp

private lemma pInt_natCast {p : ℕ} (hp : Nat.Prime p) (n : ℕ) : pInt p (n : ℚ) := by
  simp only [pInt, Rat.den_natCast]; exact hp.not_dvd_one

private lemma pInt_div_nat {p : ℕ} (hp : Nat.Prime p) {x : ℚ} (hx : pInt p x) {m : ℕ}
    (hm : ¬ p ∣ m) : pInt p (x / (m : ℚ)) := by
  have heq : x / (m : ℚ) = (x.num : ℚ) / ((x.den * m : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x]
    push_cast; rw [div_div]
  rw [heq]
  exact pInt_of_div _ _ (fun h => (hp.dvd_mul.mp h).elim hx hm) hp

private lemma pInt_sum {p : ℕ} (hp : Nat.Prime p) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, pInt p (f i)) : pInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [pInt_zero p hp]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact pInt_add hp (hf a (by simp)) (ih fun i hi => hf i (by simp [hi]))

private def ratMod (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * (q.den : ZMod p)⁻¹

private lemma ratMod_eq_of_div {p : ℕ} (hp : Nat.Prime p) (q : ℚ) (a : ℤ) (b : ℕ)
    (hq : pInt p q) (hb : ¬ p ∣ b) (heq : q = (a : ℚ) / (b : ℚ)) :
    ratMod p q = (a : ZMod p) * (b : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (fun h : b = 0 => hb (h ▸ dvd_zero p))
  have hqd0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have hrat : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have h1 := congrArg (fun t => t * (b : ℚ) * (q.den : ℚ)) heq
    rw [← Rat.num_div_den q] at h1
    field_simp [hb0, hqd0] at h1
    linarith
  have hint : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hrat
  have hmod : (q.num : ZMod p) * (b : ZMod p) = (a : ZMod p) * (q.den : ZMod p) := by
    have := congrArg (Int.cast : ℤ → ZMod p) hint; push_cast at this; exact this
  have hbz : (b : ZMod p) ≠ 0 := by
    intro h; exact hb ((ZMod.natCast_eq_zero_iff b p).mp h)
  have hdz : (q.den : ZMod p) ≠ 0 := by
    intro h; exact hq ((ZMod.natCast_eq_zero_iff q.den p).mp h)
  unfold ratMod
  field_simp [hbz, hdz]
  linear_combination hmod

private lemma ratMod_zero (p : ℕ) : ratMod p 0 = 0 := by simp [ratMod]

private lemma ratMod_natCast {p : ℕ} (_hp : Nat.Prime p) (n : ℕ) : ratMod p (n : ℚ) = (n : ZMod p) := by
  simp [ratMod]

private lemma ratMod_add {p : ℕ} (hp : Nat.Prime p) {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    ratMod p (x + y) = ratMod p x + ratMod p y := by
  have : Fact p.Prime := ⟨hp⟩
  have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
  have hyd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_pos.ne'
  have hxdz : (x.den : ZMod p) ≠ 0 := fun h => hx ((ZMod.natCast_eq_zero_iff _ p).mp h)
  have hydz : (y.den : ZMod p) ≠ 0 := fun h => hy ((ZMod.natCast_eq_zero_iff _ p).mp h)
  have heq : x + y = ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ℚ) /
      ((x.den * y.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast; field_simp [hxd, hyd]
  rw [ratMod_eq_of_div hp (x + y) _ _ (pInt_add hp hx hy) (fun h => (hp.dvd_mul.mp h).elim hx hy) heq]
  unfold ratMod
  push_cast
  field_simp [hxdz, hydz]

private lemma ratMod_mul {p : ℕ} (hp : Nat.Prime p) {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    ratMod p (x * y) = ratMod p x * ratMod p y := by
  have : Fact p.Prime := ⟨hp⟩
  have heq : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast; ring
  rw [ratMod_eq_of_div hp (x * y) _ _ (pInt_mul hp hx hy) (fun h => (hp.dvd_mul.mp h).elim hx hy) heq]
  unfold ratMod
  push_cast
  rw [mul_inv]; ring

private lemma ratMod_neg {p : ℕ} (_hp : Nat.Prime p) {x : ℚ} (_hx : pInt p x) :
    ratMod p (-x) = -ratMod p x := by
  unfold ratMod
  rw [Rat.neg_num, Rat.neg_den]
  push_cast; ring

private lemma ratMod_sum {p : ℕ} (hp : Nat.Prime p) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, pInt p (f i)) :
    ratMod p (∑ i ∈ s, f i) = ∑ i ∈ s, ratMod p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [ratMod_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ratMod_add hp (hf a (by simp)) (pInt_sum hp s f fun i hi => hf i (by simp [hi])),
      ih fun i hi => hf i (by simp [hi])]

private lemma ratMod_pow {p : ℕ} (hp : Nat.Prime p) {x : ℚ} (hx : pInt p x) (k : ℕ) :
    pInt p (x ^ k) ∧ ratMod p (x ^ k) = (ratMod p x) ^ k := by
  induction k with
  | zero =>
    exact ⟨pInt_natCast hp 1, by simp [ratMod]⟩
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ⟨pInt_mul hp ih.1 hx, by rw [ratMod_mul hp ih.1 hx, ih.2]⟩

private lemma pInt_bernoulli {p : ℕ} (hp : Nat.Prime p) :
    ∀ r : ℕ, r < p - 1 → pInt p (_root_.bernoulli r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr
    cases r with
    | zero => rw [_root_.bernoulli_zero]; exact pInt_natCast hp 1
    | succ r =>
      have hsb := _root_.sum_bernoulli (r + 2)
      have hne : r + 2 ≠ 1 := by omega
      simp only [hne, ↓reduceIte] at hsb
      rw [Finset.sum_range_succ, Nat.choose_succ_self_right] at hsb
      have heq : _root_.bernoulli (r + 1) =
          -(∑ k ∈ range (r + 1), (Nat.choose (r + 2) k : ℚ) * _root_.bernoulli k) / ((r + 2 : ℕ) : ℚ) := by
        have hpos : ((r + 2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (r + 1)
        field_simp [hpos]
        linarith
      rw [heq]
      have hndvd : ¬ p ∣ (r + 2) := by
        intro hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      refine pInt_div_nat hp (pInt_neg (pInt_sum hp _ _ fun k hk => ?_)) hndvd
      rw [mem_range] at hk
      exact pInt_mul hp (pInt_natCast hp _) (ih k hk (by omega))

private lemma faulhaber_rat (p : ℕ) (hp : 3 ≤ p) (k : ℕ) :
    ((p - 1 : ℕ) : ℚ) * ∑ b ∈ range k, (b : ℚ) ^ (p - 2) =
      ∑ r ∈ range (p - 1), (Nat.choose (p - 1) r : ℚ) * _root_.bernoulli r * (k : ℚ) ^ (p - 1 - r) := by
  induction k with
  | zero =>
    simp only [range_zero, sum_empty, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro r hr
    rw [mem_range] at hr
    have hne : p - 1 - r ≠ 0 := by omega
    simp [zero_pow hne]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hdiff :
        (∑ r ∈ range (p - 1), (Nat.choose (p - 1) r : ℚ) * _root_.bernoulli r * ((k + 1 : ℕ) : ℚ) ^ (p - 1 - r)) -
        (∑ r ∈ range (p - 1), (Nat.choose (p - 1) r : ℚ) * _root_.bernoulli r * (k : ℚ) ^ (p - 1 - r)) =
        ((p - 1 : ℕ) : ℚ) * (k : ℚ) ^ (p - 2) := by
      rw [← Finset.sum_sub_distrib]
      have hrew :
          ∀ r ∈ range (p - 1),
            (Nat.choose (p - 1) r : ℚ) * _root_.bernoulli r * ((k + 1 : ℕ) : ℚ) ^ (p - 1 - r) -
            (Nat.choose (p - 1) r : ℚ) * _root_.bernoulli r * (k : ℚ) ^ (p - 1 - r) =
            ∑ s ∈ Ico (r + 1) p,
              (Nat.choose (p - 1) r : ℚ) * _root_.bernoulli r *
                (Nat.choose (p - 1 - r) (p - 1 - s) : ℚ) * (k : ℚ) ^ (p - 1 - s) := by
        intro r hr
        rw [mem_range] at hr
        rw [show ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 by push_cast; ring, add_pow]
        rw [Finset.sum_range_succ]
        simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
        ring_nf
        rw [show (Nat.choose (p - 1) r : ℚ) * _root_.bernoulli r * (∑ x ∈ range (p - 1 - r), (k : ℚ) ^ x * (Nat.choose (p - 1 - r) x : ℚ)) =
          ∑ x ∈ range (p - 1 - r), (Nat.choose (p - 1) r : ℚ) * _root_.bernoulli r * (Nat.choose (p - 1 - r) x : ℚ) * (k : ℚ) ^ x by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring]
        -- reindex x -> s = p - 1 - x
        refine Finset.sum_bij (fun x _ => p - 1 - x) ?_ ?_ ?_ ?_
        · intro x hx; simp only [mem_range] at hx; simp only [mem_Ico]; omega
        · intro x1 hx1 x2 hx2 heq; simp only [mem_range] at hx1 hx2; omega
        · intro s hs; simp only [mem_Ico] at hs; exact ⟨p - 1 - s, by simp only [mem_range]; omega, by omega⟩
        · intro x hx; simp only [mem_range] at hx; rw [show p - 1 - (p - 1 - x) = x by omega]; ring
      rw [Finset.sum_congr rfl hrew]
      have hswap :
          ∑ r ∈ range (p - 1), ∑ s ∈ Ico (r + 1) p,
            (Nat.choose (p - 1) r : ℚ) * _root_.bernoulli r *
              (Nat.choose (p - 1 - r) (p - 1 - s) : ℚ) * (k : ℚ) ^ (p - 1 - s) =
          ∑ s ∈ Ico 1 p,
            (Nat.choose (p - 1) s : ℚ) * (k : ℚ) ^ (p - 1 - s) *
              ∑ r ∈ range s, (Nat.choose s r : ℚ) * _root_.bernoulli r := by
        have h1 :
            ∑ r ∈ range (p - 1), ∑ s ∈ Ico (r + 1) p,
              (Nat.choose (p - 1) r : ℚ) * _root_.bernoulli r *
                (Nat.choose (p - 1 - r) (p - 1 - s) : ℚ) * (k : ℚ) ^ (p - 1 - s) =
            ∑ r ∈ range (p - 1), ∑ s ∈ Ico 1 p,
              if r < s then
                (Nat.choose (p - 1) r : ℚ) * _root_.bernoulli r *
                  (Nat.choose (p - 1 - r) (p - 1 - s) : ℚ) * (k : ℚ) ^ (p - 1 - s)
              else 0 := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [mem_range] at hr
          rw [← Finset.sum_filter]
          congr 1; ext s; simp only [mem_Ico, mem_filter]; omega
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [mem_Ico] at hs
        rw [← Finset.sum_filter]
        have hfilt : (range (p - 1)).filter (fun r => r < s) = range s := by
          ext r; simp only [mem_filter, mem_range]; omega
        rw [hfilt, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [mem_range] at hr
        have hch : Nat.choose (p - 1) r * Nat.choose (p - 1 - r) (p - 1 - s) =
            Nat.choose (p - 1) s * Nat.choose s r := by
          have hsym : Nat.choose (p - 1 - r) (p - 1 - s) = Nat.choose (p - 1 - r) (s - r) := by
            rw [← Nat.choose_symm (by omega : p - 1 - s ≤ p - 1 - r)]
            congr 1; omega
          rw [hsym]
          exact (Nat.choose_mul (n := p - 1) (k := s) (s := r) (by omega)).symm
        have hchq : (Nat.choose (p - 1) r : ℚ) * (Nat.choose (p - 1 - r) (p - 1 - s) : ℚ) =
            (Nat.choose (p - 1) s : ℚ) * (Nat.choose s r : ℚ) := by exact_mod_cast hch
        calc (Nat.choose (p - 1) r : ℚ) * _root_.bernoulli r *
              (Nat.choose (p - 1 - r) (p - 1 - s) : ℚ) * (k : ℚ) ^ (p - 1 - s)
            = ((Nat.choose (p - 1) r : ℚ) * (Nat.choose (p - 1 - r) (p - 1 - s) : ℚ)) *
              (_root_.bernoulli r * (k : ℚ) ^ (p - 1 - s)) := by ring
          _ = ((Nat.choose (p - 1) s : ℚ) * (Nat.choose s r : ℚ)) *
              (_root_.bernoulli r * (k : ℚ) ^ (p - 1 - s)) := by rw [hchq]
          _ = (Nat.choose (p - 1) s : ℚ) * (k : ℚ) ^ (p - 1 - s) *
              ((Nat.choose s r : ℚ) * _root_.bernoulli r) := by ring
      rw [hswap, Finset.sum_eq_single 1]
      · simp [_root_.bernoulli_zero, show p - 1 - 1 = p - 2 by omega]
      · intro s hs hne
        rw [mem_Ico] at hs
        have hsb := _root_.sum_bernoulli s
        simp only [hne, ↓reduceIte] at hsb
        rw [hsb, mul_zero]
      · intro hnot
        simp only [mem_Ico] at hnot; omega
    linarith

-- Part 2: Power sums mod p

private lemma sum_pow_zmod_eq_zero {p j : ℕ} (hp : Nat.Prime p) (hj1 : 1 ≤ j) (hj2 : j < p - 1) :
    ∑ k ∈ Icc 1 (p - 1), (k : ZMod p) ^ j = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hgj_ne : (g : ZMod p) ^ j ≠ 1 := by
    intro h
    have hgu : g ^ j = 1 := Units.ext (by simpa using h)
    have hdvd : orderOf g ∣ j := orderOf_dvd_of_pow_eq_one hgu
    rw [hord] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hsum_units : ∑ k ∈ Icc 1 (p - 1), (k : ZMod p) ^ j = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ j := by
    refine Finset.sum_bij (fun k hk =>
      Units.mk0 (k : ZMod p) (by
        rw [mem_Icc] at hk
        intro h
        have hdvd := (ZMod.natCast_eq_zero_iff k p).mp h
        have := Nat.le_of_dvd (by omega) hdvd
        omega)) ?_ ?_ ?_ ?_
    · intro _ _; simp
    · intro k1 hk1 k2 hk2 heq
      rw [mem_Icc] at hk1 hk2
      have hv : (k1 : ZMod p) = (k2 : ZMod p) := congrArg Units.val heq
      have hval := congrArg ZMod.val hv
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      exact hval
    · intro u _
      have hpos : 0 < u.val.val := Nat.pos_of_ne_zero (fun h => u.ne_zero (by rw [← ZMod.natCast_zmod_val u.val, h, Nat.cast_zero]))
      have hlt : u.val.val < p := u.val.val_lt
      refine ⟨u.val.val, by simp only [mem_Icc]; omega, ?_⟩
      apply Units.ext; simp
    · intro k _; simp
  rw [hsum_units]
  have hmul : (g : ZMod p) ^ j * ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ j =
      ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ j := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun u => ?_
    simp [mul_pow]
  have hzero : ((g : ZMod p) ^ j - 1) * ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ j = 0 := by
    linear_combination hmul
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hgj_ne)

private lemma zmod_pow_pm1 {p k : ℕ} (hp : Nat.Prime p) (hk1 : 1 ≤ k) (hk2 : k ≤ p - 1) :
    (k : ZMod p) ^ (p - 1) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hk0 : (k : ZMod p) ≠ 0 := by
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff k p).mp h
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  exact ZMod.pow_card_sub_one_eq_one hk0

private lemma zmod_pow_pm2 {p k : ℕ} (hp : Nat.Prime p) (hk1 : 1 ≤ k) (hk2 : k ≤ p - 1) :
    (k : ZMod p) ^ (p - 2) = (k : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hk0 : (k : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k p).mp h)
    omega
  have h := zmod_pow_pm1 hp hk1 hk2
  have hsplit : (k : ZMod p) ^ (p - 2) * (k : ZMod p) = 1 := by
    rw [← pow_succ, show p - 2 + 1 = p - 1 by have := hp.two_le; omega, h]
  field_simp [hk0]
  exact hsplit

private lemma zmod_pow_pm3 {p k : ℕ} (hp : Nat.Prime p) (hk1 : 1 ≤ k) (hk2 : k ≤ p - 1) :
    (k : ZMod p) ^ (p - 3) = ((k : ZMod p) ^ 2)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hk0 : (k : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k p).mp h)
    omega
  by_cases hp3 : 3 ≤ p
  · have hsplit : (k : ZMod p) ^ (p - 3) * (k : ZMod p) ^ 2 = 1 := by
      rw [← pow_add, show p - 3 + 2 = p - 1 by omega]
      exact zmod_pow_pm1 hp hk1 hk2
    field_simp [hk0]; exact hsplit
  · have : p = 2 := by have := hp.two_le; omega
    subst this; have hk1' : k = 1 := by omega
    subst hk1'; simp

private lemma harmonic_weighted_sum_eq_bernoulli {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    ∑ k ∈ Icc 1 (p - 1), (k : ZMod p) ^ (p - 3) *
      (∑ b ∈ Icc 1 (k - 1), (b : ZMod p) ^ (p - 2)) = bernoulliMod p (p - 3) := by
  have : Fact p.Prime := ⟨hp⟩
  have hfaul : ∀ k ∈ Icc 1 (p - 1),
      ∑ b ∈ Icc 1 (k - 1), (b : ZMod p) ^ (p - 2) =
        -∑ r ∈ range (p - 1),
          (Nat.choose (p - 1) r : ZMod p) * bernoulliMod p r * (k : ZMod p) ^ (p - 1 - r) := by
    intro k hk
    rw [mem_Icc] at hk
    have hq := faulhaber_rat p (by omega) k
    have hlhs_pInt : pInt p (((p - 1 : ℕ) : ℚ) * ∑ b ∈ range k, (b : ℚ) ^ (p - 2)) :=
      pInt_mul hp (pInt_natCast hp _)
        (pInt_sum hp _ _ fun b _ => (ratMod_pow hp (pInt_natCast hp b) _).1)
    have hmod := congrArg (ratMod p) hq
    rw [ratMod_mul hp (pInt_natCast hp _)
        (pInt_sum hp _ _ fun b _ => (ratMod_pow hp (pInt_natCast hp b) _).1),
      ratMod_natCast hp,
      ratMod_sum hp _ _ fun b _ => (ratMod_pow hp (pInt_natCast hp b) _).1,
      ratMod_sum hp _ _ fun r hr => by
        rw [mem_range] at hr
        exact pInt_mul hp (pInt_mul hp (pInt_natCast hp _) (pInt_bernoulli hp r hr))
          (ratMod_pow hp (pInt_natCast hp k) _).1] at hmod
    have hsum_l : ∑ b ∈ range k, ratMod p ((b : ℚ) ^ (p - 2)) =
        ∑ b ∈ Icc 1 (k - 1), (b : ZMod p) ^ (p - 2) := by
      have hsub : ∑ b ∈ range k, (b : ZMod p) ^ (p - 2) =
          ∑ b ∈ Icc 1 (k - 1), (b : ZMod p) ^ (p - 2) := by
        symm
        trans (∑ b ∈ range k, if 1 ≤ b then (b : ZMod p) ^ (p - 2) else 0)
        · rw [← Finset.sum_filter]; congr 1; ext b; simp only [mem_Icc, mem_filter, mem_range]; omega
        · refine Finset.sum_congr rfl fun b _ => by
            by_cases hb : 1 ≤ b
            · simp [hb]
            · have hb0 : b = 0 := by omega
              subst hb0; simp [zero_pow (by omega : p - 2 ≠ 0)]
      rw [← hsub]
      refine Finset.sum_congr rfl fun b _ => by
        rw [(ratMod_pow hp (pInt_natCast hp b) _).2, ratMod_natCast hp]
    have hsum_r :
        ∑ r ∈ range (p - 1),
          ratMod p ((Nat.choose (p - 1) r : ℚ) * _root_.bernoulli r * (k : ℚ) ^ (p - 1 - r)) =
        ∑ r ∈ range (p - 1),
          (Nat.choose (p - 1) r : ZMod p) * bernoulliMod p r * (k : ZMod p) ^ (p - 1 - r) := by
      refine Finset.sum_congr rfl fun r hr => by
        rw [mem_range] at hr
        rw [ratMod_mul hp (pInt_mul hp (pInt_natCast hp _) (pInt_bernoulli hp r hr))
            (ratMod_pow hp (pInt_natCast hp k) _).1,
          ratMod_mul hp (pInt_natCast hp _) (pInt_bernoulli hp r hr),
          ratMod_natCast hp, (ratMod_pow hp (pInt_natCast hp k) _).2, ratMod_natCast hp]
        rfl
    rw [hsum_l, hsum_r] at hmod
    have hpm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [hpm1] at hmod
    linear_combination -hmod
  rw [Finset.sum_congr rfl fun k hk => by rw [hfaul k hk, mul_neg]]
  rw [Finset.sum_neg_distrib]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ r ∈ range (p - 1),
      ∑ k ∈ Icc 1 (p - 1),
        (k : ZMod p) ^ (p - 3) *
          ((Nat.choose (p - 1) r : ZMod p) * bernoulliMod p r * (k : ZMod p) ^ (p - 1 - r)) =
      if r = p - 3 then -(bernoulliMod p (p - 3)) else 0 := by
    intro r hr
    rw [mem_range] at hr
    have hpull :
        ∑ k ∈ Icc 1 (p - 1),
          (k : ZMod p) ^ (p - 3) *
            ((Nat.choose (p - 1) r : ZMod p) * bernoulliMod p r * (k : ZMod p) ^ (p - 1 - r)) =
        (Nat.choose (p - 1) r : ZMod p) * bernoulliMod p r *
          ∑ k ∈ Icc 1 (p - 1), (k : ZMod p) ^ (p - 3 + (p - 1 - r)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
    rw [hpull]
    by_cases hr3 : r = p - 3
    · subst hr3
      simp only [↓reduceIte]
      have hexp : ∀ k ∈ Icc 1 (p - 1), (k : ZMod p) ^ (p - 3 + (p - 1 - (p - 3))) = 1 := by
        intro k hk; rw [mem_Icc] at hk
        rw [show p - 3 + (p - 1 - (p - 3)) = p - 1 by omega]
        exact zmod_pow_pm1 hp hk.1 hk.2
      rw [Finset.sum_congr rfl hexp, Finset.sum_const, Nat.card_Icc,
        show p - 1 + 1 - 1 = p - 1 by omega, nsmul_one,
        Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, Nat.cast_one, zero_sub]
      have hch : (Nat.choose (p - 1) (p - 3) : ZMod p) = 1 := by
        rw [← Nat.choose_symm (by omega : p - 3 ≤ p - 1), show p - 1 - (p - 3) = 2 by omega]
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h
          have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
          omega
        have hcast : (Nat.choose (p - 1) 2) * 2 = (p - 1) * (p - 2) := by
          rw [Nat.choose_two_right, show p - 1 - 1 = p - 2 by omega]
          exact Nat.div_mul_cancel (Nat.even_mul_pred_self (p - 1)).two_dvd
        have hmod2 : (Nat.choose (p - 1) 2 : ZMod p) * 2 = ((p - 1 : ℕ) : ZMod p) * ((p - 2 : ℕ) : ZMod p) := by
          have := congrArg (Nat.cast : ℕ → ZMod p) hcast; push_cast at this; exact this
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 2 ≤ p),
          ZMod.natCast_self] at hmod2
        have h2eq : (Nat.choose (p - 1) 2 : ZMod p) * 2 = 2 := by
          push_cast at hmod2; linear_combination hmod2
        have := congrArg (fun t => t * (2 : ZMod p)⁻¹) h2eq
        field_simp [h2ne] at this ⊢
        exact this
      rw [hch]; ring
    · simp only [hr3, ↓reduceIte]
      have hsum0 : ∑ k ∈ Icc 1 (p - 1), (k : ZMod p) ^ (p - 3 + (p - 1 - r)) = 0 := by
        by_cases hlt : r < p - 3
        · have hrew : ∀ k ∈ Icc 1 (p - 1),
              (k : ZMod p) ^ (p - 3 + (p - 1 - r)) = (k : ZMod p) ^ (p - 3 - r) := by
            intro k hk; rw [mem_Icc] at hk
            have hs : p - 3 + (p - 1 - r) = (p - 1) + (p - 3 - r) := by omega
            rw [hs, pow_add, zmod_pow_pm1 hp hk.1 hk.2, one_mul]
          rw [Finset.sum_congr rfl hrew]
          exact sum_pow_zmod_eq_zero hp (by omega) (by omega)
        · have hr2 : r = p - 2 := by omega
          subst hr2
          rw [show p - 3 + (p - 1 - (p - 2)) = p - 2 by omega]
          exact sum_pow_zmod_eq_zero hp (by omega) (by omega)
      rw [hsum0, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_eq_single (p - 3)]
  · simp
  · intro r _ hne; simp [hne]
  · intro h; rw [mem_range] at h; omega

-- Part 3: Polynomial derivative identities for Mirimanoff polynomials

private lemma deriv_eq_zero_decompose {p m : ℕ} (hp : Nat.Prime p)
    (Q : (ZMod p)[X]) (hdeg : Q.natDegree < m * p) (hder : derivative Q = 0) :
    Q = ∑ j ∈ range m, C (Q.coeff (j * p)) * X ^ (j * p) := by
  have : Fact p.Prime := ⟨hp⟩
  ext d
  rw [finsetSum_coeff]
  by_cases hdvd : p ∣ d
  · obtain ⟨j, rfl⟩ := hdvd
    by_cases hj : j < m
    · rw [Finset.sum_eq_single j]
      · rw [coeff_C_mul, coeff_X_pow, if_pos (mul_comm p j), mul_one, mul_comm]
      · intro i _ hne
        have : p * j ≠ i * p := by intro h; exact hne (by nlinarith [hp.pos])
        rw [coeff_C_mul, coeff_X_pow, if_neg this, mul_zero]
      · intro h; rw [mem_range] at h; exact (h hj).elim
    · have hgt : Q.natDegree < p * j := by nlinarith
      rw [coeff_eq_zero_of_natDegree_lt hgt]
      symm; apply Finset.sum_eq_zero
      intro i hi; rw [mem_range] at hi
      have : p * j ≠ i * p := by nlinarith [hp.pos]
      rw [coeff_C_mul, coeff_X_pow, if_neg this, mul_zero]
  · have hzero : Q.coeff d = 0 := by
      cases d with
      | zero => exact (hdvd (dvd_zero p)).elim
      | succ d =>
        have hc := congrArg (fun R : (ZMod p)[X] => R.coeff d) hder
        rw [coeff_derivative, coeff_zero] at hc
        have hnz : ((d + 1 : ℕ) : ZMod p) ≠ 0 := by
          intro h; exact hdvd ((ZMod.natCast_eq_zero_iff (d + 1) p).mp h)
        exact (mul_eq_zero.mp hc).resolve_right (by exact_mod_cast hnz)
    rw [hzero]
    symm; apply Finset.sum_eq_zero
    intro i _
    have : d ≠ i * p := by intro h; exact hdvd ⟨i, by linarith⟩
    rw [coeff_C_mul, coeff_X_pow, if_neg this, mul_zero]

private lemma eq_zero_of_deg_lt_p {p : ℕ} (hp : Nat.Prime p) (Q : (ZMod p)[X])
    (hdeg : Q.natDegree < p) (hder : derivative Q = 0) (h0 : Q.eval 0 = 0) : Q = 0 := by
  have h := deriv_eq_zero_decompose hp Q (by rw [one_mul]; exact hdeg) hder
  rw [Finset.sum_range_one] at h
  simp only [zero_mul, pow_zero, mul_one] at h
  have hc0 : Q.coeff 0 = 0 := by rwa [coeff_zero_eq_eval_zero]
  rw [h, hc0, map_zero]

private lemma eq_zero_of_deg_lt_2p {p : ℕ} (hp : Nat.Prime p) (Q : (ZMod p)[X])
    (hdeg : Q.natDegree < 2 * p) (hder : derivative Q = 0)
    (h0 : Q.eval 0 = 0) (h1 : Q.eval 1 = 0) : Q = 0 := by
  have h := deriv_eq_zero_decompose hp Q hdeg hder
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [zero_mul, pow_zero, mul_one, one_mul] at h
  have hc0 : Q.coeff 0 = 0 := by rwa [coeff_zero_eq_eval_zero]
  have hc1 : Q.coeff p = 0 := by
    have he := congrArg (eval 1) h
    simp only [h1, hc0, map_zero, zero_add, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] at he
    exact he.symm
  rw [h, hc0, hc1]; simp

private lemma eq_mul_xp_1mxp_of_deg_lt_3p {p : ℕ} (hp : Nat.Prime p) (Q : (ZMod p)[X])
    (hdeg : Q.natDegree < 3 * p) (hder : derivative Q = 0)
    (h0 : Q.eval 0 = 0) (h1 : Q.eval 1 = 0) :
    Q = C (Q.coeff p) * X ^ p * (1 - X ^ p) := by
  have h := deriv_eq_zero_decompose hp Q hdeg hder
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [zero_mul, pow_zero, mul_one, one_mul] at h
  have hc0 : Q.coeff 0 = 0 := by rwa [coeff_zero_eq_eval_zero]
  have hc2 : Q.coeff (2 * p) = -Q.coeff p := by
    have he := congrArg (eval 1) h
    simp only [h1, hc0, map_zero, zero_add, eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] at he
    linear_combination -he
  conv_lhs => rw [h]
  rw [hc0, hc2, map_zero, zero_add, map_neg, show 2 * p = p + p by ring, pow_add]; ring

private lemma mir_natDegree_lt {p i : ℕ} (hp : Nat.Prime p) :
    (mir p i X).natDegree < p := by
  unfold mir
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (s := Icc 1 (p - 1))
    (f := fun k => C ((k : ZMod p) ^ (i - 1)) * X ^ k) (n := p - 1) fun k hk => ?_) (by have := hp.pos; omega)
  rw [mem_Icc] at hk
  calc (C ((k : ZMod p) ^ (i - 1)) * X ^ k).natDegree
      ≤ (C ((k : ZMod p) ^ (i - 1))).natDegree + (X ^ k).natDegree := natDegree_mul_le
    _ ≤ 0 + k := by rw [natDegree_C]; exact add_le_add le_rfl (natDegree_X_pow_le k)
    _ ≤ p - 1 := by omega

private lemma mir_one_sub_natDegree_lt {p i : ℕ} (hp : Nat.Prime p) :
    (mir p i (1 - X)).natDegree < p := by
  unfold mir
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (s := Icc 1 (p - 1))
    (f := fun k => C ((k : ZMod p) ^ (i - 1)) * (1 - X) ^ k) (n := p - 1) fun k hk => ?_) (by have := hp.pos; omega)
  rw [mem_Icc] at hk
  have hd1 : (1 - X : (ZMod p)[X]).natDegree ≤ 1 :=
    le_trans (natDegree_sub_le _ _) (by simp [natDegree_X_le])
  calc (C ((k : ZMod p) ^ (i - 1)) * (1 - X : (ZMod p)[X]) ^ k).natDegree
      ≤ (C ((k : ZMod p) ^ (i - 1))).natDegree + ((1 - X : (ZMod p)[X]) ^ k).natDegree := natDegree_mul_le
    _ ≤ 0 + k * (1 - X : (ZMod p)[X]).natDegree := by
        rw [natDegree_C]; exact add_le_add le_rfl natDegree_pow_le
    _ ≤ k * 1 := by simpa using Nat.mul_le_mul_left k hd1
    _ ≤ p - 1 := by omega

private lemma mirRec_natDegree_le (p i : ℕ) : (mirRec p i).natDegree ≤ p := by
  unfold mirRec
  refine natDegree_sum_le_of_forall_le (s := Icc 1 (p - 1)) (f := fun k => C ((k : ZMod p) ^ (i - 1)) * X ^ (p - k) * (X - 1) ^ k) (n := p) fun k hk => ?_
  rw [mem_Icc] at hk
  have hd1 : (X - 1 : (ZMod p)[X]).natDegree ≤ 1 :=
    le_trans (natDegree_sub_le _ _) (by simp [natDegree_X_le])
  calc (C ((k : ZMod p) ^ (i - 1)) * X ^ (p - k) * (X - 1 : (ZMod p)[X]) ^ k).natDegree
      ≤ (C ((k : ZMod p) ^ (i - 1)) * X ^ (p - k)).natDegree + ((X - 1 : (ZMod p)[X]) ^ k).natDegree :=
        natDegree_mul_le
    _ ≤ ((C ((k : ZMod p) ^ (i - 1))).natDegree + (X ^ (p - k) : (ZMod p)[X]).natDegree) +
        k * (X - 1 : (ZMod p)[X]).natDegree := add_le_add natDegree_mul_le natDegree_pow_le
    _ ≤ (0 + (p - k)) + k * 1 := add_le_add (add_le_add (le_of_eq (natDegree_C _)) (natDegree_X_pow_le _)) (Nat.mul_le_mul_left _ hd1)
    _ = p := by omega

private lemma mirRec_coeff_p {p i : ℕ} (hp : Nat.Prime p) (hi2 : 2 ≤ i) (hi3 : i < p) :
    (mirRec p i).coeff p = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  unfold mirRec
  rw [finsetSum_coeff]
  have hterm : ∀ k ∈ Icc 1 (p - 1),
      (C ((k : ZMod p) ^ (i - 1)) * X ^ (p - k) * (X - 1) ^ k).coeff p = (k : ZMod p) ^ (i - 1) := by
    intro k hk
    rw [mem_Icc] at hk
    rw [mul_assoc, coeff_C_mul, mul_comm (X ^ (p - k)), coeff_mul_X_pow']
    simp only [show p - k ≤ p by omega, ↓reduceIte, show p - (p - k) = k by omega]
    have hlead : ((X - 1 : (ZMod p)[X]) ^ k).coeff k = 1 := by
      have hm : (X - 1 : (ZMod p)[X]).Monic := monic_X_sub_C 1
      have hdk : ((X - 1 : (ZMod p)[X]) ^ k).natDegree = k := by
        rw [hm.natDegree_pow, show (X - 1 : (ZMod p)[X]) = X - C 1 by simp, natDegree_X_sub_C, mul_one]
      have hcoeff : ((X - 1 : (ZMod p)[X]) ^ k).coeff ((X - 1 : (ZMod p)[X]) ^ k).natDegree = 1 := by
        rw [coeff_natDegree]; exact (hm.pow k).leadingCoeff
      rw [hdk] at hcoeff; exact hcoeff
    rw [hlead, mul_one]
  rw [Finset.sum_congr rfl hterm]
  exact sum_pow_zmod_eq_zero hp (by omega) (by omega)

private lemma mirRec_natDegree_lt {p i : ℕ} (hp : Nat.Prime p) (hi2 : 2 ≤ i) (hi3 : i < p) :
    (mirRec p i).natDegree < p := by
  have hle := mirRec_natDegree_le p i
  by_contra h
  have heq : (mirRec p i).natDegree = p := by omega
  have hlc := mirRec_coeff_p hp hi2 hi3
  have hlc' : (mirRec p i).coeff (mirRec p i).natDegree = 0 := by rwa [heq]
  rw [coeff_natDegree] at hlc'
  have hz : mirRec p i = 0 := leadingCoeff_eq_zero.mp hlc'
  rw [hz, natDegree_zero] at heq
  exact hp.ne_zero heq.symm

private lemma mir_eval_zero (p i : ℕ) : (mir p i X).eval 0 = 0 := by
  unfold mir
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  apply Finset.sum_eq_zero
  intro k hk; rw [mem_Icc] at hk
  simp [zero_pow (by omega : k ≠ 0)]

private lemma mir_eval_one {p i : ℕ} (hp : Nat.Prime p) (hi2 : 2 ≤ i) (hi3 : i < p) :
    (mir p i X).eval 1 = 0 := by
  unfold mir
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  exact sum_pow_zmod_eq_zero hp (by omega) (by omega)

private lemma mirRec_eval_zero {p i : ℕ} : (mirRec p i).eval 0 = 0 := by
  unfold mirRec
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]
  apply Finset.sum_eq_zero
  intro k hk; rw [mem_Icc] at hk
  simp [zero_pow (by omega : p - k ≠ 0)]

private lemma mirRec_eval_one {p i : ℕ} : (mirRec p i).eval 1 = 0 := by
  unfold mirRec
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one, sub_self]
  apply Finset.sum_eq_zero
  intro k hk; rw [mem_Icc] at hk
  simp [zero_pow (by omega : k ≠ 0)]

private lemma mir_comp (p i : ℕ) (Y : (ZMod p)[X]) :
    (mir p i X).comp Y = mir p i Y := by
  unfold mir
  simp only [Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp]

private lemma mir_one_sub_eval_zero {p i : ℕ} (hp : Nat.Prime p) (hi2 : 2 ≤ i) (hi3 : i < p) :
    (mir p i (1 - X)).eval 0 = 0 := by
  rw [← mir_comp, eval_comp]; simp [mir_eval_one hp hi2 hi3]

private lemma mir_one_sub_eval_one (p i : ℕ) :
    (mir p i (1 - X)).eval 1 = 0 := by
  rw [← mir_comp, eval_comp]; simp [mir_eval_zero]

private lemma X_mul_deriv_mir (p i : ℕ) (hi : 1 ≤ i) :
    X * derivative (mir p i X) = mir p (i + 1) X := by
  unfold mir
  simp only [derivative_sum, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow, Finset.mul_sum, map_natCast]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [mem_Icc] at hk
  rw [show i + 1 - 1 = (i - 1) + 1 by omega, pow_succ, map_mul]
  have hpow : (X : (ZMod p)[X]) * X ^ (k - 1) = X ^ k := by
    rw [mul_comm, ← pow_succ, show k - 1 + 1 = k by omega]
  calc X * (C ((k : ZMod p) ^ (i - 1)) * (C (k : ZMod p) * X ^ (k - 1)))
      = C ((k : ZMod p) ^ (i - 1)) * C (k : ZMod p) * (X * X ^ (k - 1)) := by ring
    _ = C ((k : ZMod p) ^ (i - 1)) * C (k : ZMod p) * X ^ k := by rw [hpow]

private lemma deriv_mir_one_sub (p i : ℕ) (hi : 1 ≤ i) :
    (1 - X) * derivative (mir p i (1 - X)) = -mir p (i + 1) (1 - X) := by
  have hd : derivative (mir p i (1 - X : (ZMod p)[X])) = -(derivative (mir p i X)).comp (1 - X) := by
    rw [← mir_comp, derivative_comp, derivative_sub, derivative_one, derivative_X, zero_sub,
      neg_one_mul]
  rw [hd]
  have h := congrArg (fun Q : (ZMod p)[X] => Q.comp (1 - X)) (X_mul_deriv_mir p i hi)
  simp only [mul_comp, X_comp, mir_comp] at h
  linear_combination -h

private lemma X_mul_Xm1_mul_deriv_mirRec (p i : ℕ) (hi : 1 ≤ i) :
    X * (X - 1) * derivative (mirRec p i) = mirRec p (i + 1) := by
  unfold mirRec
  rw [derivative_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [mem_Icc] at hk
  have hdk : derivative (C ((k : ZMod p) ^ (i - 1)) * X ^ (p - k) * (X - 1 : (ZMod p)[X]) ^ k) =
      C ((k : ZMod p) ^ (i - 1)) * C ((p - k : ℕ) : ZMod p) * X ^ (p - k - 1) * (X - 1) ^ k +
      C ((k : ZMod p) ^ (i - 1)) * X ^ (p - k) * (C (k : ZMod p) * (X - 1) ^ (k - 1)) := by
    rw [derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
      derivative_pow, derivative_sub, derivative_X, derivative_one, sub_zero, mul_one,
      map_natCast, map_natCast]; ring
  rw [hdk]
  have hpx : (X : (ZMod p)[X]) * X ^ (p - k - 1) = X ^ (p - k) := by
    rw [mul_comm, ← pow_succ, show p - k - 1 + 1 = p - k by omega]
  have hpm : ((X : (ZMod p)[X]) - 1) * (X - 1) ^ (k - 1) = (X - 1) ^ k := by
    rw [mul_comm, ← pow_succ, show k - 1 + 1 = k by omega]
  have hpk : C ((p - k : ℕ) : ZMod p) = -C (k : ZMod p) := by
    rw [Nat.cast_sub (by omega : k ≤ p), ZMod.natCast_self, zero_sub, map_neg]
  rw [show i + 1 - 1 = (i - 1) + 1 by omega, pow_succ, map_mul]
  calc X * (X - 1) *
        (C ((k : ZMod p) ^ (i - 1)) * C ((p - k : ℕ) : ZMod p) * X ^ (p - k - 1) * (X - 1) ^ k +
         C ((k : ZMod p) ^ (i - 1)) * X ^ (p - k) * (C (k : ZMod p) * (X - 1) ^ (k - 1)))
      = C ((k : ZMod p) ^ (i - 1)) * (-C (k : ZMod p)) * (X * X ^ (p - k - 1)) * (X - 1) * (X - 1) ^ k +
        C ((k : ZMod p) ^ (i - 1)) * C (k : ZMod p) * X * X ^ (p - k) * ((X - 1) * (X - 1) ^ (k - 1)) := by
          rw [hpk]; ring
    _ = C ((k : ZMod p) ^ (i - 1)) * C (k : ZMod p) * X ^ (p - k) * (X - 1) ^ k * (X - (X - 1)) := by
          rw [hpx, hpm]; ring
    _ = C ((k : ZMod p) ^ (i - 1)) * C (k : ZMod p) * X ^ (p - k) * (X - 1) ^ k := by ring

private lemma deriv_mir_pm1_eq {p : ℕ} (hp : Nat.Prime p) :
    derivative (mir p (p - 1) X) = (1 - X) ^ (p - 1) - X ^ (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : (1 - X) * derivative (mir p (p - 1) X) = 1 - X ^ (p - 1) := by
    unfold mir
    simp only [derivative_sum, derivative_C_mul, derivative_X_pow]
    have hterm : ∀ k ∈ Icc 1 (p - 1),
        C ((k : ZMod p) ^ (p - 1 - 1)) * (C (k : ZMod p) * X ^ (k - 1)) = X ^ (k - 1) := by
      intro k hk; rw [mem_Icc] at hk
      rw [← mul_assoc, ← map_mul, ← pow_succ, show p - 1 - 1 + 1 = p - 1 by have := hp.two_le; omega,
        zmod_pow_pm1 hp hk.1 hk.2, map_one, one_mul]
    rw [Finset.sum_congr rfl hterm]
    have hrew : ∑ k ∈ Icc 1 (p - 1), (X : (ZMod p)[X]) ^ (k - 1) =
        ∑ j ∈ range (p - 1), X ^ j := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_Icc] at hk; simp only [mem_range]; omega
      · intro k1 hk1 k2 hk2 heq; simp only [mem_Icc] at hk1 hk2; omega
      · intro j hj; simp only [mem_range] at hj; exact ⟨j + 1, by simp only [mem_Icc]; omega, by omega⟩
      · intro _ _; rfl
    rw [hrew, mul_neg_geom_sum]
  have h2 : (1 - X) * ((1 - X) ^ (p - 1) - X ^ (p - 1) : (ZMod p)[X]) = 1 - X ^ (p - 1) := by
    rw [mul_sub, ← pow_succ', show p - 1 + 1 = p by have := hp.two_le; omega, sub_pow_char, one_pow,
      sub_mul, one_mul, ← pow_succ', show p - 1 + 1 = p by have := hp.two_le; omega]
    ring
  have hne : (1 - X : (ZMod p)[X]) ≠ 0 := by
    intro h; have := congrArg (eval 0) h; simp at this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma mirRec_p_eq {p : ℕ} (hp : Nat.Prime p) :
    mirRec p p = X * (1 - X ^ (p - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  unfold mirRec
  have hterm : ∀ k ∈ Icc 1 (p - 1),
      C ((k : ZMod p) ^ (p - 1)) * X ^ (p - k) * (X - 1) ^ k = X ^ (p - k) * (X - 1) ^ k := by
    intro k hk; rw [mem_Icc] at hk
    rw [zmod_pow_pm1 hp hk.1 hk.2, map_one, one_mul]
  rw [Finset.sum_congr rfl hterm]
  have hfull : ∑ k ∈ range (p + 1), (X : (ZMod p)[X]) ^ (p - k) * (X - 1) ^ k =
      X ^ (p + 1) - (X - 1) ^ (p + 1) := by
    have h := geom_sum₂_mul (X : (ZMod p)[X]) (X - 1) (p + 1)
    have hsub : X - (X - 1 : (ZMod p)[X]) = 1 := by ring
    rw [hsub, mul_one] at h
    rw [← h]
    refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_range] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 heq; simp only [mem_range] at hk1 hk2; omega
    · intro i hi; simp only [mem_range] at hi; exact ⟨p - i, by simp only [mem_range]; omega, by omega⟩
    · intro k hk; simp only [mem_range] at hk; rw [show p + 1 - 1 - (p - k) = k by omega]
  have hsplit : ∑ k ∈ range (p + 1), (X : (ZMod p)[X]) ^ (p - k) * (X - 1) ^ k =
      X ^ p + (∑ k ∈ Icc 1 (p - 1), X ^ (p - k) * (X - 1) ^ k) + (X - 1) ^ p := by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hp1 : p = (p - 1) + 1 := by have := hp.two_le; omega
    have hsplit2 : ∑ k ∈ range p, (X : (ZMod p)[X]) ^ (p - k) * (X - 1) ^ k =
        X ^ p + ∑ k ∈ range (p - 1), X ^ (p - (k + 1)) * (X - 1) ^ (k + 1) := by
      rw [show (∑ k ∈ range p, (X : (ZMod p)[X]) ^ (p - k) * (X - 1) ^ k) =
          ∑ k ∈ range ((p - 1) + 1), (X : (ZMod p)[X]) ^ (p - k) * (X - 1) ^ k by rw [← hp1]]
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, pow_zero, mul_one]; ring
    have hmid : ∑ k ∈ range (p - 1), (X : (ZMod p)[X]) ^ (p - (k + 1)) * (X - 1) ^ (k + 1) =
        ∑ k ∈ Icc 1 (p - 1), X ^ (p - k) * (X - 1) ^ k := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_range] at hk; simp only [mem_Icc]; omega
      · intro _ _ _ _ heq; omega
      · intro k hk; simp only [mem_Icc] at hk; exact ⟨k - 1, by simp only [mem_range]; omega, by omega⟩
      · intro _ _; rfl
    rw [hsplit2, hmid]
  have hfp : (X - 1 : (ZMod p)[X]) ^ p = X ^ p - 1 := by
    rw [sub_pow_char, one_pow]
  have hfp1 : (X - 1 : (ZMod p)[X]) ^ (p + 1) = (X - 1) * (X ^ p - 1) := by
    rw [pow_succ', hfp]
  rw [hfull, hfp, hfp1] at hsplit
  have hxp : (X : (ZMod p)[X]) * X ^ (p - 1) = X ^ p := by
    rw [mul_comm, ← pow_succ, show p - 1 + 1 = p by have := hp.two_le; omega]
  linear_combination -hsplit + hxp

private lemma mir_sym1 {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    mir p (p - 1) (1 - X) = mir p (p - 1) X := by
  have : Fact p.Prime := ⟨hp⟩
  suffices h : mir p (p - 1) (1 - X) - mir p (p - 1) X = 0 by exact sub_eq_zero.mp h
  apply eq_zero_of_deg_lt_p hp
  · exact lt_of_le_of_lt (natDegree_sub_le _ _)
      (max_lt (mir_one_sub_natDegree_lt hp) (mir_natDegree_lt hp))
  · rw [derivative_sub, ← mir_comp, derivative_comp, derivative_sub, derivative_one,
      derivative_X, zero_sub, neg_one_mul, deriv_mir_pm1_eq hp]
    simp only [sub_comp, one_comp, pow_comp, X_comp]
    ring
  · simp only [eval_sub]; rw [mir_one_sub_eval_zero hp (by omega) (by omega), mir_eval_zero]; ring

private lemma mir_sym2 {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    -mirRec p (p - 1) = mir p (p - 1) X := by
  have : Fact p.Prime := ⟨hp⟩
  suffices h : -mirRec p (p - 1) - mir p (p - 1) X = 0 by exact sub_eq_zero.mp h
  apply eq_zero_of_deg_lt_p hp
  · exact lt_of_le_of_lt (natDegree_sub_le _ _)
      (max_lt (by rw [natDegree_neg]; exact mirRec_natDegree_lt hp (by omega) (by omega))
        (mir_natDegree_lt hp))
  · rw [derivative_sub, derivative_neg]
    have h1 := X_mul_Xm1_mul_deriv_mirRec p (p - 1) (by omega)
    rw [show p - 1 + 1 = p by omega, mirRec_p_eq hp] at h1
    have h2 : X * (1 - X) * derivative (mir p (p - 1) X) = X * (1 - X ^ (p - 1)) := by
      rw [deriv_mir_pm1_eq hp, mul_assoc,
        show (1 - X) * ((1 - X) ^ (p - 1) - X ^ (p - 1) : (ZMod p)[X]) = 1 - X ^ (p - 1) by
          rw [mul_sub, ← pow_succ', show p - 1 + 1 = p by omega, sub_pow_char, one_pow,
            sub_mul, one_mul, ← pow_succ', show p - 1 + 1 = p by omega]; ring]
    have hmul : X * (X - 1) * (-derivative (mirRec p (p - 1)) - derivative (mir p (p - 1) X)) = 0 := by
      linear_combination -h1 + h2
    have hne : X * (X - 1 : (ZMod p)[X]) ≠ 0 := by
      apply mul_ne_zero X_ne_zero
      intro h; have := congrArg (eval 0) h; simp at this
    exact (mul_eq_zero.mp hmul).resolve_left hne
  · simp only [eval_sub, eval_neg]; rw [mirRec_eval_zero, mir_eval_zero]; ring

private lemma mir_pm2_rel {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    mir p (p - 2) X = mir p (p - 2) (1 - X) + mirRec p (p - 2) := by
  have : Fact p.Prime := ⟨hp⟩
  suffices h : mir p (p - 2) X - mir p (p - 2) (1 - X) - mirRec p (p - 2) = 0 by
    linear_combination h
  apply eq_zero_of_deg_lt_p hp
  · refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ (mirRec_natDegree_lt hp (by omega) (by omega)))
    exact lt_of_le_of_lt (natDegree_sub_le _ _)
      (max_lt (mir_natDegree_lt hp) (mir_one_sub_natDegree_lt hp))
  · have h1 := X_mul_deriv_mir p (p - 2) (by omega)
    have h2 := deriv_mir_one_sub p (p - 2) (by omega)
    have h3 := X_mul_Xm1_mul_deriv_mirRec p (p - 2) (by omega)
    rw [show p - 2 + 1 = p - 1 by omega] at h1 h2 h3
    rw [mir_sym1 hp hp5] at h2
    rw [show mirRec p (p - 1) = -mir p (p - 1) X by linear_combination -(mir_sym2 hp hp5)] at h3
    have hmul : X * (X - 1) * (derivative (mir p (p - 2) X) -
        derivative (mir p (p - 2) (1 - X)) - derivative (mirRec p (p - 2))) = 0 := by
      linear_combination (X - 1) * h1 + X * h2 - h3
    have hne : X * (X - 1 : (ZMod p)[X]) ≠ 0 := by
      apply mul_ne_zero X_ne_zero
      intro h; have := congrArg (eval 0) h; simp at this
    rw [derivative_sub, derivative_sub]
    exact (mul_eq_zero.mp hmul).resolve_left hne
  · simp only [eval_sub]; rw [mir_one_sub_eval_zero hp (by omega) (by omega), mir_eval_zero, mirRec_eval_zero]; ring

private lemma mir_quad {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) : MirRel p := by
  have : Fact p.Prime := ⟨hp⟩
  unfold MirRel
  suffices h : mir p (p - 1) X ^ 2 -
      (-2 * X ^ p * mir p (p - 2) X - 2 * (1 - X ^ p) * mir p (p - 2) (1 - X)) = 0 by
    linear_combination h
  have hdeg : (mir p (p - 1) X ^ 2 -
      (-2 * X ^ p * mir p (p - 2) X - 2 * (1 - X ^ p) * mir p (p - 2) (1 - X))).natDegree < 2 * p := by
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
    · have := mir_natDegree_lt (p := p) (i := p - 1) hp
      calc (mir p (p - 1) X ^ 2).natDegree ≤ 2 * (mir p (p - 1) X).natDegree := natDegree_pow_le
        _ < 2 * p := by omega
    · refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
      · have := mir_natDegree_lt (p := p) (i := p - 2) hp
        calc (-2 * X ^ p * mir p (p - 2) X).natDegree
            ≤ (-2 * X ^ p : (ZMod p)[X]).natDegree + (mir p (p - 2) X).natDegree := natDegree_mul_le
          _ ≤ (p) + (mir p (p - 2) X).natDegree := by
              gcongr; calc (-2 * X ^ p : (ZMod p)[X]).natDegree
                ≤ (-2 : (ZMod p)[X]).natDegree + (X ^ p : (ZMod p)[X]).natDegree := natDegree_mul_le
                _ ≤ 0 + p := by rw [show (-2 : (ZMod p)[X]) = C (-2) by rw [map_neg, map_ofNat], natDegree_C]; exact add_le_add le_rfl (natDegree_X_pow_le p)
                _ = p := by omega
          _ < 2 * p := by omega
      · have := mir_one_sub_natDegree_lt (p := p) (i := p - 2) hp
        calc (2 * (1 - X ^ p) * mir p (p - 2) (1 - X)).natDegree
            ≤ (2 * (1 - X ^ p) : (ZMod p)[X]).natDegree + (mir p (p - 2) (1 - X)).natDegree := natDegree_mul_le
          _ ≤ p + (mir p (p - 2) (1 - X)).natDegree := by
              gcongr; calc (2 * (1 - X ^ p) : (ZMod p)[X]).natDegree
                ≤ (2 : (ZMod p)[X]).natDegree + (1 - X ^ p : (ZMod p)[X]).natDegree := natDegree_mul_le
                _ ≤ 0 + p := by
                    have h2 : (2 : (ZMod p)[X]) = C 2 := by rw [map_ofNat]
                    rw [h2, natDegree_C]
                    exact add_le_add le_rfl (le_trans (natDegree_sub_le _ _) (by simp))
                _ = p := by omega
          _ < 2 * p := by omega
  apply eq_zero_of_deg_lt_2p hp _ hdeg
  · have hd_xp : derivative (X ^ p : (ZMod p)[X]) = 0 := by
      rw [derivative_X_pow, ZMod.natCast_self, map_zero, zero_mul]
    have hd_oxp : derivative (1 - X ^ p : (ZMod p)[X]) = 0 := by
      rw [derivative_sub, derivative_one, hd_xp, sub_zero]
    have h1 := X_mul_deriv_mir p (p - 2) (by omega)
    have h2 := deriv_mir_one_sub p (p - 2) (by omega)
    rw [show p - 2 + 1 = p - 1 by omega] at h1 h2
    rw [mir_sym1 hp hp5] at h2
    have hoxp : (1 - X ^ p : (ZMod p)[X]) = (1 - X) ^ p := by rw [sub_pow_char, one_pow]
    have hxp : (X ^ p : (ZMod p)[X]) = X ^ (p - 1) * X := by
      rw [← pow_succ, show p - 1 + 1 = p by omega]
    have hoxp2 : (1 - X : (ZMod p)[X]) ^ p = (1 - X) ^ (p - 1) * (1 - X) := by
      rw [← pow_succ, show p - 1 + 1 = p by omega]
    rw [derivative_sub, derivative_pow, derivative_sub,
      derivative_mul, derivative_mul, derivative_mul, derivative_mul,
      show derivative (-2 : (ZMod p)[X]) = 0 by
        rw [show (-2 : (ZMod p)[X]) = C (-2) by rw [map_neg, map_ofNat], derivative_C],
      show derivative (2 : (ZMod p)[X]) = 0 by
        rw [show (2 : (ZMod p)[X]) = C 2 by rw [map_ofNat], derivative_C],
      hd_xp, hd_oxp]
    simp only [zero_mul, mul_zero, zero_add, add_zero]
    rw [deriv_mir_pm1_eq hp, show 2 - 1 = 1 by omega, pow_one, Nat.cast_ofNat, map_ofNat]
    have hR1 : X ^ p * derivative (mir p (p - 2) X) = X ^ (p - 1) * mir p (p - 1) X := by
      rw [hxp, mul_assoc, h1]
    have hR2 : (1 - X ^ p) * derivative (mir p (p - 2) (1 - X)) = -(1 - X) ^ (p - 1) * mir p (p - 1) X := by
      rw [hoxp, hoxp2, mul_assoc, h2]; ring
    linear_combination 2 * hR1 + 2 * hR2
  · simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_neg, zero_pow hp.ne_zero]; rw [mir_one_sub_eval_zero hp (by omega) (by omega), mir_eval_zero]; ring
  · simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_neg, one_pow, sub_self, zero_mul, mul_zero]; rw [mir_eval_one hp (by omega) (by omega), mir_eval_one hp (by omega) (by omega)]; ring

private lemma mir_cube_coeff_p {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    (mir p (p - 1) X ^ 3).coeff p = -2 * bernoulliMod p (p - 3) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [show mir p (p - 1) X ^ 3 = mir p (p - 1) X * mir p (p - 1) X * mir p (p - 1) X by ring]
  have hinv : ∀ k ∈ Icc 1 (p - 1), (k : ZMod p) ^ (p - 1 - 1) = (k : ZMod p)⁻¹ := by
    intro k hk; rw [mem_Icc] at hk
    exact zmod_pow_pm2 hp hk.1 hk.2
  have hf1 : mir p (p - 1) X = ∑ k ∈ Icc 1 (p - 1), C (k : ZMod p)⁻¹ * X ^ k := by
    unfold mir
    exact Finset.sum_congr rfl fun k hk => by rw [hinv k hk]
  rw [hf1]
  simp only [Finset.sum_mul, Finset.mul_sum, finsetSum_coeff]
  have hrew :
      ∀ a ∈ Icc 1 (p - 1), ∀ b ∈ Icc 1 (p - 1), ∀ c ∈ Icc 1 (p - 1),
        (C (a : ZMod p)⁻¹ * X ^ a * (C (b : ZMod p)⁻¹ * X ^ b) * (C (c : ZMod p)⁻¹ * X ^ c)).coeff p =
        if a + b + c = p then (a : ZMod p)⁻¹ * (b : ZMod p)⁻¹ * (c : ZMod p)⁻¹ else 0 := by
    intro a _ b _ c _
    have hm : C (a : ZMod p)⁻¹ * X ^ a * (C (b : ZMod p)⁻¹ * X ^ b) * (C (c : ZMod p)⁻¹ * X ^ c) =
        C ((a : ZMod p)⁻¹ * (b : ZMod p)⁻¹ * (c : ZMod p)⁻¹) * X ^ (a + b + c) := by
      simp only [map_mul, pow_add]; ring
    rw [hm, coeff_C_mul, coeff_X_pow]
    by_cases h : p = a + b + c
    · simp [h]
    · simp [h, Ne.symm h]
  have hsum1 :
      ∑ a ∈ Icc 1 (p - 1), ∑ b ∈ Icc 1 (p - 1), ∑ c ∈ Icc 1 (p - 1),
        (C (a : ZMod p)⁻¹ * X ^ a * (C (b : ZMod p)⁻¹ * X ^ b) * (C (c : ZMod p)⁻¹ * X ^ c)).coeff p =
      ∑ a ∈ Icc 1 (p - 1), ∑ b ∈ Icc 1 (p - 1 - a),
        (a : ZMod p)⁻¹ * (b : ZMod p)⁻¹ * (((p - a - b : ℕ) : ZMod p))⁻¹ := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [mem_Icc] at ha
    have hb_eq : ∀ b ∈ Icc 1 (p - 1),
        ∑ c ∈ Icc 1 (p - 1),
          (C (a : ZMod p)⁻¹ * X ^ a * (C (b : ZMod p)⁻¹ * X ^ b) * (C (c : ZMod p)⁻¹ * X ^ c)).coeff p =
        if b ≤ p - 1 - a then (a : ZMod p)⁻¹ * (b : ZMod p)⁻¹ * (((p - a - b : ℕ) : ZMod p))⁻¹ else 0 := by
      intro b hb; rw [mem_Icc] at hb
      rw [Finset.sum_congr rfl fun c hc => hrew a (mem_Icc.mpr ha) b (mem_Icc.mpr hb) c hc]
      by_cases hle : b ≤ p - 1 - a
      · simp only [hle, ↓reduceIte]
        rw [Finset.sum_eq_single (p - a - b)]
        · simp [show a + b + (p - a - b) = p by omega]
        · intro c _ hne; simp [show a + b + c ≠ p by omega]
        · intro hnot; rw [mem_Icc] at hnot; omega
      · simp only [hle, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro c hc; rw [mem_Icc] at hc; simp [show a + b + c ≠ p by omega]
    rw [Finset.sum_congr rfl hb_eq, ← Finset.sum_filter]
    congr 1; ext b; simp only [mem_filter, mem_Icc]; omega
  have hswap : ∀ x y z : (ZMod p)[X], x * y * z = z * y * x := fun x y z => by ring
  simp_rw [hswap (C _ * X ^ _) (C _ * X ^ _) (C _ * X ^ _)]
  rw [hsum1]
  have hinner : ∀ a ∈ Icc 1 (p - 1),
      ∑ b ∈ Icc 1 (p - 1 - a),
        (a : ZMod p)⁻¹ * (b : ZMod p)⁻¹ * (((p - a - b : ℕ) : ZMod p))⁻¹ =
      -2 * ((a : ZMod p) ^ 2)⁻¹ * ∑ b ∈ Icc 1 (p - 1 - a), (b : ZMod p)⁻¹ := by
    intro a ha; rw [mem_Icc] at ha
    have haz : (a : ZMod p) ≠ 0 := by
      intro h; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff a p).mp h); omega
    have hpf : ∀ b ∈ Icc 1 (p - 1 - a),
        (a : ZMod p)⁻¹ * (b : ZMod p)⁻¹ * (((p - a - b : ℕ) : ZMod p))⁻¹ =
        -((a : ZMod p) ^ 2)⁻¹ * ((b : ZMod p)⁻¹ + (((p - a - b : ℕ) : ZMod p))⁻¹) := by
      intro b hb; rw [mem_Icc] at hb
      have hbz : (b : ZMod p) ≠ 0 := by
        intro h; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff b p).mp h); omega
      have hcz : ((p - a - b : ℕ) : ZMod p) ≠ 0 := by
        intro h; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ p).mp h); omega
      have hsum : (b : ZMod p) + ((p - a - b : ℕ) : ZMod p) = -(a : ZMod p) := by
        have : b + (p - a - b) = p - a := by omega
        calc (b : ZMod p) + ((p - a - b : ℕ) : ZMod p)
            = ((p - a : ℕ) : ZMod p) := by rw [← Nat.cast_add, this]
          _ = -(a : ZMod p) := by
              rw [Nat.cast_sub (by omega : a ≤ p), ZMod.natCast_self, zero_sub]
      field_simp [haz, hbz, hcz]
      linear_combination hsum
    rw [Finset.sum_congr rfl hpf, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hsym : ∑ b ∈ Icc 1 (p - 1 - a), (((p - a - b : ℕ) : ZMod p))⁻¹ =
        ∑ b ∈ Icc 1 (p - 1 - a), (b : ZMod p)⁻¹ := by
      refine Finset.sum_bij (fun b _ => p - a - b) ?_ ?_ ?_ ?_
      · intro b hb; simp only [mem_Icc] at hb ⊢; omega
      · intro b1 hb1 b2 hb2 heq; simp only [mem_Icc] at hb1 hb2; omega
      · intro c hc; simp only [mem_Icc] at hc; exact ⟨p - a - c, by simp only [mem_Icc]; omega, by omega⟩
      · intro _ _; rfl
    rw [hsym]; ring
  rw [Finset.sum_congr rfl hinner, ← harmonic_weighted_sum_eq_bernoulli hp hp5, Finset.mul_sum]
  refine Finset.sum_bij (fun a _ => p - a) ?_ ?_ ?_ ?_
  · intro a ha; simp only [mem_Icc] at ha ⊢; omega
  · intro a1 ha1 a2 ha2 heq; simp only [mem_Icc] at ha1 ha2; omega
  · intro k hk; simp only [mem_Icc] at hk; exact ⟨p - k, by simp only [mem_Icc]; omega, by omega⟩
  · intro a ha
    rw [mem_Icc] at ha
    have hka : ((p - a : ℕ) : ZMod p) = -(a : ZMod p) := by
      rw [Nat.cast_sub (by omega : a ≤ p), ZMod.natCast_self, zero_sub]
    have hpow : ((p - a : ℕ) : ZMod p) ^ (p - 3) = ((a : ZMod p) ^ 2)⁻¹ := by
      rw [zmod_pow_pm3 hp (by omega) (by omega), hka, neg_sq]
    have hidx : p - a - 1 = p - 1 - a := by omega
    rw [hpow, hidx, mul_assoc]; congr 1; congr 1
    exact Finset.sum_congr rfl fun b hb => by
      rw [mem_Icc] at hb
      exact (zmod_pow_pm2 hp hb.1 (by omega)).symm

private lemma mir_cube {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    mir p (p - 1) X ^ 3 =
      6 * X ^ p * mir p (p - 3) X +
      6 * (1 - X ^ p) * mir p (p - 3) (1 - X) +
      6 * X ^ p * (1 - X ^ p) * mirRec p (p - 3) -
      2 * C (bernoulliMod p (p - 3)) * X ^ p * (1 - X ^ p) := by
  have : Fact p.Prime := ⟨hp⟩
  let Q : (ZMod p)[X] :=
    mir p (p - 1) X ^ 3 -
      (6 * X ^ p * mir p (p - 3) X +
       6 * (1 - X ^ p) * mir p (p - 3) (1 - X) +
       6 * X ^ p * (1 - X ^ p) * mirRec p (p - 3))
  have hdegQ : Q.natDegree < 3 * p := by
    have hd1 : (mir p (p - 1) X ^ 3).natDegree < 3 * p := by
      have := mir_natDegree_lt (p := p) (i := p - 1) hp
      calc (mir p (p - 1) X ^ 3).natDegree ≤ 3 * (mir p (p - 1) X).natDegree := natDegree_pow_le
        _ < 3 * p := by omega
    have hd2 : (6 * X ^ p * mir p (p - 3) X).natDegree < 3 * p := by
      have := mir_natDegree_lt (p := p) (i := p - 3) hp
      calc (6 * X ^ p * mir p (p - 3) X).natDegree
          ≤ (6 * X ^ p : (ZMod p)[X]).natDegree + (mir p (p - 3) X).natDegree := natDegree_mul_le
        _ ≤ p + (mir p (p - 3) X).natDegree := by
            gcongr
            have h6 : (6 : (ZMod p)[X]) = C 6 := by rw [map_ofNat]
            rw [h6]
            calc (C (6 : ZMod p) * X ^ p).natDegree
              ≤ (C (6 : ZMod p)).natDegree + (X ^ p : (ZMod p)[X]).natDegree := natDegree_mul_le
              _ ≤ 0 + p := add_le_add (le_of_eq (natDegree_C _)) (natDegree_X_pow_le p)
              _ = p := by omega
        _ < 3 * p := by omega
    have hd3 : (6 * (1 - X ^ p) * mir p (p - 3) (1 - X)).natDegree < 3 * p := by
      have := mir_one_sub_natDegree_lt (p := p) (i := p - 3) hp
      calc (6 * (1 - X ^ p) * mir p (p - 3) (1 - X)).natDegree
          ≤ (6 * (1 - X ^ p) : (ZMod p)[X]).natDegree + (mir p (p - 3) (1 - X)).natDegree := natDegree_mul_le
        _ ≤ p + (mir p (p - 3) (1 - X)).natDegree := by
            gcongr
            have h6 : (6 : (ZMod p)[X]) = C 6 := by rw [map_ofNat]
            rw [h6]
            calc (C (6 : ZMod p) * (1 - X ^ p)).natDegree
              ≤ (C (6 : ZMod p)).natDegree + (1 - X ^ p : (ZMod p)[X]).natDegree := natDegree_mul_le
              _ ≤ 0 + p := add_le_add (le_of_eq (natDegree_C _)) (le_trans (natDegree_sub_le _ _) (by simp))
              _ = p := by omega
        _ < 3 * p := by omega
    have hd4 : (6 * X ^ p * (1 - X ^ p) * mirRec p (p - 3)).natDegree < 3 * p := by
      have := mirRec_natDegree_lt (p := p) (i := p - 3) hp (by omega) (by omega)
      calc (6 * X ^ p * (1 - X ^ p) * mirRec p (p - 3)).natDegree
          ≤ (6 * X ^ p * (1 - X ^ p) : (ZMod p)[X]).natDegree + (mirRec p (p - 3)).natDegree := natDegree_mul_le
        _ ≤ 2 * p + (mirRec p (p - 3)).natDegree := by
            gcongr; calc (6 * X ^ p * (1 - X ^ p) : (ZMod p)[X]).natDegree
              ≤ (6 * X ^ p : (ZMod p)[X]).natDegree + (1 - X ^ p : (ZMod p)[X]).natDegree := natDegree_mul_le
              _ ≤ p + p := by
                  refine add_le_add ?_ (le_trans (natDegree_sub_le _ _) (by simp))
                  have h6 : (6 : (ZMod p)[X]) = C 6 := by rw [map_ofNat]
                  rw [h6]
                  calc (C (6 : ZMod p) * X ^ p).natDegree
                    ≤ (C (6 : ZMod p)).natDegree + (X ^ p : (ZMod p)[X]).natDegree := natDegree_mul_le
                    _ ≤ 0 + p := add_le_add (le_of_eq (natDegree_C _)) (natDegree_X_pow_le p)
                    _ = p := by omega
              _ = 2 * p := by omega
        _ < 3 * p := by omega
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hd1 ?_)
    exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt
      (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt hd2 hd3)) hd4)
  have hderQ : derivative Q = 0 := by
    have hd_xp : derivative (X ^ p : (ZMod p)[X]) = 0 := by
      rw [derivative_X_pow, ZMod.natCast_self, map_zero, zero_mul]
    have hd_oxp : derivative (1 - X ^ p : (ZMod p)[X]) = 0 := by
      rw [derivative_sub, derivative_one, hd_xp, sub_zero]
    have hd6 : derivative (6 : (ZMod p)[X]) = 0 := by
      rw [show (6 : (ZMod p)[X]) = C 6 by rw [map_ofNat], derivative_C]
    have h1 := X_mul_deriv_mir p (p - 3) (by omega)
    have h2 := deriv_mir_one_sub p (p - 3) (by omega)
    have h3 := X_mul_Xm1_mul_deriv_mirRec p (p - 3) (by omega)
    rw [show p - 3 + 1 = p - 2 by omega] at h1 h2 h3
    have hoxp : (1 - X ^ p : (ZMod p)[X]) = (1 - X) ^ p := by rw [sub_pow_char, one_pow]
    have hxp : (X ^ p : (ZMod p)[X]) = X ^ (p - 1) * X := by
      rw [← pow_succ, show p - 1 + 1 = p by omega]
    have hoxp2 : (1 - X : (ZMod p)[X]) ^ p = (1 - X) ^ (p - 1) * (1 - X) := by
      rw [← pow_succ, show p - 1 + 1 = p by omega]
    have hR1 : X ^ p * derivative (mir p (p - 3) X) = X ^ (p - 1) * mir p (p - 2) X := by
      rw [hxp, mul_assoc, h1]
    have hR2 : (1 - X ^ p) * derivative (mir p (p - 3) (1 - X)) = -(1 - X) ^ (p - 1) * mir p (p - 2) (1 - X) := by
      rw [hoxp, hoxp2, mul_assoc, h2]; ring
    have hR3 : X ^ p * (1 - X ^ p) * derivative (mirRec p (p - 3)) =
        -X ^ (p - 1) * (1 - X) ^ (p - 1) * mirRec p (p - 2) := by
      rw [hoxp, hxp, hoxp2]
      calc X ^ (p - 1) * X * ((1 - X) ^ (p - 1) * (1 - X)) * derivative (mirRec p (p - 3))
          = -X ^ (p - 1) * (1 - X) ^ (p - 1) * (X * (X - 1) * derivative (mirRec p (p - 3))) := by ring
        _ = -X ^ (p - 1) * (1 - X) ^ (p - 1) * mirRec p (p - 2) := by rw [h3]
    have hquad := mir_quad hp hp5
    unfold MirRel at hquad
    have hLHS : derivative (mir p (p - 1) X ^ 3) =
        -6 * (X ^ p * mir p (p - 2) X + (1 - X ^ p) * mir p (p - 2) (1 - X)) *
          derivative (mir p (p - 1) X) := by
      rw [derivative_pow, show 3 - 1 = 2 by omega, Nat.cast_ofNat, map_ofNat, hquad]; ring
    have hRHS : derivative (6 * X ^ p * mir p (p - 3) X +
        6 * (1 - X ^ p) * mir p (p - 3) (1 - X) +
        6 * X ^ p * (1 - X ^ p) * mirRec p (p - 3)) =
        6 * (X ^ (p - 1) * mir p (p - 2) X - (1 - X) ^ (p - 1) * mir p (p - 2) (1 - X) -
          X ^ (p - 1) * (1 - X) ^ (p - 1) * mirRec p (p - 2)) := by
      simp only [derivative_add, derivative_mul, hd6, hd_xp, hd_oxp, zero_mul, mul_zero,
        zero_add, add_zero]
      linear_combination 6 * hR1 + 6 * hR2 + 6 * hR3
    show derivative (mir p (p - 1) X ^ 3 - (6 * X ^ p * mir p (p - 3) X +
        6 * (1 - X ^ p) * mir p (p - 3) (1 - X) +
        6 * X ^ p * (1 - X ^ p) * mirRec p (p - 3))) = 0
    rw [derivative_sub, hLHS, hRHS]
    have hrec2 : mirRec p (p - 2) = mir p (p - 2) X - mir p (p - 2) (1 - X) := by
      linear_combination -(mir_pm2_rel hp hp5)
    rw [hrec2]
    have hfd : (1 - X) * derivative (mir p (p - 1) X) = 1 - X ^ (p - 1) := by
      rw [deriv_mir_pm1_eq hp, mul_sub, ← pow_succ', show p - 1 + 1 = p by omega, sub_pow_char, one_pow,
        sub_mul, one_mul, ← pow_succ', show p - 1 + 1 = p by omega]; ring
    have hid1 : 1 - (1 - X) ^ (p - 1) = -X * derivative (mir p (p - 1) X) := by
      have hmul : (1 - X) * (1 - (1 - X) ^ (p - 1) - (-X * derivative (mir p (p - 1) X))) = 0 := by
        have h1' : (1 - X : (ZMod p)[X]) * (1 - X) ^ (p - 1) = 1 - X ^ p := by
          rw [← pow_succ', show p - 1 + 1 = p by omega, sub_pow_char, one_pow]
        linear_combination -h1' + X * hfd + hxp
      have hne : (1 - X : (ZMod p)[X]) ≠ 0 := by intro h; have := congrArg (eval 0) h; simp at this
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)
    have hid2 : (1 - X) ^ (p - 1) * (1 - X ^ (p - 1)) = (1 - X ^ p) * derivative (mir p (p - 1) X) := by
      rw [hoxp, hoxp2, mul_assoc, hfd]
    linear_combination -6 * X ^ (p - 1) * mir p (p - 2) X * hid1
      + 6 * mir p (p - 2) (1 - X) * hid2
      - 6 * mir p (p - 2) X * derivative (mir p (p - 1) X) * hxp
  have hQ0 : Q.eval 0 = 0 := by
    simp only [Q, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_one, zero_pow hp.ne_zero]
    rw [mir_eval_zero, mir_eval_zero, mir_one_sub_eval_zero hp (by omega) (by omega), mirRec_eval_zero]; ring
  have hQ1 : Q.eval 1 = 0 := by
    simp only [Q, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_one, one_pow, sub_self]
    rw [mir_eval_one hp (by omega) (by omega), mir_eval_one hp (by omega) (by omega), mir_one_sub_eval_one, mirRec_eval_one]; ring
  have hQeq := eq_mul_xp_1mxp_of_deg_lt_3p hp Q hdegQ hderQ hQ0 hQ1
  have hQcp : Q.coeff p = -2 * bernoulliMod p (p - 3) := by
    have hRHS_p : (6 * X ^ p * mir p (p - 3) X +
        6 * (1 - X ^ p) * mir p (p - 3) (1 - X) +
        6 * X ^ p * (1 - X ^ p) * mirRec p (p - 3)).coeff p = 0 := by
      rw [coeff_add, coeff_add]
      have h6 : (6 : (ZMod p)[X]) = C 6 := by rw [map_ofNat]
      have h1 : (6 * X ^ p * mir p (p - 3) X).coeff p = 0 := by
        rw [mul_assoc, h6, coeff_C_mul, mul_comm (X ^ p), coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self,
          coeff_zero_eq_eval_zero, mir_eval_zero, mul_zero]
      have h2 : (6 * (1 - X ^ p) * mir p (p - 3) (1 - X)).coeff p = 0 := by
        have hrew : 6 * (1 - X ^ p) * mir p (p - 3) (1 - X) =
            C 6 * mir p (p - 3) (1 - X) - C 6 * (mir p (p - 3) (1 - X) * X ^ p) := by rw [h6]; ring
        rw [hrew, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self,
          coeff_eq_zero_of_natDegree_lt (mir_one_sub_natDegree_lt (p := p) (i := p - 3) hp),
          coeff_zero_eq_eval_zero, mir_one_sub_eval_zero hp (by omega) (by omega), mul_zero, sub_self]
      have h3 : (6 * X ^ p * (1 - X ^ p) * mirRec p (p - 3)).coeff p = 0 := by
        have hrew : 6 * X ^ p * (1 - X ^ p) * mirRec p (p - 3) =
            C 6 * (mirRec p (p - 3) * X ^ p) - C 6 * ((mirRec p (p - 3) * X ^ p) * X ^ p) := by rw [h6]; ring
        rw [hrew, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self,
          coeff_zero_eq_eval_zero, mirRec_eval_zero, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero]
        right
        rw [coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, coeff_mul_X_pow', if_neg (by omega)]
      rw [h1, h2, h3, add_zero, add_zero]
    simp only [Q, coeff_sub, hRHS_p, sub_zero]
    exact mir_cube_coeff_p hp hp5
  rw [hQcp, map_mul, map_neg, show C (2 : ZMod p) = 2 by rw [map_ofNat]] at hQeq
  linear_combination hQeq

end OMA.P_mo_223803_c2

theorem OMA.solution : type_of% @OMA.S_mo_223803_c2.main := by
  intro p hp hp5
  exact ⟨OMA.P_mo_223803_c2.pInt_bernoulli hp (p - 3) (by omega),
    OMA.P_mo_223803_c2.mir_sym1 hp hp5,
    OMA.P_mo_223803_c2.mir_sym2 hp hp5,
    OMA.P_mo_223803_c2.mir_quad hp hp5,
    OMA.P_mo_223803_c2.mir_cube hp hp5⟩
