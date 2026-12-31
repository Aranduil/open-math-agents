import OMAReductions.R_oeis_a108069_R3_H1_R2_H2_R1_H2_R1_H2_R1

-- Step oeis-a108069.R3.H1.R2.H2.R1.H2.R1.H2.R1.H1
-- Credit: @BAIPIAOKER
-- Source: OEIS A108069 and the ordered triples in reduction R3.
/- The interval in H1 is empty in view of the lower bound 21! on n.
We discard both lower bounds on n and prove a restriction for every n.

Write a! w! = b! v! = c! u!, p = w-v, q = v-u. On cancellation,
A = (a+1)...b equals P(v), where P(X) = (X+1)...(X+p), while
B = (b+1)...c equals v(v-1)...(v-q+1). Eliminate v by testing
B | ∏_{0 ≤ s < q} (A - P(s)). Each v-s divides its own factor,
so this retains multiplicities even when the divisors share primes.
A second evaluation uses v = u + q. Thus u divides both
A - P(q) and B - q!, so their positive gcd G gives A ≤ P(G+q).
Both tests take just five inputs a,b,c,p,q and have no size limit. -/

namespace FactorialElimination

def block (x k : ℕ) : ℕ := (x + 1).ascFactorial k

def probe (A p : ℕ) : ℕ → ℕ
  | 0 => 1
  | q + 1 => (A - block q p) * probe A p q

private theorem strict {x y p : ℕ} (h : x < y) (hp : 0 < p) :
    block x p < block y p := by
  cases p with
  | zero => omega
  | succ k =>
    unfold block
    rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]
    exact (Nat.mul_lt_mul_of_pos_right (show x + 1 + k < y + 1 + k by omega)
      (Nat.ascFactorial_pos x k)).trans_le
        (Nat.mul_le_mul_left _ (Nat.ascFactorial_le k (by omega)))

private theorem longer (x : ℕ) {j k : ℕ} (h : j ≤ k) : block x j ≤ block x k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    apply ih.trans
    unfold block
    rw [Nat.ascFactorial_succ]
    exact Nat.le_mul_of_pos_left _ (by omega)

private theorem join {x y : ℕ} (h : x ≤ y) :
    x.factorial * block x (y-x) = y.factorial := by
  unfold block
  rw [Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le h]

private theorem cancel {x y z t : ℕ} (hxy : x ≤ y) (hzt : z ≤ t)
    (eq : x.factorial * t.factorial = y.factorial * z.factorial) :
    block x (y-x) = block z (t-z) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos x) (Nat.factorial_pos z))
  calc
    _ = x.factorial * block x (y-x) * z.factorial := by ac_rfl
    _ = y.factorial * z.factorial := by rw [join hxy]
    _ = x.factorial * t.factorial := eq.symm
    _ = x.factorial * (z.factorial * block z (t-z)) := by rw [join hzt]
    _ = _ := (Nat.mul_assoc ..).symm

private theorem congruent {x y m : ℕ} (h : Nat.ModEq m x y) (p : ℕ) :
    Nat.ModEq m (block x p) (block y p) := by
  induction p with
  | zero => exact Nat.ModEq.refl 1
  | succ k ih => exact ((h.add_right 1).add_right k).mul ih

private theorem product_test {v p : ℕ} (hp : 0 < p) (q : ℕ) (h : q ≤ v) :
    0 < probe (block v p) p q ∧ v.descFactorial q ∣ probe (block v p) p q := by
  induction q with
  | zero => exact ⟨Nat.zero_lt_one, dvd_refl 1⟩
  | succ s ih =>
    have hs : s < v := by omega
    obtain ⟨pos, div⟩ := ih hs.le
    have hm : Nat.ModEq (v-s) s v := (Nat.modEq_iff_dvd' hs.le).mpr (dvd_refl _)
    have ht := strict hs hp
    rw [probe, Nat.descFactorial_succ]
    exact ⟨Nat.mul_pos (Nat.sub_pos_of_lt ht) pos,
      Nat.mul_dvd_mul ((Nat.modEq_iff_dvd' ht.le).mp (congruent hm p)) div⟩

def bound (A B p q : ℕ) : ℕ :=
  Nat.gcd (A - block q p) (B - block 0 q)

theorem bound_spec {u p q : ℕ} (hu : 0 < u) (hp : 0 < p) :
    u ∣ bound (block (u+q) p) (block u q) p q ∧
    u ≤ bound (block (u+q) p) (block u q) p q := by
  have hm : Nat.ModEq u 0 u := (dvd_refl u).zero_modEq_nat
  have h := congruent (hm.add_right q) p
  rw [Nat.zero_add] at h
  have hd := Nat.dvd_gcd h.dvd' (congruent hm q).dvd'
  refine ⟨hd, Nat.le_of_dvd ?_ hd⟩
  exact Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt (strict (by omega) hp))

def Pass (a b c p q : ℕ) : Prop :=
  let A := block a (b-a)
  let B := block b (c-b)
  block (c+q) p ≤ A ∧ block c q ≤ B ∧ 0 < probe A p q ∧
    B ∣ probe A p q ∧ A ≤ block (bound A B p q + q) p

instance (a b c p q : ℕ) : Decidable (Pass a b c p q) := by
  unfold Pass
  infer_instance

theorem eliminate {a w b v c u : ℕ} (hab : a < b) (hbc : b < c) (hcu : c ≤ u)
    (huv : u < v) (hvw : v < w)
    (h₁ : a.factorial * w.factorial = b.factorial * v.factorial)
    (h₂ : b.factorial * v.factorial = c.factorial * u.factorial) :
    w-v < b-a ∧ v-u < c-b ∧ Pass a b c (w-v) (v-u) := by
  have hA := cancel hab.le hvw.le h₁
  have hB := cancel hbc.le huv.le h₂
  refine ⟨?_, ?_, ?_⟩
  · by_contra he
    have ht := strict (x := a) (y := v) (p := b-a) (by omega) (by omega)
    exact (ht.trans_le (longer v (Nat.le_of_not_gt he))).ne hA
  · by_contra he
    have ht := strict (x := b) (y := u) (p := c-b) (by omega) (by omega)
    exact (ht.trans_le (longer u (Nat.le_of_not_gt he))).ne hB
  · unfold Pass
    rw [hA, hB]
    refine ⟨Nat.ascFactorial_le _ (by omega), Nat.ascFactorial_le _ (by omega), ?_⟩
    have hd := Nat.add_descFactorial_eq_ascFactorial u (v-u)
    rw [Nat.add_sub_of_le huv.le] at hd
    have hr := product_test (v := v) (p := w-v) (by omega) (v-u) (by omega)
    rw [hd] at hr
    refine ⟨hr.1, hr.2, ?_⟩
    have hb := (bound_spec (u := u) (p := w-v) (q := v-u) (by omega) (by omega)).2
    rw [Nat.add_sub_of_le huv.le] at hb
    exact Nat.ascFactorial_le _ (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem table :
    ∀ (c : Fin 16) (b : Fin c.val) (a : Fin b.val)
      (p : Fin (b.val-a.val)) (q : Fin (c.val-b.val)),
      0 < a.val → 0 < p.val → 0 < q.val → ¬ Pass a.val b.val c.val p.val q.val := by
  decide +kernel

theorem lower_bound {a w b v c u : ℕ} (ha : 1 ≤ a)
    (hab : a < b) (hbc : b < c) (hcu : c ≤ u) (huv : u < v) (hvw : v < w)
    (h₁ : a.factorial * w.factorial = b.factorial * v.factorial)
    (h₂ : b.factorial * v.factorial = c.factorial * u.factorial) : 16 ≤ c := by
  obtain ⟨hp, hq, test⟩ := eliminate hab hbc hcu huv hvw h₁ h₂
  by_contra he
  exact table ⟨c, by omega⟩ ⟨b, hbc⟩ ⟨a, hab⟩ ⟨w-v, hp⟩ ⟨v-u, hq⟩
    ha (Nat.sub_pos_of_lt hvw) (Nat.sub_pos_of_lt huv) test

end FactorialElimination

theorem OMA.solution : OMA.R_oeis_a108069_R3_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n a w b v c u _ hsmall _ ha hab hbc hcu huv hvw E₁ E₂ E₃
  have low := FactorialElimination.lower_bound ha hab hbc hcu huv hvw
    (E₁.trans E₂.symm) (E₂.trans E₃.symm)
  have h : Nat.factorial 16 * Nat.factorial 16 ≤ n := by
    rw [← E₃]
    exact Nat.mul_le_mul (Nat.factorial_le low) (Nat.factorial_le (low.trans hcu))
  exact (by decide : 1200 < Nat.factorial 16 * Nat.factorial 16).not_ge (h.trans hsmall)
