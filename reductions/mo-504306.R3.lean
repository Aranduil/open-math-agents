import OMAStatements.S_mo_504306
import Mathlib

open Polynomial Matrix Finset

namespace OMA.R_mo_504306_R3

/-- 整数点满足一组固定的仿射关系时，寻找同时满足齐次关系和各素数幂整除条件的短向量。 -/
def H1 : Prop :=
  ∀ (n : ℕ) (J : Type) [Fintype J] (a : J → Fin n → ℤ) (b : J → ℤ),
    ∃ H : ℕ, n ≤ 3 → ∀ (x : Fin n ⊕ J → ℤ) (B : ℕ), (∀ i, (x i).natAbs ≤ B) →
      (∃ i, H < (x i).natAbs) →
      (∀ j, (∑ i, x (.inl i) * a j i) - x (.inr j) = b j) →
      ∃ v : Fin n ⊕ J → ℤ, v ≠ 0 ∧ (∀ i, (v i).natAbs ≤ B ^ 5) ∧
        (∀ j, (∑ i, v (.inl i) * a j i) - v (.inr j) = 0) ∧
        ∀ (i : Fin n ⊕ J) (p k : ℕ), p.Prime → p^(k+1) ∣ (x i).natAbs → p^k ∣ (v i).natAbs

/-- 把不可约因子的整除性估计转化为窗口中不同横坐标的数量上界。 -/
def H2 : Prop :=
  (∀ D : ℕ, ∃ K : ℕ, 1 ≤ K ∧
    ∀ (f : ℤ[X]) (B : ℕ), f.Monic → Irreducible f → f.natDegree ≤ 3 →
      1 ≤ B → (∀ i, (f.coeff i).natAbs ≤ B) →
      ∃ q : ℤ[X], q ≠ 0 ∧ q.natDegree < f.natDegree ∧
        (∀ i, (q.coeff i).natAbs ≤ K * B ^ 5) ∧
        ∀ (t : Fin D) (z : ℤ), f.eval (t.val : ℤ) ∣ z ^ 2 →
          f.eval (t.val : ℤ) ∣ z * q.eval (t.val : ℤ)) →
  ∀ D : ℕ, ∃ H : ℕ, ∀ A B c : ℤ, H ≤ max A.natAbs B.natAbs →
      4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
      ∀ s : Finset (Fin D), (∀ t ∈ s, ∃ y : ℤ,
        y ^ 2 = (c + t.val) ^ 3 + A * (c + t.val) + B) → s.card ≤ 906

lemma tangent_dvd {m u z : ℤ}
    (drop : ∀ p k : ℕ, p.Prime → p^(k+1) ∣ m.natAbs → p^k ∣ u.natAbs)
    (h : m ∣ z^2) : m ∣ z*u := by
  have hs := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_pow] at hs
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_mul, Nat.dvd_iff_prime_pow_dvd_dvd]
  rintro p (_ | k) hp hd
  · simp
  have hz := hp.dvd_of_dvd_pow ((dvd_pow_self p k.succ_ne_zero).trans (hd.trans hs))
  rw [pow_succ']
  exact mul_dvd_mul hz (drop p k hp hd)

lemma variation_of_tangents (ht : H1) :
  ∀ D : ℕ, ∃ K : ℕ, 1 ≤ K ∧
    ∀ (f : ℤ[X]) (B : ℕ), f.Monic → Irreducible f → f.natDegree ≤ 3 →
      1 ≤ B → (∀ i, (f.coeff i).natAbs ≤ B) →
      ∃ q : ℤ[X], q ≠ 0 ∧ q.natDegree < f.natDegree ∧
        (∀ i, (q.coeff i).natAbs ≤ K * B ^ 5) ∧
        ∀ (t : Fin D) (z : ℤ), f.eval (t.val : ℤ) ∣ z ^ 2 →
          f.eval (t.val : ℤ) ∣ z * q.eval (t.val : ℤ) := by
  classical
  intro D
  let a (n : ℕ) (t : Fin D) (i : Fin n) := (t.val : ℤ)^i.val
  let b (n : ℕ) (t : Fin D) := -((t.val : ℤ)^n)
  choose H hH using fun n : ℕ => ht n _ (a n) (b n)
  let T := (range 4).sup H
  let L := 1 + ∑ i ∈ range 4, D^i
  have hL : 1 ≤ L := Nat.le_add_right _ _
  refine ⟨T.factorial + L^5, Nat.le_add_right_of_le (Nat.factorial_pos T), ?_⟩
  intro f B hm hi hd hB hc
  let n := f.natDegree
  have hn : 0 < n := hm.natDegree_pos_of_not_isUnit hi.not_isUnit
  let x : Fin n ⊕ Fin D → ℤ :=
    Sum.elim (fun i => f.coeff i.val) (fun t => f.eval (t.val : ℤ))
  have size (j) : (x j).natAbs ≤ L * B := by
    rcases j with i | t
    · exact (hc i.val).trans (Nat.le_mul_of_pos_left B hL)
    change (f.eval _).natAbs ≤ _
    rw [eval_eq_sum_range]
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ range (f.natDegree + 1), D^i * B := sum_le_sum fun i _ => by
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, mul_comm]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left t.isLt.le _) (hc _)
      _ ≤ L * B := by
        rw [← Finset.sum_mul]
        exact Nat.mul_le_mul_right _ ((sum_le_sum_of_subset (range_mono (by omega :
          f.natDegree + 1 ≤ 4))).trans (Nat.le_add_left _ _))
  by_cases small : ∀ i, (x i).natAbs ≤ T
  · refine ⟨C (T.factorial : ℤ), C_ne_zero.mpr (by exact_mod_cast (Nat.factorial_pos T).ne'),
      by rwa [natDegree_C], ?_, ?_⟩
    · intro i
      rw [coeff_C]
      split
      · rw [Int.natAbs_natCast]
        exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (pow_pos hB _))
      · exact Nat.zero_le _
    intro t z hz
    rw [eval_C]
    by_cases hzero : f.eval (t.val : ℤ) = 0
    · rw [hzero, zero_dvd_iff, sq_eq_zero_iff] at hz
      simp [hz]
    apply dvd_mul_of_dvd_right
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast]
    exact Nat.dvd_factorial (Int.natAbs_pos.mpr hzero) (small (.inr t))
  push Not at small
  obtain ⟨j,hj⟩ := small
  have high : H n < (x j).natAbs :=
    lt_of_le_of_lt (le_sup (f := H) (mem_range.mpr (by omega : n < 4))) hj
  have eqn (t : Fin D) : (∑ i, x (.inl i) * a n t i) - x (.inr t) = b n t := by
    change (∑ i : Fin n, f.coeff i.val * (t.val : ℤ)^i.val) - f.eval _ = _
    rw [eval_eq_sum_range, sum_range_succ, hm.coeff_natDegree, one_mul,
      ← Fin.sum_univ_eq_sum_range]
    dsimp [n, b]
    ring
  obtain ⟨v,hv,sz,lin,drop⟩ := hH n hd x (L*B) size ⟨j,high⟩ eqn
  let w (i : Fin n) := v (.inl i)
  let q := Polynomial.ofFn n w
  have dq : q.natDegree < n := ofFn_natDegree_lt hn w
  have value (t : Fin D) : q.eval (t.val : ℤ) = v (.inr t) := by
    rw [eval_eq_sum_range' dq, ← Fin.sum_univ_eq_sum_range]
    have h := lin t
    rw [sub_eq_zero] at h
    simpa [q, ofFn_coeff_eq_val_of_lt, w] using h
  refine ⟨q, ?_, dq, ?_, fun t z hz => ?_⟩
  · intro he
    apply hv
    funext i
    rcases i with i | t
    · have e : w = 0 := injective_ofFn n (he.trans (map_zero _).symm)
      exact congrFun e i
    · simpa [he] using (value t).symm
  · intro i
    by_cases h : i < n
    · rw [show q.coeff i = w ⟨i,h⟩ from ofFn_coeff_eq_val_of_lt w h]
      refine (sz (.inl ⟨i,h⟩)).trans ?_
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact Nat.zero_le _
  rw [value]
  exact tangent_dvd (drop (.inr t)) hz

open OMA.S_mo_504306

-- The block colouring below is adapted from @bigdegenenergy's
-- reductions/mo-504306.R2.lean in lefttosolve2/open-math-agents (Apache-2.0).
private theorem quotient_eq_of_close {x z W : ℤ} (hW : 0 < W)
    (hpar : x / W % 2 = z / W % 2) (hclose : (x - z).natAbs < W.toNat) :
    x / W = z / W := by
  have hx := Int.ediv_mul_add_emod x W
  have hz := Int.ediv_mul_add_emod z W
  have hxr := Int.emod_nonneg x hW.ne'
  have hzr := Int.emod_nonneg z hW.ne'
  have hxr' := Int.emod_lt_of_pos x hW
  have hzr' := Int.emod_lt_of_pos z hW
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have hgap : x / W + 2 ≤ z / W := by omega
    have hm := mul_le_mul_of_nonneg_right hgap hW.le
    rw [add_mul] at hm
    omega
  · have hgap : z / W + 2 ≤ x / W := by omega
    have hm := mul_le_mul_of_nonneg_right hgap hW.le
    rw [add_mul] at hm
    omega

private theorem same_sign_eq {y z : ℤ} (hs : (0 ≤ y ↔ 0 ≤ z))
    (he : y ^ 2 = z ^ 2) : y = z := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · exact h
  · omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_504306.main := by
  intro ht hw
  classical
  let k : ℕ := 906
  have hk : 0 < k := by decide
  let Colors := Bool × Fin 2 × Fin k
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  refine ⟨Fintype.card Colors, Fintype.card_pos, ?_⟩
  intro D
  by_cases hD : D = 0
  · subst D
    exact ⟨0, fun A B _ _ _ => ⟨fun _ => Fintype.equivFin Colors (false, 0, ⟨0, by omega⟩), by simp⟩⟩
  obtain ⟨H, hH⟩ := hw (variation_of_tangents ht) D
  refine ⟨H, ?_⟩
  intro A B hheight hdisc _
  let W : ℤ := D
  have hW : 0 < W := by dsimp [W]; omega
  let block (q : ℤ) : Finset (Fin D) :=
    Finset.univ.filter (fun t : Fin D => ∃ y : ℤ, 0 ≤ y ∧
      y ^ 2 = (q * W + t.val) ^ 3 + A * (q * W + t.val) + B)
  have mem_block (q : ℤ) (t : Fin D) : t ∈ block q ↔
      ∃ y : ℤ, 0 ≤ y ∧ y ^ 2 = (q * W + (t.val : ℤ)) ^ 3 + A * (q * W + t.val) + B := by
    simp [block]
  have bound (q : ℤ) : (block q).card ≤ k := by
    apply hH A B (q * W) hheight hdisc
    intro t ht
    obtain ⟨y, -, hy⟩ := (mem_block _ _).mp ht
    exact ⟨y, hy⟩
  let index (q : ℤ) (t : block q) : Fin k :=
    Fin.castLE (bound q) ((block q).equivFin t)
  have index_inj (q : ℤ) : Function.Injective (index q) := by
    intro s t he
    apply (block q).equivFin.injective
    apply Fin.ext
    exact congrArg (fun i : Fin k => i.val) he
  let rem (x : ℤ) : Fin D := ⟨(x % W).toNat, by
    have hn := Int.emod_nonneg x hW.ne'
    have hl := Int.emod_lt_of_pos x hW
    change (x % W).toNat < W.toNat
    omega⟩
  have rem_val (x : ℤ) : ((rem x).val : ℤ) = x % W :=
    Int.toNat_of_nonneg (Int.emod_nonneg x hW.ne')
  let pointRem (P : IntegralPoints A B) : block (P.val.1 / W) :=
    ⟨rem P.val.1, by
      apply (mem_block _ _).2
      rw [rem_val, Int.ediv_mul_add_emod]
      have hp : P.val.2 ^ 2 = P.val.1 ^ 3 + A * P.val.1 + B := P.property
      by_cases hy : 0 ≤ P.val.2
      · exact ⟨_, hy, hp⟩
      · exact ⟨-P.val.2, by omega, by simpa using hp⟩⟩
  let parity (x : ℤ) : Fin 2 := ⟨(x / W % 2).toNat, by omega⟩
  have parity_val (x : ℤ) : ((parity x).val : ℤ) = x / W % 2 :=
    Int.toNat_of_nonneg (by omega)
  let color (P : IntegralPoints A B) : Colors :=
    (decide (0 ≤ P.val.2), parity P.val.1, index (P.val.1 / W) (pointRem P))
  refine ⟨fun P => Fintype.equivFin Colors (color P), ?_⟩
  intro P Q hne hcolor
  have hc := (Fintype.equivFin Colors).injective hcolor
  by_contra hgap
  have hpar : parity P.val.1 = parity Q.val.1 :=
    congrArg (fun c : Colors => c.2.1) hc
  have hpar' := congrArg (fun t : Fin 2 => (t.val : ℤ)) hpar
  rw [parity_val, parity_val] at hpar'
  have hb := quotient_eq_of_close hW hpar' (show _ < W.toNat by
    dsimp [W]; omega)
  have hi : index (P.val.1 / W) (pointRem P) = index (Q.val.1 / W) (pointRem Q) :=
    congrArg (fun c : Colors => c.2.2) hc
  have rem_eq {p q : ℤ} (s : block p) (t : block q) (he : p = q)
      (hi : index p s = index q t) : s.val = t.val := by
    subst q
    exact congrArg Subtype.val (index_inj p hi)
  have hr : rem P.val.1 = rem Q.val.1 := rem_eq (pointRem P) (pointRem Q) hb hi
  have hv := congrArg (fun t : Fin D => (t.val : ℤ)) hr
  rw [rem_val, rem_val] at hv
  have hx : P.val.1 = Q.val.1 := by
    rw [← Int.ediv_mul_add_emod P.val.1 W, ← Int.ediv_mul_add_emod Q.val.1 W, hb, hv]
  have hy : P.val.2 = Q.val.2 := by
    apply same_sign_eq
    · have hs : decide (0 ≤ P.val.2) = decide (0 ≤ Q.val.2) :=
        congrArg (fun c : Colors => c.1) hc
      simpa only [decide_eq_decide] using hs
    · have hp : P.val.2 ^ 2 = _ := P.property
      have hq : Q.val.2 ^ 2 = _ := Q.property
      rw [hp, hq, hx]
  exact hne (Subtype.ext (Prod.ext hx hy))

end OMA.R_mo_504306_R3
