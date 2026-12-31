import OMAStatements.S_mo_302273_c2

namespace OMA
section alg
open Finset Polynomial

/-- `(1 - X)^p (1 + X)^q`. -/
noncomputable def ph (p q : ℕ) : ℤ[X] := (1 - X) ^ p * (1 + X) ^ q

def ee : ℕ → ℤ
  | 0 => 1
  | n + 1 => ∑ i : Fin (n + 1), ((n - i : ℕ) : ℤ) * ((2 * n + 2).choose (2 * i) : ℤ) * ee i

/-- The value attached to a column that separates the later entries into `p` and `2N - p`. -/
noncomputable def hh (N p : ℕ) : ℤ :=
  ∑ i ∈ range (N + 1), ee i * (ph p (2 * N - p)).coeff (2 * (N - i))

lemma ph_symm (p q k : ℕ) : (ph p q).coeff (2 * k) = (ph q p).coeff (2 * k) := by
  have h : ph q p = (ph p q).comp (-X) := by
    simp only [ph, mul_comp, pow_comp, sub_comp, add_comp, one_comp, X_comp]
    ring
  rw [h, show (-X : ℤ[X]) = C (-1) * X by simp, comp_C_mul_X_coeff]
  simp

lemma hh_symm (N p q : ℕ) (h : p + q = 2 * N) : hh N p = hh N q := by
  refine sum_congr rfl fun i _ => ?_
  rw [show 2 * N - p = q by omega, show 2 * N - q = p by omega, ph_symm]

lemma hh_diff (N p : ℕ) (h : p ≤ 2 * N) :
    hh (N + 1) (p + 2) - 2 * hh (N + 1) (p + 1) + hh (N + 1) p = 4 * hh N p := by
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le h
  have key : ph (p + 2) q - 2 * ph (p + 1) (q + 1) + ph p (q + 2) = 4 * (ph p q * X ^ 2) := by
    simp only [ph]; ring
  have kc : ∀ k, (ph (p + 2) q).coeff k - 2 * (ph (p + 1) (q + 1)).coeff k + (ph p (q + 2)).coeff k
      = 4 * (ph p q * X ^ 2).coeff k := fun k => by
    have := congrArg (fun P => coeff P k) key
    simpa only [coeff_sub, coeff_add, coeff_ofNat_mul] using this
  simp only [hh]
  rw [show 2 * (N + 1) - (p + 2) = q by omega, show 2 * (N + 1) - (p + 1) = q + 1 by omega,
    show 2 * (N + 1) - p = q + 2 by omega, show 2 * N - p = q by omega, mul_sum, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib, sum_range_succ _ (N + 1)]
  have e0 : ee (N + 1) * (ph (p + 2) q).coeff (2 * (N + 1 - (N + 1)))
      - 2 * (ee (N + 1) * (ph (p + 1) (q + 1)).coeff (2 * (N + 1 - (N + 1))))
      + ee (N + 1) * (ph p (q + 2)).coeff (2 * (N + 1 - (N + 1))) = 0 := by
    have := kc 0
    rw [coeff_mul_X_pow'] at this
    simp only [Nat.sub_self, mul_zero]
    simp only [show ¬ (2 ≤ 0) by omega, if_false] at this
    linear_combination ee (N + 1) * this
  rw [e0, add_zero]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  have := kc (2 * (N + 1 - i))
  rw [show 2 * (N + 1 - i) = 2 * (N - i) + 2 by omega, coeff_mul_X_pow] at this
  rw [show 2 * (N + 1 - i) = 2 * (N - i) + 2 by omega]
  linear_combination ee i * this

lemma hh_zero (N : ℕ) : hh N 0 = ∑ i ∈ range (N + 1), ee i * ((2 * N).choose (2 * i) : ℤ) := by
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [ph, pow_zero, one_mul, Nat.sub_zero, coeff_one_add_X_pow,
    ← Nat.choose_symm (show 2 * i ≤ 2 * N by omega), show 2 * N - 2 * i = 2 * (N - i) by omega]

lemma ee_succ (n : ℕ) : ee (n + 1)
    = ∑ i ∈ range (n + 1), ((n - i : ℕ) : ℤ) * ((2 * n + 2).choose (2 * i) : ℤ) * ee i := by
  rw [ee, ← Fin.sum_univ_eq_sum_range
    (fun i => ((n - i : ℕ) : ℤ) * ((2 * n + 2).choose (2 * i) : ℤ) * ee i)]

lemma hh_one (N : ℕ) : ((N : ℤ) + 1) * (hh (N + 1) 1 - hh (N + 1) 0) = -2 * hh (N + 1) 0 := by
  have key : ph 1 (2 * N + 1) - ph 0 (2 * N + 2) = -2 * ((1 + X) ^ (2 * N + 1) * X) := by
    simp only [ph]; ring
  have kc : ∀ k, (ph 1 (2 * N + 1)).coeff k - (ph 0 (2 * N + 2)).coeff k
      = -2 * (((1 + X : ℤ[X]) ^ (2 * N + 1)) * X).coeff k := fun k => by
    have := congrArg (fun P => coeff P k) key
    simp only [coeff_sub, neg_mul, coeff_neg, coeff_ofNat_mul] at this
    linarith
  have e1 : hh (N + 1) 1 - hh (N + 1) 0
      = ∑ i ∈ range (N + 1), ee i * (-2 * ((2 * N + 1).choose (2 * (N - i) + 1) : ℤ)) := by
    simp only [hh]
    rw [← sum_sub_distrib, show 2 * (N + 1) - 1 = 2 * N + 1 by omega,
      show 2 * (N + 1) - 0 = 2 * N + 2 by omega, sum_range_succ _ (N + 1)]
    have h0 := kc 0
    rw [coeff_mul_X_zero] at h0
    rw [show 2 * (N + 1 - (N + 1)) = 0 by omega, ← mul_sub, h0, mul_zero, mul_zero, add_zero]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    rw [← mul_sub, show 2 * (N + 1 - i) = 2 * (N - i) + 1 + 1 by omega, kc, coeff_mul_X,
      coeff_one_add_X_pow]
  have e2 : hh (N + 1) 0 = ∑ i ∈ range (N + 1), (((N - i : ℕ) : ℤ) + 1)
      * ((2 * N + 2).choose (2 * i) : ℤ) * ee i := by
    rw [hh_zero, sum_range_succ, show 2 * (N + 1) = 2 * N + 2 by ring, Nat.choose_self, ee_succ,
      Nat.cast_one, mul_one, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e1, e2, mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  have h1 := Nat.add_one_mul_choose_eq (2 * N + 1) (2 * (N - i) + 1)
  have h2 : (2 * N + 2).choose (2 * i) = (2 * N + 1 + 1).choose (2 * (N - i) + 1 + 1) := by
    rw [← Nat.choose_symm (show 2 * i ≤ 2 * N + 2 by omega)]
    congr 1; omega
  have h3 : ((2 * N + 1 + 1 : ℕ) : ℤ) * ((2 * N + 1).choose (2 * (N - i) + 1) : ℤ)
      = ((2 * N + 2).choose (2 * i) : ℤ) * ((2 * (N - i) + 1 + 1 : ℕ) : ℤ) := by
    rw [h2]; exact_mod_cast h1
  push_cast at h3 ⊢
  linear_combination (-ee i) * h3

/-- Partial sums. -/
noncomputable def HH (N n : ℕ) : ℤ := ∑ k ∈ range n, hh N k
noncomputable def TT (N n : ℕ) : ℤ := ∑ k ∈ range n, HH N k

lemma HH_split (N r m : ℕ) (h : r + m = 2 * N + 1) : HH N r + HH N m = HH N (2 * N + 1) := by
  rw [← h]
  simp only [HH]
  rw [sum_range_add, ← sum_range_reflect _ m]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.1 hk
  exact hh_symm _ _ _ (by omega)

lemma taylor (N p : ℕ) (h : p ≤ 2 * N + 2) :
    hh (N + 1) p = TT N (2 * N + 2) - 2 * p * HH N (2 * N + 1) + 4 * TT N p := by
  have d : ∀ p, p ≤ 2 * N + 1 →
      hh (N + 1) (p + 1) - hh (N + 1) p = hh (N + 1) 1 - hh (N + 1) 0 + 4 * HH N p := by
    intro p
    induction p with
    | zero => intro _; simp [HH]
    | succ p ih =>
      intro hp
      have h1 := ih (by omega)
      have h2 := hh_diff N p (by omega)
      rw [HH, sum_range_succ, ← HH]
      linarith
  have s1 := d (2 * N + 1) le_rfl
  rw [hh_symm (N + 1) (2 * N + 1 + 1) 0 (by ring), hh_symm (N + 1) (2 * N + 1) 1 (by ring)] at s1
  have s2 : hh (N + 1) 1 - hh (N + 1) 0 = -2 * HH N (2 * N + 1) := by linarith
  have t : ∀ p, p ≤ 2 * N + 2 →
      hh (N + 1) p = hh (N + 1) 0 - 2 * p * HH N (2 * N + 1) + 4 * TT N p := by
    intro p
    induction p with
    | zero => intro _; simp [TT]
    | succ p ih =>
      intro hp
      have h1 := ih (by omega)
      have h2 := d p (by omega)
      rw [TT, sum_range_succ, ← TT]
      push_cast
      linarith
  have u := t (2 * N + 2) le_rfl
  rw [hh_symm (N + 1) (2 * N + 2) 0 (by ring)] at u
  have v := hh_one N
  rw [s2] at v
  have w : hh (N + 1) 0 = TT N (2 * N + 2) := by
    push_cast at u
    linarith
  rw [t p h, w]
end alg
section sets
open Finset

/-- `u` lies between `a` and `b`. -/
def bt (a b u : ℕ) : Prop := ¬ (u < a ↔ u < b)
instance (a b u : ℕ) : Decidable (bt a b u) := by unfold bt; infer_instance

/-- Number of elements of `V` other than `a`, `b` between `a` and `b`. -/
def nb (V : Finset ℕ) (a b : ℕ) : ℕ := (((V.erase a).erase b).filter (bt a b)).card

lemma nb_comm (V : Finset ℕ) (a b : ℕ) : nb V a b = nb V b a := by
  unfold nb
  congr 1; ext u; simp only [mem_filter, mem_erase, bt]; tauto

lemma nb_lt (V : Finset ℕ) (a b : ℕ) (h : a < b) :
    nb V a b = (V.filter fun u => a < u ∧ u < b).card := by
  unfold nb
  congr 1; ext u; simp only [mem_filter, mem_erase, bt]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h3, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, by omega, h1⟩, by omega⟩

variable (h : ℕ → ℤ)

lemma up_sum (U : Finset ℕ) : ∑ a ∈ U, h (U.filter fun u => a < u).card = ∑ k ∈ range U.card, h k := by
  induction U using Finset.induction_on_min with
  | empty => simp
  | insert m U hm ih =>
    have hmU : m ∉ U := fun h => lt_irrefl _ (hm m h)
    rw [sum_insert hmU, card_insert_of_notMem hmU, sum_range_succ, ← ih, add_comm]
    congr 1
    · refine sum_congr rfl fun a ha => ?_
      congr 2; ext u; simp only [mem_filter, mem_insert]
      have := hm a ha
      constructor
      · rintro ⟨rfl | h1, h2⟩
        · omega
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
    · congr 2; ext u; simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | h1, h2⟩
        · omega
        · exact h1
      · intro h1; exact ⟨Or.inr h1, hm u h1⟩

lemma dn_sum (U : Finset ℕ) : ∑ a ∈ U, h (U.filter fun u => u < a).card = ∑ k ∈ range U.card, h k := by
  induction U using Finset.induction_on_max with
  | empty => simp
  | insert m U hm ih =>
    have hmU : m ∉ U := fun h => lt_irrefl _ (hm m h)
    rw [sum_insert hmU, card_insert_of_notMem hmU, sum_range_succ, ← ih, add_comm]
    congr 1
    · refine sum_congr rfl fun a ha => ?_
      congr 2; ext u; simp only [mem_filter, mem_insert]
      have := hm a ha
      constructor
      · rintro ⟨rfl | h1, h2⟩
        · omega
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
    · congr 2; ext u; simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | h1, h2⟩
        · omega
        · exact h1
      · intro h1; exact ⟨Or.inr h1, hm u h1⟩

/-- Off-diagonal kernel. -/
def MM (V : Finset ℕ) (a b : ℕ) : ℤ := if a = b then 0 else h (nb V a b)

lemma MM_comm (V : Finset ℕ) (a b : ℕ) : MM h V a b = MM h V b a := by
  unfold MM; rw [nb_comm]; simp only [eq_comm]

lemma quad (U : Finset ℕ) :
    ∑ a ∈ U, ∑ b ∈ U, MM h U a b = 2 * ∑ n ∈ range U.card, ∑ k ∈ range n, h k := by
  induction U using Finset.induction_on_max with
  | empty => simp
  | insert m U hm ih =>
    have hmU : m ∉ U := fun h => lt_irrefl _ (hm m h)
    have e1 : ∀ a ∈ U, ∀ b ∈ U, MM h (insert m U) a b = MM h U a b := by
      intro a ha b hb
      unfold MM nb
      have := hm a ha
      have := hm b hb
      congr 3; ext u; simp only [mem_filter, mem_erase, mem_insert, bt]
      constructor
      · rintro ⟨⟨h1, h2, rfl | h3⟩, h4⟩
        · omega
        · exact ⟨⟨h1, h2, h3⟩, h4⟩
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨⟨h1, h2, Or.inr h3⟩, h4⟩
    have e2 : ∀ a ∈ U, MM h (insert m U) a m = h (U.filter fun u => a < u).card := by
      intro a ha
      have h1 := hm a ha
      rw [MM, if_neg h1.ne, nb_lt _ _ _ h1]
      congr 2; ext u; simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | h2, h3, h4⟩
        · omega
        · exact ⟨h2, h3⟩
      · rintro ⟨h2, h3⟩; exact ⟨Or.inr h2, h3, hm u h2⟩
    have e3 : ∑ a ∈ U, MM h (insert m U) a m = ∑ k ∈ range U.card, h k := by
      rw [sum_congr rfl e2, up_sum]
    rw [sum_insert hmU, sum_insert hmU, card_insert_of_notMem hmU, sum_range_succ]
    simp only [sum_insert hmU]
    rw [sum_add_distrib, e3, sum_congr rfl fun a ha => sum_congr rfl fun b hb => e1 a ha b hb, ih,
      sum_congr rfl fun b _ => MM_comm h (insert m U) m b, e3]
    simp only [MM, if_true]
    ring

lemma row_sum (V : Finset ℕ) (a : ℕ) (ha : a ∈ V) :
    ∑ b ∈ V, MM h V a b = ∑ k ∈ range (V.filter (· < a)).card, h k
      + ∑ k ∈ range (V.filter (a < ·)).card, h k := by
  rw [← up_sum, ← dn_sum]
  have s : V = insert a (V.filter (· < a) ∪ V.filter (a < ·)) := by
    ext u; simp only [mem_insert, mem_union, mem_filter]
    constructor
    · intro hu
      rcases lt_trichotomy u a with h | h | h
      · exact Or.inr (Or.inl ⟨hu, h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨hu, h⟩)
    · rintro (rfl | h | h)
      exacts [ha, h.1, h.1]
  have s1 : ∑ b ∈ V, MM h V a b = ∑ b ∈ insert a (V.filter (· < a) ∪ V.filter (a < ·)), MM h V a b := by
    rw [← s]
  rw [s1, sum_insert (by simp), sum_union (by
    rw [disjoint_left]; intro u; simp only [mem_filter]; omega)]
  rw [show MM h V a a = 0 by simp [MM], zero_add]
  congr 1
  · refine sum_congr rfl fun b hb => ?_
    have hb' := (mem_filter.1 hb).2
    rw [MM, if_neg hb'.ne', nb_comm, nb_lt _ _ _ hb', filter_filter]
    congr 2; ext u; simp only [mem_filter]; tauto
  · refine sum_congr rfl fun b hb => ?_
    have hb' := (mem_filter.1 hb).2
    rw [MM, if_neg hb'.ne, nb_lt _ _ _ hb', filter_filter]

def chi (x y a : ℕ) : ℤ := if bt x y a then -1 else 1

lemma cards (V : Finset ℕ) (a : ℕ) (ha : a ∈ V) :
    (V.filter (· < a)).card + (V.filter (a < ·)).card + 1 = V.card := by
  have h1 := card_filter_add_card_filter_not (s := V.erase a) (· < a)
  have h2 := card_erase_add_one ha
  have e1 : (V.erase a).filter (· < a) = V.filter (· < a) := by
    ext u; simp only [mem_filter, mem_erase, bt]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨by omega, h.1⟩, h.2⟩⟩
  have e2 : (V.erase a).filter (fun u => ¬ u < a) = V.filter (a < ·) := by
    ext u; simp only [mem_filter, mem_erase, bt]
    exact ⟨fun h => ⟨h.1.2, by omega⟩, fun h => ⟨⟨by omega, h.1⟩, by omega⟩⟩
  rw [e1, e2] at h1
  omega

/-- The sign-weighted quadratic form. -/
lemma form (N : ℕ) (V : Finset ℕ) (hV : V.card = 2 * N + 2) (x y : ℕ) :
    ∑ a ∈ V, ∑ b ∈ V, chi x y a * chi x y b * MM (hh N) V a b
      = 2 * hh (N + 1) (V.filter (bt x y)).card := by
  set I := V.filter (bt x y) with hI
  have hIV : I.card ≤ 2 * N + 2 := hV ▸ card_filter_le _ _
  have ch : ∀ a, chi x y a = 1 - 2 * (if bt x y a then 1 else 0) := fun a => by
    unfold chi; split_ifs <;> norm_num
  have e1 : ∑ a ∈ V, ∑ b ∈ V, chi x y a * chi x y b * MM (hh N) V a b
      = ∑ a ∈ V, ∑ b ∈ V, MM (hh N) V a b
        - 2 * (∑ a ∈ V, ∑ b ∈ V, (if bt x y a then MM (hh N) V a b else 0))
        - 2 * (∑ a ∈ V, ∑ b ∈ V, (if bt x y b then MM (hh N) V a b else 0))
        + 4 * (∑ a ∈ V, ∑ b ∈ V, (if bt x y a then (if bt x y b then MM (hh N) V a b else 0) else 0)) := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [ch, ch]
    split_ifs <;> ring
  have rs : ∀ a ∈ V, ∑ b ∈ V, MM (hh N) V a b = HH N (2 * N + 1) := by
    intro a ha
    rw [row_sum _ _ _ ha]
    have := cards V a ha
    exact HH_split N _ _ (by omega)
  have e2 : ∑ a ∈ V, ∑ b ∈ V, (if bt x y a then MM (hh N) V a b else 0)
      = I.card * HH N (2 * N + 1) := by
    have : ∀ a ∈ V, ∑ b ∈ V, (if bt x y a then MM (hh N) V a b else 0)
        = if bt x y a then HH N (2 * N + 1) else 0 := fun a ha => by
      split_ifs
      · exact rs a ha
      · simp
    rw [sum_congr rfl this, ← sum_filter, sum_const, nsmul_eq_mul]
  have e3 : ∑ a ∈ V, ∑ b ∈ V, (if bt x y b then MM (hh N) V a b else 0)
      = I.card * HH N (2 * N + 1) := by
    rw [sum_comm, ← e2]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [MM_comm]
  have e4 : ∑ a ∈ V, ∑ b ∈ V, (if bt x y a then (if bt x y b then MM (hh N) V a b else 0) else 0)
      = ∑ a ∈ I, ∑ b ∈ I, MM (hh N) I a b := by
    rw [hI, sum_filter]
    refine sum_congr rfl fun a ha => ?_
    split_ifs with h1
    · rw [← sum_filter]
      refine sum_congr rfl fun b hb => ?_
      have h2 : ¬ (b < x ↔ b < y) := (mem_filter.1 hb).2
      have h1' : ¬ (a < x ↔ a < y) := h1
      unfold MM nb
      congr 3; ext u
      simp only [mem_filter, mem_erase, bt]
      constructor
      · rintro ⟨⟨h3, h4, h5⟩, h6⟩; exact ⟨⟨h3, h4, h5, by omega⟩, h6⟩
      · rintro ⟨⟨h3, h4, h5, _⟩, h6⟩; exact ⟨⟨h3, h4, h5⟩, h6⟩
    · simp
  rw [e1, e2, e3, e4, quad, quad, hV, taylor N _ hIV]
  simp only [TT, HH]
  ring
end sets
section lists
open Finset OMA.S_mo_302273_c2

/-- All orderings of `V`. -/
noncomputable def PP (V : Finset ℕ) : Finset (List ℕ) := V.toList.permutations.toFinset

lemma mem_PP (V : Finset ℕ) (l : List ℕ) : l ∈ PP V ↔ l.Nodup ∧ l.toFinset = V := by
  rw [PP, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.2 V.nodup_toList, by rw [List.toFinset_eq_of_perm _ _ h, toList_toFinset]⟩
  · rintro ⟨h1, rfl⟩
    exact (List.toFinset_toList h1).symm

lemma len_PP (V : Finset ℕ) (l : List ℕ) (h : l ∈ PP V) : l.length = V.card := by
  obtain ⟨h1, rfl⟩ := (mem_PP V l).1 h
  exact (List.toFinset_card_of_nodup h1).symm

/-- Insert a new first column `(a, b)`. -/
def ins (N a b : ℕ) (l : List ℕ) : List ℕ := a :: (l.take N ++ b :: l.drop N)

lemma ins_perm (N a b : ℕ) (l : List ℕ) : (ins N a b l).Perm (a :: b :: l) := by
  refine List.Perm.cons a ?_
  refine List.perm_middle.trans ?_
  rw [List.take_append_drop]

lemma sum_ins (N : ℕ) (V : Finset ℕ) (hV : V.card = 2 * N + 2) (F : List ℕ → ℤ) :
    ∑ l ∈ PP V, F l = ∑ a ∈ V, ∑ b ∈ V.erase a, ∑ l ∈ PP ((V.erase a).erase b), F (ins N a b l) := by
  have hm : ∀ a b l, l ∈ PP ((V.erase a).erase b) → a ∈ V → b ∈ V.erase a →
      ins N a b l ∈ PP V := by
    intro a b l hl ha hb
    obtain ⟨h1, h2⟩ := (mem_PP _ _).1 hl
    have hb' := mem_erase.1 hb
    have key : ∀ u, u ∈ l ↔ u ≠ b ∧ u ≠ a ∧ u ∈ V := fun u => by
      rw [← List.mem_toFinset, h2, mem_erase, mem_erase]
    rw [mem_PP, (ins_perm N a b l).nodup_iff, List.toFinset_eq_of_perm _ _ (ins_perm N a b l)]
    refine ⟨?_, ?_⟩
    · rw [List.nodup_cons, List.nodup_cons, List.mem_cons, key, key]
      exact ⟨by rintro (h | h); exacts [hb'.1 h.symm, h.2.1 rfl], fun h => h.1 rfl, h1⟩
    · ext u
      rw [List.mem_toFinset, List.mem_cons, List.mem_cons, key]
      constructor
      · rintro (rfl | rfl | h)
        exacts [ha, hb'.2, h.2.2]
      · intro hu
        by_cases h1 : u = a
        · exact Or.inl h1
        · by_cases h2 : u = b
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨h2, h1, hu⟩)
  rw [sum_congr rfl fun a _ => sum_sigma' (V.erase a) (fun b => PP ((V.erase a).erase b))
    (fun b l => F (ins N a b l)), sum_sigma']
  symm
  refine sum_bij (fun q _ => ins N q.1 q.2.1 q.2.2) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨a, b, l⟩ h
    simp only [mem_sigma] at h
    exact hm a b l h.2.2 h.1 h.2.1
  · rintro ⟨a, b, l⟩ h ⟨a', b', l'⟩ h' e
    simp only [mem_sigma] at h h'
    simp only [ins, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    have c : ∀ b, b ∈ V.erase a → ((V.erase a).erase b).card = 2 * N := fun b hb => by
      rw [card_erase_of_mem hb, card_erase_of_mem h.1, hV]; omega
    have l1 := len_PP _ _ h.2.2
    have l2 := len_PP _ _ h'.2.2
    rw [c _ h.2.1] at l1
    rw [c _ h'.2.1] at l2
    obtain ⟨e1, e2⟩ := List.append_inj e (by simp [l1, l2])
    simp only [List.cons.injEq] at e2
    obtain ⟨rfl, e2⟩ := e2
    have : l = l' := by rw [← List.take_append_drop N l, e1, e2, List.take_append_drop]
    rw [this]
  · intro l hl
    have hlen := len_PP _ _ hl
    rw [hV] at hlen
    obtain ⟨h1, h2⟩ := (mem_PP _ _).1 hl
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_length_pos (show 0 < l.length by omega)
    have ht : t.length = 2 * N + 1 := by simpa using hlen
    obtain ⟨b, r, hr⟩ := List.exists_cons_of_length_pos
      (show 0 < (t.drop N).length by rw [List.length_drop]; omega)
    have hN : (t.take N).length = N := by rw [List.length_take]; omega
    have e : ins N a b (t.take N ++ r) = a :: t := by
      rw [ins, List.take_left' hN, List.drop_left' hN, ← hr, List.take_append_drop]
    have p := ins_perm N a b (t.take N ++ r)
    rw [e] at p
    have n1 := p.nodup_iff.1 h1
    rw [List.nodup_cons, List.nodup_cons, List.mem_cons, not_or] at n1
    have key : ∀ u, u ∈ V ↔ u = a ∨ u = b ∨ u ∈ t.take N ++ r := fun u => by
      rw [← h2, List.mem_toFinset, p.mem_iff, List.mem_cons, List.mem_cons]
    refine ⟨⟨a, b, t.take N ++ r⟩, ?_, e⟩
    simp only [mem_sigma]
    refine ⟨(key a).2 (Or.inl rfl), mem_erase.2 ⟨fun h => n1.1.1 h.symm, (key b).2 (Or.inr (Or.inl rfl))⟩,
      (mem_PP _ _).2 ⟨n1.2.2, ?_⟩⟩
    ext u
    rw [List.mem_toFinset, mem_erase, mem_erase, key]
    constructor
    · intro hu
      exact ⟨fun h => n1.2.1 (h ▸ hu), fun h => n1.1.2 (h ▸ hu), Or.inr (Or.inr hu)⟩
    · rintro ⟨h3, h4, h5 | h5 | h5⟩
      exacts [absurd h5 h4, absurd h5 h3, h5]

/-- Descents from column `(x, y)` to column `(a, b)`. -/
def pd (x y a b : ℕ) : ℕ :=
  ((if a < x then 1 else 0) + if b < x then 1 else 0) + ((if a < y then 1 else 0) + if b < y then 1 else 0)

lemma pd_sign (x y a b : ℕ) : (-1 : ℤ) ^ pd x y a b = chi x y a * chi x y b := by
  unfold pd chi bt
  by_cases h1 : a < x <;> by_cases h2 : b < x <;> by_cases h3 : a < y <;> by_cases h4 : b < y <;>
    simp [h1, h2, h3, h4]

lemma descents_pd (N : ℕ) (l : List ℕ) : descents N l
    = ∑ i ∈ range (N - 1), pd (cell N l 0 i) (cell N l 1 i) (cell N l 0 (i + 1)) (cell N l 1 (i + 1)) := by
  unfold descents pd
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_range_succ, sum_range_zero, zero_add]

lemma cell_ins0 (N a b : ℕ) (l : List ℕ) (h : l.length = 2 * N) :
    cell (N + 1) (ins N a b l) 0 0 = a ∧ cell (N + 1) (ins N a b l) 1 0 = b := by
  have hN : (l.take N).length = N := by rw [List.length_take]; omega
  constructor
  · simp [cell, ins]
  · rw [cell, ins, show 1 * (N + 1) + 0 = N + 1 by ring, List.getD_cons_succ,
      List.getD_append_right _ _ _ _ (by omega), hN, Nat.sub_self, List.getD_cons_zero]

lemma cell_ins (N a b c : ℕ) (l : List ℕ) (h : l.length = 2 * N) (hc : c < N) :
    cell (N + 1) (ins N a b l) 0 (c + 1) = cell N l 0 c ∧
    cell (N + 1) (ins N a b l) 1 (c + 1) = cell N l 1 c := by
  have hN : (l.take N).length = N := by rw [List.length_take]; omega
  constructor
  · rw [cell, cell, ins, show 0 * (N + 1) + (c + 1) = c + 1 by ring, List.getD_cons_succ,
      List.getD_append _ _ _ _ (by omega), show 0 * N + c = c by ring,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hc]
  · rw [cell, cell, ins, show 1 * (N + 1) + (c + 1) = (N + (c + 1)) + 1 by ring, List.getD_cons_succ,
      List.getD_append_right _ _ _ _ (by omega), hN, Nat.add_sub_cancel_left, List.getD_cons_succ,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, one_mul]

/-- Signed sum over the orderings of `V` as tables following a column `(x, y)`. -/
noncomputable def ZZ (N : ℕ) (V : Finset ℕ) (x y : ℕ) : ℤ :=
  ∑ l ∈ PP V, (-1 : ℤ) ^ descents N l * (chi x y (cell N l 0 0) * chi x y (cell N l 1 0))

lemma desc_ins (N a b : ℕ) (l : List ℕ) (h : l.length = 2 * N) :
    (-1 : ℤ) ^ descents (N + 1) (ins N a b l)
      = (-1 : ℤ) ^ descents N l * (chi a b (cell N l 0 0) * chi a b (cell N l 1 0)) := by
  rw [descents_pd, descents_pd]
  cases N with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp only [cell, List.getD_nil]
    unfold chi
    split_ifs <;> simp
  | succ N =>
    rw [show N + 1 + 1 - 1 = N + 1 by omega, show N + 1 - 1 = N by omega, sum_range_succ', pow_add]
    congr 1
    · congr 1
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [(cell_ins (N + 1) a b i l h (by omega)).1, (cell_ins (N + 1) a b i l h (by omega)).2,
        (cell_ins (N + 1) a b (i + 1) l h (by omega)).1, (cell_ins (N + 1) a b (i + 1) l h (by omega)).2]
    · rw [(cell_ins0 (N + 1) a b l h).1, (cell_ins0 (N + 1) a b l h).2,
        (cell_ins (N + 1) a b 0 l h (by omega)).1, (cell_ins (N + 1) a b 0 l h (by omega)).2, pd_sign]

lemma ZZ_eq (N : ℕ) : ∀ (V : Finset ℕ), V.card = 2 * N → ∀ x y : ℕ,
    ZZ N V x y = 2 ^ N * hh N (V.filter (bt x y)).card := by
  induction N with
  | zero =>
    intro V hV x y
    have : V = ∅ := card_eq_zero.1 (by omega)
    subst this
    have e : PP ∅ = {[]} := by
      ext l; rw [mem_PP, mem_singleton]
      constructor
      · rintro ⟨_, h⟩; simpa using h
      · rintro rfl; simp
    rw [ZZ, e, sum_singleton, filter_empty, card_empty]
    have h0 : hh 0 0 = 1 := by rw [hh_zero]; simp [ee]
    rw [h0, descents_pd]
    simp only [cell, List.getD_nil]
    unfold chi
    split_ifs <;> simp
  | succ N ih =>
    intro V hV x y
    have hV' : V.card = 2 * N + 2 := by omega
    rw [ZZ, sum_ins N V hV']
    have e : ∀ a ∈ V, ∑ b ∈ V.erase a, ∑ l ∈ PP ((V.erase a).erase b),
          (-1 : ℤ) ^ descents (N + 1) (ins N a b l) * (chi x y (cell (N + 1) (ins N a b l) 0 0)
            * chi x y (cell (N + 1) (ins N a b l) 1 0))
        = 2 ^ N * ∑ b ∈ V, chi x y a * chi x y b * MM (hh N) V a b := by
      intro a ha
      rw [← add_sum_erase V _ ha, show MM (hh N) V a a = 0 by simp [MM], mul_zero, zero_add, mul_sum]
      refine sum_congr rfl fun b hb => ?_
      have hc : ((V.erase a).erase b).card = 2 * N := by
        rw [card_erase_of_mem hb, card_erase_of_mem ha, hV']; omega
      have hab : a ≠ b := (mem_erase.1 hb).1.symm
      have := ih _ hc a b
      rw [ZZ] at this
      rw [MM, if_neg hab, nb,
        show (2 : ℤ) ^ N * (chi x y a * chi x y b * hh N (((V.erase a).erase b).filter (bt a b)).card)
          = (2 ^ N * hh N (((V.erase a).erase b).filter (bt a b)).card) * (chi x y a * chi x y b) by ring,
        ← this, sum_mul]
      refine sum_congr rfl fun l hl => ?_
      have hl' := (len_PP _ _ hl).trans hc
      rw [desc_ins N a b l hl', (cell_ins0 N a b l hl').1, (cell_ins0 N a b l hl').2]
    rw [sum_congr rfl e, ← mul_sum, form N V hV' x y]
    ring

lemma signed_eq (N : ℕ) : signedSum N = 2 ^ N * hh N 0 := by
  have h1 : ((range (2 * N)).filter (bt (2 * N) (2 * N))).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro u _; simp [bt]
  have h2 := ZZ_eq N (range (2 * N)) (card_range _) (2 * N) (2 * N)
  rw [h1] at h2
  rw [← h2, ZZ, signedSum]
  have nd : ((List.range (2 * N)).permutations').Nodup :=
    (List.permutations_perm_permutations' _).nodup_iff.1 (List.nodup_permutations _ List.nodup_range)
  rw [← List.sum_toFinset _ nd]
  refine sum_congr ?_ fun l _ => ?_
  · ext l
    rw [List.mem_toFinset, List.mem_permutations', mem_PP]
    constructor
    · intro h
      exact ⟨h.nodup_iff.2 List.nodup_range, by
        rw [List.toFinset_eq_of_perm _ _ h, List.toFinset_range]⟩
    · rintro ⟨h3, h4⟩
      refine (List.perm_ext_iff_of_nodup h3 List.nodup_range).2 fun u => ?_
      rw [← List.mem_toFinset, h4, mem_range, List.mem_range]
  · have : ∀ a, chi (2 * N) (2 * N) a = 1 := fun a => by simp [chi, bt]
    rw [this, this]; ring

lemma signed_bound (N : ℕ) : |signedSum N| ≤ (2 * N).factorial := by
  rw [signedSum]
  have h : ∀ L : List (List ℕ), |(L.map fun l => (-1 : ℤ) ^ descents N l).sum| ≤ L.length := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons]
      refine (abs_add_le _ _).trans ?_
      rw [abs_pow, abs_neg, abs_one, one_pow]
      push_cast; linarith
  refine (h _).trans ?_
  rw [(List.permutations_perm_permutations' _).symm.length_eq, List.length_permutations,
    List.length_range]
end lists
section recur
open Finset OMA.S_mo_302273_c2

noncomputable def ps (a : ℕ → ℤ) : PowerSeries ℚ := PowerSeries.mk fun N => (a N : ℚ) / (2 * N).factorial

lemma ps_mul (a b c : ℕ → ℤ)
    (h : ∀ N, c N = ∑ i ∈ range (N + 1), ((2 * N).choose (2 * i) : ℤ) * a i * b (N - i)) :
    ps a * ps b = ps c := by
  ext N
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ps, ps, ps,
    PowerSeries.coeff_mk, h, eq_div_iff (by positivity), sum_mul]
  push_cast
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * i ≤ 2 * N by omega)
  rw [show 2 * N - 2 * i = 2 * (N - i) by omega] at h1
  have h2 : ((2 * N).factorial : ℚ)
      = ((2 * N).choose (2 * i) : ℚ) * (2 * i).factorial * (2 * (N - i)).factorial := by
    exact_mod_cast h1.symm
  rw [h2]
  simp only [PowerSeries.coeff_mk]
  have n1 : ((2 * i).factorial : ℚ) ≠ 0 := by positivity
  have n2 : ((2 * (N - i)).factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma hh_rec (N : ℕ) : hh N 0
    = 1 + ∑ i ∈ range (N + 1), ((2 * N).choose (2 * i) : ℤ) * hh i 0 * ((N - i - 1 : ℕ) : ℤ) := by
  have hF : ps ee * ps (fun _ => 1) = ps (fun N => hh N 0) := ps_mul _ _ _ fun N => by
    rw [hh_zero]; exact sum_congr rfl fun i _ => by ring
  have hH : ps ee * ps (fun j => ((j - 1 : ℕ) : ℤ))
      = ps (fun N => if N = 0 then 0 else ee N) := ps_mul _ _ _ fun N => by
    cases N with
    | zero => simp
    | succ n =>
      rw [if_neg (Nat.succ_ne_zero n), sum_range_succ, ee_succ]
      simp only [Nat.sub_self, Nat.zero_sub, Nat.cast_zero, mul_zero, add_zero]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [show n + 1 - i - 1 = n - i by omega, show 2 * (n + 1) = 2 * n + 2 by ring]
      ring
  have hH' : ps ee = 1 + ps ee * ps (fun j => ((j - 1 : ℕ) : ℤ)) := by
    rw [hH]
    ext N
    rw [map_add, PowerSeries.coeff_one, ps, ps, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    cases N with
    | zero => simp [ee]
    | succ n => simp
  have hG := ps_mul (fun N => hh N 0) (fun j => ((j - 1 : ℕ) : ℤ)) _ fun N => rfl
  have key : ps (fun N => hh N 0) = ps (fun _ => 1)
      + ps (fun N => hh N 0) * ps (fun j => ((j - 1 : ℕ) : ℤ)) := by
    rw [← hF]
    linear_combination (ps fun _ => 1) * hH'
  rw [hG] at key
  have k := congrArg (PowerSeries.coeff N) key
  rw [map_add, ps, ps, ps, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    ← add_div, div_left_inj' (by positivity)] at k
  exact_mod_cast k

lemma signed_rec' (N : ℕ) : signedSum N = 2 ^ N
    + ∑ i ∈ range (N + 1), ((2 * N).choose (2 * i) : ℤ) * signedSum i
      * (((N - i - 1 : ℕ) : ℤ) * 2 ^ (N - i)) := by
  rw [signed_eq, hh_rec, mul_add, mul_one, mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 hi')
  rw [signed_eq, Nat.add_sub_cancel_left, pow_add]
  ring

lemma signed_rec (N : ℕ) : signedSum N = (2 : ℤ) ^ N + ∑ j ∈ Icc 2 N,
      (Nat.choose (2 * N) (2 * j) : ℤ) * ((j : ℤ) - 1) * (2 : ℤ) ^ j * signedSum (N - j) := by
  rw [signed_rec']
  congr 1
  rw [← sum_range_reflect]
  have h : Icc 2 N ⊆ range (N + 1) := fun j hj => by
    rw [mem_range]; have := (mem_Icc.1 hj).2; omega
  have e : ∑ j ∈ Icc 2 N, (Nat.choose (2 * N) (2 * j) : ℤ) * ((j : ℤ) - 1) * (2 : ℤ) ^ j
        * signedSum (N - j)
      = ∑ j ∈ Icc 2 N, (Nat.choose (2 * N) (2 * j) : ℤ) * ((j - 1 : ℕ) : ℤ) * (2 : ℤ) ^ j
        * signedSum (N - j) := sum_congr rfl fun j hj => by
    have := (mem_Icc.1 hj).1
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [e, sum_subset h fun j hj hj' => by
    have h1 := mem_range.1 hj
    have h2 : j - 1 = 0 := by
      by_contra h3
      exact hj' (mem_Icc.2 ⟨by omega, by omega⟩)
    rw [h2]; simp]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  rw [show N + 1 - 1 - j = N - j by omega, show N - (N - j) = j by omega,
    ← Nat.choose_symm (show 2 * j ≤ 2 * N by omega), show 2 * N - 2 * j = 2 * (N - j) by omega]
  ring

lemma signed_vals : signedSum 0 = 1 ∧ signedSum 1 = 2 ∧ signedSum 2 = 8 ∧ signedSum 3 = 144 ∧
      signedSum 4 = 3200 ∧ signedSum 5 = 152320 ∧ signedSum 6 = 8672256 := by
  have h0 : signedSum 0 = 1 := by rw [signed_rec]; simp
  have h1 : signedSum 1 = 2 := by rw [signed_rec]; simp
  have h2 : signedSum 2 = 8 := by
    rw [signed_rec, show Icc 2 2 = {2} by rfl, sum_singleton, h0]; norm_num [Nat.choose]
  have h3 : signedSum 3 = 144 := by
    rw [signed_rec, show Icc 2 3 = {2, 3} by rfl, sum_pair (by norm_num), h0, h1]
    norm_num [Nat.choose]
  have h4 : signedSum 4 = 3200 := by
    rw [signed_rec, sum_Icc_succ_top (by norm_num), show Icc 2 3 = {2, 3} by rfl,
      sum_pair (by norm_num), h0, h1, h2]
    norm_num [Nat.choose]
  have h5 : signedSum 5 = 152320 := by
    rw [signed_rec, sum_Icc_succ_top (by norm_num), sum_Icc_succ_top (by norm_num),
      show Icc 2 3 = {2, 3} by rfl, sum_pair (by norm_num), h0, h1, h2, h3]
    norm_num [Nat.choose]
  have h6 : signedSum 6 = 8672256 := by
    rw [signed_rec, sum_Icc_succ_top (by norm_num), sum_Icc_succ_top (by norm_num),
      sum_Icc_succ_top (by norm_num), show Icc 2 3 = {2, 3} by rfl, sum_pair (by norm_num),
      h0, h1, h2, h3, h4]
    norm_num [Nat.choose]
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

lemma G_sum (x : ℝ) : HasSum (fun j : ℕ => ((j - 1 : ℕ) : ℝ) * (x ^ (2 * j) / (2 * j).factorial))
    (x / 2 * Real.sinh x - Real.cosh x + 1) := by
  have hc := Real.hasSum_cosh x
  have hs := (Real.hasSum_sinh x).mul_left (x / 2)
  have h1 : HasSum (fun j : ℕ => (j : ℝ) * (x ^ (2 * j) / (2 * j).factorial)) (x / 2 * Real.sinh x) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    refine hs.congr_fun fun j => ?_
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.factorial_succ (2 * j + 1)]
    have : ((2 * j + 1).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have h2 : HasSum (fun j : ℕ => if j = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
  refine ((h1.sub hc).add h2).congr_fun fun j => ?_
  cases j with
  | zero => simp
  | succ j => simp; ring

lemma egf (t : ℝ) (ht : |t| < 1) :
    HasSum (fun N : ℕ => (signedSum N : ℝ) / ((2 * N).factorial : ℝ) * t ^ (2 * N))
        (2 * Real.cosh (Real.sqrt 2 * t) /
          (2 * Real.cosh (Real.sqrt 2 * t) - Real.sqrt 2 * t * Real.sinh (Real.sqrt 2 * t))) := by
  set x := Real.sqrt 2 * t with hx
  have hx2 : ∀ N : ℕ, x ^ (2 * N) = 2 ^ N * t ^ (2 * N) := fun N => by
    rw [hx, mul_pow, pow_mul (Real.sqrt 2), Real.sq_sqrt (by norm_num)]
  set f : ℕ → ℝ := fun N => (signedSum N : ℝ) / ((2 * N).factorial : ℝ) * t ^ (2 * N) with hf
  set g : ℕ → ℝ := fun j => ((j - 1 : ℕ) : ℝ) * (x ^ (2 * j) / (2 * j).factorial) with hg
  have ht2 : t ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  have sf : Summable fun N => ‖f N‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun N => ?_)
      (summable_geometric_of_lt_one (sq_nonneg t) ht2)
    have h1 : |(signedSum N : ℝ)| ≤ (2 * N).factorial := by exact_mod_cast signed_bound N
    have h2 : (0 : ℝ) < (2 * N).factorial := by positivity
    rw [hf, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos h2, pow_mul, abs_of_nonneg
      (pow_nonneg (sq_nonneg t) N)]
    exact mul_le_of_le_one_left (pow_nonneg (sq_nonneg t) N) ((div_le_one h2).2 h1)
  have hgs := G_sum x
  have sg : Summable fun N => ‖g N‖ := by
    have : (fun N => ‖g N‖) = g := by
      funext N
      rw [Real.norm_eq_abs, abs_of_nonneg]
      rw [hg]
      have : 0 ≤ x ^ (2 * N) := by rw [pow_mul]; positivity
      positivity
    rw [this]; exact hgs.summable
  have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm sf sg
  have hpt : ∀ N, f N = x ^ (2 * N) / (2 * N).factorial + ∑ i ∈ range (N + 1), f i * g (N - i) := by
    intro N
    have h := signed_rec' N
    have h' : (signedSum N : ℝ) = 2 ^ N
      + ∑ i ∈ range (N + 1), ((2 * N).choose (2 * i) : ℝ) * signedSum i
        * (((N - i - 1 : ℕ) : ℝ) * 2 ^ (N - i)) := by exact_mod_cast h
    simp only [hf, hg]
    rw [h', add_div, add_mul, hx2]
    congr 1
    · ring
    · rw [sum_div, sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.1 hi
      have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * i ≤ 2 * N by omega)
      rw [show 2 * N - 2 * i = 2 * (N - i) by omega] at h1
      have h2 : ((2 * N).factorial : ℝ)
          = ((2 * N).choose (2 * i) : ℝ) * (2 * i).factorial * (2 * (N - i)).factorial := by
        exact_mod_cast h1.symm
      have n0 : ((2 * N).choose (2 * i) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (show 2 * i ≤ 2 * N by omega)).ne'
      have n1 : ((2 * i).factorial : ℝ) ≠ 0 := by positivity
      have n2 : ((2 * (N - i)).factorial : ℝ) ≠ 0 := by positivity
      have h3 : t ^ (2 * N) = t ^ (2 * i) * t ^ (2 * (N - i)) := by
        rw [← pow_add]; congr 1; omega
      rw [h2, hx2, h3]
      field_simp
  have hc := Real.hasSum_cosh x
  have sF : Summable f := sf.of_norm
  have sP : Summable fun N => ∑ i ∈ range (N + 1), f i * g (N - i) := by
    have : (fun N => ∑ i ∈ range (N + 1), f i * g (N - i))
        = fun N => f N - x ^ (2 * N) / (2 * N).factorial := by
      funext N; rw [hpt N]; ring
    rw [this]; exact sF.sub hc.summable
  have key : ∑' N, f N = Real.cosh x + (∑' N, f N) * (x / 2 * Real.sinh x - Real.cosh x + 1) := by
    conv_lhs => rw [tsum_congr hpt]
    rw [Summable.tsum_add hc.summable sP, hc.tsum_eq, ← hprod, hgs.tsum_eq]
  have k2 : (∑' N, f N) * (2 * Real.cosh x - x * Real.sinh x) = 2 * Real.cosh x := by
    linear_combination 2 * key
  have hd : 2 * Real.cosh x - x * Real.sinh x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at k2
    have := Real.cosh_pos x
    linarith
  rw [← eq_div_iff hd] at k2
  rw [← k2]
  exact sF.hasSum
end recur

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_302273_c2.main :=
  ⟨OMA.signed_rec, OMA.egf, OMA.signed_vals.2⟩
