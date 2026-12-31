import OMAStatements.S_mo_260169_c2

-- 两步邻域的估计思路来自 Bocheng Li 和 Qingzhong Ji 的
-- A linear algebraic proof of the Laplacian spread conjecture (arXiv:2607.03711)。
-- 在覆盖边情形，直接对两侧顶点之间的项配平方，余图可用无覆盖边的估计。
open Finset
open scoped Classical

noncomputable section
namespace PairEnergy

variable {n : ℕ}

def D (z : Fin n → ℝ) (i j : Fin n) := (z i - z j)^2

lemma flipD (z : Fin n → ℝ) (i j : Fin n) : D z i j = D z j i := by
  unfold D
  ring

lemma posD (z : Fin n → ℝ) (i j : Fin n) : 0 ≤ D z i j := sq_nonneg _

lemma variance (z : Fin n → ℝ) (s : Finset (Fin n)) (c : ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, D z i j) =
    2 * ((s.card : ℝ) * (∑ i ∈ s, (z i - c)^2) - (∑ i ∈ s, (z i - c))^2) := by
  have h (i j : Fin n) : D z i j =
      (z i - c)^2 + (z j - c)^2 - 2 * (z i - c) * (z j - c) := by unfold D; ring
  simp only [h, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← sum_mul]
  ring

lemma row (z : Fin n → ℝ) (h : ∑ i, z i = 0) (h' : ∑ i, z i ^ 2 = 1)
    (a : Fin n) : ∑ i, D z a i = 1 + n * z a ^ 2 := by
  simp only [D, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin, ← mul_sum, h, h']
  ring

lemma total (z : Fin n → ℝ) (h : ∑ i, z i = 0) (h' : ∑ i, z i ^ 2 = 1) :
    ∑ i, ∑ j, D z i j = 2 * (n : ℝ) := by
  simp [variance z univ 0, h, h']

abbrev Reln (n : ℕ) := Fin n → Fin n → Prop

def E (A : Reln n) (z : Fin n → ℝ) :=
  ∑ i, ∑ j, if A i j then D z i j else 0

def near (A : Reln n) (i j : Fin n) := A i j ∨ ∃ k, A k i ∧ A k j

def nb (A : Reln n) (i : Fin n) := univ.filter (A i)

@[simp] lemma mem_nb (A : Reln n) (i j : Fin n) : j ∈ nb A i ↔ A i j := by
  simp [nb]

def wt (A : Reln n) (z : Fin n → ℝ) (i j : Fin n) :=
  (nb A i).card * (if A i j then D z i j else 0 : ℝ)

-- 对各邻域的方差不等式求和，每对顶点的重数等于公共邻居数。
lemma common (A : Reln n) (hs : ∀ i j, A i j ↔ A j i) (z : Fin n → ℝ) :
    (∑ i, ∑ j, ((nb A i ∩ nb A j).card : ℝ) * D z i j) ≤
    2 * (∑ i, ∑ j, wt A z i j) := by
  have count (i j : Fin n) :
      ((nb A i ∩ nb A j).card : ℝ) * D z i j =
        ∑ k, if A k i then (if A k j then D z i j else 0) else 0 := by
    rw [← nsmul_eq_mul, ← sum_const]
    have he : nb A i ∩ nb A j = univ.filter (fun k => A k i ∧ A k j) := by
      ext k
      simp only [mem_inter, mem_nb, mem_filter, mem_univ, true_and, hs i k, hs j k]
    rw [he, sum_filter]
    simp only [ite_and]
  simp_rw [count]
  rw [show (∑ i, ∑ j, ∑ k, if A k i then (if A k j then D z i j else 0) else 0) =
      ∑ k, ∑ i, ∑ j, if A k i then (if A k j then D z i j else 0) else 0 from by
        conv_lhs => arg 2; ext i; rw [sum_comm]
        rw [sum_comm], mul_sum]
  apply sum_le_sum
  intro k _
  have ee : (∑ i, ∑ j, if A k i then (if A k j then D z i j else 0) else 0) =
      ∑ i ∈ nb A k, ∑ j ∈ nb A k, D z i j := by
    simp only [nb, sum_filter, ← ite_sum_zero]
  rw [ee, variance z _ (z k)]
  have e : (∑ j, wt A z k j) = (nb A k).card * ∑ j ∈ nb A k, (z j - z k)^2 := by
    simp only [wt, ← mul_sum, nb, sum_filter, flipD z k]
    rfl
  rw [e]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by norm_num)

lemma short (A : Reln n) (hs : ∀ i j, A i j ↔ A j i)
    (h : ∀ i j, A i j → ∃ k, ¬ A i k ∧ ¬ A j k) (z : Fin n → ℝ) :
    E (near A) z ≤ n * E A z := by
  have one (i j : Fin n) :
      (if near A i j then D z i j else 0) + (wt A z i j + wt A z j i) ≤
      (n : ℝ) * (if A i j then D z i j else 0) +
      ((nb A i ∩ nb A j).card : ℝ) * D z i j := by
    have hd := posD z i j
    by_cases hij : A i j
    · obtain ⟨k, hi, hj⟩ := h i j hij
      have hu : (nb A i ∪ nb A j).card < n := by
        suffices (nb A i ∪ nb A j).card < (univ : Finset (Fin n)).card by simpa using this
        apply card_lt_card
        exact ⟨subset_univ _, fun hh => by simpa [hi, hj] using hh (mem_univ k)⟩
      have hc := card_union_add_card_inter (nb A i) (nb A j)
      have he : 1 + ((nb A i).card : ℝ) + (nb A j).card ≤
          n + ((nb A i ∩ nb A j).card : ℝ) := by exact_mod_cast (by omega :
            1 + (nb A i).card + (nb A j).card ≤ n + (nb A i ∩ nb A j).card)
      simp only [wt, if_pos hij, if_pos ((hs i j).mp hij), if_pos (show near A i j from Or.inl hij),
        flipD z j i]
      linarith only [mul_le_mul_of_nonneg_right he hd]
    · simp only [wt, if_neg hij, if_neg (mt (hs j i).mp hij), mul_zero, add_zero, zero_add]
      split_ifs with hn
      · obtain ⟨k, hk, hk'⟩ := hn.resolve_left hij
        have hp : 1 ≤ ((nb A i ∩ nb A j).card : ℝ) := by
          exact_mod_cast card_pos.mpr (show (nb A i ∩ nb A j).Nonempty from
            ⟨k, by simp [hs i k, hs j k, hk, hk']⟩)
        exact le_mul_of_one_le_left hd hp
      · exact mul_nonneg (by positivity) hd
  have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => one i j
  simp only [sum_add_distrib, ← mul_sum] at hh
  rw [sum_comm (f := fun i j => wt A z j i)] at hh
  unfold E
  linarith only [hh, common A hs z]

-- X、Y 分别为只邻接覆盖边一个端点的其余顶点。单独保留两侧之间的差平方和。
def diff (z : Fin n → ℝ) (a b i : Fin n) := D z a i - D z b i

lemma cross (X Y : Finset (Fin n)) (z : Fin n → ℝ) (a b : Fin n) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p + q = 1 ∧
      0 ≤ (n : ℝ) * (n * (p*q*D z a b) + q * (∑ i ∈ X, diff z a b i)
        - p * (∑ i ∈ Y, diff z a b i)) + ∑ i ∈ X, ∑ j ∈ Y, D z i j := by
  by_cases he : (X.card : ℝ) + Y.card = 0
  · have h0 : X.card + Y.card = 0 := by exact_mod_cast he
    have hx : X = ∅ := card_eq_zero.mp (by omega)
    have hy : Y = ∅ := card_eq_zero.mp (by omega)
    exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by simp [hx, hy]⟩
  let t : ℝ := ((X.card : ℝ) + Y.card)⁻¹
  have ht : 0 ≤ t := by unfold t; positivity
  refine ⟨X.card * t, Y.card * t, by positivity, by positivity, ?_, ?_⟩
  · rw [← add_mul]
    exact mul_inv_cancel₀ he
  have one (i j : Fin n) :
      0 ≤ ((n : ℝ)*t)^2 * D z a b + n*t * diff z a b i
        - n*t * diff z a b j + D z i j := by
    unfold diff D
    linarith only [sq_nonneg ((z i - z j) - n*t*(z a - z b))]
  have H := sum_nonneg (s := X) fun i _ => sum_nonneg (s := Y) fun j _ => one i j
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at H
  linarith only [H]

def side (A : Reln n) (a b : Fin n) :=
  univ.filter fun i => i ≠ a ∧ i ≠ b ∧ ¬ A b i

@[simp] lemma mem_side (A : Reln n) (a b i : Fin n) :
    i ∈ side A a b ↔ i ≠ a ∧ i ≠ b ∧ ¬ A b i := by simp [side]

def cost (A : Reln n) (z : Fin n → ℝ) (i j : Fin n) :=
  if A i j then D z i j else 0

lemma star (A : Reln n) (a b : Fin n) (hab : a ≠ b) (ha : A a b) (hb : A b a)
    (hd : ∀ i, A a i ∨ A b i) (z : Fin n → ℝ)
    (h : ∑ i, z i = 0) (h' : ∑ i, z i ^ 2 = 1) :
    (n : ℝ) * (1 + D z a b) ≤
      n * (∑ i, (cost A z a i + cost A z b i)) +
        ∑ i ∈ side A a b, ∑ j ∈ side A b a, D z i j := by
  obtain ⟨p, q, hp, hq, hpq, hc⟩ := cross (side A a b) (side A b a) z a b
  have one (i : Fin n) :
      p * D z a i + q * D z b i + (if i = a then p * D z a b else 0) +
      (if i = b then q * D z a b else 0) +
      q * (if i ∈ side A a b then diff z a b i else 0) -
      p * (if i ∈ side A b a then diff z a b i else 0) ≤
      cost A z a i + cost A z b i := by
    have e (u : ℝ) : p * u + q * u = u := by rw [← add_mul, hpq, one_mul]
    by_cases ia : i = a
    · subst i
      simp only [cost, mem_side, ne_eq, not_true_eq_false, false_and, and_false,
        if_false, if_true, if_neg hab, if_pos hb, flipD z b a, show D z a a = 0 by simp [D],
        ite_self, mul_zero, add_zero, zero_add, sub_zero]
      linarith only [e (D z a b)]
    by_cases ib : i = b
    · subst i
      simp [cost, hab.symm, ha, show D z b b = 0 by simp [D], e]
    simp only [mem_side, ia, ib, ne_eq, not_false_eq_true, true_and, if_false,
      add_zero, cost, diff]
    rcases hd i with hi | hi
    · by_cases hj : A b i
      · simp only [hi, hj, not_true_eq_false, if_true, if_false, mul_zero, add_zero, sub_zero]
        linarith only [e (D z a i), e (D z b i), mul_nonneg hp (posD z b i),
          mul_nonneg hq (posD z a i)]
      · simp only [hi, hj, not_true_eq_false, not_false_eq_true, if_true, if_false]
        linarith only [e (D z a i)]
    · by_cases hj : A a i
      · simp only [hi, hj, not_true_eq_false, if_true, if_false, mul_zero, add_zero, sub_zero]
        linarith only [e (D z a i), e (D z b i), mul_nonneg hp (posD z b i),
          mul_nonneg hq (posD z a i)]
      · simp only [hi, hj, not_true_eq_false, not_false_eq_true, if_true, if_false]
        linarith only [e (D z b i)]
  have hs := sum_le_sum (s := univ) fun i _ => one i
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ,
    if_true, ← sum_filter, filter_mem_eq_inter, univ_inter, row z h h'] at hs
  have hv : p*q*D z a b ≤ p * z a ^ 2 + q * z b ^ 2 := by
    unfold D
    have eq : p * z a ^ 2 + q * z b ^ 2 - p*q*(z a - z b)^2 =
        (p*z a + q*z b)^2 := by
      linear_combination -(p * z a ^ 2 + q * z b ^ 2) * hpq
    exact sub_nonneg.mp (eq.symm ▸ sq_nonneg _)
  have hh : 1 + D z a b + (n : ℝ) * (p*q*D z a b) +
      q * (∑ i ∈ side A a b, diff z a b i) -
      p * (∑ i ∈ side A b a, diff z a b i) ≤
      ∑ i, (cost A z a i + cost A z b i) := by
    rw [sum_add_distrib]
    linarith only [hs, hpq, congrArg (fun r : ℝ => r * D z a b) hpq,
      mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n)]
  linarith only [hc, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)]

def cut (A : Reln n) (a b : Fin n) : Reln n :=
  fun i j => i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b ∧ A i j

lemma cost_symm (A : Reln n) (hs : ∀ i j, A i j ↔ A j i) (z : Fin n → ℝ)
    (i j : Fin n) : cost A z i j = cost A z j i := by
  simp only [cost, hs i j, flipD z i j]

lemma splitE (A : Reln n) (hs : ∀ i j, A i j ↔ A j i) (a b : Fin n)
    (hab : a ≠ b) (ha : A a b) (z : Fin n → ℝ) :
    E A z = E (cut A a b) z + 2 * (∑ i, (cost A z a i + cost A z b i)) - 2 * D z a b := by
  let F (i j : Fin n) := (if i = a then cost A z a j else 0) +
    (if i = b then cost A z b j else 0) - (if i = a then if j = b then D z a b else 0 else 0)
  have eab : cost A z a b = D z a b := if_pos ha
  have eba : cost A z b a = D z a b := (cost_symm A hs z b a).trans eab
  have self (i : Fin n) : cost A z i i = 0 := by simp [cost, D]
  have one (i j : Fin n) :
      cost A z i j = cost (cut A a b) z i j + F i j + F j i := by
    have ec : cost (cut A a b) z i j =
        if i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b then cost A z i j else 0 := by
      unfold cost cut; split_ifs <;> grind
    rw [ec]
    by_cases ia : i = a <;> by_cases ib : i = b <;>
      by_cases ja : j = a <;> by_cases jb : j = b <;>
      simp_all only [F, ne_eq, not_true_eq_false, not_false_eq_true, and_false, false_and,
        true_and, if_true, if_false, add_zero, zero_add, sub_zero, sub_self,
        hab.symm, cost_symm A hs z i a, cost_symm A hs z i b]
  have sf : (∑ i, ∑ j, F i j) = (∑ i, (cost A z a i + cost A z b i)) - D z a b := by
    rw [sum_comm]
    simp [F, sum_add_distrib, sum_sub_distrib]
  change (∑ i, ∑ j, cost A z i j) = (∑ i, ∑ j, cost (cut A a b) z i j) + _ - _
  conv_lhs => simp only [one]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j => F j i), sf, sum_add_distrib]
  ring

def block (X Y : Finset (Fin n)) (z : Fin n → ℝ) (i j : Fin n) :=
  if i ∈ X then (if j ∈ Y then D z i j else 0) else 0

lemma sum_block (X Y : Finset (Fin n)) (z : Fin n → ℝ) :
    (∑ i, ∑ j, block X Y z i j) = ∑ i ∈ X, ∑ j ∈ Y, D z i j := by
  simp only [block, ← ite_sum_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]

lemma cover (A : Reln n) (a b : Fin n) (z : Fin n → ℝ)
    (h : ∑ i, z i = 0) (h' : ∑ i, z i ^ 2 = 1) (hd : ∀ i, A a i ∨ A b i) :
    E (near A) z + 2 * (∑ i ∈ side A a b, ∑ j ∈ side A b a, D z i j) ≤
      2 * (n : ℝ) + E (near (cut A a b)) z := by
  let X := side A a b
  let Y := side A b a
  have aux (i j : Fin n) (hi : i ∈ X) (hj : j ∈ Y) :
      near A i j → near (cut A a b) i j := by
    obtain ⟨ia, ib, hi'⟩ := (mem_side ..).mp hi
    obtain ⟨jb, ja, hj'⟩ := (mem_side ..).mp hj
    rintro (e | ⟨k, ki, kj⟩)
    · exact Or.inl ⟨ia, ib, ja, jb, e⟩
    · have ka : k ≠ a := fun e => hj' (e ▸ kj)
      have kb : k ≠ b := fun e => hi' (e ▸ ki)
      exact Or.inr ⟨k, ⟨ka, kb, ia, ib, ki⟩, ⟨ka, kb, ja, jb, kj⟩⟩
  have dis (i : Fin n) (hi : i ∈ X) (hi' : i ∈ Y) : False :=
    (hd i).elim ((mem_side ..).mp hi').2.2 ((mem_side ..).mp hi).2.2
  have one (i j : Fin n) :
      cost (near A) z i j + block X Y z i j + block X Y z j i ≤
      D z i j + cost (near (cut A a b)) z i j := by
    have hd' := posD z i j
    have zero : 0 ≤ cost (near (cut A a b)) z i j := by
      unfold cost; split <;> simp [hd']
    have le : cost (near A) z i j ≤ D z i j := by
      unfold cost; split <;> simp [hd']
    have main : (i ∈ X ∧ j ∈ Y) ∨ (j ∈ X ∧ i ∈ Y) →
        cost (near A) z i j ≤ cost (near (cut A a b)) z i j := by
      intro hv
      by_cases hh : near A i j
      · have hr : near (cut A a b) i j := by
          rcases hv with ⟨hi, hj⟩ | ⟨hj, hi⟩
          · exact aux i j hi hj hh
          · obtain ⟨ib, ia, hi'⟩ := (mem_side ..).mp hi
            obtain ⟨ja, jb, hj'⟩ := (mem_side ..).mp hj
            rcases hh with e | ⟨k, ki, kj⟩
            · exact Or.inl ⟨ia, ib, ja, jb, e⟩
            · have ka : k ≠ a := fun e => hi' (e ▸ ki)
              have kb : k ≠ b := fun e => hj' (e ▸ kj)
              exact Or.inr ⟨k, ⟨ka, kb, ia, ib, ki⟩, ⟨ka, kb, ja, jb, kj⟩⟩
        simp [cost, hh, hr]
      · simpa only [cost, if_neg hh] using zero
    unfold block
    rw [flipD z j i, ← ite_and, ← ite_and]
    split_ifs with h₁ h₂ h₃
    · exact (dis i h₁.1 h₂.2).elim
    · linarith only [main (.inl h₁)]
    · linarith only [main (.inr h₃)]
    · linarith only [zero, le]
  have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => one i j
  simp only [sum_add_distrib] at hh
  rw [sum_comm (f := fun i j => block X Y z j i), sum_block, total z h h'] at hh
  change E (near A) z + _ + _ ≤ _ + E (near (cut A a b)) z at hh
  unfold X Y at hh
  linarith only [hh]

lemma two_steps (A : Reln n) (hs : ∀ i j, A i j ↔ A j i) (hl : ∀ i, ¬ A i i)
    (z : Fin n → ℝ) (h : ∑ i, z i = 0) (h' : ∑ i, z i ^ 2 = 1) :
    E (near A) z ≤ n * E A z := by
  by_cases hh : ∀ i j, A i j → ∃ k, ¬ A i k ∧ ¬ A j k
  · exact short A hs hh z
  push Not at hh
  obtain ⟨a, b, ha, hd⟩ := hh
  have hab : a ≠ b := by rintro rfl; exact hl a ha
  have dom (i) : A a i ∨ A b i := or_iff_not_imp_left.mpr (hd i)
  have hsc (i j) : cut A a b i j ↔ cut A a b j i := by
    simp only [cut, hs i j]; tauto
  have hc := short (cut A a b) hsc (fun _ _ _ => ⟨a, by simp [cut]⟩) z
  rw [splitE A hs a b hab ha, mul_sub, mul_add]
  linarith only [hc, cover A a b z h h' dom, star A a b hab ha ((hs a b).mp ha) dom z h h']

-- 两步能量未计入的非对角项，两个端点都在 far 中。
def far (A : Reln n) := univ.filter fun i => ∃ j, i ≠ j ∧ ¬ near A i j

lemma far_bound (A : Reln n) (hs : ∀ i j, A i j ↔ A j i) (hl : ∀ i, ¬ A i i)
    (z : Fin n → ℝ) (h : ∑ i, z i = 0) (h' : ∑ i, z i ^ 2 = 1) :
    2 * (n : ℝ) ≤ n * E A z + 2 * (far A).card := by
  have one (i j : Fin n) : D z i j ≤ cost (near A) z i j + block (far A) (far A) z i j := by
    by_cases e : i = j
    · subst j; simp [block, cost, D]
    by_cases hn : near A i j
    · simp only [cost, if_pos hn, le_add_iff_nonneg_right, block]
      split_ifs <;> simp [posD]
    have hi : i ∈ far A := mem_filter.mpr ⟨mem_univ _, j, e, hn⟩
    have hj : j ∈ far A := by
      refine mem_filter.mpr ⟨mem_univ _, i, Ne.symm e, fun H => hn ?_⟩
      rcases H with ha | ⟨k, h₁, h₂⟩
      · exact Or.inl ((hs j i).mp ha)
      · exact Or.inr ⟨k, h₂, h₁⟩
    simp [cost, hn, block, hi, hj]
  have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => one i j
  simp only [sum_add_distrib, sum_block, total z h h', variance z (far A) 0, sub_zero] at hh
  have hz : (∑ i ∈ far A, z i ^ 2) ≤ 1 :=
    (sum_le_univ_sum_of_nonneg fun i => sq_nonneg (z i)).trans_eq h'
  change 2 * (n : ℝ) ≤ E (near A) z + _ at hh
  linarith only [hh, two_steps A hs hl z h h', sq_nonneg (∑ i ∈ far A, z i),
    mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) (far A).card)]

lemma complementary (A B : Reln n) (hs : ∀ i j, A i j ↔ A j i)
    (hc : ∀ i j, i ≠ j → ¬ A i j → B i j) :
    (far A).card + (far B).card ≤ n := by
  have dis : Disjoint (far A) (far B) := by
    refine disjoint_left.mpr ?_
    intro i hi hi'
    obtain ⟨j, ij, nj⟩ := (mem_filter.mp hi).2
    obtain ⟨k, ik, nk⟩ := (mem_filter.mp hi').2
    have bj := hc j i ij.symm (fun e => nj (.inl ((hs j i).mp e)))
    by_cases h : A i k
    · have jk : j ≠ k := by rintro rfl; exact nj (.inl h)
      have bk := hc j k jk (fun e => nj (.inr ⟨k, (hs i k).mp h, (hs j k).mp e⟩))
      exact nk (.inr ⟨j, bj, bk⟩)
    · exact nk (.inl (hc i k ik h))
  rw [← card_union_of_disjoint dis]
  simpa using card_le_univ (far A ∪ far B)

def small (f g : Fin n → ℝ) := ∑ i, ∑ j, min (D f i j) (D g i j)
def big (f g : Fin n → ℝ) := ∑ i, ∑ j, max (D f i j) (D g i j)

lemma lower (hn : 3 ≤ n) (f g : Fin n → ℝ)
    (hf : ∑ i, f i = 0) (hg : ∑ i, g i = 0)
    (hf' : ∑ i, f i ^ 2 = 1) (hg' : ∑ i, g i ^ 2 = 1) :
    2 ≤ small f g := by
  let A : Reln n := fun i j => i ≠ j ∧ D f i j ≤ D g i j
  let B : Reln n := fun i j => i ≠ j ∧ D g i j < D f i j
  have sa (i j) : A i j ↔ A j i := by
    simp only [A, flipD f i j, flipD g i j, ne_comm (a := i) (b := j)]
  have sb (i j) : B i j ↔ B j i := by
    simp only [B, flipD f i j, flipD g i j, ne_comm (a := i) (b := j)]
  have card : ((far A).card : ℝ) + (far B).card ≤ n := by
    exact_mod_cast complementary A B sa (fun i j e h => ⟨e, lt_of_not_ge fun h' => h ⟨e, h'⟩⟩)
  have he : small f g = E A f + E B g := by
    unfold small E
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases e : i = j
    · subst j; simp [A, B, D]
    rcases le_or_gt (D f i j) (D g i j) with h | h
    · simp [A, B, e, h, not_lt.mpr h]
    · simp [A, B, e, h, not_le.mpr h, min_eq_right h.le]
  rw [he]
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply le_of_mul_le_mul_left _ hn'
  linarith only [card, far_bound A sa (by simp [A]) f hf hf', far_bound B sb (by simp [B]) g hg hg']

lemma totals (f g : Fin n → ℝ)
    (hf : ∑ i, f i = 0) (hg : ∑ i, g i = 0)
    (hf' : ∑ i, f i ^ 2 = 1) (hg' : ∑ i, g i ^ 2 = 1) :
    small f g + big f g = 4 * (n : ℝ) := by
  unfold small big
  simp only [← sum_add_distrib, min_add_max]
  simp only [sum_add_distrib, total f hf hf', total g hg hg']
  ring

lemma ratio (hn : 3 ≤ n) (f g : Fin n → ℝ)
    (hf : ∑ i, f i = 0) (hg : ∑ i, g i = 0)
    (hf' : ∑ i, f i ^ 2 = 1) (hg' : ∑ i, g i ^ 2 = 1) :
    (1 : ℝ) / (2 * n - 1) ≤ small f g / big f g := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 2 * (n : ℝ) ≤ big f g := by
    rw [← total f hf hf']
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => le_max_left (D f i j) (D g i j)
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  linarith only [totals f g hf hg hf' hg',
    mul_le_mul_of_nonneg_left (lower hn f g hf hg hf' hg') (Nat.cast_nonneg (α := ℝ) n)]

lemma sharp (hn : 3 ≤ n) (f g : Fin n → ℝ)
    (hf : ∑ i, f i = 0) (hg : ∑ i, g i = 0)
    (hf' : ∑ i, f i ^ 2 = 1) (hg' : ∑ i, g i ^ 2 = 1)
    (c : Fin n) (hc : f c = 0) (hconst : ∀ i j, i ≠ c → j ≠ c → g i = g j) :
    small f g / big f g = (1 : ℝ) / (2 * n - 1) := by
  let F (i j : Fin n) := if i = c then D f c j else 0
  have one (i j : Fin n) : min (D f i j) (D g i j) ≤ F i j + F j i := by
    by_cases hi : i = c
    · subst i
      simp only [F, if_true, show D f c c = 0 by simp [D], ite_self, add_zero]
      exact min_le_left ..
    by_cases hj : j = c
    · subst j
      simp only [F, if_neg hi, zero_add, if_true, flipD f i c]
      exact min_le_left ..
    simp only [F, if_neg hi, if_neg hj, zero_add]
    exact (min_le_right _ _).trans (by simp [D, hconst i j hi hj])
  have sf : (∑ i, ∑ j, F i j) = 1 := by
    rw [sum_comm]
    simp [F, row f hf hf', hc]
  have hs : small f g = 2 := by
    refine le_antisymm ?_ (lower hn f g hf hg hf' hg')
    have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => one i j
    simp only [sum_add_distrib] at hh
    rw [sum_comm (f := fun i j => F j i), sf, one_add_one_eq_two] at hh
    exact hh
  have hb := totals f g hf hg hf' hg'
  rw [hs] at hb
  rw [hs, show big f g = 2 * (2 * (n : ℝ) - 1) by linarith]
  simpa only [mul_one] using mul_div_mul_left (1 : ℝ) (2 * n - 1) (by norm_num : (2 : ℝ) ≠ 0)

lemma witness (hn : 3 ≤ n) :
    ∃ f g : Fin n → ℝ, (∑ i, f i) = 0 ∧ (∑ i, g i) = 0 ∧
        (∑ i, f i * g i) = 0 ∧
        (∑ i, f i ^ 2) = 1 ∧ (∑ i, g i ^ 2) = 1 ∧
        small f g / big f g = (1 : ℝ) / (2 * n - 1) := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have ab : a ≠ b := by simp [a, b]
  have ca : c ≠ a := by simp [c, a]
  have cb : c ≠ b := by simp [c, b]
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let u := Real.sqrt (1 / 2)
  let v := Real.sqrt (1 / ((n : ℝ) * (n - 1)))
  have hu : u^2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < (n : ℝ) * (n - 1) := by
    exact mul_pos (by linarith) (by linarith)
  have hv : (n : ℝ) * (n - 1) * v^2 = 1 := by
    rw [show v^2 = 1 / ((n : ℝ) * (n - 1)) from Real.sq_sqrt (by positivity)]
    exact mul_one_div_cancel hpos.ne'
  let f := fun i : Fin n => (if i = a then u else 0) - (if i = b then u else 0)
  let g := fun i : Fin n => (if i = c then (n : ℝ) * v else 0) - v
  have hf : ∑ i, f i = 0 := by simp [f, sum_sub_distrib]
  have hg : ∑ i, g i = 0 := by simp [g, sum_sub_distrib]
  have hc : f c = 0 := by simp [f, ca, cb]
  have hfg : ∑ i, f i * g i = 0 := by
    have e (i) : f i * g i = f i * (-v) := by
      by_cases hi : i = c
      · simp [hi, hc]
      · simp [g, hi]
    simp only [e, ← sum_mul, hf, zero_mul]
  have hf' : ∑ i, f i ^ 2 = 1 := by
    have e (i) : f i ^ 2 = (if i = a then u^2 else 0) + (if i = b then u^2 else 0) := by
      by_cases hi : i = a
      · simp [f, hi, ab]
      · by_cases hj : i = b <;> simp [f, hi, hj, ab.symm]
    simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, if_true, hu]
    norm_num
  have hg' : ∑ i, g i ^ 2 = 1 := by
    have e (i) : g i ^ 2 =
        (if i = c then ((n : ℝ)^2 - 2*n)*v^2 else 0) + v^2 := by
      unfold g
      split <;> ring
    simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, nsmul_eq_mul,
      card_univ, Fintype.card_fin]
    linarith only [hv]
  exact ⟨f, g, hf, hg, hfg, hf', hg', sharp hn f g hf hg hf' hg' c hc
    (fun i j hi hj => by simp [g, hi, hj])⟩

end PairEnergy

theorem OMA.solution : type_of% @OMA.S_mo_260169_c2.main := by
  intro n hn
  refine ⟨?_, PairEnergy.witness hn⟩
  intro f g hf hg _ hf' hg'
  exact PairEnergy.ratio hn f g hf hg hf' hg'
