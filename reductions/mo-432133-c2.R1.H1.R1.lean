import OMAReductions.R_mo_432133_c2_R1

/- From hereditary growth to a question on the weight distribution of binary
linear codes. The small expansion ball approach also appears in the notes
of @Misty-Finity on mo-432133-c2. Here the size of the exceptional list,
the minimum distance and the dual distance are constrained simultaneously. -/

namespace OMA.R_mo_432133_c2_R1_H1_R1

open Finset Module Submodule
open scoped Pointwise Classical

/-- Uniform sampling of characters with no short dependence. For iid samples
use Hoeffding for the 2^n characters and the atom bound for each nonempty
subset sum, conditioning on all but one of its members. -/
def H1 : Prop :=
  ∀ L : ℕ, 256 ≤ L → ∃ N : ℕ, ∀ n : ℕ, N < n →
    ∀ p : (Fin n → ZMod 2) → ℝ, (∀ y, 0 ≤ p y) → (∑ y, p y) = 1 →
    (∀ y, p y ^ 2 * 2^n ≤ 1) →
    ∃ y : Fin (L^4 * n) → (Fin n → ZMod 2),
      (∀ I : Finset (Fin (L^4 * n)), I.Nonempty → L * I.card ≤ n → ∑ i ∈ I, y i ≠ 0) ∧
      ∀ x : Fin n → ZMod 2,
        |(∑ i, if x ⬝ᵥ y i = 0 then (1:ℝ) else -1) / (↑(L^4 * n : ℕ) : ℝ) -
          (∑ z, p z * (if x ⬝ᵥ z = 0 then (1:ℝ) else -1))| ≤ 1 / (L:ℝ)

/-- The coding question. Bias is one minus twice relative weight. For some
precision L, can one restrict messages by boundedly many affine checks so
the list at fixed positive bias is only linear in the dimension? -/
def H2 : Prop :=
  ∀ K : ℕ, 0 < K → ∃ L t N : ℕ, 256 ≤ L ∧ 2*K ≤ L ∧ ∀ n : ℕ, N < n →
    ∀ y : Fin (L^4 * n) → (Fin n → ZMod 2),
    (∀ I : Finset (Fin (L^4 * n)), I.Nonempty → L * I.card ≤ n → ∑ i ∈ I, y i ≠ 0) →
    let b := fun x : Fin n → ZMod 2 =>
      (∑ i, if x ⬝ᵥ y i = 0 then (1:ℝ) else -1) / (↑(L^4 * n : ℕ) : ℝ)
    (∀ x, x ≠ 0 → -(1 / (L:ℝ)) ≤ b x ∧ b x ≤ 1/2 + 1 / (L:ℝ)) →
    (univ.filter fun x => 1 / (L:ℝ) < b x).card ^ 8 ≤ 2^n →
    ∃ (U : Submodule (ZMod 2) (Fin n → ZMod 2)) (v : Fin n → ZMod 2),
      n - finrank (ZMod 2) U ≤ t ∧
      (univ.filter fun x => x - v ∈ U ∧ 1 / (K:ℝ) ≤ b x).card ≤ t*n

variable {n k r : ℕ} {A S : Finset (Fin n → ZMod 2)}

/-- At any scale where the threshold is met, raise the volume to a power
of two by iterating the hypothesis. -/
lemma iterate_volume (hk : 0 < k) (h0 : 0 ∈ A)
    (hg : ∀ s : ℕ, 0 < s → ∀ Y : Finset (Fin n → ZMod 2),
      0 ∈ Y → Y ⊆ s • A → 2^(k*s) ≤ Y.card → Y.card^2 < (k • Y).card)
    (hr : 0 < r) (j : ℕ) (h : 2^(k^j*r) ≤ (r • A).card) :
    (r • A).card ^ (2^j) ≤ ((k^j*r) • A).card := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hle : k^j*r ≤ k^(j+1)*r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk (by omega))
    have ih' := ih ((Nat.pow_le_pow_right (by decide : 0 < 2) hle).trans h)
    have hm := card_le_card (nsmul_subset_nsmul (Subset.refl A) h0
      (Nat.le_mul_of_pos_left r (show 0 < k^j by positivity)))
    rw [pow_succ' k, mul_assoc] at h ⊢
    rw [pow_succ 2, pow_mul, ← smul_smul]
    exact (Nat.pow_le_pow_left ih' 2).trans
      (hg _ (by positivity) _ (zero_mem_nsmul h0) (Subset.refl _) (h.trans hm)).le

lemma small_ball (hk : 0 < k) (h0 : 0 ∈ A)
    (hg : ∀ s : ℕ, 0 < s → ∀ Y : Finset (Fin n → ZMod 2),
      0 ∈ Y → Y ⊆ s • A → 2^(k*s) ≤ Y.card → Y.card^2 < (k • Y).card)
    (hr : 0 < r) (hb : 16 * k^4 * r ≤ n) : (r • A).card ^ 16 ≤ 2^n := by
  by_cases h : 2^(k^4*r) ≤ (r • A).card
  · have hc := (iterate_volume hk h0 hg hr 4 h).trans (card_le_univ _)
    simpa [Fintype.card_fun, ZMod.card] using hc
  · refine (Nat.pow_le_pow_left (le_of_not_ge h) 16).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by linarith)

lemma slow_step {K : ℕ} (h : (r • A).card < K^r) :
    ∃ s < r, ((s+1) • A).card ≤ K * (s • A).card := by
  by_contra! hbad
  have grow (i : ℕ) (hi : i ≤ r) : K^i ≤ (i • A).card := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left K (ih (by omega))).trans (hbad i hi).le
  exact h.not_ge (grow r le_rfl)

lemma small_step (hk : 0 < k) (h0 : 0 ∈ A)
    (hg : ∀ s : ℕ, 0 < s → ∀ Y : Finset (Fin n → ZMod 2),
      0 ∈ Y → Y ⊆ s • A → 2^(k*s) ≤ Y.card → Y.card^2 < (k • Y).card)
    (hn : 16*k^4 ≤ n) :
    ∃ B S : Finset (Fin n → ZMod 2), 0 < B.card ∧ B ⊆ S ∧ S.card ^ 16 ≤ 2^n ∧
      S.card ≤ 2^(32*k^4) * B.card ∧ ∀ a ∈ A, ∀ x ∈ B, x + a ∈ S := by
  let r := n / (16*k^4)
  have hr : 0 < r := Nat.div_pos hn (by positivity)
  have hu : 16*k^4*r ≤ n := Nat.mul_div_le _ _
  have hv := small_ball hk h0 hg hr hu
  have hc : (r • A).card < (2^(32*k^4))^r := by
    have hh := Nat.lt_div_mul_add (a := n) (show 0 < 16*k^4 by positivity)
    change n < r * _ + _ at hh
    have hb : n < 32*k^4*r := by
      nlinarith only [hh, Nat.le_mul_of_pos_left (16*k^4) hr]
    rw [← pow_mul]
    exact (le_trans (Nat.le_self_pow (by decide : 16 ≠ 0) _) hv).trans_lt
      ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hb)
  obtain ⟨s,hs,hh⟩ := slow_step hc
  refine ⟨s • A, (s+1) • A, card_pos.mpr ⟨0, zero_mem_nsmul h0⟩,
    nsmul_subset_nsmul (Subset.refl A) h0 (by omega), ?_, hh, ?_⟩
  · exact (Nat.pow_le_pow_left (card_le_card
      (nsmul_subset_nsmul (Subset.refl A) h0 (show s+1 ≤ r from hs))) 16).trans hv
  · intro a ha x hx
    rw [add_nsmul, one_nsmul]
    exact mem_add.mpr ⟨x,hx,a,ha,rfl⟩

lemma bit_sign (x y : ZMod 2) :
    (if x+y = 0 then (1:ℝ) else -1) =
      (if x = 0 then (1:ℝ) else -1) * (if y = 0 then (1:ℝ) else -1) := by
  rcases OMA.R_mo_432133_c2_R1.bit x with rfl | rfl <;>
    rcases OMA.R_mo_432133_c2_R1.bit y with rfl | rfl <;>
    simp [show (1:ZMod 2) + 1 = 0 by decide]

lemma orthogonal (x : Fin n → ZMod 2) :
    (∑ y : Fin n → ZMod 2, if x ⬝ᵥ y = 0 then (1:ℝ) else -1) =
      if x = 0 then 2^n else 0 := by
  by_cases hx : x = 0
  · subst x
    simp [ZMod.card]
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := not_forall.mp (fun h => hx (funext h))
  have h := Equiv.sum_comp (Equiv.addRight (Pi.single i (1:ZMod 2)))
    (fun y : Fin n → ZMod 2 => if x ⬝ᵥ y = 0 then (1:ℝ) else -1)
  simp only [Equiv.coe_addRight, dotProduct_add, bit_sign, dotProduct_single,
    mul_one, if_neg hi, mul_neg, sum_neg_distrib] at h
  rw [if_neg hx]
  exact eq_zero_of_neg_eq h

/-- Autocorrelation counts ordered pairs. -/
lemma walsh (S : Finset (Fin n → ZMod 2)) (x : Fin n → ZMod 2) :
    (∑ y : Fin n → ZMod 2,
      (∑ a ∈ S, if a ⬝ᵥ y = 0 then (1:ℝ) else -1)^2 *
      (if x ⬝ᵥ y = 0 then (1:ℝ) else -1)) =
    (S.filter fun a => x+a ∈ S).card * (2:ℝ)^n := by
  let c := fun (a y : Fin n → ZMod 2) => if a ⬝ᵥ y = 0 then (1:ℝ) else -1
  have hadd (a b y) : c (a+b) y = c a y * c b y := by
    simp only [c, add_dotProduct, bit_sign]
  change (∑ y, (∑ a ∈ S, c a y)^2 * c x y) = _
  simp only [sq, sum_mul]
  simp only [mul_sum, sum_mul]
  simp only [mul_assoc]
  rw [sum_comm, ← sum_boole (R := ℝ), sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  have hel (b : Fin n → ZMod 2) :
      (∑ y, c a y * (c b y * c x y)) = if x+a = b then (2:ℝ)^n else 0 := by
    have hz : a+b+x = 0 ↔ x+a = b := by
      rw [add_comm (a+b), ← add_assoc, add_eq_zero_iff_eq_neg]
      have hneg : -b = b := by ext i; exact CharTwo.neg_eq _
      rw [hneg]
    simp_rw [← mul_assoc, ← hadd]
    exact (orthogonal (a+b+x)).trans (if_congr hz rfl rfl)
  simp_rw [hel]
  rw [sum_ite_eq]
  split <;> simp

/-- Mix the squared Walsh spectrum with the uniform distribution. The
first term bounds nontrivial biases by one half. The second term records
the intersections with translates of S. -/
lemma measure_of_small_set (hS : 0 < S.card) (hs : S.card^16 ≤ 2^n) :
    ∃ p : (Fin n → ZMod 2) → ℝ, (∀ y, 0 ≤ p y) ∧ (∑ y, p y) = 1 ∧
      (∀ y, p y ^ 2 * 2^n ≤ 1) ∧
      ∀ x : Fin n → ZMod 2, (∑ y, p y * (if x ⬝ᵥ y = 0 then (1:ℝ) else -1)) =
        ((if x = 0 then (S.card:ℝ) else 0) + (S.filter fun a => x+a ∈ S).card) /
        (2 * S.card : ℝ) := by
  let f := fun y : Fin n → ZMod 2 => ∑ a ∈ S, if a ⬝ᵥ y = 0 then (1:ℝ) else -1
  let p := fun y => ((S.card:ℝ) + f y ^ 2) / ((2*S.card:ℝ)*2^n)
  have hc : (0:ℝ) < S.card := by exact_mod_cast hS
  have hnon (y) : 0 ≤ p y := by unfold p; positivity
  have hmean (x : Fin n → ZMod 2) :
      (∑ y, p y * (if x ⬝ᵥ y = 0 then (1:ℝ) else -1)) =
        ((if x = 0 then (S.card:ℝ) else 0) + (S.filter fun a => x+a ∈ S).card) /
        (2 * S.card : ℝ) := by
    simp only [p, div_mul_eq_mul_div, ← sum_div, add_mul, sum_add_distrib, ← mul_sum]
    unfold f
    rw [orthogonal, walsh]
    split <;> field_simp
    ring
  refine ⟨p, hnon, ?_, ?_, hmean⟩
  · have h := hmean 0
    simpa [filter_mem_eq_inter, ← two_mul, ne_of_gt hc] using h
  intro y
  have hf : |f y| ≤ (S.card:ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [apply_ite abs, abs_one, abs_neg, ite_self, sum_const, nsmul_eq_mul, mul_one]
    exact le_rfl
  have hc1 : (1:ℝ) ≤ S.card := by exact_mod_cast hS
  have ht : p y ≤ S.card / (2:ℝ)^n := by
    unfold p
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [sq_abs (f y), pow_le_pow_left₀ (abs_nonneg (f y)) hf 2]
  have ht' : (S.card:ℝ)^2 ≤ 2^n := by
    exact_mod_cast (Nat.pow_le_pow_right hS (by decide : 2 ≤ 16)).trans hs
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hnon y) ht 2) (by positivity)).trans ?_
  field_simp
  exact ht'

lemma profile {B : Finset (Fin n → ZMod 2)} {R L : ℕ}
    (hB : 0 < B.card) (hBS : B ⊆ S) (hs : S.card^16 ≤ 2^n)
    (hR : 0 < R) (hc : S.card ≤ R * B.card)
    (ha : ∀ a ∈ A, ∀ x ∈ B, x + a ∈ S)
    (hL : 2 * (4*R) ≤ L)
    (b : (Fin n → ZMod 2) → ℝ)
    (hb : ∀ x : Fin n → ZMod 2,
      |b x - ((if x = 0 then (S.card:ℝ) else 0) + (S.filter fun a => x+a ∈ S).card) /
        (2 * S.card : ℝ)| ≤ 1 / (L:ℝ)) :
    (∀ x, x ≠ 0 → -(1 / (L:ℝ)) ≤ b x ∧ b x ≤ 1/2 + 1 / (L:ℝ)) ∧
    (univ.filter fun x => 1 / (L:ℝ) < b x).card ^ 8 ≤ 2^n ∧
    ∀ a ∈ A, 1 / (↑(4*R : ℕ) : ℝ) ≤ b a := by
  have hp : (0:ℝ) < S.card := by exact_mod_cast hB.trans_le (card_le_card hBS)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have hh := abs_le.mp (hb x)
    rw [if_neg hx, zero_add] at hh
    have hf : ((S.filter fun a => x+a ∈ S).card : ℝ) ≤ S.card := by
      exact_mod_cast card_filter_le S _
    have hu : ((S.filter fun a => x+a ∈ S).card : ℝ) / (2 * S.card : ℝ) ≤ 1/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hl : 0 ≤ ((S.filter fun a => x+a ∈ S).card : ℝ) / (2 * S.card : ℝ) := by positivity
    constructor <;> linarith [hh.1, hh.2]
  · have hh : (univ.filter fun x => 1 / (L:ℝ) < b x) ⊆ S + S := by
      intro x hx
      by_cases hz : x = 0
      · obtain ⟨a,ha'⟩ := card_pos.mp hB
        exact mem_add.mpr ⟨a,hBS ha',a,hBS ha',by rw [hz]; ext i; exact CharTwo.add_self_eq_zero _⟩
      have hh := (abs_le.mp (hb x)).2
      have ht := (mem_filter.mp hx).2
      have hf : (S.filter fun a => x+a ∈ S).Nonempty := by
        by_contra hem
        rw [not_nonempty_iff_eq_empty.mp hem, card_empty, Nat.cast_zero, if_neg hz,
          zero_add, zero_div, sub_zero] at hh
        exact ht.not_ge hh
      obtain ⟨a,ha'⟩ := hf
      obtain ⟨h₁,h₂⟩ := mem_filter.mp ha'
      exact mem_add.mpr ⟨x+a,h₂,a,h₁,by
        rw [add_assoc, show a + a = 0 by ext i; exact CharTwo.add_self_eq_zero _, add_zero]⟩
    refine (Nat.pow_le_pow_left ((card_le_card hh).trans card_add_le) 8).trans ?_
    rw [← sq, ← pow_mul]
    exact hs
  · intro a ha'
    have hm : B ⊆ S.filter fun x => a+x ∈ S :=
      fun x hx => mem_filter.mpr ⟨hBS hx, by rw [add_comm]; exact ha a ha' x hx⟩
    have hu : (S.card:ℝ) ≤ R * ((S.filter fun x => a+x ∈ S).card : ℝ) := by
      exact_mod_cast hc.trans (Nat.mul_le_mul_left R (card_le_card hm))
    have hr : (0:ℝ) < R := by exact_mod_cast hR
    have hw : (1:ℝ) / (2 * R) ≤
        ((if a = 0 then (S.card:ℝ) else 0) + (S.filter fun x => a+x ∈ S).card) /
        (2 * S.card : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      split <;> nlinarith
    have hl : 1 / (L:ℝ) ≤ 1 / (4 * R : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show 4*R ≤ L by omega))
    have he : 1 / (2 * R : ℝ) = 2 * (1 / (4 * R : ℝ)) := by field_simp; norm_num
    push_cast
    linarith [(abs_le.mp (hb a)).1]

/-- Split a list of linear size into at most 3t sets of half the dimension
and use their spans. -/
lemma list_cover {t : ℕ} (h : S.card ≤ t*n) (hn : 12*t+2 ≤ n) :
    ∃ D : Finset (Submodule (ZMod 2) (Fin n → ZMod 2)), D.card ≤ 3*t ∧
      (∀ W ∈ D, finrank (ZMod 2) W + 2*(3*t) ≤ n) ∧ ∀ x ∈ S, ∃ W ∈ D, x ∈ W := by
  have hh : Fintype.card S ≤ Fintype.card (Fin (3*t) × Fin (n/2)) := by
    rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      mul_comm 3 t, mul_assoc]
    exact h.trans (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hh
  let T (i : Fin (3*t)) := (univ.filter fun x : S => (e x).1 = i)
  let W (i : Fin (3*t)) := span (ZMod 2) ((T i).image Subtype.val : Set (Fin n → ZMod 2))
  refine ⟨univ.image W, card_image_le.trans (by simp), ?_, ?_⟩
  · intro U hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    have hc : (T i).card ≤ (univ : Finset (Fin (n/2))).card := by
      apply card_le_card_of_injOn (fun x => (e x).2) (fun _ _ => mem_univ _)
      intro x hx y hy he
      exact e.injective (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he)
    rw [card_univ, Fintype.card_fin] at hc
    have hb : finrank (ZMod 2) (W i) ≤ n/2 :=
      (finrank_span_finset_le_card (R := ZMod 2) _).trans (card_image_le.trans hc)
    omega
  · intro x hx
    let a : S := ⟨x,hx⟩
    refine ⟨W (e a).1, mem_image_of_mem W (mem_univ _), subset_span ?_⟩
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩

theorem main : H1 → H2 → OMA.R_mo_432133_c2_R1.H1 := by
  intro sample codes k hk
  let R : ℕ := 2^(32*k^4)
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨L,t,N,hL,hgap,hcodes⟩ := codes (4*R) (by positivity)
  obtain ⟨M,hsample⟩ := sample L hL
  refine ⟨3*t, N + M + 12*t + 2 + 16*k^4, ?_⟩
  intro n hn A h0 hg
  obtain ⟨B,S,hB,hBS,hs,hc,ha⟩ := small_step hk h0 hg (by omega)
  obtain ⟨p,hp,hp',hcap,hmean⟩ := measure_of_small_set (hB.trans_le (card_le_card hBS)) hs
  obtain ⟨y,hy,hy'⟩ := hsample n (by omega) p hp hp' hcap
  let b := fun x : Fin n → ZMod 2 =>
    (∑ i, if x ⬝ᵥ y i = 0 then (1:ℝ) else -1) / (↑(L^4 * n : ℕ) : ℝ)
  obtain ⟨hbound,hlist,hlarge⟩ := profile hB hBS hs hr hc ha hgap b (by
    intro x
    rw [← hmean]
    exact hy' x)
  obtain ⟨U,v,hu,hv⟩ := hcodes n (by omega) y hy hbound hlist
  obtain ⟨D,hd,hd',hcover⟩ := list_cover hv (by omega)
  refine ⟨U, by omega, v, D, hd, hd', ?_⟩
  intro a ha' hu'
  exact hcover a (mem_filter.mpr ⟨mem_univ _, hu', hlarge a ha'⟩)
end OMA.R_mo_432133_c2_R1_H1_R1
