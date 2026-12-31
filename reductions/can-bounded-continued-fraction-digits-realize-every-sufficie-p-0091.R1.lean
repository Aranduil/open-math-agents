import OMAStatements.S_can_bounded_continued_fraction_digits_realize_every_sufficie_p_0091

-- Reduction can-bounded-continued-fraction-digits-realize-every-sufficie-p-0091.R1 of Can bounded continued-fraction digits realize every sufficiently large determinant-one trace?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_can_bounded_continued_fraction_digits_realize_every_sufficie_p_0091_R1

open OMA.S_can_bounded_continued_fraction_digits_realize_every_sufficie_p_0091 (M)

-- Count inverse pairs throughout a window of width comparable to t^(15/16).
-- Both fractions only have to avoid approximations with 1024 u^2 < b.
-- No particular integer in the window needs to occur.
def H1 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    let m := Nat.log 2 t / 32
    let R := (2:ℕ)^m
    let w := t / (R*R)
    let S := t * (w+1) / (24 * R)
    ∃ P : Finset (ℤ × ℤ × ℤ), 3*S ≤ P.card ∧
      ∀ bxy ∈ P,
        let b := bxy.1
        let x := bxy.2.1
        let y := bxy.2.2
        0 < x ∧ x < b ∧ 0 < y ∧ y < b ∧ b ∣ x * y - 1 ∧
        (t : ℤ) ≤ b + x + y ∧ b + x + y ≤ (t : ℤ) + w ∧
        ∀ u p : ℤ, 1 ≤ u → 1024 * u * u < b →
          b ≤ 1024 * u * |u * x - p * b| ∧ b ≤ 1024 * u * |u * y - p * b|

-- Compare the low binomial moments of the number B of digits above 1024.
-- A and C contain ALL positive odd tails after the fixed initial digit 1,
-- at one trace and over the window, respectively. The factors in front of
-- the sums account for the unequal sizes of the two samples. The term for
-- i = 0 cancels. For i > 0 each summand counts i marked large digits and
-- places no upper bound on any unmarked digit.
def H2 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    let m := Nat.log 2 t / 32
    let R := (2:ℕ)^m
    let w := t / (R*R)
    let S := t * (w+1) / (24 * R)
    let posOdd := fun l : List ℤ => l.length % 2 = 1 ∧ ∀ a ∈ l, 1 ≤ a
    let tr := fun l : List ℤ => Matrix.trace (M 1 * (l.map M).prod)
    let B := fun l : List ℤ => (l.filter fun a => decide (1024 < a)).length
    let f := fun (F : Finset (List ℤ)) (i : ℕ) => ∑ l ∈ F, ((B l).choose i : ℤ)
    ∀ A C : Finset (List ℤ), (∀ l, l ∈ A ↔ posOdd l ∧ tr l = (t:ℤ)) →
      (∀ l, l ∈ C ↔ posOdd l ∧ (t:ℤ) ≤ tr l ∧ tr l ≤ (t:ℤ) + w) →
      ∑ i ∈ Finset.range (2*m+2),
        |(C.card:ℤ) * f A i - (A.card:ℤ) * f C i| ≤ (S:ℤ)*A.card

lemma lower_corner (l : List ℤ) (hl : ∀ d ∈ l, 1 ≤ d) :
    let A := (l.map M).prod
    0 ≤ A 0 0 ∧ 0 ≤ A 0 1 ∧ 0 ≤ A 1 0 ∧ 1 ≤ A 1 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (fun d hd => hl d (List.mem_cons_of_mem a hd))
    have ha := hl a (by simp)
    simp [Matrix.mul_apply, Fin.sum_univ_two, M] at *
    exact ⟨h₃, by omega, add_nonneg h₁ (mul_nonneg (by omega) h₃),
      by nlinarith⟩

lemma unimodular (l : List ℤ) :
    let A := (l.map M).prod
    A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 ∨ A 0 0 * A 1 1 - A 0 1 * A 1 0 = -1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [Matrix.mul_apply, Fin.sum_univ_two, M] at *
    rcases ih with h | h
    · right
      linear_combination -h
    · left
      linear_combination -h

-- Euclidean descent retains both columns. The sign determines the parity
-- even at the two possible terminal expansions of a rational.
lemma euclid_word (b x y c e : ℤ) (hx : 0 < x) (hxb : x < b)
    (hy : 0 < y) (hyb : y < b) (he : e = 1 ∨ e = -1)
    (hdet : x * y - b * c = e) :
    ∃ l : List ℤ, (∀ a ∈ l, 1 ≤ a) ∧
      l.length % 2 = (if e = 1 then 1 else 0) ∧
      (l.map M).prod = !![c, x; y, b] := by
  induction b using Int.strongRec (m := 2) generalizing x y c e with
  | lt b hb => omega
  | ge b hb ih =>
    by_cases hx1 : x = 1
    · subst x
      rw [one_mul] at hdet
      rcases he with rfl|rfl
      · have hc : c = 0 := by
          by_contra h
          rcases lt_or_gt_of_ne h with h|h <;> nlinarith
        have hy1 : y = 1 := by simpa [hc] using hdet
        subst c
        subst y
        exact ⟨[b], by simp [show 1 ≤ b by omega], by simp, by simp [M]⟩
      · have hc : c = 1 := by
          by_contra h
          rcases lt_or_gt_of_ne h with h|h <;> nlinarith
        rw [hc, mul_one] at hdet
        have hy1 : y = b - 1 := by omega
        subst c
        subst y
        refine ⟨[b - 1, 1], by simp [show 1 ≤ b - 1 by omega], by simp, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    have hx2 : 2 ≤ x := by omega
    have hc : 0 < c := by
      by_contra! h
      have hxy : 2 ≤ x * y := by nlinarith
      have hbc : b * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) h
      omega
    have hcx : c < x := by
      by_contra! h
      have hbc := mul_le_mul_of_nonneg_left h (show 0 ≤ b by omega)
      have hyx : x * y + 2 ≤ b * x := by nlinarith
      omega
    let q := b / x
    let r := b % x
    have hr : 0 ≤ r := Int.emod_nonneg _ hx.ne'
    have hrx : r < x := Int.emod_lt_of_pos _ hx
    have hqr : r + x * q = b := Int.emod_add_mul_ediv _ _
    have hq : 1 ≤ q := by
      by_contra! h
      have : x * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx.le (by omega)
      omega
    have hrec : r * c - x * (y - q * c) = -e := by
      linear_combination c * hqr - hdet
    have hr0 : 0 < r := by
      by_contra! h
      rw [show r = 0 by omega, zero_mul] at hrec
      rcases lt_or_ge (y - q * c) 0 with h'|h'
      · have : x * (y - q * c) ≤ -2 := by nlinarith
        omega
      · rcases h'.eq_or_lt with h''|h''
        · rw [← h'', mul_zero] at hrec
          omega
        · have : 2 ≤ x * (y - q * c) := by nlinarith
          omega
    obtain ⟨l,hl,hpar,hm⟩ := ih x hxb r c (y-q*c) (-e) hr0 hrx hc hcx (by omega) hrec
    refine ⟨q :: l, ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|hm'
      · exact hq
      · exact hl _ hm'
    · rw [List.length_cons]
      split_ifs at * <;> omega
    · rw [List.map_cons, List.prod_cons, hm]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
      linarith

-- Cut at a digit a. The lower right entries u and v of the two pieces
-- give reciprocal errors by unimodularity, and a*u*v is at most b.
lemma digit_witness (l : List ℤ) (hl : ∀ d ∈ l, 1 ≤ d)
    (c x y b : ℤ) (hm : (l.map M).prod = !![c,x;y,b])
    (a : ℤ) (ha : a ∈ l) :
    ∃ u v p q : ℤ, 1 ≤ u ∧ 1 ≤ v ∧ a * u * v ≤ b ∧
      |u * x - p * b| = v ∧ |v * y - q * b| = u := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem ha
  have hs : ∀ d ∈ s, 1 ≤ d := fun d hd => hl d (by simp [hd])
  have ht : ∀ d ∈ t, 1 ≤ d := fun d hd => hl d (by simp [hd])
  obtain ⟨_,_,hs₁,hs₂⟩ := lower_corner s hs
  obtain ⟨_,ht₁,_,ht₂⟩ := lower_corner t ht
  let A := (s.map M).prod
  let B := (t.map M).prod
  rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons] at hm
  have h := fun i j => congrArg (fun Z : Matrix (Fin 2) (Fin 2) ℤ => Z i j) hm
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h01 h10 h11
  simp [M] at h01 h10 h11
  refine ⟨A 1 1,B 1 1,A 0 1,B 1 0,hs₂,ht₂,?_,?_,?_⟩
  · dsimp [A,B]
    have h1 := mul_nonneg hs₁ (show 0 ≤ (t.map M).prod 1 1 by omega)
    have h2 := mul_nonneg (show 0 ≤ (s.map M).prod 1 1 by omega) ht₁
    linarith
  · dsimp [A,B]
    rw [← h01, ← h11]
    rcases unimodular s with hdet|hdet
    · rw [show _ - _ = (t.map M).prod 1 1 by
            linear_combination (t.map M).prod 1 1 * hdet]
      exact abs_of_nonneg (by omega)
    · rw [show _ - _ = -(t.map M).prod 1 1 by
            linear_combination (t.map M).prod 1 1 * hdet, abs_neg]
      exact abs_of_nonneg (by omega)
  · dsimp [A,B]
    rw [← h10, ← h11]
    rcases unimodular t with hdet|hdet
    · rw [show _ - _ = (s.map M).prod 1 1 by
            linear_combination (s.map M).prod 1 1 * hdet]
      exact abs_of_nonneg (by omega)
    · rw [show _ - _ = -(s.map M).prod 1 1 by
            linear_combination (s.map M).prod 1 1 * hdet, abs_neg]
      exact abs_of_nonneg (by omega)

lemma list_to_trace (t H : ℤ) (w : List ℤ) (hpos : 0 < w.length)
    (heven : w.length % 2 = 0) (hbound : ∀ a ∈ w, 1 ≤ a ∧ a ≤ H)
    (ht : Matrix.trace (w.map M).prod = t) :
    ∃ r : ℕ, 1 ≤ r ∧ ∃ a : Fin (2 * r) → ℤ, (∀ i, 1 ≤ a i ∧ a i ≤ H) ∧
      Matrix.trace (List.ofFn fun i => M (a i)).prod = t := by
  refine ⟨w.length / 2, by omega, ?_⟩
  rw [show 2 * (w.length / 2) = w.length by omega]
  refine ⟨w.get, fun i => hbound _ (w.get_mem i), ?_⟩
  change Matrix.trace (List.ofFn (M ∘ w.get)).prod = t
  rw [← List.map_ofFn, List.ofFn_get]
  exact ht

lemma inverse_digit_word (H b x y : ℤ) (hH : 1 ≤ H)
    (hx : 0 < x) (hxb : x < b) (hy : 0 < y) (hyb : y < b) (hdiv : b ∣ x*y-1)
    (hsep : ∀ u p : ℤ, 1 ≤ u → H*u*u < b →
      b ≤ H*u*|u*x-p*b| ∧ b ≤ H*u*|u*y-p*b|) :
    ∃ l : List ℤ, l.length % 2 = 1 ∧ (∀ a ∈ l, 1 ≤ a ∧ a ≤ H) ∧
      Matrix.trace (M 1 * (l.map M).prod) = b+x+y ∧
      ((l.map M).prod 1 1, (l.map M).prod 0 1, (l.map M).prod 1 0) = (b,x,y) := by
  obtain ⟨c,hc⟩ := hdiv
  obtain ⟨l,hl,hpar,hm⟩ := euclid_word b x y c 1 hx hxb hy hyb (Or.inl rfl) (by linarith)
  refine ⟨l, by simpa using hpar, ?_, ?_, ?_⟩
  · intro a h
    refine ⟨hl _ h, ?_⟩
    obtain ⟨u,v,p,q,hu,hv,hb,hx',hy'⟩ := digit_witness _ hl _ _ _ _ hm _ h
    by_contra! hbad
    have hs : H*u*v < b :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hbad
        (by omega : 0 < u)) (by omega : 0 < v)) hb
    rcases le_total u v with huv|hvu
    · have hh := (hsep u p hu ((mul_le_mul_of_nonneg_left huv
        (show 0 ≤ H*u by nlinarith)).trans_lt hs)).1
      rw [hx'] at hh
      omega
    · rw [mul_right_comm] at hs
      have hh := (hsep v q hv ((mul_le_mul_of_nonneg_left hvu
        (show 0 ≤ H*v by nlinarith)).trans_lt hs)).2
      rw [hy'] at hh
      omega
  · rw [hm, Matrix.trace_fin_two]
    simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · rw [hm]
    rfl

-- For consecutive denominators p,b the interval has length 1/(b*(b+p)).
-- Weight each digit above 1024 by 9. The extra contribution telescopes
-- from the first such digit and costs a factor at most 65/64 per level.
lemma tilted_cylinder (b p : ℚ) (hb : 0 < b) (hp : 0 ≤ p) (hpb : p ≤ b) (D : ℕ) :
    ∑ i ∈ Finset.range D, (if 1024 ≤ i then (9:ℚ) else 1) *
       (1 / ((p + ((i:ℚ)+1)*b)*(p + ((i:ℚ)+2)*b))) ≤
       (65/64:ℚ) * (1 / (b*(b+p))) := by
  let f := fun i : ℕ => 1 / (b * (p + ((i:ℚ)+1)*b))
  let F := fun i : ℕ => f i + 8 * f (max i 1024)
  have hd (i : ℕ) : f i - f (i+1) =
      1 / ((p + ((i:ℚ)+1)*b)*(p + ((i:ℚ)+2)*b)) := by
    dsimp [f]
    push_cast
    rw [show (i:ℚ)+1+1 = i+2 by ring]
    have h1 : 0 < p + ((i:ℚ)+1)*b := by positivity
    have h2 : 0 < p + ((i:ℚ)+2)*b := by positivity
    field_simp
    ring
  calc
    _ = ∑ i ∈ Finset.range D, (F i - F (i+1)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← hd i]
      dsimp [F]
      by_cases hi : 1024 ≤ i
      · rw [if_pos hi, max_eq_left hi, max_eq_left (by omega : 1024 ≤ i+1)]
        ring
      · rw [if_neg hi, max_eq_right (by omega : i ≤ 1024),
          max_eq_right (by omega : i+1 ≤ 1024)]
        ring
    _ ≤ F 0 := by
      rw [Finset.sum_range_sub']
      exact sub_le_self _ (by dsimp [F, f]; positivity)
    _ ≤ _ := by
      have hr : 512 * (b+p) ≤ p+1025*b := by linarith
      have hh : 512 * (b*(b+p)) ≤ b*(p+1025*b) := by nlinarith
      have ht : 8 * (1/(b*(p+1025*b))) ≤ (1/64:ℚ) * (1/(b*(b+p))) := by
        field_simp
        linarith
      norm_num [F, f, add_comm p b] at ht ⊢
      linarith

lemma tree_step (A : Matrix (Fin 2) (Fin 2) ℤ) (hp : 0 ≤ A 1 0)
    (hb : 1 ≤ A 1 1) (hp' : A 1 0 ≤ A 1 1) (D : ℕ) :
    let μ := fun B : Matrix (Fin 2) (Fin 2) ℤ =>
      1 / ((B 1 1 : ℚ)*((B 1 1 : ℚ)+(B 1 0 : ℚ)))
    ∑ i ∈ Finset.range D, (if 1024 ≤ i then (9:ℚ) else 1) *
      μ (A * M ((i:ℤ)+1)) ≤ (65/64:ℚ) * μ A := by
  have h := tilted_cylinder (A 1 1) (A 1 0) (by exact_mod_cast (by omega : 0 < A 1 1))
    (by exact_mod_cast hp) (by exact_mod_cast hp') D
  apply le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp [M]
  ring_nf

lemma branching (D : ℕ) (U : Finset (List ℤ)) :
    let child := fun i : ℕ => U.image (List.cons ((i:ℤ)+1))
    let V := insert [] ((Finset.range D).biUnion child)
    (∀ w : List ℤ, w ∈ V ↔ w = [] ∨
      ∃ a l, w = a :: l ∧ 1 ≤ a ∧ a ≤ (D:ℤ) ∧ l ∈ U) ∧
    (∀ f : List ℤ → ℚ, ∑ w ∈ V, f w = f [] +
        ∑ i ∈ Finset.range D, ∑ w ∈ U, f (((i:ℤ)+1)::w)) := by
  intro child V
  constructor
  · intro w
    simp only [V, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range, child,
      Finset.mem_image]
    apply or_congr_right
    constructor
    · rintro ⟨i,hi,l,hl,rfl⟩
      exact ⟨(i:ℤ)+1,l,rfl,by omega,by omega,hl⟩
    · rintro ⟨a,l,rfl,ha,hD,hl⟩
      exact ⟨(a-1).toNat, by omega, l, hl, by rw [show ((a-1).toNat:ℤ)+1=a by omega]⟩
  · intro f
    have hd : (↑(Finset.range D) : Set ℕ).PairwiseDisjoint child := by
      intro i hi j hj hne
      apply Finset.disjoint_left.mpr
      intro w hw hv
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨t,_,h⟩ := Finset.mem_image.mp hv
      simp at h
      omega
    have hem : [] ∉ (Finset.range D).biUnion child := by simp [child]
    rw [Finset.sum_insert hem, Finset.sum_biUnion hd]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_image (by intro x _ y _ h; simpa using h)

-- Build a finite tree covering every length up to n. The geometric sum
-- includes its root, so the bound also applies to sets of mixed lengths.
set_option maxHeartbeats 800000 in
lemma tree_mass (D n : ℕ) :
    let μ := fun B : Matrix (Fin 2) (Fin 2) ℤ =>
      1 / ((B 1 1 : ℚ)*((B 1 1 : ℚ)+(B 1 0 : ℚ)))
    let bad := fun l : List ℤ => (l.filter fun a => decide (1024 < a)).length
    ∃ U : Finset (List ℤ), (∀ l, l ∈ U ↔ l.length ≤ n ∧
        ∀ a ∈ l, 1 ≤ a ∧ a ≤ (D:ℤ)) ∧
      ∀ A : Matrix (Fin 2) (Fin 2) ℤ,
          0 ≤ A 1 0 → 1 ≤ A 1 1 → A 1 0 ≤ A 1 1 →
        ∑ l ∈ U, (9:ℚ)^(bad l) * μ (A * (l.map M).prod) ≤
          64 * ((65/64:ℚ)^(n+1) - 1) * μ A := by
  intro μ bad
  induction n with
  | zero =>
    refine ⟨{[]}, by simp, ?_⟩
    intro A _ _ _
    norm_num [bad]
  | succ n ih =>
    obtain ⟨U,hU,ih⟩ := ih
    let V := insert [] ((Finset.range D).biUnion fun i => U.image (List.cons ((i:ℤ)+1)))
    obtain ⟨hv,hs⟩ := branching D U
    refine ⟨V, ?_, ?_⟩
    · intro l
      rw [hv]
      cases l with
      | nil => simp
      | cons a l =>
        simp [hU]
        tauto
    intro A hp hb hp'
    let K := 64 * ((65/64:ℚ)^(n+1) - 1)
    have hk : 0 ≤ K := mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    let wt := fun i : ℕ => if 1024 ≤ i then (9:ℚ) else 1
    rw [hs]
    have h0 : (9:ℚ)^(bad []) * μ (A * (List.map M []).prod) = μ A := by simp [bad]
    rw [h0]
    calc
      _ ≤ μ A + ∑ i ∈ Finset.range D, K * (wt i * μ (A * M ((i:ℤ)+1))) := by
        apply add_le_add le_rfl
        apply Finset.sum_le_sum
        intro i _
        let B := A * M ((i:ℤ)+1)
        have hB : 0 ≤ B 1 0 ∧ 1 ≤ B 1 1 ∧ B 1 0 ≤ B 1 1 := by
          simp [B, M, Matrix.mul_apply, Fin.sum_univ_two]
          refine ⟨?_,?_,?_⟩ <;> nlinarith
        have hw : 0 ≤ wt i := by dsimp [wt]; split <;> norm_num
        have ht := mul_le_mul_of_nonneg_left (ih B hB.1 hB.2.1 hB.2.2) hw
        rw [Finset.mul_sum] at ht
        refine le_trans (le_of_eq ?_) (ht.trans (le_of_eq ?_))
        · apply Finset.sum_congr rfl
          intro w _
          rw [List.map_cons, List.prod_cons, ← Matrix.mul_assoc]
          have hj : (9:ℚ)^bad ((↑i+1)::w) = wt i * 9^bad w := by
            by_cases hi : 1024 ≤ i
            · simp [bad, wt, hi, show (1024:ℤ) < ↑i+1 by omega, pow_succ, mul_comm]
            · simp [bad, wt, hi, show ¬ (1024:ℤ) < ↑i+1 by omega]
          rw [hj, mul_assoc]
        · change wt i * (K * μ B) = K * (wt i * μ B)
          ring
      _ ≤ μ A + K * (65/64 * μ A) := by
        rw [← Finset.mul_sum]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (tree_step A hp hb hp' D) hk)
      _ = _ := by
        dsimp [K]
        rw [pow_succ (65/64:ℚ) (n+1)]
        ring

-- A single term of the binomial expansion bounds the contribution
-- of all ways of marking j large digits.
lemma mark_est (j k : ℕ) :
    (8:ℚ)^j * k.choose j ≤ 9^k := by
  by_cases h : j ≤ k
  · have hi := Finset.single_le_sum (f := fun i : ℕ =>
        (8:ℚ)^i * 1^(k-i) * k.choose i)
        (s := Finset.range (k+1)) (fun i _ => by positivity)
        (show j ∈ Finset.range (k+1) by simp; omega)
    rw [← add_pow] at hi
    norm_num at hi
    exact hi
  · simp [Nat.choose_eq_zero_of_lt (by omega : k < j)]

lemma height (l : List ℤ) (hl : ∀ d ∈ l, 1 ≤ d) :
    (2:ℤ)^(l.length/2) ≤ (l.map M).prod 1 1 := by
  match l with
  | [] => simp
  | [a] => simpa [M] using hl a (by simp)
  | a :: b :: s =>
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    have hs : ∀ d ∈ s, 1 ≤ d := fun d hd => hl d (by simp [hd])
    have ih := height s hs
    obtain ⟨_,hp,_,hq⟩ := lower_corner s hs
    simp only [List.map_cons, List.prod_cons, List.length_cons, Matrix.mul_apply, Fin.sum_univ_two]
    rw [show (s.length+1+1)/2 = s.length/2 + 1 by omega, pow_succ]
    simp [M]
    have hc : (s.map M).prod 1 1 ≤ (s.map M).prod 0 1 + b * (s.map M).prod 1 1 := by
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right ha
      (show 0 ≤ (s.map M).prod 0 1 + b * (s.map M).prod 1 1 by omega)]

lemma trace_bounds (l : List ℤ) (hl : ∀ d ∈ l, 1 ≤ d) (t m : ℕ)
    (ht : t < 2^(32*(m+1))) (htr : Matrix.trace (M 1 * (l.map M).prod) ≤ 2*t) :
    l.length ≤ 64*(m+1)+1 ∧ (∀ a ∈ l, 1 ≤ a ∧ a ≤ ((2*t:ℕ):ℤ)) ∧
    (l.map M).prod 1 1 + (l.map M).prod 1 0 ≤ 2*t := by
  obtain ⟨_,hx,hy,hb⟩ := lower_corner l hl
  rw [Matrix.trace_fin_two] at htr
  simp [M, Matrix.mul_apply, Fin.sum_univ_two] at htr
  refine ⟨?_, ?_, by omega⟩
  · have h := height l hl
    have h' : (2:ℤ)^(l.length/2) < 2^(32*(m+1)+1) := by
      rw [pow_succ]
      have hh : (t:ℤ) < 2^(32*(m+1)) := by exact_mod_cast ht
      omega
    by_contra! hbad
    exact (not_le.mpr h') (pow_le_pow_right₀ (by norm_num) (by omega))
  · intro a ha
    obtain ⟨s,v,rfl⟩ := List.append_of_mem ha
    have hs : ∀ d ∈ s, 1 ≤ d := fun d hd => hl d (by simp [hd])
    have hv : ∀ d ∈ v, 1 ≤ d := fun d hd => hl d (by simp [hd])
    obtain ⟨_,_,hp,hq⟩ := lower_corner s hs
    obtain ⟨_,hr,_,hu⟩ := lower_corner v hv
    have ha1 := hl a (by simp)
    refine ⟨ha1, ?_⟩
    have h : (List.map M (s ++ a :: v)).prod 1 1 ≤ 2*(t:ℤ) := by omega
    simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      Matrix.mul_apply, Fin.sum_univ_two] at h
    simp [M] at h
    have hv' : a ≤ (v.map M).prod 0 1 + a * (v.map M).prod 1 1 := by nlinarith
    have hq' := mul_le_mul_of_nonneg_right hq
      (show 0 ≤ (v.map M).prod 0 1 + a * (v.map M).prod 1 1 by omega)
    push_cast
    nlinarith

-- The moment of order 2m+2 will control the truncation error. The
-- factor 8^(2m+2) dominates both tree growth and the window loss.
lemma tail_arithmetic (t m X : ℕ) (hm : 12 ≤ m)
    (h : (8:ℚ)^(2*m+2) * (X:ℚ) ≤
      (2*(t:ℚ))^2 * (64*((65/64:ℚ)^(64*(m+1)+1+1)-1))) :
    X ≤ t * (t / (2^m * 2^m) + 1) / (24 * 2^m) := by
  let R : ℕ := 2^m
  have hR : 1536 ≤ R := by
    have hh : 2^12 ≤ (2:ℕ)^m := pow_le_pow_right₀ (by decide) hm
    change 1536 ≤ (2:ℕ)^m
    omega
  have hr0 : 0 < R := by omega
  have h65 : (65/64:ℚ)^(64*(m+1)+1+1) ≤ 16*(R:ℚ)^2 := by
    calc
      _ ≤ (65/64:ℚ)^(64*(m+2)) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = ((65/64:ℚ)^64)^(m+2) := pow_mul _ _ _
      _ ≤ (4:ℚ)^(m+2) := by gcongr; norm_num
      _ = _ := by
        dsimp [R]
        push_cast
        rw [pow_add, ← pow_mul, mul_comm m, pow_mul]
        norm_num
        ring
  have h8 : (8:ℚ)^(2*m+2) = 64*(R:ℚ)^6 := by
    dsimp [R]
    push_cast
    rw [pow_add, pow_mul, ← pow_mul (2:ℚ) m 6, mul_comm m, pow_mul]
    norm_num
    ring
  rw [h8] at h
  have hnat : X * R^6 ≤ 64 * t^2 * R^2 := by
    have hrat : (X:ℚ) * (R:ℚ)^6 ≤ 64 * (t:ℚ)^2 * (R:ℚ)^2 := by
      nlinarith [mul_le_mul_of_nonneg_left h65 (sq_nonneg (t:ℚ))]
    exact_mod_cast hrat
  let w := t / (R*R)
  have hw : t ≤ (w+1)*(R*R) := (Nat.div_lt_iff_lt_mul (by positivity : 0 < R*R)).mp
      (show t / (R*R) < w+1 by omega) |>.le
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 24*R)).mpr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < R^6)
  calc
    _ = X * R^6 * (24 * R) := by ring
    _ ≤ 64 * t^2 * R^2 * (24 * R) := by gcongr
    _ = t * (t * 1536) * R^3 := by ring
    _ ≤ t * (((w+1)*(R*R)) * R) * R^3 := by gcongr
    _ = t * (w+1) * R^6 := by ring

lemma marked_weight (j k : ℕ) (b p t : ℚ) (hb : 0 < b) (hp : 0 ≤ p)
    (ht : b + p ≤ t) :
    (8:ℚ)^j * k.choose j ≤ t^2 * ((9:ℚ)^k * (1 / (b*(b+p)))) := by
  have hbp := add_pos_of_pos_of_nonneg hb hp
  have hmul : b*(b+p) ≤ t^2 := by
    rw [sq]
    exact mul_le_mul ((le_add_of_nonneg_right hp).trans ht) ht hbp.le (hbp.le.trans ht)
  have hrat : 1 ≤ t^2 * (1/(b*(b+p))) := by
    rw [← mul_div_assoc, mul_one]
    exact (le_div_iff₀ (mul_pos hb hbp)).mpr (by simpa using hmul)
  apply le_trans (mark_est j k)
  rw [mul_left_comm (t^2)]
  exact le_mul_of_one_le_right (by positivity) hrat

set_option maxHeartbeats 1000000 in
lemma bounded_universe (t m : ℕ) (hm : 12 ≤ m) (ht : t < 2^(32*(m+1))) :
    let bad := fun l : List ℤ => (l.filter fun a => decide (1024 < a)).length
    let good := fun l : List ℤ => l.length % 2 = 1 ∧ ∀ a ∈ l, 1 ≤ a
    let tr := fun l : List ℤ => Matrix.trace (M 1 * (l.map M).prod)
    ∃ U : Finset (List ℤ), (∀ l, good l → tr l ≤ 2*t → l ∈ U) ∧
      ∀ C : Finset (List ℤ), (∀ l ∈ C, good l ∧ tr l ≤ 2*t) →
         ∑ l ∈ C, (bad l).choose (2*m+2) ≤
           t * (t / (2^m * 2^m) + 1) / (24 * 2^m) := by
  intro bad good tr
  let n := 64*(m+1)+1
  let μ := fun B : Matrix (Fin 2) (Fin 2) ℤ =>
      1 / ((B 1 1 : ℚ)*((B 1 1 : ℚ)+(B 1 0 : ℚ)))
  let wt := fun l : List ℤ => (9:ℚ)^bad l * μ (l.map M).prod
  obtain ⟨U,hU,hW⟩ := tree_mass (2*t) n
  have hc : ∀ l, good l → tr l ≤ 2*t → l ∈ U := by
    intro l hl hl'
    obtain ⟨hlen,hd,_⟩ := trace_bounds l hl.2 t m ht hl'
    exact (hU l).mpr ⟨hlen,hd⟩
  refine ⟨U,hc,?_⟩
  intro C hC
  have hwt : ∑ l ∈ U, wt l ≤ 64 * ((65/64:ℚ)^(n+1)-1) := by
    have hh := hW 1 (by simp) (by simp) (by simp)
    simpa [wt,μ,bad] using hh
  have hsub : C ⊆ U := fun l hl => hc l (hC l hl).1 (hC l hl).2
  have hwp : ∀ l ∈ U, 0 ≤ wt l := by
    intro l hl
    obtain ⟨_,_,hp,hb⟩ := lower_corner l (fun d hd => ((hU l).mp hl).2 d hd |>.1)
    dsimp [wt,μ]
    have : 0 < (l.map M).prod 1 1 := by omega
    positivity
  have hh := (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i hi _ => hwp i hi)).trans hwt
  apply tail_arithmetic t m _ hm
  push_cast
  rw [Finset.mul_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (sq_nonneg (2*(t:ℚ))))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l hl
  obtain ⟨hg,hle⟩ := hC l hl
  obtain ⟨_,_,hp,hb⟩ := lower_corner l hg.2
  have hsum := (trace_bounds l hg.2 t m ht hle).2.2
  exact marked_weight (2*m+2) (bad l) ((l.map M).prod 1 1) ((l.map M).prod 1 0)
    (2*(t:ℚ)) (by exact_mod_cast (by omega : 0 < (l.map M).prod 1 1))
    (by exact_mod_cast hp) (by exact_mod_cast hsum)

-- The odd and even truncations bracket the indicator of zero marks.
lemma alternating (k j : ℕ) :
    ∑ i ∈ Finset.range (j+1), (-1:ℤ)^i * (k+1).choose i =
      (-1:ℤ)^j * k.choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, pow_succ]
    push_cast
    ring

lemma bonferroni (k m : ℕ) :
    let s := ∑ i ∈ Finset.range (2*m+2), (-1:ℤ)^i * k.choose i
    s ≤ (if k = 0 then (1:ℤ) else 0) ∧
       (if k = 0 then (1:ℤ) else 0) ≤ s + k.choose (2*m+2) := by
  intro s
  cases k with
  | zero =>
    have hs : s = 1 := by
      dsimp [s]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj
        rw [Nat.choose_eq_zero_of_lt (by omega : 0 < j)]
        simp
      · simp
    simp [hs]
  | succ k =>
    have hs : s = -(k.choose (2*m+1):ℤ) := by
      dsimp [s]
      rw [alternating k (2*m+1), pow_succ, pow_mul]
      norm_num
    rw [hs, if_neg (Nat.succ_ne_zero k), Nat.choose_succ_succ k (2*m+1)]
    push_cast
    omega

-- Sum the brackets, then transfer the odd truncation using only the
-- discrepancies of the unrestricted marked counts.
lemma sieve_bounds {α : Type} (F : Finset α) (B : α → ℕ) (m : ℕ) :
    let cnt := (F.filter (fun a => B a = 0)).card
    let mom := fun i : ℕ => ∑ a ∈ F, ((B a).choose i : ℤ)
    let s := ∑ i ∈ Finset.range (2*m+2), (-1:ℤ)^i * mom i
    s ≤ (cnt:ℤ) ∧ (cnt:ℤ) ≤ s + mom (2*m+2) := by
  intro cnt mom s
  let f := fun a : α => ∑ i ∈ Finset.range (2*m+2), (-1:ℤ)^i * (B a).choose i
  have h : s = ∑ a ∈ F, f a := by
    dsimp [s, mom, f]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  have he : (cnt:ℤ) = ∑ a ∈ F, if B a = 0 then (1:ℤ) else 0 := by
    rw [Finset.sum_boole]
  rw [he, h]
  constructor
  · exact Finset.sum_le_sum (fun a _ => (bonferroni (B a) m).1)
  · dsimp [mom]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun a _ => (bonferroni (B a) m).2)

lemma transfer {α : Type} (A C : Finset α) (B : α → ℕ) (m S : ℕ)
    (hA : 0 < A.card) (hS : 0 < S)
    (havg : 3*S ≤ (C.filter (fun a => B a = 0)).card)
    (htail : ∑ a ∈ C, (B a).choose (2*m+2) ≤ S)
    (hd : ∑ i ∈ Finset.range (2*m+2),
        |(C.card:ℤ) * (∑ a ∈ A, ((B a).choose i:ℤ)) -
         (A.card:ℤ) * (∑ a ∈ C, ((B a).choose i:ℤ))| ≤ (S:ℤ)*A.card) :
    ∃ a ∈ A, B a = 0 := by
  let f := fun (F : Finset α) (i : ℕ) => ∑ a ∈ F, ((B a).choose i:ℤ)
  let s := fun F : Finset α => ∑ i ∈ Finset.range (2*m+2), (-1:ℤ)^i * f F i
  have hdiff : |(C.card:ℤ)*s A - (A.card:ℤ)*s C| ≤ (S:ℤ)*A.card := by
    dsimp [s]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply le_trans _ hd
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm (C.card:ℤ), mul_left_comm (A.card:ℤ),
      ← mul_sub, abs_mul, abs_pow]
    simp [f]
  have h1 : s A ≤ ((A.filter (fun a => B a = 0)).card:ℤ) := (sieve_bounds A B m).1
  have h2 : ((C.filter (fun a => B a = 0)).card:ℤ) ≤ s C + f C (2*m+2) :=
    (sieve_bounds C B m).2
  have hf : f C (2*m+2) ≤ (S:ℤ) := by dsimp [f]; exact_mod_cast htail
  have hsc : 2*(S:ℤ) ≤ s C := by omega
  have hsa : 0 < s A := by
    by_contra! h
    have hp := mul_pos (show (0:ℤ) < S by omega) (show (0:ℤ) < A.card by omega)
    have hc := mul_le_mul_of_nonneg_left hsc (show (0:ℤ) ≤ A.card by omega)
    have ha := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ C.card by omega) h
    linarith [(abs_le.mp hdiff).1]
  have hne : 0 < (A.filter (fun a => B a = 0)).card := by omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hne
  exact ⟨a,Finset.mem_filter.mp ha⟩

-- Reading off the three entries recovers each triple. This preserves
-- the count without requiring uniqueness of an expansion.
lemma average_words (t w : ℕ) (P : Finset (ℤ × ℤ × ℤ))
    (hP : ∀ bxy ∈ P,
        let b := bxy.1
        let x := bxy.2.1
        let y := bxy.2.2
        0 < x ∧ x < b ∧ 0 < y ∧ y < b ∧ b ∣ x * y - 1 ∧
        (t : ℤ) ≤ b + x + y ∧ b + x + y ≤ (t : ℤ) + w ∧
        ∀ u p : ℤ, 1 ≤ u → 1024 * u * u < b →
          b ≤ 1024 * u * |u * x - p * b| ∧ b ≤ 1024 * u * |u * y - p * b|)
    (C : Finset (List ℤ))
    (hC : ∀ l : List ℤ, l ∈ C ↔ (l.length % 2 = 1 ∧ ∀ a ∈ l, 1 ≤ a) ∧
       (t:ℤ) ≤ Matrix.trace (M 1 * (l.map M).prod) ∧
       Matrix.trace (M 1 * (l.map M).prod) ≤ (t:ℤ) + w) :
    P.card ≤ (C.filter fun l => (l.filter fun a => decide (1024 < a)).length = 0).card := by
  let f := fun l : List ℤ =>
    ((l.map M).prod 1 1, (l.map M).prod 0 1, (l.map M).prod 1 0)
  apply le_trans _ (Finset.card_image_le (f := f))
  apply Finset.card_le_card
  rintro ⟨b,x,y⟩ hz
  obtain ⟨hx,hxb,hy,hyb,hd,ht,hw,hs⟩ := hP _ hz
  obtain ⟨l,hl,hb,hm,he⟩ := inverse_digit_word 1024 b x y (by norm_num) hx hxb hy hyb hd hs
  refine Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨(hC l).mpr ?_,?_⟩,he⟩
  · rw [hm]
    exact ⟨⟨hl,fun a ha => (hb a ha).1⟩,ht,hw⟩
  · suffices l.filter (fun a => decide (1024 < a)) = [] by simp [this]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨ha,hh⟩ := List.mem_filter.mp ha
    exact (not_lt.mpr (hb a ha).2) (of_decide_eq_true hh)

-- This threshold only ensures that the elementary estimates apply.
-- Each of the two input estimates has its own eventual threshold.
lemma at_scale (t : ℕ) (ht : 2^384 ≤ t) :
    let m := Nat.log 2 t / 32
    let R := (2:ℕ)^m
    let w := t / (R*R)
    12 ≤ m ∧ t < 2^(32*(m+1)) ∧ 4 ≤ t ∧ w ≤ t ∧ 0 < t * (w+1) / (24 * R) := by
  intro m R w
  have hh := Nat.le_log_of_pow_le (by decide : 1 < 2) ht
  have hm : 12 ≤ m := by dsimp [m]; omega
  have hR : 0 < R := by dsimp [R]; positivity
  have h4 : 4 ≤ t := by omega
  refine ⟨hm, ?_, h4, Nat.div_le_self _ _, ?_⟩
  · apply lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t)
    apply pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
    dsimp [m]
    omega
  · have ht' : 24 * R ≤ t := by
      calc
        _ ≤ 2^5 * 2^m := Nat.mul_le_mul_right R (by decide)
        _ = 2^(5+m) := (pow_add _ _ _).symm
        _ ≤ 2^(Nat.log 2 t) := by
          apply pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
          dsimp [m]
          omega
        _ ≤ t := Nat.pow_log_le_self 2 (by omega)
    exact (Nat.le_div_iff_mul_le (by positivity : 0 < 24 * R)).mpr (by nlinarith)

theorem main : H1 → H2 → type_of% @OMA.S_can_bounded_continued_fraction_digits_realize_every_sufficie_p_0091.main := by
  rintro ⟨T₁,h₁⟩ ⟨T₂,h₂⟩
  refine ⟨1024, by norm_num, (↑(max (2^384) (max T₁ T₂)):ℤ), ?_⟩
  intro z hz
  have ht : 2^384 ≤ z.toNat := by omega
  have ht₁ : T₁ ≤ z.toNat := by omega
  have ht₂ : T₂ ≤ z.toNat := by omega
  let t := z.toNat
  let m := Nat.log 2 t / 32
  let R := (2:ℕ)^m
  let w := t / (R*R)
  let S := t * (w+1) / (24 * R)
  let good := fun l : List ℤ => l.length % 2 = 1 ∧ ∀ a ∈ l, 1 ≤ a
  let tr := fun l : List ℤ => Matrix.trace (M 1 * (l.map M).prod)
  let B := fun l : List ℤ => (l.filter fun a => decide (1024 < a)).length
  obtain ⟨hm,hmax,h4,hw,hS⟩ := at_scale t ht
  obtain ⟨U,hU,hbound⟩ := bounded_universe t m hm hmax
  classical
  let A := U.filter (fun l => good l ∧ tr l = (t:ℤ))
  let C := U.filter (fun l => good l ∧ (t:ℤ) ≤ tr l ∧ tr l ≤ (t:ℤ) + w)
  have hA : ∀ l, l ∈ A ↔ good l ∧ tr l = (t:ℤ) := by
    intro l
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp (fun h => hU l h.1 (by change tr l ≤ _; rw [h.2]; omega))
  have hw' : w ≤ t := hw
  have hC : ∀ l, l ∈ C ↔ good l ∧ (t:ℤ) ≤ tr l ∧ tr l ≤ (t:ℤ) + w := by
    intro l
    rw [Finset.mem_filter]
    apply and_iff_right_of_imp
    rintro ⟨hg,_,hl⟩
    exact hU l hg (by change tr l ≤ _; omega)
  have hpos : 0 < A.card := by
    apply Finset.card_pos.mpr
    refine ⟨[(t:ℤ)-2], (hA _).mpr ⟨?_, ?_⟩⟩
    · simp [good, show 1 ≤ (t:ℤ)-2 by omega]
    · simp [tr, Matrix.trace_fin_two, M]
      ring
  obtain ⟨P,hP,hQ⟩ := h₁ t ht₁
  have havg := hP.trans (average_words t w P hQ C hC)
  have htail := hbound C (by
    intro l hl
    obtain ⟨hg,_,hh⟩ := (hC l).mp hl
    exact ⟨hg,by change tr l ≤ _; omega⟩)
  obtain ⟨l,hl,hb⟩ := transfer A C B m S hpos hS havg htail (h₂ t ht₂ A C hA hC)
  obtain ⟨⟨hpar,hlo⟩,htr⟩ := (hA l).mp hl
  apply list_to_trace z 1024 (1 :: l) (by simp) (by rw [List.length_cons]; omega)
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · norm_num
    refine ⟨hlo a ha, ?_⟩
    by_contra! hh
    have hmem : a ∈ l.filter (fun d : ℤ => decide (1024 < d)) :=
      List.mem_filter.mpr ⟨ha,decide_eq_true hh⟩
    have hem := List.length_eq_zero_iff.mp hb
    rw [hem] at hmem
    exact List.not_mem_nil hmem
  · rw [List.map_cons, List.prod_cons]
    exact htr.trans (Int.toNat_of_nonneg (by omega : 0 ≤ z))

end OMA.R_can_bounded_continued_fraction_digits_realize_every_sufficie_p_0091_R1
