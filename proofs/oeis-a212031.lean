import OMAStatements.S_oeis_a212031

namespace OMA.S_oeis_a212031

open PowerSeries Finset

variable {n : ℕ}






instance : Fintype (Cell n) := by unfold Cell; infer_instance

instance : DecidableEq (Cell n) := by unfold Cell; infer_instance

instance (c c' : Cell n) : Decidable (Nbr c c') := by unfold Nbr; infer_instance

/-! ## Row major order -/

/-- The triangular numbers: tri k is the number of cells in the first k rows. -/
def tri : ℕ → ℕ
  | 0 => 0
  | k + 1 => tri k + k + 1

lemma tri_succ (k : ℕ) : tri (k + 1) = tri k + k + 1 := rfl

lemma two_mul_tri (k : ℕ) : 2 * tri k = k * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tri_succ]; nlinarith [ih]

lemma tri_mono {i i' : ℕ} (h : i ≤ i') : tri i ≤ tri i' := by
  induction h with
  | refl => rfl
  | step _ ih => rw [tri_succ]; omega

lemma tri_add_lt {i i' : ℕ} (h : i < i') : tri i + i < tri i' := by
  have := tri_mono (show i + 1 ≤ i' from h)
  rw [tri_succ] at this
  omega

/-- The position of a cell in row major order. -/
def rank (c : Cell n) : ℕ := tri c.1.1.val + c.1.2.val

lemma rank_lt (c : Cell n) : rank c < tri n := by
  have h1 : c.1.2.val ≤ c.1.1.val := c.2
  have h2 : tri (c.1.1.val + 1) ≤ tri n := tri_mono c.1.1.isLt
  rw [tri_succ] at h2
  unfold rank
  omega

lemma before_iff (c c' : Cell n) :
    (c.1.1 < c'.1.1 ∨ (c.1.1 = c'.1.1 ∧ c.1.2 < c'.1.2)) ↔ rank c < rank c' := by
  have hc : c.1.2.val ≤ c.1.1.val := c.2
  have hc' : c'.1.2.val ≤ c'.1.1.val := c'.2
  simp only [Fin.lt_def, Fin.ext_iff]
  unfold rank
  rcases lt_trichotomy c.1.1.val c'.1.1.val with h | h | h
  · have := tri_add_lt h; omega
  · rw [h]; omega
  · have := tri_add_lt h; omega

lemma rank_inj : Function.Injective (@rank n) := by
  intro c c' h
  have x := (before_iff c c').not.mpr (by omega)
  have y := (before_iff c' c).not.mpr (by omega)
  simp only [Fin.lt_def,Fin.ext_iff] at x y
  exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

lemma rank_surj (n k : ℕ) (hk : k < tri n) : ∃ c : Cell n, rank c = k := by
  induction n with
  | zero => simp [tri] at hk
  | succ n ih =>
    by_cases h : k < tri n
    · obtain ⟨⟨⟨i, j⟩, hij⟩, e⟩ := ih h
      exact ⟨⟨(i.castSucc, j.castSucc), Fin.castSucc_le_castSucc_iff.2 hij⟩, e⟩
    · rw [tri_succ] at hk
      exact ⟨⟨(Fin.last n, ⟨k - tri n, by omega⟩), Fin.mk_le_mk.2 (by omega)⟩, show tri n + (k - tri n) = k by omega⟩

lemma rmn_iff (x : Cell n → ℕ) :
    RowMajorNew x ↔ ∀ c, ∀ u < x c, ∃ c', rank c' < rank c ∧ x c' = u := by
  unfold RowMajorNew
  simp only [before_iff]

/-! ## Colorings with at least n(n+1)/2 - 1 values -/

/-- The coloring that gives the cell b the value of the cell a and numbers the other cells in row
major order, skipping b. -/
def rep (a b c : Cell n) : ℕ :=
  if rank c < rank b then rank c else if rank c = rank b then rank a else rank c - 1

lemma rep_lt {a b c : Cell n} (h : rank c < rank b) : rep a b c = rank c := by
  unfold rep; rw [if_pos h]

lemma rep_eq {a b c : Cell n} (h : rank c = rank b) : rep a b c = rank a := by
  unfold rep; split_ifs <;> omega

lemma rep_gt {a b c : Cell n} (h : rank b < rank c) : rep a b c = rank c - 1 := by
  unfold rep; split_ifs <;> omega

lemma le_rank (x : Cell n → ℕ) (hx : ∀ c, ∀ u < x c, ∃ c', rank c' < rank c ∧ x c' = u)
    (c : Cell n) : x c ≤ rank c := by
  induction hk : rank c using Nat.strong_induction_on generalizing c with
  | _ k ih =>
    by_contra h
    obtain ⟨e, he, hxe⟩ := hx c k (by omega)
    have := ih (rank e) (by omega) e rfl
    omega

/-- A coloring whose values are introduced in row major order and which reaches n(n+1)/2 - 2 is
the numbering of the cells in row major order, or repeats the value of one cell once. -/
lemma rgs_cases (x : Cell n → ℕ) (hx : ∀ c, ∀ u < x c, ∃ c', rank c' < rank c ∧ x c' = u)
    (c0 : Cell n) (h0 : x c0 + 2 = tri n) :
    x = rank ∨ ∃ a b : Cell n, rank a < rank b ∧ x = rep a b := by
  by_cases hall : ∀ c, x c = rank c
  · exact Or.inl (funext hall)
  push Not at hall
  have hex : ∃ k, ∃ c, rank c = k ∧ x c ≠ rank c := let ⟨c, hc⟩ := hall; ⟨rank c, c, rfl, hc⟩
  obtain ⟨b, hbk, hbne⟩ := Nat.find_spec hex
  have hmin : ∀ c, rank c < rank b → x c = rank c := by
    intro c hc
    by_contra hne
    exact Nat.find_min hex (hbk ▸ hc) ⟨c, rfl, hne⟩
  have hblt : x b < rank b := lt_of_le_of_ne (le_rank x hx b) hbne
  obtain ⟨a, ha⟩ := rank_surj n (x b) (by have := rank_lt b; omega)
  have R2 : ∀ c, rank b ≤ rank c → x c + 1 ≤ rank c := by
    intro c
    induction hk : rank c using Nat.strong_induction_on generalizing c with
    | _ k ih =>
      intro hbc
      rcases Nat.eq_or_lt_of_le hbc with h | h
      · have : c = b := rank_inj (by omega)
        subst this; omega
      · by_contra hc
        have hxc := le_rank x hx c
        obtain ⟨e, he, hxe⟩ := hx c (k - 1) (by omega)
        by_cases heb : rank e < rank b
        · have := hmin e heb; omega
        · have := ih (rank e) (by omega) e rfl (by omega); omega
  have R3 : ∀ t, ∀ c, rank c + t + 1 = tri n → rank b < rank c → x c = rank c - 1 := by
    intro t
    induction t with
    | zero =>
      intro c hc hbc
      have hc0 : rank c0 + 1 = tri n := by
        by_cases h : rank c0 < rank b
        · have := hmin c0 h; omega
        · have := R2 c0 (by omega); have := rank_lt c0; omega
      have : c = c0 := rank_inj (by omega)
      subst this; omega
    | succ t ih =>
      intro c hc hbc
      obtain ⟨c', hc'⟩ := rank_surj n (rank c + 1) (by omega)
      have hx' := ih c' (by omega) (by omega)
      obtain ⟨e, he, hxe⟩ := hx c' (rank c - 1) (by omega)
      by_cases heb : rank e < rank b
      · have := hmin e heb; omega
      · by_cases hec : rank e < rank c
        · have := R2 e (by omega); omega
        · have : e = c := rank_inj (by omega)
          subst this; omega
  refine Or.inr ⟨a, b, by omega, funext fun c => ?_⟩
  rcases lt_trichotomy (rank c) (rank b) with h | h | h
  · rw [rep_lt h]; exact hmin c h
  · rw [rep_eq h, rank_inj h]; omega
  · rw [rep_gt h]; exact R3 (tri n - 1 - rank c) c (by have := rank_lt c; omega) h

lemma rgs_rank : ∀ c : Cell n, ∀ u < rank c, ∃ c' : Cell n, rank c' < rank c ∧ rank c' = u :=
  fun c u hu => let ⟨c', h⟩ := rank_surj n u (hu.trans (rank_lt c)); ⟨c', by omega, h⟩

lemma rgs_rep (a b : Cell n) (hab : rank a < rank b) :
    ∀ c, ∀ u < rep a b c, ∃ c', rank c' < rank c ∧ rep a b c' = u := by
  intro c u hu
  have hc := rank_lt c
  unfold rep at hu
  obtain ⟨e,he⟩ := rank_surj n (if u < rank b then u else u+1) (by split_ifs at * <;> omega)
  refine ⟨e,?_⟩
  unfold rep
  split_ifs at * <;> omega

lemma rep_top (a b : Cell n) (hab : rank a < rank b) : ∃ c, rep a b c + 2 = tri n := by
  have hb := rank_lt b
  by_cases hlast : rank b + 1 = tri n
  · obtain ⟨c, hc⟩ := rank_surj n (tri n - 2) (by omega)
    exact ⟨c, by rw [rep_lt (by omega)]; omega⟩
  · obtain ⟨c, hc⟩ := rank_surj n (tri n - 1) (by omega)
    exact ⟨c, by rw [rep_gt (by omega)]; omega⟩

lemma rep_inj (a b : Cell n) (hab : rank a < rank b) (c c' : Cell n)
    (h : rep a b c = rep a b c') (hne : c ≠ c') : (c = a ∧ c' = b) ∨ (c = b ∧ c' = a) := by
  simp only [ne_eq, ← rank_inj.eq_iff] at hne ⊢
  unfold rep at h
  split_ifs at h <;> omega

/-! ## The neighbor condition on these colorings -/

lemma nbr_symm {c c' : Cell n} (h : Nbr c c') : Nbr c' c := by
  unfold Nbr at h ⊢; omega

lemma nbr_ne {c c' : Cell n} (h : Nbr c c') : c ≠ c' := by
  rintro rfl; unfold Nbr at h; omega

lemma cond_rank : Cond (@rank n) := fun _ _ h e => nbr_ne h (rank_inj e)

lemma cond_rep (a b : Cell n) (hab : rank a < rank b) : Cond (rep a b) ↔ ¬ Nbr a b := by
  constructor
  · intro h hn
    exact h a b hn (by rw [rep_lt hab, rep_eq rfl])
  · intro hn c c' hcc' heq
    rcases rep_inj a b hab c c' heq (nbr_ne hcc') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hn hcc'
    · exact hn (nbr_symm hcc')

/-! ## The count as one plus the pairs of cells that are not neighbors -/

lemma tri_cast (n : ℕ) : ((n : ℤ) * (n + 1) / 2) = (tri n : ℤ) := by
  have h : ((n : ℤ) * (n + 1)) = 2 * (tri n : ℤ) := by exact_mod_cast (two_mul_tri n).symm
  rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]

/-- The colorings counted: the images of none (all values distinct) and of some (a, b) (the cell b
repeats the value of the earlier cell a, which is not its neighbor). -/
lemma set_eq (hn : 2 ≤ n) :
    {x : Cell n → ℕ | RowMajorNew x ∧ Cond x ∧ ∃ c, (x c : ℤ) = (n : ℤ) * (n + 1) / 2 - 2} =
      (fun o : Option (Cell n × Cell n) => o.elim rank (fun p => rep p.1 p.2)) ''
        ↑(insert none ((univ.filter (fun p : Cell n × Cell n => rank p.1 < rank p.2 ∧ ¬ Nbr p.1 p.2)).map
          Function.Embedding.some)) := by
  have htri : 3 ≤ tri n := by
    have := tri_mono hn
    simp only [tri] at this
    omega
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image, coe_insert, coe_map, coe_filter, mem_univ, true_and,
    Set.mem_insert_iff, tri_cast]
  constructor
  · rintro ⟨hr, hc, c0, h0⟩
    rw [rmn_iff] at hr
    rcases rgs_cases x hr c0 (by omega) with rfl | ⟨a, b, hab, rfl⟩
    · exact ⟨none, Or.inl rfl, rfl⟩
    · exact ⟨some (a, b), Or.inr ⟨(a, b), ⟨hab, (cond_rep a b hab).1 hc⟩, rfl⟩, rfl⟩
  · rintro ⟨o, ho, rfl⟩
    rcases ho with rfl | ⟨⟨a, b⟩, ⟨hab, hn⟩, rfl⟩
    · refine ⟨(rmn_iff _).2 rgs_rank, cond_rank, ?_⟩
      obtain ⟨c, hc⟩ := rank_surj n (tri n - 2) (by omega)
      exact ⟨c, by simp only [Option.elim]; omega⟩
    · refine ⟨(rmn_iff _).2 (rgs_rep a b hab), (cond_rep a b hab).2 hn, ?_⟩
      obtain ⟨c, hc⟩ := rep_top a b hab
      exact ⟨c, by simp only [Option.elim, Function.Embedding.some_apply]; omega⟩

lemma injOn_opt :
    Set.InjOn (fun o : Option (Cell n × Cell n) => o.elim rank (fun p => rep p.1 p.2))
      ↑(insert none ((univ.filter (fun p : Cell n × Cell n => rank p.1 < rank p.2 ∧ ¬ Nbr p.1 p.2)).map
          Function.Embedding.some)) := by
  have key : ∀ a b : Cell n, rank a < rank b → rep a b ≠ rank := fun a b hab e => by
    have := congrFun e b
    rw [rep_eq rfl] at this; omega
  intro o ho o' ho' h
  simp only [coe_insert, coe_map, coe_filter, mem_univ, true_and, Set.mem_insert_iff,
    Set.mem_image, Set.mem_ofPred_eq, Function.Embedding.some_apply] at ho ho'
  rcases ho with rfl | ⟨⟨a, b⟩, ⟨hab, _⟩, rfl⟩ <;> rcases ho' with rfl | ⟨⟨a', b'⟩, ⟨hab', _⟩, rfl⟩
  · rfl
  · exact absurd h.symm (key a' b' hab')
  · exact absurd h (key a b hab)
  · simp only [Option.elim] at h
    dsimp only at hab hab'
    have u := congrFun h b
    have v := congrFun h b'
    rw [rep_eq rfl] at u v
    have hb : rank b = rank b' := by unfold rep at u v; split_ifs at * <;> omega
    have hbb := rank_inj hb
    subst hbb
    rw [rep_eq rfl] at u
    rw [rank_inj u]

lemma a_eq (hn : 2 ≤ n) :
    a n = (univ.filter (fun p : Cell n × Cell n => rank p.1 < rank p.2 ∧ ¬ Nbr p.1 p.2)).card + 1 := by
  unfold a
  rw [set_eq hn, injOn_opt.ncard_image, Set.ncard_coe_finset, card_insert_of_notMem (by simp),
    card_map]

lemma a_one : a 1 = 0 := by
  unfold a
  convert Set.ncard_empty (Cell 1 → ℕ)
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro - - ⟨c, hc⟩
  norm_num at hc
  omega

/-! ## Counting pairs of cells -/

/-- The cells as pairs (row, column) of naturals. -/
def Tri (n : ℕ) : Finset (ℕ × ℕ) := (range n ×ˢ range n).filter (fun p => p.2 ≤ p.1)

lemma mem_Tri {p : ℕ × ℕ} : p ∈ Tri n ↔ p.2 ≤ p.1 ∧ p.1 < n := by
  unfold Tri; simp only [mem_filter, mem_product, mem_range]; omega

lemma card_Tri (k : ℕ) : (Tri k).card = tri k := by
  have h := card_filter_add_card_filter_not (s := range k ×ˢ range k)
    (fun p => p.1 < p.2)
  simp only [card_product_filter_lt,not_lt,card_product,card_range,Nat.choose_two_right] at h
  unfold Tri
  have e := two_mul_tri k
  rw [Nat.mul_sub_one] at h
  rw [Nat.mul_add,Nat.mul_one] at e
  have := Nat.le_mul_self k
  omega

/-- The pairs of cells whose second cell is the first moved by (di, dj): a triangle with
n - max di dj rows. -/
lemma shift_pos (n di dj : ℕ) :
    ((Tri n ×ˢ Tri n).filter (fun pq : (ℕ × ℕ) × (ℕ × ℕ) =>
      pq.2.1 = pq.1.1 + di ∧ pq.2.2 = pq.1.2 + dj)).card = tri (n - max di dj) := by
  rw [← card_Tri]
  apply card_nbij' (fun pq => (pq.1.1 - (max di dj - di), pq.1.2))
    (fun p => ((p.1 + (max di dj - di), p.2), (p.1 + max di dj, p.2 + dj)))
  all_goals
    rintro ⟨i,j⟩ h
    simp [mem_Tri,Prod.ext_iff] at h ⊢ <;> omega

/-- The pairs of cells whose second cell is the first moved by (di, -dj): a triangle with
n - (di + dj) rows. -/
lemma shift_neg (n di dj : ℕ) :
    ((Tri n ×ˢ Tri n).filter (fun pq : (ℕ × ℕ) × (ℕ × ℕ) =>
      pq.2.1 = pq.1.1 + di ∧ pq.2.2 + dj = pq.1.2)).card = tri (n - (di + dj)) := by
  rw [← card_Tri]
  apply card_nbij' (fun pq => (pq.1.1 - dj, pq.1.2 - dj))
    (fun p => ((p.1 + dj, p.2 + dj), (p.1 + dj + di, p.2)))
  all_goals
    rintro ⟨i,j⟩ h
    simp [mem_Tri,Prod.ext_iff] at h ⊢ <;> omega

/-- A relation between cells read in coordinates. -/
lemma card_coord (R : ℕ × ℕ → ℕ × ℕ → Prop) [DecidableRel R] :
    (univ.filter (fun p : Cell n × Cell n =>
      R (p.1.1.1.val, p.1.1.2.val) (p.2.1.1.val, p.2.1.2.val))).card =
      ((Tri n ×ˢ Tri n).filter (fun pq => R pq.1 pq.2)).card := by
  apply card_nbij (fun p => ((p.1.1.1.val, p.1.1.2.val), (p.2.1.1.val, p.2.1.2.val)))
  · intro p hp
    simp at hp
    simp [mem_Tri]
    exact ⟨⟨p.1.2,p.2.2⟩,hp⟩
  · intro p _ q _ h
    unfold Cell at *
    simpa [Prod.ext_iff,Subtype.ext_iff,Fin.ext_iff] using h
  · rintro ⟨⟨i, j⟩, ⟨i', j'⟩⟩ h
    simp [mem_Tri] at h
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, hR⟩ := h
    refine ⟨(⟨(⟨i, h2⟩, ⟨j, by omega⟩), Fin.mk_le_mk.mpr h1⟩,
      ⟨(⟨i', h4⟩, ⟨j', by omega⟩), Fin.mk_le_mk.mpr h3⟩), ?_, rfl⟩
    simpa using hR

lemma card_before (n : ℕ) :
    2 * (univ.filter (fun p : Cell n × Cell n => rank p.1 < rank p.2)).card = tri n * (tri n - 1) := by
  let _ : LinearOrder (Cell n) := LinearOrder.lift' rank rank_inj
  have h : (univ : Finset (Cell n)).card = tri n := by
    rw [← card_range (tri n)]
    apply card_nbij rank
    · exact fun c _ => mem_range.mpr (rank_lt c)
    · exact rank_inj.injOn
    · exact fun k hk => by simpa using rank_surj n k (mem_range.mp hk)
  change 2 * (univ.filter (fun p : Cell n × Cell n => p.1 < p.2)).card = _
  rw [← univ_product_univ,card_product_filter_lt,h,Nat.choose_two_right,Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]

lemma card_split (n : ℕ) :
    (univ.filter (fun p : Cell n × Cell n => rank p.1 < rank p.2 ∧ ¬ Nbr p.1 p.2)).card +
      (univ.filter (fun p : Cell n × Cell n => rank p.1 < rank p.2 ∧ Nbr p.1 p.2)).card =
      (univ.filter (fun p : Cell n × Cell n => rank p.1 < rank p.2)).card := by
  rw [← card_filter_add_card_filter_not (s := univ.filter (fun p : Cell n × Cell n => rank p.1 < rank p.2))
    (fun p => Nbr p.1 p.2), filter_filter, filter_filter, add_comm]

lemma tri_q (k : ℕ) : (tri k : ℚ) = k * (k + 1) / 2 := by
  have h : ((2 * tri k : ℕ) : ℚ) = ((k * (k + 1) : ℕ) : ℚ) := by rw [two_mul_tri]
  push_cast at h
  linarith

/-! ## The neighbors in coordinates -/

/-- Row major order and the neighbor relation, in coordinates. -/
def RelN (p q : ℕ × ℕ) : Prop :=
  (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) ∧
    ((p.1 - q.1) + (q.1 - p.1) + ((p.2 - q.2) + (q.2 - p.2)) = 2)

instance : DecidableRel RelN := fun p q => by unfold RelN; infer_instance

/-- The pairs of neighbors, counted by the offset from the earlier cell to the later one. -/
lemma card_adj (n : ℕ) :
    (univ.filter (fun p : Cell n × Cell n => rank p.1 < rank p.2 ∧ Nbr p.1 p.2)).card =
      tri (n - 2) + (tri (n - 2) + (tri (n - 1) + tri (n - 2))) := by
  have e1 : univ.filter (fun p : Cell n × Cell n => rank p.1 < rank p.2 ∧ Nbr p.1 p.2) =
      univ.filter (fun p : Cell n × Cell n =>
        RelN (p.1.1.1.val, p.1.1.2.val) (p.2.1.1.val, p.2.1.2.val)) := by
    refine filter_congr (fun p _ => ?_)
    rw [← before_iff]
    simp only [Fin.lt_def, Fin.ext_iff, RelN, Nbr]
  rw [e1, card_coord RelN]
  have e2 : (Tri n ×ˢ Tri n).filter (fun pq => RelN pq.1 pq.2) =
      (Tri n ×ˢ Tri n).filter (fun pq : (ℕ × ℕ) × (ℕ × ℕ) =>
        (pq.2.1 = pq.1.1 + 0 ∧ pq.2.2 = pq.1.2 + 2) ∨
          (pq.2.1 = pq.1.1 + 1 ∧ pq.2.2 + 1 = pq.1.2) ∨
          (pq.2.1 = pq.1.1 + 1 ∧ pq.2.2 = pq.1.2 + 1) ∨
          (pq.2.1 = pq.1.1 + 2 ∧ pq.2.2 = pq.1.2 + 0)) := by
    refine filter_congr (fun pq h => ?_)
    obtain ⟨⟨i, j⟩, ⟨i', j'⟩⟩ := pq
    simp only [mem_product, mem_Tri] at h
    simp only [RelN]
    omega
  rw [e2,
    filter_or, card_union_of_disjoint (disjoint_filter.2 (fun _ _ h1 h2 => by omega)),
    filter_or, card_union_of_disjoint (disjoint_filter.2 (fun _ _ h1 h2 => by omega)),
    filter_or, card_union_of_disjoint (disjoint_filter.2 (fun _ _ h1 h2 => by omega)),
    shift_pos, shift_neg, shift_pos, shift_pos]
  all_goals rfl

/-! ## The formula -/

lemma a_poly (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℚ) = ((n:ℚ)^4+2*n^3-17*n^2+38*n-16)/8 := by
  have e1 := a_eq hn
  have e2 := card_split n
  have e3 := card_before n
  have e4 := card_adj n
  have h1 : 1 ≤ tri n := by have := tri_mono (show 1 ≤ n by omega); simp only [tri] at this; omega
  qify [Nat.cast_sub h1] at e1 e2 e3 e4
  simp only [tri_q] at e3 e4
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub hn] at e4
  linear_combination e1 + e2 + e3 / 2 - e4

end OMA.S_oeis_a212031

open PowerSeries OMA.S_oeis_a212031 in
theorem OMA.solution : type_of% @OMA.S_oeis_a212031.main := by
  have u := a_one
  have t := a_poly
  generalize a = f at u t ⊢
  constructor
  · ring_nf
    ext (_|_|_|_|_|_|_|m) <;>
      simp (disch := omega) [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,u,t] <;> ring
  · intro n hn
    qify
    simp (disch := omega) [t,Nat.cast_sub]
    ring
