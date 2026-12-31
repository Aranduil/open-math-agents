import OMAStatements.S_oeis_a233402

-- Source: https://oeis.org/A233402
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/26568

namespace OMA.S_oeis_a233402

open PowerSeries Finset

/-- The row sum. -/
def rs (r : Fin 2 → Fin 3) : ℕ := (r 0).val + (r 1).val

/-- The contribution of a row to the difference of the column sums. -/
def dl (w : Fin 2 → Fin 3) : ℤ := (w 1).val - (w 0).val

/-- Row w below row r: different entries in both columns, row sum not smaller. -/
def okv (r w : Fin 2 → Fin 3) : Prop := r 0 ≠ w 0 ∧ r 1 ≠ w 1 ∧ rs r ≤ rs w

/-- Row w may follow row r: w has distinct entries and lies validly below r. -/
def step (r w : Fin 2 → Fin 3) : Prop := w 0 ≠ w 1 ∧ okv r w

instance (r w : Fin 2 → Fin 3) : Decidable (step r w) := by unfold step okv; infer_instance

/-- Consecutive elements related by P. -/
def chain {m : ℕ} (P : (Fin 2 → Fin 3) → (Fin 2 → Fin 3) → Prop) (g : Fin m → Fin 2 → Fin 3) : Prop :=
  ∀ t t' : Fin m, t'.val = t.val + 1 → P (g t) (g t')

lemma chain_cons {m : ℕ} (P : (Fin 2 → Fin 3) → (Fin 2 → Fin 3) → Prop) (v : Fin 2 → Fin 3)
    (g : Fin m → Fin 2 → Fin 3) :
    chain P (Fin.cons v g : Fin (m + 1) → Fin 2 → Fin 3) ↔
      (∀ t : Fin m, t.val = 0 → P v (g t)) ∧ chain P g := by
  unfold chain
  constructor
  · intro h
    refine ⟨fun t ht => ?_, fun t t' ht => ?_⟩
    · simpa using h 0 t.succ (by simp [ht])
    · simpa using h t.succ t'.succ (by simp [ht])
  · rintro ⟨h0, h1⟩ t t' ht
    induction t using Fin.cases with
    | zero =>
      induction t' using Fin.cases with
      | zero => simp at ht
      | succ t' => simpa using h0 t' (by simpa using ht)
    | succ t =>
      induction t' using Fin.cases with
      | zero => simp at ht
      | succ t' => simpa using h1 t t' (by simpa using ht)

/-- A valid continuation by the rows g after the row r with column-sum difference d. -/
def V (r : Fin 2 → Fin 3) (d : ℤ) {m : ℕ} (g : Fin m → Fin 2 → Fin 3) : Prop :=
  (∀ t : Fin m, t.val = 0 → step r (g t)) ∧ chain step g ∧ 0 ≤ d + ∑ t, dl (g t)

instance (r : Fin 2 → Fin 3) (d : ℤ) {m : ℕ} : DecidablePred (@V r d m) := fun g => by
  unfold V chain; infer_instance

lemma V_cons (r : Fin 2 → Fin 3) (d : ℤ) {m : ℕ} (w : Fin 2 → Fin 3) (h : Fin m → Fin 2 → Fin 3) :
    V r d (Fin.cons w h : Fin (m + 1) → Fin 2 → Fin 3) ↔ step r w ∧ V w (d + dl w) h := by
  unfold V
  rw [chain_cons, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨h0, ⟨h1, h2⟩, hs⟩
    exact ⟨by simpa using h0 0 rfl, h1, h2, by linarith⟩
  · rintro ⟨hw, h1, h2, hs⟩
    refine ⟨fun t ht => ?_, ⟨h1, h2⟩, by linarith⟩
    have e : t = 0 := Fin.ext ht
    subst e
    simpa using hw

/-- W(m, r, d): the valid continuations by m rows. -/
def W (m : ℕ) (r : Fin 2 → Fin 3) (d : ℤ) : ℕ :=
  ((univ : Finset (Fin m → Fin 2 → Fin 3)).filter (V r d)).card

lemma splitRows {j : ℕ} (G : (Fin (j + 1) → Fin 2 → Fin 3) → ℕ) :
    ∑ v, G v = ∑ x : Fin 2 → Fin 3, ∑ w : Fin j → Fin 2 → Fin 3, G (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 2 → Fin 3) _ _ (fun p => rfl)).symm

lemma W_zero (r : Fin 2 → Fin 3) (d : ℤ) : W 0 r d = if 0 ≤ d then 1 else 0 := by
  rw [W, card_filter, Fintype.sum_unique]
  simp [V, chain]

lemma W_succ (m : ℕ) (r : Fin 2 → Fin 3) (d : ℤ) :
    W (m + 1) r d = ∑ w : Fin 2 → Fin 3, if step r w then W m w (d + dl w) else 0 := by
  unfold W
  rw [card_filter, splitRows]
  refine sum_congr rfl fun w _ => ?_
  rw [card_filter]
  by_cases hw : step r w <;> simp [V_cons, hw]

lemma good_cons {n : ℕ} (v : Fin 2 → Fin 3) (g : Fin n → Fin 2 → Fin 3) :
    good (Fin.cons v g : Fin (n + 1) → Fin 2 → Fin 3) ↔ v 0 ≠ v 1 ∧ V v (dl v) g := by
  have hs : ∀ f : Fin (n + 1) → Fin 2 → Fin 3,
      ((∑ i, (f i 0).val ≤ ∑ i, (f i 1).val) ↔ 0 ≤ ∑ i, dl (f i)) := by
    intro f
    unfold dl
    rw [Finset.sum_sub_distrib]
    constructor
    · intro h
      have : ((∑ i, (f i 0).val : ℕ) : ℤ) ≤ ((∑ i, (f i 1).val : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at this
      linarith
    · intro h
      have : ((∑ i, (f i 0).val : ℕ) : ℤ) ≤ ((∑ i, (f i 1).val : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
  have hgood : ∀ f : Fin (n + 1) → Fin 2 → Fin 3, good f ↔
      (∀ i, f i 0 ≠ f i 1) ∧ chain okv f ∧ 0 ≤ ∑ i, dl (f i) := by
    intro f
    unfold good chain okv rs
    rw [← hs f]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨fun i => h3 i 0 1 rfl, fun i i' hi => ⟨h4 i i' 0 hi, h4 i i' 1 hi, h1 i i' hi⟩,
        h2 0 1 rfl⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun i i' hi => (h2 i i' hi).2.2, fun j j' hj => ?_, fun i j j' hj => ?_,
        fun i i' j hi => ?_⟩
      · fin_cases j <;> fin_cases j' <;> simp_all
      · fin_cases j <;> fin_cases j' <;> simp_all
      · fin_cases j
        · exact (h2 i i' hi).1
        · exact (h2 i i' hi).2.1
  rw [hgood]
  unfold V
  rw [Fin.forall_fin_succ, chain_cons, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  unfold chain step
  constructor
  · rintro ⟨⟨hv, hg⟩, ⟨h0, h1⟩, hsum⟩
    refine ⟨hv, fun t ht => ⟨hg t, h0 t ht⟩, fun t t' ht => ⟨hg t', h1 t t' ht⟩, hsum⟩
  · rintro ⟨hv, h0, h1, hsum⟩
    refine ⟨⟨hv, fun t => ?_⟩, ⟨fun t ht => (h0 t ht).2, fun t t' ht => (h1 t t' ht).2⟩, hsum⟩
    by_cases ht : t.val = 0
    · exact (h0 t ht).1
    · obtain ⟨u, hu⟩ : ∃ u : Fin n, u.val + 1 = t.val := ⟨⟨t.val - 1, by omega⟩, by simp; omega⟩
      exact (h1 u t hu.symm).1

lemma a_eq (n : ℕ) : a n = ∑ v : Fin 2 → Fin 3, if v 0 ≠ v 1 then W n v (dl v) else 0 := by
  unfold a W
  rw [card_filter, splitRows]
  refine sum_congr rfl fun v _ => ?_
  rw [card_filter]
  by_cases h : v 0 ≠ v 1 <;> simp [good_cons, h]

private abbrev Row := Fin 2 → Fin 3
private abbrev Family := ℕ → Row → ℤ → ℤ

private def revRow (r : Row) : Row := ![r 1,r 0]

private def Follows (F : Family) : Prop :=
  ∀ m r d, F (m+1) r d = ∑ w : Row, if step r w then F m w (d + dl w) else 0

private def vanishes (F : Family) (p : ℕ) : Prop :=
  ∀ m r d, r 0 ≠ r 1 → p ≤ rs r → F m r d = 0

private def diffTwo (F : Family) : Family := fun m r d => F (m+2) r d - F m r d

private lemma follows_diff {F : Family} (h : Follows F) : Follows (diffTwo F) := by
  intro m r d
  change F (m+2+1) r d - F (m+1) r d = _
  rw [h, h m, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : step r w <;> simp [diffTwo, hw]

/-- At the highest remaining row sum, the only possible contribution comes
from swapping the two entries. In two rows both the row and the running
difference return to their original values. -/
private lemma lower {F : Family} {p : ℕ} (h : Follows F) (z : vanishes F (p+1)) :
    vanishes (diffTwo F) p := by
  have single (m : ℕ) (r : Row) (d : ℤ) (hr : r 0 ≠ r 1) (hp : p ≤ rs r) :
      F (m+1) r d = F m (revRow r) (d + dl (revRow r)) := by
    rw [h, sum_eq_single (revRow r)]
    · rw [if_pos]
      simp [step, okv, revRow, rs, hr, Ne.symm hr, Nat.add_comm]
    · intro w _ hne
      split_ifs with hw
      · apply z _ _ _ hw.1
        rcases hw with ⟨hw, h₁, h₂, h₃⟩
        by_contra! hlt
        apply hne
        unfold rs at *
        funext j
        fin_cases j
        · change w 0 = r 1
          omega
        · change w 1 = r 0
          omega
      · rfl
    · simp
  intro m r d hr hp
  have hs : rs (revRow r) = rs r := by simp [rs, revRow, Nat.add_comm]
  have hd : d + dl (revRow r) + dl r = d := by simp [dl, revRow]; ring
  have he : revRow (revRow r) = r := by funext j; fin_cases j <;> rfl
  unfold diffTwo
  rw [single (m+1) r d hr hp, single m (revRow r) _ (Ne.symm hr) (hs.symm ▸ hp),
    he, hd, sub_self]

/-- The row sums are 1, 2, 3. Three two-step differences suffice for all
integer column differences, without enumerating the reachable ones. -/
lemma W_rec (n : ℕ) (r : Row) (d : ℤ) (hr : r 0 ≠ r 1) :
    W (n+6) r d + 3 * W (n+2) r d = W n r d + 3 * W (n+4) r d := by
  let F : Family := fun k s e => W k s e
  have h : Follows F := by
    intro m s e
    dsimp [F]
    rw [W_succ, Nat.cast_sum]
    refine sum_congr rfl fun w _ => ?_
    split <;> simp
  have z : vanishes F 4 := by intro _ s _ hs hp; unfold rs at hp; omega
  have u := lower (p := 3) h z
  have v := lower (p := 2) (follows_diff h) u
  have w := lower (p := 1) (follows_diff (follows_diff h)) v n r d hr (by unfold rs; omega)
  norm_num [F,diffTwo,Nat.add_assoc] at w
  omega

lemma a_rec (n : ℕ) : a (n + 6) + 3 * a (n + 2) = a n + 3 * a (n + 4) := by
  rw [a_eq, a_eq, a_eq, a_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  split_ifs with hv
  · exact W_rec n v (dl v) hv
  · rfl

/-- Evaluate just the initial six counts by the transfer on rows. -/
private def shortCount : ℕ → Row → ℤ → ℕ
  | 0, _, d => if 0 ≤ d then 1 else 0
  | m+1, r, d => ∑ x : Fin 3, ∑ y : Fin 3,
      if step r ![x,y] then shortCount m ![x,y] (d + dl ![x,y]) else 0

private lemma rows (f : Row → ℕ) :
    ∑ r, f r = ∑ x : Fin 3, ∑ y : Fin 3, f ![x,y] := by
  let e : Fin 3 × Fin 3 ≃ Row :=
    ⟨fun p => ![p.1,p.2], fun r => (r 0,r 1), fun p => rfl,
      fun r => by funext i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  rfl

private lemma evalCount (n : ℕ) : W n = shortCount n := by
  induction n with
  | zero => funext r d; exact W_zero r d
  | succ n ih => funext r d; rw [W_succ, ih, rows, shortCount]

private lemma evalRow (n : ℕ) :
    a n = ∑ x : Fin 3, ∑ y : Fin 3, if x ≠ y then shortCount n ![x,y] (dl ![x,y]) else 0 := by
  rw [a_eq, evalCount, rows]
  rfl

lemma a_0 : a 0 = 3 := by rw [evalRow]; decide +kernel
lemma a_1 : a 1 = 9 := by rw [evalRow]; decide +kernel
lemma a_2 : a 2 = 11 := by rw [evalRow]; decide +kernel
lemma a_3 : a 3 = 22 := by rw [evalRow]; decide +kernel
lemma a_4 : a 4 = 24 := by rw [evalRow]; decide +kernel
lemma a_5 : a 5 = 41 := by rw [evalRow]; decide +kernel

lemma a_6 : a 6 = 42 := by
  have h := a_rec 0
  simp only [Nat.zero_add, a_0, a_2, a_4] at h
  omega

/-- The closed form of the entry, as a rational function of n. -/
def c (n : ℕ) : ℚ :=
  (62 - 14 * (-1) ^ n + (50 - 6 * (-1) ^ n) * n + (11 + (-1) ^ (1 + n)) * n ^ 2) / 16

lemma c_rec (n : ℕ) : c (n + 6) + 3 * c (n + 2) = c n + 3 * c (n + 4) := by
  unfold c
  push_cast
  ring

theorem closed_all (n : ℕ) : (a n : ℚ) = c n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 6 with hn | hn
    · interval_cases n
      · rw [a_0]; unfold c; norm_num
      · rw [a_1]; unfold c; norm_num
      · rw [a_2]; unfold c; norm_num
      · rw [a_3]; unfold c; norm_num
      · rw [a_4]; unfold c; norm_num
      · rw [a_5]; unfold c; norm_num
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 6 := ⟨n - 6, by omega⟩
      have h := a_rec j
      have hq : (a (j + 6) : ℚ) + 3 * a (j + 2) = a j + 3 * a (j + 4) := by exact_mod_cast h
      have e2 := ih (j + 2) (by omega)
      have e0 := ih j (by omega)
      have e4 := ih (j + 4) (by omega)
      linear_combination hq - 3 * e2 + e0 + 3 * e4 - c_rec j

/-- Barker's closed form, for every n >= 1. -/
theorem closed_form (n : ℕ) (_hn : 1 ≤ n) : (a n : ℚ) =
    (62 - 14 * (-1) ^ n + (50 - 6 * (-1) ^ n) * n + (11 + (-1) ^ (1 + n)) * n ^ 2) / 16 :=
  closed_all n

end OMA.S_oeis_a233402

open PowerSeries OMA.S_oeis_a233402 in
theorem OMA.solution : type_of% @OMA.S_oeis_a233402.main := by
  refine ⟨?_, closed_form⟩
  ring_nf
  ext (_|_|_|_|_|_|_|m) <;>
    simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,a_1,a_2,a_3,a_4,a_5,a_6] <;> try norm_num
  have h := a_rec (m+1)
  qify at h
  linear_combination h
