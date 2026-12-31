import OMAStatements.S_oeis_a133745

-- Reduction oeis-a133745.R1 of A133745: Numbers n such that A133744(n) = 0.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a133745_R1

open OMA.S_oeis_a133745
open scoped Classical

/-!
At length n, start just above m, the larger of the two last roots (zero for empty lists).
Use a window of w roots. Freeze each prefix: test every root against the same old pairs,
even after finding an admissible one. Discard the window on a side if it could have
taken a root at or below m. Thus a nonempty window contains the actual next root.

For the two sets X and Y of remaining candidates, M = |X| |Y| / w is the average
overlap under a cyclic shift of one set. Each ordered pair meets in one shift.
T counts all common roots. U counts pairs s < t where t is common and s belongs to
either set. Every common root except a shared minimum contributes at least one pair.
The three estimates below would force the cumulative difference T - U to be
unbounded. No independence between the greedy sequences is assumed in the argument.
-/

/-- Short overlapping steps, weighted by reciprocal window length. -/
def H1 : Prop :=
  let m := fun n => max (A062295 n).sqrt (A133743 n).sqrt
  let w := fun n => 1 + m n / (2 * (n+1))
  let S := fun n => if (m n)^2 < min (A062295 (n+1)) (A133743 (n+1)) ∧
      max (A062295 (n+1)) (A133743 (n+1)) ≤ (m n + w n)^2 then (1 : ℚ) / w n else 0
  ∀ K : ℚ, ∃ N : ℕ, K < ∑ n ∈ Finset.range N, S n

/-- Overlap of the frozen candidate sets compared to their mean under relative translation. -/
def H2 : Prop :=
  let m := fun n => max (A062295 n).sqrt (A133743 n).sqrt
  let w := fun n => 1 + m n / (2 * (n+1))
  let ok := fun (q : Bool) (n r : ℕ) =>
    let L := greedy (if q then SumsDistinct else SumsDistinctStrict) n
    1 ≤ r ∧ (∀ a ∈ L, a < r^2) ∧
      ∀ i j k : ℕ, i < n → j < n → k < n → (if q then j ≤ k else j < k) →
        L.getD i 0 + r^2 ≠ L.getD j 0 + L.getD k 0
  let F := fun q n => (Finset.Ioc (m n) (m n + w n)).filter
    (fun t => ok q n t ∧ ∀ s ≤ m n, ¬ok q n s)
  let M := fun n => ((F true n).card * (F false n).card : ℕ) / (w n : ℚ)
  let T := fun n => ((F true n ∩ F false n).card : ℚ)
  ∃ C : ℚ, ∀ k : ℕ, ∃ N ≥ k,
    2 * (∑ n ∈ Finset.range N, M n) ≤ 3 * (∑ n ∈ Finset.range N, T n) + C

/-- Upper estimate for pairs of distinct positions, with the later admissible on both sides. -/
def H3 : Prop :=
  let m := fun n => max (A062295 n).sqrt (A133743 n).sqrt
  let w := fun n => 1 + m n / (2 * (n+1))
  let ok := fun (q : Bool) (n r : ℕ) =>
    let L := greedy (if q then SumsDistinct else SumsDistinctStrict) n
    1 ≤ r ∧ (∀ a ∈ L, a < r^2) ∧
      ∀ i j k : ℕ, i < n → j < n → k < n → (if q then j ≤ k else j < k) →
        L.getD i 0 + r^2 ≠ L.getD j 0 + L.getD k 0
  let F := fun q n => (Finset.Ioc (m n) (m n + w n)).filter
    (fun t => ok q n t ∧ ∀ s ≤ m n, ¬ok q n s)
  let M := fun n => ((F true n).card * (F false n).card : ℕ) / (w n : ℚ)
  let U := fun n => ((∑ t ∈ F true n ∩ F false n,
    ((F true n ∪ F false n).filter (fun s => s < t)).card : ℕ) : ℚ)
  ∃ D : ℚ, ∀ N : ℕ,
    2 * (∑ n ∈ Finset.range N, U n) ≤ (∑ n ∈ Finset.range N, M n) + D

lemma index_iff (q : Bool) (L : List ℕ) :
    (if q then SumsDistinct else SumsDistinctStrict) L ↔
    ∀ i j k l : ℕ, i < L.length → j < L.length → k < L.length → l < L.length →
      (if q then i ≤ j else i < j) → (if q then k ≤ l else k < l) →
      L.getD i 0 + L.getD j 0 = L.getD k 0 + L.getD l 0 → i = k ∧ j = l := by
  cases q <;> simp only [Bool.false_eq_true, if_false, if_true, SumsDistinct,
    SumsDistinctStrict, Fin.forall_iff, Fin.mk_le_mk, Fin.mk_lt_mk, Fin.mk.injEq] <;>
    constructor
  all_goals
    intro h
    first
    | intro i j k l hi hj hk hl hij hkl he
      apply h i hi j hj k hk l hl hij hkl
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj,
        List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hl] at he
      exact he
    | intro i hi j hj k hk l hl hij hkl he
      apply h i j k l hi hj hk hl hij hkl
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj,
        List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hl]
      exact he

lemma old_val {L : List ℕ} {i : ℕ} (hi : i < L.length) (s : ℕ) :
    (L ++ [s]).getD i 0 = L.getD i 0 := by
  simp [List.getD, List.getElem?_append_left hi]

lemma top_val (L : List ℕ) (s : ℕ) : (L ++ [s]).getD L.length 0 = s := by
  simp [List.getD]

lemma val_mem {L : List ℕ} {i : ℕ} (hi : i < L.length) : L.getD i 0 ∈ L := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

/-- Among the sums involving the new largest term, only old-new versus old-old can collide. -/
lemma append_iff (q : Bool) (L : List ℕ) (s : ℕ)
    (hs : ∀ a ∈ L, a < s) (ho : L.Pairwise (· < ·))
    (hv : (if q then SumsDistinct else SumsDistinctStrict) L) :
    (if q then SumsDistinct else SumsDistinctStrict) (L ++ [s]) ↔
    ∀ i j k : ℕ, i < L.length → j < L.length → k < L.length →
      (if q then j ≤ k else j < k) → L.getD i 0 + s ≠ L.getD j 0 + L.getD k 0 := by
  rw [index_iff] at hv ⊢
  constructor
  · intro h i j k hi hj hk hjk he
    have he' : (L ++ [s]).getD i 0 + (L ++ [s]).getD L.length 0 =
        (L ++ [s]).getD j 0 + (L ++ [s]).getD k 0 := by
      rwa [old_val hi, top_val, old_val hj, old_val hk]
    have hh := (h i L.length j k (by simp; omega) (by simp) (by simp; omega)
      (by simp; omega) (by split <;> omega) hjk he').2
    omega
  intro hf
  have avoid (i j k : ℕ) (hi : i ≤ L.length) (hj : j < L.length) (hk : k < L.length)
      (hjk : if q then j ≤ k else j < k) :
      (L ++ [s]).getD i 0 + s ≠ (L ++ [s]).getD j 0 + (L ++ [s]).getD k 0 := by
    rw [old_val hj, old_val hk]
    rcases hi.eq_or_lt with rfl' | hi'
    · rw [rfl', top_val]
      have := hs _ (val_mem hj)
      have := hs _ (val_mem hk)
      omega
    rw [old_val hi']
    exact hf i j k hi' hj hk hjk
  intro i j k l hi hj hk hl hij hkl he
  simp only [List.length_append, List.length_singleton, Nat.lt_succ_iff] at hi hj hk hl
  have ij : i ≤ j := by split at hij <;> omega
  have kl : k ≤ l := by split at hkl <;> omega
  rcases hj.eq_or_lt with rj | rj <;> rcases hl.eq_or_lt with rl | rl
  · subst j l
    rw [add_left_inj] at he
    have hn : (L ++ [s]).Nodup := by
      have h : (L ++ [s]).Pairwise (· < ·) := by
        simpa [List.pairwise_append, ho] using hs
      exact h.imp (fun hh => ne_of_lt hh)
    have hi' : i < (L ++ [s]).length := by simp; omega
    have hk' : k < (L ++ [s]).length := by simp; omega
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hk'] at he
    have e := List.nodup_iff_injective_get.mp hn (a₁ := ⟨i, hi'⟩) (a₂ := ⟨k, hk'⟩) he
    exact ⟨congrArg Fin.val e, rfl⟩
  · rw [rj, top_val] at he
    exact (avoid i k l hi (by omega) rl hkl he).elim
  · rw [rl, top_val] at he
    exact (avoid k i j hk (by omega) rj hij he.symm).elim
  · have ri : i < L.length := by omega
    have rk : k < L.length := by omega
    rw [old_val ri, old_val rj, old_val rk, old_val rl] at he
    exact hv i j k l ri rj rk rl hij hkl he

lemma exists_next (q : Bool) (L : List ℕ)
    (ho : L.Pairwise (· < ·)) (hv : (if q then SumsDistinct else SumsDistinctStrict) L) :
    {s : ℕ | (∃ k : ℕ, 1 ≤ k ∧ s = k ^ 2) ∧ (∀ x ∈ L, x < s) ∧
      (if q then SumsDistinct else SumsDistinctStrict) (L ++ [s])}.Nonempty := by
  let r := L.sum + L.sum + 1
  have big : L.sum + L.sum < r ^ 2 := by
    change r ≤ r ^ 2
    exact Nat.le_self_pow (by decide) _
  have bound (x : ℕ) (h : x ∈ L) : x ≤ L.sum := List.single_le_sum (by intros; omega) x h
  have gt (x : ℕ) (h : x ∈ L) : x < r ^ 2 := by have := bound x h; omega
  refine ⟨r^2, ⟨r, by unfold r; omega, rfl⟩, gt, (append_iff q L _ gt ho hv).mpr ?_⟩
  intro i j k _ hj hk _
  have := bound _ (val_mem hj)
  have := bound _ (val_mem hk)
  omega

lemma prefix_facts (q : Bool) (n : ℕ) :
    let P := if q then SumsDistinct else SumsDistinctStrict
    let L := greedy P n
    L.length = n ∧ L.Pairwise (· < ·) ∧ P L := by
  let P := if q then SumsDistinct else SumsDistinctStrict
  change (greedy P n).length = n ∧ (greedy P n).Pairwise (· < ·) ∧ P (greedy P n)
  induction n with
  | zero => simp [greedy, P, index_iff]
  | succ n ih =>
    obtain ⟨hl, ho, hv⟩ := ih
    have e := Nat.sInf_mem (exists_next q _ ho hv)
    rw [greedy]
    exact ⟨by simp [hl], List.pairwise_append.mpr ⟨ho, by simp, by simpa using e.2.1⟩, e.2.2⟩

/-- A uniform description of both greedy minima using triples of earlier entries. -/
lemma next_spec (q : Bool) (n : ℕ) :
    let P := if q then SumsDistinct else SumsDistinctStrict
    let L := greedy P n
    let ok := fun r : ℕ => 1 ≤ r ∧ (∀ a ∈ L, a < r^2) ∧
      ∀ i j k : ℕ, i < n → j < n → k < n → (if q then j ≤ k else j < k) →
        L.getD i 0 + r^2 ≠ L.getD j 0 + L.getD k 0
    ∃ t, IsLeast {r | ok r} t ∧ (if q then A062295 else A133743) (n+1) = t^2 := by
  intro P L ok
  let S := {s : ℕ | (∃ k : ℕ, 1 ≤ k ∧ s = k ^ 2) ∧ (∀ x ∈ L, x < s) ∧ P (L ++ [s])}
  obtain ⟨hl, ho, hv⟩ := prefix_facts q n
  change L.length = n at hl
  have mem : sInf S ∈ S := Nat.sInf_mem (exists_next q L ho hv)
  obtain ⟨⟨t, ht, et⟩, gt, val⟩ := mem
  rw [et] at gt val
  refine ⟨t, ⟨⟨ht, gt, ?_⟩, ?_⟩, ?_⟩
  · have h1 := (append_iff q L _ gt ho hv).mp val
    rwa [hl] at h1
  · intro r hr
    obtain ⟨hr, gr, fr⟩ := hr
    have h2 : r^2 ∈ S := by
      refine ⟨⟨r, hr, rfl⟩, gr, (append_iff q L _ gr ho hv).mpr ?_⟩
      rwa [hl]
    have hle := Nat.sInf_le h2
    rw [et] at hle
    exact le_of_not_gt fun e => (not_lt_of_ge hle) (pow_lt_pow_left₀ e (Nat.zero_le _) (by decide))
  · have step : (greedy P (n+1)).getD n 0 = t^2 := by
      rw [greedy]
      change (L ++ [sInf S]).getD n 0 = t^2
      rw [← hl, top_val, et]
    cases q <;> exact step

/-- A shared candidate either represents the next term of both lists or has an
earlier competitor. Distinct candidates give distinct pairs with their competitors. -/
lemma charge_shared (X Y : Finset ℕ) (x y : ℕ)
    (hx : ∀ t ∈ X, x ≤ t ∧ x ∈ X)
    (hy : ∀ t ∈ Y, y ≤ t ∧ y ∈ Y) :
    (X ∩ Y).card ≤
      (∑ t ∈ X ∩ Y, ((X ∪ Y).filter (fun s => s < t)).card) +
      if x^2 = y^2 then 1 else 0 := by
  let b : ℕ := if x^2 = y^2 then 1 else 0
  let c := fun t => ((X ∪ Y).filter (fun s => s < t)).card
  calc
    _ = ∑ _t ∈ X ∩ Y, (1 : ℕ) := Finset.card_eq_sum_ones _
    _ ≤ ∑ t ∈ X ∩ Y, (c t + if t = x then b else 0) := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨hX, hY⟩ := Finset.mem_inter.mp ht
      obtain ⟨hxt, hm⟩ := hx t hX
      obtain ⟨hyt, hn⟩ := hy t hY
      by_cases h : x < t ∨ y < t
      · have cp : 0 < c t := by
          apply Finset.card_pos.mpr
          rcases h with h | h
          · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hm, h⟩⟩
          · exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hn, h⟩⟩
        omega
      · have h1 : t = x := by omega
        have h2 : x = y := by omega
        simp [h1, b, h2]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      apply Nat.add_le_add_left
      change (if x ∈ X ∩ Y then b else 0) ≤ b
      split <;> omega

lemma window_min (ok : ℕ → Prop) (x m w : ℕ) (hx : IsLeast {t | ok t} x)
    (X : Finset ℕ) (hX : ∀ t, t ∈ X ↔ t ∈ Finset.Ioc m (m+w) ∧ ok t ∧ ∀ s ≤ m, ¬ok s) :
    ∀ t ∈ X, x ≤ t ∧ x ∈ X := by
  intro t ht
  obtain ⟨htp, htgood, hguard⟩ := (hX t).mp ht
  have hxt := hx.2 (show t ∈ {r | ok r} from htgood)
  have hmx : m < x := lt_of_not_ge fun h => hguard x h hx.1
  exact ⟨hxt, (hX x).mpr
    ⟨Finset.mem_Ioc.mpr ⟨hmx, hxt.trans (Finset.mem_Ioc.mp htp).2⟩, hx.1, hguard⟩⟩

lemma window_hit (ok : ℕ → Prop) (x m w : ℕ) (hx : IsLeast {t | ok t} x)
    (X : Finset ℕ) (hX : ∀ t, t ∈ X ↔ t ∈ Finset.Ioc m (m+w) ∧ ok t ∧ ∀ s ≤ m, ¬ok s)
    (lo : m^2 < x^2) (hi : x^2 ≤ (m+w)^2) : x ∈ X := by
  have lm : m < x := lt_of_not_ge (fun h => lo.not_ge (Nat.pow_le_pow_left h 2))
  have hm : x ≤ m+w := le_of_not_gt (fun h => hi.not_gt (pow_lt_pow_left₀ h (Nat.zero_le _) (by decide)))
  exact (hX x).mpr ⟨Finset.mem_Ioc.mpr ⟨lm, hm⟩, hx.1, fun s hs hs' =>
    lm.not_ge ((hx.2 (show s ∈ {r | ok r} from hs')).trans hs)⟩

/-- If agreements are bounded by B, the estimates imply a bound of 2C + 3D + 6B
on the cumulative mass at the selected cutoffs. -/
lemma force_hits (M T U : ℕ → ℚ) (hm : ∀ n, 0 ≤ M n)
    (charge : ∀ n, T n ≤ U n + if A062295 (n+1) = A133743 (n+1) then 1 else 0)
    (growth : ∀ K : ℚ, ∃ N : ℕ, K < ∑ n ∈ Finset.range N, M n)
    (pairs : ∃ C : ℚ, ∀ k : ℕ, ∃ N ≥ k,
      2 * (∑ n ∈ Finset.range N, M n) ≤ 3 * (∑ n ∈ Finset.range N, T n) + C)
    (triples : ∃ D : ℚ, ∀ N : ℕ,
      2 * (∑ n ∈ Finset.range N, U n) ≤ (∑ n ∈ Finset.range N, M n) + D) :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ A062295 n = A133743 n} := by
  intro hfin
  obtain ⟨B, hB⟩ := Set.Finite.bddAbove hfin
  obtain ⟨C, hp⟩ := pairs
  obtain ⟨D, ht⟩ := triples
  obtain ⟨k, hk⟩ := growth (2*C + 3*D + 6*B)
  obtain ⟨N, hN, hpair⟩ := hp k
  have hbig : 2*C + 3*D + 6*(B : ℚ) < ∑ n ∈ Finset.range N, M n := by
    exact hk.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
      (fun n _ _ => hm n))
  have bound : ((Finset.range N).filter (fun n => A062295 (n+1) = A133743 (n+1))).card ≤ B := by
    rw [← Finset.card_range B]
    apply Finset.card_le_card
    intro n hn
    have hle : n + 1 ≤ B := hB (show n+1 ∈ {r : ℕ | 1 ≤ r ∧ A062295 r = A133743 r}
      from ⟨by omega, (Finset.mem_filter.mp hn).2⟩)
    exact Finset.mem_range.mpr hle
  have count : (∑ n ∈ Finset.range N, T n) ≤ (∑ n ∈ Finset.range N, U n) + B := by
    refine (Finset.sum_le_sum (s := Finset.range N) (fun n _ => charge n)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_boole]
    exact add_le_add_right (by exact_mod_cast bound) _
  linarith [ht N]


theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a133745.main := by
  intro h1 h2 h3
  let m := fun n => max (A062295 n).sqrt (A133743 n).sqrt
  let w := fun n => 1 + m n / (2 * (n+1))
  let S := fun n => if (m n)^2 < min (A062295 (n+1)) (A133743 (n+1)) ∧
      max (A062295 (n+1)) (A133743 (n+1)) ≤ (m n + w n)^2 then (1 : ℚ) / w n else 0
  let ok := fun (q : Bool) (n r : ℕ) =>
    let L := greedy (if q then SumsDistinct else SumsDistinctStrict) n
    1 ≤ r ∧ (∀ a ∈ L, a < r^2) ∧
      ∀ i j k : ℕ, i < n → j < n → k < n → (if q then j ≤ k else j < k) →
        L.getD i 0 + r^2 ≠ L.getD j 0 + L.getD k 0
  let F := fun q n => (Finset.Ioc (m n) (m n + w n)).filter
    (fun t => ok q n t ∧ ∀ s ≤ m n, ¬ok q n s)
  let M := fun n => ((F true n).card * (F false n).card : ℕ) / (w n : ℚ)
  let T := fun n => ((F true n ∩ F false n).card : ℚ)
  let U := fun n => ((∑ t ∈ F true n ∩ F false n,
    ((F true n ∪ F false n).filter (fun s => s < t)).card : ℕ) : ℚ)
  have spec (q : Bool) (n : ℕ) : ∃ t, IsLeast {r | ok q n r} t ∧
      (if q then A062295 else A133743) (n+1) = t^2 := next_spec q n
  have hf (q : Bool) (n t : ℕ) : t ∈ F q n ↔ t ∈ Finset.Ioc (m n) (m n + w n) ∧
      ok q n t ∧ ∀ s ≤ m n, ¬ok q n s := Finset.mem_filter
  have nonneg (n : ℕ) : 0 ≤ M n := by unfold M; positivity
  refine force_hits M T U nonneg ?_ ?_ h2 h3
  · intro n
    obtain ⟨x, hx, ex⟩ := spec true n
    obtain ⟨y, hy, ey⟩ := spec false n
    change A062295 (n+1) = x^2 at ex
    change A133743 (n+1) = y^2 at ey
    rw [ex, ey]
    have c := charge_shared (F true n) (F false n) x y
      (window_min _ x (m n) (w n) hx _ (hf true n)) (window_min _ y (m n) (w n) hy _ (hf false n))
    unfold T U
    exact_mod_cast c
  · intro K
    change ∀ K : ℚ, ∃ N : ℕ, K < ∑ n ∈ Finset.range N, S n at h1
    obtain ⟨N, hN⟩ := h1 K
    refine ⟨N, hN.trans_le (Finset.sum_le_sum ?_)⟩
    intro n _
    unfold S
    split
    · rename_i h
      obtain ⟨x, hx, ex⟩ := spec true n
      obtain ⟨y, hy, ey⟩ := spec false n
      change A062295 (n+1) = x^2 at ex
      change A133743 (n+1) = y^2 at ey
      rw [ex, ey, lt_min_iff, max_le_iff] at h
      have xm : x ∈ F true n := window_hit _ _ _ _ hx _ (hf true n) h.1.1 h.2.1
      have ym : y ∈ F false n := window_hit _ _ _ _ hy _ (hf false n) h.1.2 h.2.2
      unfold M
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hxy : 1 ≤ (F true n).card * (F false n).card :=
        Nat.mul_pos (Finset.card_pos.mpr ⟨_, xm⟩) (Finset.card_pos.mpr ⟨_, ym⟩)
      exact_mod_cast hxy
    · exact nonneg n

end OMA.R_oeis_a133745_R1
