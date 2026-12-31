import OMAStatements.S_oeis_a006468_c2
import Mathlib

/-!
Proof for oeis-a006468-c2: the number of labelled maps (σ, α) on `2 (n + 2)` darts with `n`
vertices, four faces, no isthmus and a connected group is `(2n + 3)!` times
`n (n + 1) (n + 2) (2 n^3 + 33 n^2 + 142 n + 123) / 360`.

The proof is our own. Plan:
1. A dart `p` with `σ p ≠ p` and `σ (σ p) = p` sits at a vertex of degree two. Removing that
   vertex and joining its two edges gives a map with one edge less; vertices, faces, isthmus and
   connectivity correspond (lemma `corr`), and the removal is a bijection onto pairs of a smaller
   map and a dart (lemma `count_pq`). Double counting the darts at degree-two vertices gives
   `(k + 2) N(e + 1, k + 2) = (2e + 2)(2e + 1)(2e) N(e, k)` (lemma `rec_step`).
2. Without degree-two vertices every vertex has degree at least three, so `3 (e - 2) ≤ 2e` and
   the cycle type of `σ` is one of (6), (4,4), (3,5), (3,3,4), (3,3,3,3). The count of `α` is a
   class function of `σ`; it is computed in the kernel for one representative of each class by a
   base-16 encoding of permutations whose correctness is proved (lemmas `okc_iff`, `count_eq`),
   giving 5, 36, 15, 108, 648, and the class sizes come from Mathlib's `card_of_cycleType`.
3. Induction gives `N(e, 2m) = (2e - 1)! R(e - m) C(e, m)` with `R(3..6) = 5, 17, 15, 4`, and the
   sum over `m` is the polynomial (lemma `sum_F`).
The formula is the one conjectured by Simon Plouffe (1992) and proved by Andrew Howroyd (OEIS,
2 April 2021) from the counts of T. R. S. Walsh and A. B. Lehman (J. Combin. Theory B 18 (1975)).
-/

namespace OMA.P6468

open Equiv Finset Function

/-! ## Base 16 codes -/

/-- digit `i` of `c` in base 16 -/
def g (c i : ℕ) : ℕ := c / 16 ^ i % 16

/-- the number with digits `f 0, ..., f (k - 1)` in base 16 -/
def codeF (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => codeF f k + f k * 16 ^ k

lemma codeF_lt (f : ℕ → ℕ) (k : ℕ) (hf : ∀ j < k, f j < 16) : codeF f k < 16 ^ k := by
  induction k with
  | zero => simp [codeF]
  | succ k ih =>
    simp only [codeF]
    have h1 := ih (fun j hj => hf j (by omega))
    have h2 := hf k (by omega)
    calc codeF f k + f k * 16 ^ k < 16 ^ k + f k * 16 ^ k := by omega
      _ = (f k + 1) * 16 ^ k := by ring
      _ ≤ 16 * 16 ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = 16 ^ (k + 1) := by ring

lemma g_codeF (f : ℕ → ℕ) (k : ℕ) (hf : ∀ j < k, f j < 16) (i : ℕ) (hi : i < k) :
    g (codeF f k) i = f i := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hlt := codeF_lt f k (fun j hj => hf j (by omega))
    simp only [codeF, g]
    rcases Nat.lt_or_ge i k with h | h
    · have e : codeF f k + f k * 16 ^ k = codeF f k + f k * 16 ^ (k - i - 1) * 16 * 16 ^ i := by
        have : 16 ^ k = 16 ^ (k - i - 1) * 16 * 16 ^ i := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        rw [this]; ring
      rw [e, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]
      exact ih (fun j hj => hf j (by omega)) h
    · have hik : i = k := by omega
      subst hik
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add,
        Nat.mod_eq_of_lt (hf i (by omega))]

lemma codeF_add (f h : ℕ → ℕ) (k : ℕ) : codeF (fun i => f i + h i) k = codeF f k + codeF h k := by
  induction k with
  | zero => simp [codeF]
  | succ k ih => simp only [codeF, ih]; ring

lemma codeF_congr (f h : ℕ → ℕ) (k : ℕ) (e : ∀ i < k, f i = h i) : codeF f k = codeF h k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [codeF, ih (fun i hi => e i (by omega)), e k (by omega)]

lemma codeF_single (v a k : ℕ) (ha : a < k) : codeF (fun i => if i = a then v else 0) k = v * 16 ^ a := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [codeF]
    rcases Nat.lt_or_ge a k with h | h
    · rw [ih h, if_neg (by omega)]; ring
    · have : a = k := by omega
      subst this
      rw [if_pos rfl, codeF_congr _ (fun _ => 0) a (fun i hi => if_neg (by omega))]
      have : ∀ n, codeF (fun _ => 0) n = 0 := by
        intro n; induction n with
        | zero => rfl
        | succ n ihn => simp [codeF, ihn]
      rw [this]; ring

lemma codeF_zero (k : ℕ) : codeF (fun _ => 0) k = 0 := by
  induction k with
  | zero => rfl
  | succ n ihn => simp [codeF, ihn]

/-- a permutation of `Fin m` as a function on `ℕ` -/
def permN {m : ℕ} (π : Perm (Fin m)) (i : ℕ) : ℕ := if h : i < m then (π ⟨i, h⟩ : ℕ) else 0

/-- the code of a permutation -/
def code {m : ℕ} (π : Perm (Fin m)) : ℕ := codeF (permN π) m

lemma g_code {m : ℕ} (hm : m ≤ 16) (π : Perm (Fin m)) (x : Fin m) : g (code π) x = π x := by
  unfold code
  rw [g_codeF _ _ (fun j hj => by simp only [permN, dif_pos hj]; omega) _ x.2]
  simp [permN]

/-! ## Walks along a cycle -/

/-- walk from `x` until `d` is met, checking that no value is below `d` -/
def cyc (F : ℕ → ℕ) (d : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, x => x == d || (decide (d ≤ x) && cyc F d k (F x))

lemma cyc_iff (F : ℕ → ℕ) (d : ℕ) (k : ℕ) (x : ℕ) :
    cyc F d k x = true ↔ ∀ i < k, (∀ j < i, F^[j] x ≠ d) → d ≤ F^[i] x := by
  induction k generalizing x with
  | zero => simp [cyc]
  | succ k ih =>
    simp only [cyc, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (rfl | ⟨h1, h2⟩) i hi hj
      · rcases i with _ | i
        · simp
        · exact absurd rfl (hj 0 (by omega))
      · rcases i with _ | i
        · simpa using h1
        · rw [iterate_succ_apply]
          exact h2 i (by omega) (fun j hj' => by
            have := hj (j + 1) (by omega); rwa [iterate_succ_apply] at this)
    · intro h
      by_cases hx : x = d
      · exact Or.inl hx
      · refine Or.inr ⟨by simpa using h 0 (by omega) (fun j hj => by omega), fun i hi hj => ?_⟩
        have := h (i + 1) (by omega) (fun j hj' => by
          rcases j with _ | j
          · simpa using hx
          · rw [iterate_succ_apply]; exact hj j (by omega))
        rwa [iterate_succ_apply] at this

/-- walk from `x` until `d` is met, looking for `t` -/
def memw (F : ℕ → ℕ) (d t : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, x => x == t || (!(x == d) && memw F d t k (F x))

lemma memw_iff (F : ℕ → ℕ) (d t : ℕ) (k : ℕ) (x : ℕ) :
    memw F d t k x = true ↔ ∃ i < k, F^[i] x = t ∧ ∀ j < i, F^[j] x ≠ d := by
  induction k generalizing x with
  | zero => simp [memw]
  | succ k ih =>
    simp only [memw, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, ih]
    constructor
    · rintro (rfl | ⟨h1, i, hi, h2, h3⟩)
      · exact ⟨0, by omega, rfl, fun j hj => by omega⟩
      · refine ⟨i + 1, by omega, by rwa [iterate_succ_apply], fun j hj => ?_⟩
        rcases j with _ | j
        · simpa using h1
        · rw [iterate_succ_apply]; exact h3 j (by omega)
    · rintro ⟨i, hi, h2, h3⟩
      by_cases hx : x = t
      · exact Or.inl hx
      · right
        rcases i with _ | i
        · exact absurd h2 hx
        · refine ⟨by simpa using h3 0 (by omega), i, by omega, by rwa [iterate_succ_apply] at h2,
            fun j hj => ?_⟩
          have := h3 (j + 1) (by omega); rwa [iterate_succ_apply] at this

/-! ## Facts on cycles of a permutation of `Fin m` -/

lemma iter_eq {m : ℕ} (π : Perm (Fin m)) (F : ℕ → ℕ) (hF : ∀ x : Fin m, F x = π x)
    (i : ℕ) (x : Fin m) : F^[i] (x : ℕ) = ((π ^ i) x : ℕ) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih => rw [iterate_succ_apply, hF, ih, pow_succ, Perm.mul_apply]

lemma pow_eq_iterate {m : ℕ} (π : Perm (Fin m)) (i : ℕ) (x : Fin m) : (π ^ i) x = (⇑π)^[i] x := by
  rw [Perm.coe_pow]

lemma mp_pos {m : ℕ} (π : Perm (Fin m)) (d : Fin m) : 0 < minimalPeriod π d := by
  apply minimalPeriod_pos_of_mem_periodicPts
  refine ⟨orderOf π, orderOf_pos π, ?_⟩
  show (⇑π)^[orderOf π] d = d
  rw [← Perm.coe_pow, pow_orderOf_eq_one]; rfl

lemma mp_le {m : ℕ} (π : Perm (Fin m)) (d : Fin m) : minimalPeriod π d ≤ m := by
  have := minimalPeriod_le_card (f := π) (x := d); simpa using this

lemma pow_mp {m : ℕ} (π : Perm (Fin m)) (d : Fin m) : (π ^ minimalPeriod π d) d = d := by
  rw [pow_eq_iterate]; exact iterate_minimalPeriod

lemma pow_ne_of_lt {m : ℕ} (π : Perm (Fin m)) (d : Fin m) (j : ℕ) (h0 : 0 < j)
    (h : j < minimalPeriod π d) : (π ^ j) d ≠ d := by
  rw [pow_eq_iterate]
  exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega) h

lemma sameCycle_iff_lt {m : ℕ} (π : Perm (Fin m)) (d y : Fin m) :
    π.SameCycle d y ↔ ∃ n < minimalPeriod π d, (π ^ n) d = y := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    refine ⟨n % minimalPeriod π d, Nat.mod_lt _ (mp_pos π d), ?_⟩
    rw [pow_eq_iterate, iterate_mod_minimalPeriod_eq, ← pow_eq_iterate, hn]
  · rintro ⟨n, -, hn⟩
    exact ⟨n, by simpa using hn⟩

lemma cyc_perm {m : ℕ} (π : Perm (Fin m)) (F : ℕ → ℕ) (hF : ∀ x : Fin m, F x = π x) (d : Fin m) :
    cyc F d m (F d) = true ↔ ∀ y, π.SameCycle d y → d ≤ y := by
  rw [cyc_iff]
  have it : ∀ i, F^[i] (F d) = ((π ^ (i + 1)) d : ℕ) := by
    intro i; rw [hF, iter_eq π F hF, ← Perm.mul_apply, ← pow_succ]
  constructor
  · intro h y hy
    obtain ⟨n, hn, rfl⟩ := (sameCycle_iff_lt π d y).1 hy
    rcases n with _ | i
    · simp
    · have := h i (by have := mp_le π d; omega) (fun j hj => by
        rw [it]; intro e
        exact pow_ne_of_lt π d (j + 1) (by omega) (by omega) (Fin.ext e))
      rw [it] at this
      exact_mod_cast this
  · intro h i _ _
    rw [it]
    exact_mod_cast h _ ⟨((i + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩

lemma memw_perm {m : ℕ} (π : Perm (Fin m)) (F : ℕ → ℕ) (hF : ∀ x : Fin m, F x = π x)
    (d t : Fin m) : (t = d ∨ memw F d t m (F d) = true) ↔ π.SameCycle d t := by
  rw [memw_iff]
  have it : ∀ i, F^[i] (F d) = ((π ^ (i + 1)) d : ℕ) := by
    intro i; rw [hF, iter_eq π F hF, ← Perm.mul_apply, ← pow_succ]
  constructor
  · rintro (rfl | ⟨i, -, h, -⟩)
    · exact Perm.SameCycle.refl _ _
    · rw [it] at h
      exact ⟨((i + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact Fin.ext h⟩
  · intro hy
    obtain ⟨n, hn, rfl⟩ := (sameCycle_iff_lt π d t).1 hy
    rcases n with _ | i
    · simp
    · refine Or.inr ⟨i, by have := mp_le π d; omega, by rw [it], fun j hj => ?_⟩
      rw [it]; intro e
      exact pow_ne_of_lt π d (j + 1) (by omega) (by omega) (Fin.ext e)

end OMA.P6468

namespace OMA.P6468

open Equiv Finset Function

/-- number of cycles, fixed points included -/
noncomputable def nc {α : Type*} (π : Perm α) : ℕ := Nat.card (Quotient (Perm.SameCycle.setoid π))

lemma nc_eq_card_min {m : ℕ} (π : Perm (Fin m)) :
    nc π = (univ.filter fun d : Fin m => ∀ y, π.SameCycle d y → d ≤ y).card := by
  classical
  set S := univ.filter fun d : Fin m => ∀ y, π.SameCycle d y → d ≤ y
  have hb : Function.Bijective (fun d : S => (Quotient.mk (Perm.SameCycle.setoid π) d.1)) := by
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      have h' : π.SameCycle a b := Quotient.exact h
      simp only [S, mem_filter, mem_univ, true_and] at ha hb
      exact Subtype.ext (le_antisymm (ha b h') (hb a h'.symm))
    · intro c
      induction c using Quotient.inductionOn with
      | h x =>
        let T := univ.filter fun y : Fin m => π.SameCycle x y
        have hT : T.Nonempty := ⟨x, by simp only [T, mem_filter, mem_univ, true_and]; exact Perm.SameCycle.refl _ _⟩
        have hmem := T.min'_mem hT
        simp only [T, mem_filter, mem_univ, true_and] at hmem
        refine ⟨⟨T.min' hT, ?_⟩, Quotient.sound hmem.symm⟩
        simp only [S, mem_filter, mem_univ, true_and]
        intro y hy
        exact T.min'_le y (by simp [T]; exact hmem.trans hy)
  unfold nc
  rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_eq_fintype_card, Fintype.card_coe]

/-! ## Loops below a bound -/

def cntBelow (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cntBelow p k + if p k then 1 else 0

def anyBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => anyBelow p k || p k

def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => allBelow p k && p k

lemma cntBelow_eq (p : ℕ → Bool) (m : ℕ) :
    cntBelow p m = (univ.filter fun d : Fin m => p d = true).card := by
  have h1 : ∀ k, cntBelow p k = ∑ i ∈ range k, if p i = true then 1 else 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [cntBelow, ih, sum_range_succ]
  rw [h1, card_filter, ← Fin.sum_univ_eq_sum_range (fun i => if p i = true then 1 else 0)]

lemma anyBelow_iff (p : ℕ → Bool) (m : ℕ) : anyBelow p m = true ↔ ∃ d : Fin m, p d = true := by
  induction m with
  | zero => simp [anyBelow]
  | succ k ih =>
    simp only [anyBelow, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨d, hd⟩ | h)
      · exact ⟨d.castSucc, by simpa using hd⟩
      · exact ⟨Fin.last k, by simpa using h⟩
    · rintro ⟨d, hd⟩
      rcases Fin.eq_castSucc_or_eq_last d with ⟨d', rfl⟩ | rfl
      · exact Or.inl ⟨d', by simpa using hd⟩
      · exact Or.inr (by simpa using hd)

lemma allBelow_iff (p : ℕ → Bool) (m : ℕ) : allBelow p m = true ↔ ∀ d : Fin m, p d = true := by
  induction m with
  | zero => simp [allBelow]
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ d
      rcases Fin.eq_castSucc_or_eq_last d with ⟨d', rfl⟩ | rfl
      · simpa using h1 d'
      · simpa using h2
    · intro h
      exact ⟨fun d => by simpa using h d.castSucc, by simpa using h (Fin.last k)⟩

/-! ## Reachability with bit masks -/

/-- the darts reachable from `a` by steps `σ` and `α` -/
def R {D : Type*} (σ α : Perm D) : D → D → Prop :=
  Relation.ReflTransGen (fun a b => b = σ a ∨ b = α a)

def img (F : ℕ → ℕ) (S : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => img F S k ||| (if S.testBit k then 2 ^ F k else 0)

lemma testBit_img (F : ℕ → ℕ) (S k j : ℕ) :
    (img F S k).testBit j = true ↔ ∃ i < k, S.testBit i = true ∧ F i = j := by
  induction k with
  | zero => simp [img]
  | succ k ih =>
    simp only [img, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · split_ifs at h with hk
        · rw [Nat.testBit_two_pow] at h
          exact ⟨k, by omega, hk, by simpa using h⟩
        · simp at h
    · rintro ⟨i, hi, h1, h2⟩
      rcases Nat.lt_or_ge i k with h | h
      · exact Or.inl ⟨i, h, h1, h2⟩
      · have : i = k := by omega
        subst this
        right; rw [if_pos h1, Nat.testBit_two_pow]; simpa using h2

def T (F G : ℕ → ℕ) (m S : ℕ) : ℕ := S ||| img F S m ||| img G S m

def reach (F G : ℕ → ℕ) (m : ℕ) : ℕ → ℕ → ℕ
  | 0, S => S
  | k + 1, S => reach F G m k (T F G m S)

lemma reach_eq (F G : ℕ → ℕ) (m k S : ℕ) : reach F G m k S = (T F G m)^[k] S := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih => rw [reach, ih, iterate_succ_apply]

def conn (F G : ℕ → ℕ) (m : ℕ) : Bool := allBelow (fun i => (reach F G m m 1).testBit i) m

section conn
variable {m : ℕ} (σ α : Perm (Fin m)) (F G : ℕ → ℕ) (hF : ∀ x : Fin m, F x = σ x)
  (hG : ∀ x : Fin m, G x = α x)
include hF hG

/-- masks whose bits are all below `m` -/
def Inv (S : ℕ) : Prop := ∀ j, S.testBit j = true → j < m

omit hF hG in
lemma inv_one (h : 1 ≤ m) : Inv (m := m) 1 := by
  intro j hj; rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hj; omega

lemma testBit_T (S : ℕ) (_hS : Inv (m := m) S) (j : ℕ) :
    (T F G m S).testBit j = true ↔ S.testBit j = true ∨
      ∃ i : Fin m, S.testBit i = true ∧ ((σ i : ℕ) = j ∨ (α i : ℕ) = j) := by
  simp only [T, Nat.testBit_or, Bool.or_eq_true, testBit_img]
  constructor
  · rintro ((h | ⟨i, hi, h1, h2⟩) | ⟨i, hi, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨i, hi⟩, h1, Or.inl (by rw [← hF]; exact h2)⟩
    · exact Or.inr ⟨⟨i, hi⟩, h1, Or.inr (by rw [← hG]; exact h2)⟩
  · rintro (h | ⟨i, h1, h2 | h2⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨i, i.2, h1, by rw [hF]; exact h2⟩)
    · exact Or.inr ⟨i, i.2, h1, by rw [hG]; exact h2⟩

lemma inv_T (S : ℕ) (hS : Inv (m := m) S) : Inv (m := m) (T F G m S) := by
  intro j hj
  rcases (testBit_T σ α F G hF hG S hS j).1 hj with h | ⟨i, -, h | h⟩
  · exact hS j h
  · rw [← h]; exact (σ i).2
  · rw [← h]; exact (α i).2

lemma inv_iter (h : 1 ≤ m) (k : ℕ) : Inv (m := m) ((T F G m)^[k] 1) := by
  induction k with
  | zero => exact inv_one h
  | succ k ih => rw [iterate_succ_apply']; exact inv_T σ α F G hF hG _ ih

/-- the darts in a mask -/
def A (S : ℕ) : Finset (Fin m) := univ.filter fun j => S.testBit j = true

lemma conn_iff (h1 : 1 ≤ m) : conn F G m = true ↔ ∀ d : Fin m, R σ α ⟨0, by omega⟩ d := by
  have z : ∀ j : Fin m, (1 : ℕ).testBit j = true ↔ j = ⟨0, by omega⟩ := by
    intro j; rw [Nat.testBit_one_eq_true_iff_self_eq_zero]; simp [Fin.ext_iff]
  unfold conn
  rw [allBelow_iff, reach_eq]
  constructor
  · intro h
    have P : ∀ k, ∀ j : Fin m, ((T F G m)^[k] 1).testBit j = true → R σ α ⟨0, by omega⟩ j := by
      intro k; induction k with
      | zero => intro j hj; rw [(z j).1 (by simpa using hj)]; exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro j hj
        rw [iterate_succ_apply'] at hj
        rcases (testBit_T σ α F G hF hG _ (inv_iter σ α F G hF hG h1 k) j).1 hj with
          h' | ⟨i, hi, h2 | h2⟩
        · exact ih j h'
        · exact (ih i hi).tail (Or.inl (Fin.ext h2.symm))
        · exact (ih i hi).tail (Or.inr (Fin.ext h2.symm))
    intro d; exact P m d (h d)
  · intro hc j
    classical
    let Ak : ℕ → Finset (Fin m) := fun k => A (m := m) ((T F G m)^[k] 1)
    have memA : ∀ k (j : Fin m), j ∈ Ak k ↔ ((T F G m)^[k] 1).testBit j = true := by
      intro k j; simp [Ak, A]
    have step : ∀ k (j : Fin m), j ∈ Ak (k + 1) ↔ j ∈ Ak k ∨ ∃ i ∈ Ak k, σ i = j ∨ α i = j := by
      intro k j
      rw [memA, memA, iterate_succ_apply',
        testBit_T σ α F G hF hG _ (inv_iter σ α F G hF hG h1 k)]
      simp only [memA, Fin.val_inj]
    have mono : ∀ k, Ak k ⊆ Ak (k + 1) := fun k j hj => (step k j).2 (Or.inl hj)
    have closed : ∀ k, Ak (k + 1) ⊆ Ak k → Ak k = univ := by
      intro k hk
      have h0 : (⟨0, by omega⟩ : Fin m) ∈ Ak k := by
        clear hk
        induction k with
        | zero => rw [memA]; simpa using (z ⟨0, by omega⟩).2 rfl
        | succ k ih => exact (step k _).2 (Or.inl ih)
      have : ∀ d, R σ α ⟨0, by omega⟩ d → d ∈ Ak k := by
        intro d hd
        induction hd with
        | refl => exact h0
        | tail _ hbc ih =>
          rcases hbc with h' | h'
          · exact hk ((step k _).2 (Or.inr ⟨_, ih, Or.inl h'.symm⟩))
          · exact hk ((step k _).2 (Or.inr ⟨_, ih, Or.inr h'.symm⟩))
      exact eq_univ_of_forall fun d => this d (hc d)
    have grow : ∀ k, Ak k = univ ∨ k + 1 ≤ (Ak k).card := by
      intro k
      induction k with
      | zero =>
        right
        have : (⟨0, by omega⟩ : Fin m) ∈ Ak 0 := by rw [memA]; simpa using (z ⟨0, by omega⟩).2 rfl
        exact card_pos.2 ⟨_, this⟩
      | succ k ih =>
        rcases ih with h | h
        · left; exact eq_univ_of_forall fun d => mono k (h ▸ mem_univ d)
        · by_cases hs : Ak (k + 1) ⊆ Ak k
          · left; exact eq_univ_of_forall fun d => mono k ((closed k hs) ▸ mem_univ d)
          · right
            have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨mono k, fun e => hs (e ▸ subset_rfl)⟩)
            omega
    rcases grow m with h | h
    · rw [← memA, h]; exact mem_univ _
    · have := card_le_univ (Ak m); simp at this; omega

end conn

end OMA.P6468

namespace OMA.P6468

open Equiv Finset Function

/-- the face map `x ↦ σ (α x)` read from codes -/
def phiN (s a : ℕ) (x : ℕ) : ℕ := g s (g a x)

/-- four faces, no isthmus, connected: the test on codes -/
def okc (s m a : ℕ) : Bool :=
  cntBelow (fun d => cyc (phiN s a) d m (phiN s a d)) m == 4 &&
  !(anyBelow (fun d => g a d == d || memw (phiN s a) d (g a d) m (phiN s a d)) m) &&
  conn (g s) (g a) m

lemma R_pow {D : Type*} (σ α : Perm D) (x : D) (k : ℕ) : R σ α x ((σ ^ k) x) := by
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih => rw [pow_succ', Perm.mul_apply]; exact ih.tail (Or.inl rfl)

lemma R_pow' {D : Type*} (σ α : Perm D) (x : D) (k : ℕ) : R σ α x ((α ^ k) x) := by
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih => rw [pow_succ', Perm.mul_apply]; exact ih.tail (Or.inr rfl)

lemma R_symm {D : Type*} [Finite D] (σ α : Perm D) {a b : D} (h : R σ α a b) : R σ α b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    refine Relation.ReflTransGen.trans ?_ ih
    rcases hbc with h | h
    · have e : (σ ^ (orderOf σ - 1)) c = b := by
        rw [h, ← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one,
          Perm.one_apply]
      rw [← e]; exact R_pow σ α _ _
    · have e : (α ^ (orderOf α - 1)) c = b := by
        rw [h, ← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (orderOf_pos α), pow_orderOf_eq_one,
          Perm.one_apply]
      rw [← e]; exact R_pow' σ α _ _

lemma okc_iff {m : ℕ} (hm : m ≤ 16) (h1 : 1 ≤ m) (σ α : Perm (Fin m)) :
    okc (code σ) m (code α) = true ↔
      nc (σ * α) = 4 ∧ ¬ (∃ d, (σ * α).SameCycle d (α d)) ∧ ∀ d d', R σ α d d' := by
  have hφ : ∀ x : Fin m, phiN (code σ) (code α) x = (σ * α) x := by
    intro x; simp only [phiN, g_code hm, Perm.mul_apply]
  have hA : ∀ x : Fin m, g (code α) x = α x := g_code hm α
  have hS : ∀ x : Fin m, g (code σ) x = σ x := g_code hm σ
  have c1 : cntBelow (fun d => cyc (phiN (code σ) (code α)) d m (phiN (code σ) (code α) d)) m
      = nc (σ * α) := by
    rw [cntBelow_eq, nc_eq_card_min]
    congr 1; apply filter_congr; intro d _
    exact cyc_perm (σ * α) _ hφ d
  have c2 : anyBelow (fun d => g (code α) d == d ||
      memw (phiN (code σ) (code α)) d (g (code α) d) m (phiN (code σ) (code α) d)) m = true ↔
      ∃ d, (σ * α).SameCycle d (α d) := by
    rw [anyBelow_iff]
    apply exists_congr; intro d
    rw [Bool.or_eq_true, beq_iff_eq, hA, ← memw_perm (σ * α) _ hφ d (α d), Fin.val_inj]
  have c3 : conn (g (code σ)) (g (code α)) m = true ↔ ∀ d d', R σ α d d' := by
    rw [conn_iff σ α _ _ hS hA h1]
    constructor
    · intro h d d'; exact (R_symm σ α (h d)).trans (h d')
    · intro h d; exact h _ _
  simp only [okc, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', c1, c3]
  rw [← c2, Bool.not_eq_true, and_assoc]

/-! ## Matchings -/

/-- fixed point free involutions on `S`, the identity elsewhere -/
def Fsupp {m : ℕ} (S : Finset (Fin m)) : Finset (Perm (Fin m)) :=
  univ.filter fun α => α * α = 1 ∧ (∀ d ∈ S, α d ≠ d) ∧ ∀ d ∉ S, α d = d

lemma split_card {m : ℕ} (a : Fin m) (Tt : Finset (Fin m)) (ha : a ∉ Tt) (P : Perm (Fin m) → Prop)
    [DecidablePred P] :
    ((Fsupp (insert a Tt)).filter P).card =
      ∑ b ∈ Tt, ((Fsupp (Tt.erase b)).filter fun α' => P (swap a b * α')).card := by
  have hmap : ∀ α ∈ (Fsupp (insert a Tt)).filter P, α a ∈ Tt := by
    intro α hα
    simp only [Fsupp, mem_filter, mem_univ, true_and] at hα
    obtain ⟨⟨h2, hne, hout⟩, -⟩ := hα
    have hab : α a ≠ a := hne a (mem_insert_self _ _)
    by_contra hT
    have : α a ∉ insert a Tt := by simp [hab, hT]
    have := hout _ this
    rw [← Perm.mul_apply, h2, Perm.one_apply] at this
    exact hab this.symm
  rw [card_eq_sum_card_fiberwise hmap]
  apply sum_congr rfl
  intro b hb
  have hab : a ≠ b := fun e => ha (e ▸ hb)
  have comm : ∀ γ : Perm (Fin m), (γ a = b ∧ γ b = a) ∨ (γ a = a ∧ γ b = b) →
      γ * swap a b = swap a b * γ := by
    intro γ h
    rw [Equiv.mul_swap_eq_swap_mul]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, swap_comm]
    · rw [h1, h2]
  have sw : ∀ x, x ≠ a → x ≠ b → swap a b x = x := fun x h1 h2 => swap_apply_of_ne_of_ne h1 h2
  apply card_nbij' (fun α => swap a b * α) (fun α' => swap a b * α')
  · intro α hα
    simp only [Fsupp, mem_filter, mem_univ, true_and, coe_filter, Set.mem_ofPred_eq] at hα ⊢
    obtain ⟨⟨⟨h2, hne, hout⟩, hP⟩, hαa⟩ := hα
    have hαb : α b = a := by rw [← hαa, ← Perm.mul_apply, h2, Perm.one_apply]
    have hc := comm α (Or.inl ⟨hαa, hαb⟩)
    refine ⟨⟨?_, ?_, ?_⟩, by rwa [← mul_assoc, swap_mul_self, one_mul]⟩
    · rw [mul_assoc, ← mul_assoc α, hc, mul_assoc, h2, mul_one, swap_mul_self]
    · intro d hd
      rw [mem_erase] at hd
      have hda : d ≠ a := fun e => ha (e ▸ hd.2)
      have h1 : α d ≠ a := fun e => hd.1 (by rw [← hαa, ← e, ← Perm.mul_apply, h2, Perm.one_apply])
      have h3 : α d ≠ b := fun e => hda (by rw [← hαb, ← e, ← Perm.mul_apply, h2, Perm.one_apply])
      rw [Perm.mul_apply, sw _ h1 h3]
      exact hne d (mem_insert_of_mem hd.2)
    · intro d hd
      rw [mem_erase, not_and_or, not_not] at hd
      rw [Perm.mul_apply]
      by_cases hdb : d = b
      · rw [hdb, hαb, swap_apply_left]
      by_cases hda : d = a
      · rw [hda, hαa, swap_apply_right]
      have : d ∉ insert a Tt := by
        rw [mem_insert, not_or]; exact ⟨hda, hd.resolve_left hdb⟩
      rw [hout d this, sw d hda hdb]
  · intro α' hα'
    simp only [Fsupp, mem_filter, mem_univ, true_and, coe_filter, Set.mem_ofPred_eq] at hα' ⊢
    obtain ⟨⟨h2, hne, hout⟩, hP⟩ := hα'
    have hα'a : α' a = a := hout a (by rw [mem_erase]; exact fun h => ha h.2)
    have hα'b : α' b = b := hout b (by simp)
    have hc := comm α' (Or.inr ⟨hα'a, hα'b⟩)
    refine ⟨⟨⟨?_, ?_, ?_⟩, hP⟩, by rw [Perm.mul_apply, hα'a, swap_apply_left]⟩
    · rw [mul_assoc, ← mul_assoc α', hc, mul_assoc, h2, mul_one, swap_mul_self]
    · intro d hd
      rw [Perm.mul_apply]
      rcases mem_insert.1 hd with rfl | hd
      · rw [hα'a, swap_apply_left]; exact hab.symm
      by_cases hdb : d = b
      · rw [hdb, hα'b, swap_apply_right]; exact hab
      have hdT : d ∈ Tt.erase b := mem_erase.2 ⟨hdb, hd⟩
      have hin : α' d ∈ Tt.erase b := by
        by_contra hc'
        have := hout _ hc'
        rw [← Perm.mul_apply, h2, Perm.one_apply] at this
        exact hne d hdT this.symm
      rw [mem_erase] at hin
      rw [sw _ (fun e => ha (e ▸ hin.2)) hin.1]
      exact hne d hdT
    · intro d hd
      rw [mem_insert, not_or] at hd
      have hdb : d ≠ b := fun e => hd.2 (e ▸ hb)
      rw [Perm.mul_apply, hout d (by rw [mem_erase]; exact fun h => hd.2 h.2), sw d hd.1 hdb]
  · intro α _; simp only; rw [← mul_assoc, swap_mul_self, one_mul]
  · intro α _; simp only; rw [← mul_assoc, swap_mul_self, one_mul]

/-- count the fixed point free involutions on the darts of `l`, completed by `acc`, that pass `okc` -/
def cntL (s m : ℕ) : ℕ → List (Fin m) → ℕ → ℕ
  | _, [], acc => if okc s m acc then 1 else 0
  | 0, _ :: _, _ => 0
  | k + 1, a :: rest, acc =>
      (rest.map fun b => cntL s m k (rest.erase b) (acc + (b : ℕ) * 16 ^ (a : ℕ) + (a : ℕ) * 16 ^ (b : ℕ))).sum

/-- the code of `β` with zeros at the darts of `l` -/
def accOf {m : ℕ} (l : List (Fin m)) (β : Perm (Fin m)) : ℕ :=
  codeF (fun i => if h : i < m then (if (⟨i, h⟩ : Fin m) ∈ l then 0 else (β ⟨i, h⟩ : ℕ)) else 0) m

lemma toFinset_erase_of_nodup {m : ℕ} (l : List (Fin m)) (hl : l.Nodup) (b : Fin m) :
    (l.erase b).toFinset = l.toFinset.erase b := by
  ext d; simp [hl.mem_erase_iff, and_comm]

lemma accOf_nil {m : ℕ} (β : Perm (Fin m)) : accOf [] β = code β := by
  unfold accOf code; apply codeF_congr; intro i hi; simp [permN, hi]

lemma Fsupp_empty {m : ℕ} : Fsupp (∅ : Finset (Fin m)) = {1} := by
  ext α
  simp only [Fsupp, mem_filter, mem_univ, true_and, notMem_empty, IsEmpty.forall_iff,
    implies_true, not_false_eq_true, forall_const, mem_singleton]
  constructor
  · rintro ⟨-, h⟩; ext d; simp [h d]
  · rintro rfl; simp

lemma accOf_step {m : ℕ} (a : Fin m) (rest : List (Fin m)) (hl : (a :: rest).Nodup)
    (β : Perm (Fin m)) (hβ : ∀ d ∈ a :: rest, β d = d) (b : Fin m) (hb : b ∈ rest) :
    accOf (a :: rest) β + (b : ℕ) * 16 ^ (a : ℕ) + (a : ℕ) * 16 ^ (b : ℕ) =
      accOf (rest.erase b) (β * swap a b) := by
  have har : a ∉ rest := (List.nodup_cons.1 hl).1
  have hr : rest.Nodup := (List.nodup_cons.1 hl).2
  have hab : a ≠ b := fun e => har (e ▸ hb)
  unfold accOf
  rw [← codeF_single (b : ℕ) a m a.2, ← codeF_single (a : ℕ) b m b.2, ← codeF_add, ← codeF_add]
  apply codeF_congr
  intro i hi
  simp only [dif_pos hi]
  set x : Fin m := ⟨i, hi⟩ with hx
  have hxi : (x : ℕ) = i := rfl
  rw [← hxi]
  simp only [Fin.val_inj, hr.mem_erase_iff, Perm.mul_apply]
  by_cases hxa : x = a
  · subst hxa
    simp [har, hab, hβ b (List.mem_cons_of_mem _ hb)]
  by_cases hxb : x = b
  · subst hxb
    simp [hb, hxa, Ne.symm hab, hβ a (List.mem_cons_self)]
  by_cases hxr : x ∈ rest
  · simp [hxr, hxa, hxb]
  · simp [hxr, hxa, hxb, swap_apply_of_ne_of_ne hxa hxb]

lemma cntL_eq (s : ℕ) {m : ℕ} : ∀ (k : ℕ) (l : List (Fin m)) (β : Perm (Fin m)), l.Nodup →
    l.length ≤ 2 * k → (∀ d ∈ l, β d = d) →
    cntL s m k l (accOf l β) = ((Fsupp l.toFinset).filter fun α => okc s m (code (β * α)) = true).card := by
  have leaf : ∀ k β, cntL s m k [] (accOf [] β) =
      ((Fsupp ([] : List (Fin m)).toFinset).filter fun α => okc s m (code (β * α)) = true).card := by
    intro k β
    rcases k with _ | k <;>
    · simp only [cntL, accOf_nil, List.toFinset_nil, Fsupp_empty, filter_singleton, mul_one]
      split_ifs <;> simp
  intro k
  induction k with
  | zero =>
    intro l β hl hlen hβ
    rcases l with _ | ⟨a, rest⟩
    · exact leaf 0 β
    · simp at hlen
  | succ k ih =>
    intro l β hl hlen hβ
    rcases l with _ | ⟨a, rest⟩
    · exact leaf _ β
    · have har : a ∉ rest := (List.nodup_cons.1 hl).1
      have hr : rest.Nodup := (List.nodup_cons.1 hl).2
      simp only [cntL]
      rw [List.toFinset_cons, split_card a rest.toFinset (by simpa using har), ← List.sum_toFinset _ hr]
      apply sum_congr rfl
      intro b hb
      rw [List.mem_toFinset] at hb
      have hab : a ≠ b := fun e => har (e ▸ hb)
      rw [accOf_step a rest hl β hβ b hb, ih (rest.erase b) (β * swap a b) (hr.erase b)
        (by rw [List.length_erase_of_mem hb]; simp at hlen; omega)
        (fun d hd => by
          rw [hr.mem_erase_iff] at hd
          have hda : d ≠ a := fun e => har (e ▸ hd.2)
          rw [Perm.mul_apply, swap_apply_of_ne_of_ne hda hd.1, hβ d (List.mem_cons_of_mem _ hd.2)]),
        toFinset_erase_of_nodup _ hr]
      simp only [mul_assoc]

/-- the count of fixed point free involutions passing the test, as computed -/
lemma count_eq (s : ℕ) (m : ℕ) :
    (univ.filter fun α : Perm (Fin m) => α * α = 1 ∧ (∀ d, α d ≠ d) ∧ okc s m (code α) = true).card =
      cntL s m m (List.finRange m) 0 := by
  have h0 : accOf (List.finRange m) (1 : Perm (Fin m)) = 0 := by
    unfold accOf
    rw [codeF_congr _ (fun _ => 0) m (fun i hi => by simp [hi]), codeF_zero]
  rw [← h0, cntL_eq s m _ 1 (List.nodup_finRange m) (by simp; omega) (fun d _ => rfl)]
  congr 1
  ext α
  simp [Fsupp, and_assoc]

end OMA.P6468

namespace OMA.P6468

open Equiv

/-- a permutation of `Fin m` from its values and inverse values -/
def mkP {m : ℕ} (f h : Fin m → Fin m) (h1 : ∀ x, h (f x) = x) (h2 : ∀ x, f (h x) = x) : Perm (Fin m) :=
  ⟨f, h, h1, h2⟩

def r6 : Perm (Fin 6) := mkP ![1, 2, 3, 4, 5, 0] ![5, 0, 1, 2, 3, 4] (by decide) (by decide)
lemma r6_code : code r6 = 344865 := by decide +kernel

def r44 : Perm (Fin 8) := mkP ![1, 2, 3, 0, 5, 6, 7, 4] ![3, 0, 1, 2, 7, 4, 5, 6] (by decide) (by decide)
lemma r44_code : code r44 = 1197802273 := by decide +kernel

def r35 : Perm (Fin 8) := mkP ![1, 2, 0, 4, 5, 6, 7, 3] ![2, 0, 1, 7, 3, 4, 5, 6] (by decide) (by decide)
lemma r35_code : code r35 = 929382433 := by decide +kernel

def r334 : Perm (Fin 10) := mkP ![1, 2, 0, 4, 5, 3, 7, 8, 9, 6] ![2, 0, 1, 5, 3, 4, 9, 6, 7, 8] (by decide) (by decide)
lemma r334_code : code r334 = 453239980065 := by decide +kernel

def r3333 : Perm (Fin 12) := mkP ![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9] ![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10] (by decide) (by decide)
lemma r3333_code : code r3333 = 171139535290401 := by decide +kernel

/-- one branch of the top level of `cntL` -/
def ch (s m : ℕ) (rest : List (Fin m)) (a b : Fin m) : ℕ :=
  cntL s m (m - 1) (rest.erase b) (0 + (b : ℕ) * 16 ^ (a : ℕ) + (a : ℕ) * 16 ^ (b : ℕ))

set_option maxRecDepth 100000 in
lemma r6_ch1 : ch 344865 6 [1, 2, 3, 4, 5] 0 1 = 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r6_ch2 : ch 344865 6 [1, 2, 3, 4, 5] 0 2 = 0 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r6_ch3 : ch 344865 6 [1, 2, 3, 4, 5] 0 3 = 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r6_ch4 : ch 344865 6 [1, 2, 3, 4, 5] 0 4 = 0 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r6_ch5 : ch 344865 6 [1, 2, 3, 4, 5] 0 5 = 2 := by decide +kernel
lemma r6_cnt : cntL 344865 6 6 (List.finRange 6) 0 = 5 := by
  rw [show List.finRange 6 = (0 : Fin 6) :: [1, 2, 3, 4, 5] from by decide]
  show (List.map (ch 344865 6 [1, 2, 3, 4, 5] 0) [1, 2, 3, 4, 5]).sum = 5
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r6_ch1, r6_ch2, r6_ch3, r6_ch4, r6_ch5]
  rfl

set_option maxRecDepth 100000 in
lemma r44_ch1 : ch 1197802273 8 [1, 2, 3, 4, 5, 6, 7] 0 1 = 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r44_ch2 : ch 1197802273 8 [1, 2, 3, 4, 5, 6, 7] 0 2 = 0 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r44_ch3 : ch 1197802273 8 [1, 2, 3, 4, 5, 6, 7] 0 3 = 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r44_ch4 : ch 1197802273 8 [1, 2, 3, 4, 5, 6, 7] 0 4 = 5 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r44_ch5 : ch 1197802273 8 [1, 2, 3, 4, 5, 6, 7] 0 5 = 5 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r44_ch6 : ch 1197802273 8 [1, 2, 3, 4, 5, 6, 7] 0 6 = 5 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r44_ch7 : ch 1197802273 8 [1, 2, 3, 4, 5, 6, 7] 0 7 = 5 := by decide +kernel
lemma r44_cnt : cntL 1197802273 8 8 (List.finRange 8) 0 = 36 := by
  rw [show List.finRange 8 = (0 : Fin 8) :: [1, 2, 3, 4, 5, 6, 7] from by decide]
  show (List.map (ch 1197802273 8 [1, 2, 3, 4, 5, 6, 7] 0) [1, 2, 3, 4, 5, 6, 7]).sum = 36
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r44_ch1, r44_ch2, r44_ch3, r44_ch4, r44_ch5, r44_ch6, r44_ch7]
  rfl

set_option maxRecDepth 100000 in
lemma r35_ch1 : ch 929382433 8 [1, 2, 3, 4, 5, 6, 7] 0 1 = 0 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r35_ch2 : ch 929382433 8 [1, 2, 3, 4, 5, 6, 7] 0 2 = 0 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r35_ch3 : ch 929382433 8 [1, 2, 3, 4, 5, 6, 7] 0 3 = 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r35_ch4 : ch 929382433 8 [1, 2, 3, 4, 5, 6, 7] 0 4 = 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r35_ch5 : ch 929382433 8 [1, 2, 3, 4, 5, 6, 7] 0 5 = 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r35_ch6 : ch 929382433 8 [1, 2, 3, 4, 5, 6, 7] 0 6 = 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r35_ch7 : ch 929382433 8 [1, 2, 3, 4, 5, 6, 7] 0 7 = 3 := by decide +kernel
lemma r35_cnt : cntL 929382433 8 8 (List.finRange 8) 0 = 15 := by
  rw [show List.finRange 8 = (0 : Fin 8) :: [1, 2, 3, 4, 5, 6, 7] from by decide]
  show (List.map (ch 929382433 8 [1, 2, 3, 4, 5, 6, 7] 0) [1, 2, 3, 4, 5, 6, 7]).sum = 15
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r35_ch1, r35_ch2, r35_ch3, r35_ch4, r35_ch5, r35_ch6, r35_ch7]
  rfl

set_option maxRecDepth 100000 in
lemma r334_ch1 : ch 453239980065 10 [1, 2, 3, 4, 5, 6, 7, 8, 9] 0 1 = 0 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r334_ch2 : ch 453239980065 10 [1, 2, 3, 4, 5, 6, 7, 8, 9] 0 2 = 0 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r334_ch3 : ch 453239980065 10 [1, 2, 3, 4, 5, 6, 7, 8, 9] 0 3 = 20 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r334_ch4 : ch 453239980065 10 [1, 2, 3, 4, 5, 6, 7, 8, 9] 0 4 = 20 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r334_ch5 : ch 453239980065 10 [1, 2, 3, 4, 5, 6, 7, 8, 9] 0 5 = 20 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r334_ch6 : ch 453239980065 10 [1, 2, 3, 4, 5, 6, 7, 8, 9] 0 6 = 12 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r334_ch7 : ch 453239980065 10 [1, 2, 3, 4, 5, 6, 7, 8, 9] 0 7 = 12 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r334_ch8 : ch 453239980065 10 [1, 2, 3, 4, 5, 6, 7, 8, 9] 0 8 = 12 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r334_ch9 : ch 453239980065 10 [1, 2, 3, 4, 5, 6, 7, 8, 9] 0 9 = 12 := by decide +kernel
lemma r334_cnt : cntL 453239980065 10 10 (List.finRange 10) 0 = 108 := by
  rw [show List.finRange 10 = (0 : Fin 10) :: [1, 2, 3, 4, 5, 6, 7, 8, 9] from by decide]
  show (List.map (ch 453239980065 10 [1, 2, 3, 4, 5, 6, 7, 8, 9] 0) [1, 2, 3, 4, 5, 6, 7, 8, 9]).sum = 108
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r334_ch1, r334_ch2, r334_ch3, r334_ch4, r334_ch5, r334_ch6, r334_ch7, r334_ch8, r334_ch9]
  rfl

set_option maxRecDepth 100000 in
lemma r3333_ch1 : ch 171139535290401 12 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] 0 1 = 0 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r3333_ch2 : ch 171139535290401 12 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] 0 2 = 0 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r3333_ch3 : ch 171139535290401 12 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] 0 3 = 72 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r3333_ch4 : ch 171139535290401 12 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] 0 4 = 72 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r3333_ch5 : ch 171139535290401 12 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] 0 5 = 72 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r3333_ch6 : ch 171139535290401 12 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] 0 6 = 72 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r3333_ch7 : ch 171139535290401 12 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] 0 7 = 72 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r3333_ch8 : ch 171139535290401 12 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] 0 8 = 72 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r3333_ch9 : ch 171139535290401 12 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] 0 9 = 72 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r3333_ch10 : ch 171139535290401 12 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] 0 10 = 72 := by decide +kernel
set_option maxRecDepth 100000 in
lemma r3333_ch11 : ch 171139535290401 12 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] 0 11 = 72 := by decide +kernel
lemma r3333_cnt : cntL 171139535290401 12 12 (List.finRange 12) 0 = 648 := by
  rw [show List.finRange 12 = (0 : Fin 12) :: [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] from by decide]
  show (List.map (ch 171139535290401 12 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] 0) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).sum = 648
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r3333_ch1, r3333_ch2, r3333_ch3, r3333_ch4, r3333_ch5, r3333_ch6, r3333_ch7, r3333_ch8, r3333_ch9, r3333_ch10, r3333_ch11]
  rfl

end OMA.P6468

namespace OMA.P6468

open Equiv Finset Function

section general
variable {D : Type*} [Fintype D] [DecidableEq D]

lemma sameCycle_iff_nat (π : Perm D) (x y : D) : π.SameCycle x y ↔ ∃ n : ℕ, (π ^ n) x = y :=
  ⟨fun h => h.exists_nat_pow_eq, fun ⟨n, hn⟩ => ⟨n, by rw [zpow_natCast]; exact hn⟩⟩

/-- a permutation agreeing with `π` on a subtype has the same cycles there -/
lemma sameCycle_sub {S : D → Prop} (π : Perm D) (π' : Perm {d // S d}) (h : ∀ d, (π' d : D) = π d)
    (a b : {d // S d}) : π'.SameCycle a b ↔ π.SameCycle a b := by
  have hS : ∀ d, S d ↔ S (π d) := by
    intro d
    constructor
    · intro hd; rw [← h ⟨d, hd⟩]; exact (π' ⟨d, hd⟩).2
    · intro hd
      have e : π' (π'⁻¹ ⟨π d, hd⟩) = ⟨π d, hd⟩ := by simp
      have e2 : π (π'⁻¹ ⟨π d, hd⟩ : D) = π d := by rw [← h, e]
      rw [← π.injective e2]; exact (π'⁻¹ ⟨π d, hd⟩).2
  have : π' = π.subtypePerm (fun d => (hS d).symm) := by ext d; simp [h]
  subst this
  exact Perm.sameCycle_subtypePerm

/-- removing points fixed by `π` -/
lemma nc_restrict {S : D → Prop} [DecidablePred S] (π : Perm D) (π' : Perm {d // S d})
    (h : ∀ d, (π' d : D) = π d) (hfix : ∀ d, ¬ S d → π d = d) :
    nc π = nc π' + Fintype.card {d // ¬ S d} := by
  let F : Quotient (Perm.SameCycle.setoid π') ⊕ {d // ¬ S d} → Quotient (Perm.SameCycle.setoid π) :=
    fun z => match z with
      | Sum.inl c => Quotient.lift (fun d : {d // S d} => Quotient.mk (Perm.SameCycle.setoid π) d.1)
          (fun a b hab => Quotient.sound ((sameCycle_sub π π' h a b).1 hab)) c
      | Sum.inr d => Quotient.mk _ d.1
  have hF : Function.Bijective F := by
    constructor
    · rintro (c1 | d1) (c2 | d2) e
      · induction c1 using Quotient.inductionOn
        induction c2 using Quotient.inductionOn
        exact congrArg Sum.inl (Quotient.sound ((sameCycle_sub π π' h _ _).2 (Quotient.exact e)))
      · induction c1 using Quotient.inductionOn with
        | h a =>
          have h' : π.SameCycle a d2 := Quotient.exact e
          exact absurd ((h'.eq_of_right (hfix _ d2.2)) ▸ a.2) d2.2
      · induction c2 using Quotient.inductionOn with
        | h a =>
          have h' : π.SameCycle d1 a := Quotient.exact e
          exact absurd ((h'.symm.eq_of_right (hfix _ d1.2)) ▸ a.2) d1.2
      · have h' : π.SameCycle d1 d2 := Quotient.exact e
        exact congrArg Sum.inr (Subtype.ext (h'.eq_of_right (hfix _ d2.2)))
    · intro c
      induction c using Quotient.inductionOn with
      | h d =>
        by_cases hd : S d
        · exact ⟨Sum.inl (Quotient.mk _ ⟨d, hd⟩), rfl⟩
        · exact ⟨Sum.inr ⟨d, hd⟩, rfl⟩
  unfold nc
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_sum, Nat.card_eq_fintype_card (α := {d // ¬ S d})]

/-- skipping a point that is not fixed -/
lemma sameCycle_skip (φ : Perm D) (v : D) (φv : Perm {d // d ≠ v})
    (h : ∀ d, (φv d : D) = if φ d = v then φ v else φ d) (a b : {d // d ≠ v}) :
    φv.SameCycle a b ↔ φ.SameCycle a b := by
  constructor
  · intro hab
    obtain ⟨n, rfl⟩ := (sameCycle_iff_nat φv a b).1 hab
    clear hab
    induction n with
    | zero => exact Perm.SameCycle.refl _ _
    | succ n ih =>
      refine ih.trans ?_
      rw [pow_succ', Perm.mul_apply, h]
      split_ifs with hv
      · have e : φ v = (φ ^ 2) ((φv ^ n) a) := by rw [pow_two, Perm.mul_apply, hv]
        rw [e]; exact ⟨2, by simp⟩
      · exact ⟨1, by simp⟩
  · intro hab
    obtain ⟨n, hn⟩ := (sameCycle_iff_nat φ a b).1 hab
    have key : ∀ n : ℕ, ∀ hn : (φ ^ n) a ≠ v, φv.SameCycle a ⟨(φ ^ n) a, hn⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hnv
        rcases n with _ | n
        · exact Perm.SameCycle.refl _ _
        · by_cases hc : (φ ^ n) a = v
          · rcases n with _ | n
            · exact absurd hc (by simpa using a.2)
            · have hc' : (φ ^ n) a ≠ v := by
                intro e
                have : (φ ^ (n + 1)) a = φ v := by rw [pow_succ', Perm.mul_apply, e]
                rw [this] at hc
                have hv2 : φ v ≠ v := by
                  intro e2; rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, e, e2, e2] at hnv
                  exact hnv rfl
                exact hv2 hc
              refine (ih n (by omega) hc').trans ⟨1, ?_⟩
              apply Subtype.ext
              have e1 : φ ((φ ^ n) a) = v := by rw [← Perm.mul_apply, ← pow_succ']; exact hc
              show (φv ⟨(φ ^ n) a, hc'⟩ : D) = (φ ^ (n + 1 + 1)) a
              rw [h, if_pos e1, pow_succ' φ (n + 1), Perm.mul_apply, hc]
          · refine (ih n (by omega) hc).trans ⟨1, ?_⟩
            apply Subtype.ext
            show (φv ⟨(φ ^ n) a, hc⟩ : D) = (φ ^ (n + 1)) a
            rw [h, if_neg (by rw [← Perm.mul_apply, ← pow_succ']; exact hnv), ← Perm.mul_apply, ← pow_succ']
    have e : (⟨(φ ^ n) a, hn ▸ b.2⟩ : {d // d ≠ v}) = b := Subtype.ext hn
    rw [← e]; exact key n _

lemma nc_skip (φ : Perm D) (v : D) (hv : φ v ≠ v) (φv : Perm {d // d ≠ v})
    (h : ∀ d, (φv d : D) = if φ d = v then φ v else φ d) : nc φ = nc φv := by
  let F : Quotient (Perm.SameCycle.setoid φv) → Quotient (Perm.SameCycle.setoid φ) :=
    Quotient.lift (fun d : {d // d ≠ v} => Quotient.mk (Perm.SameCycle.setoid φ) d.1)
      (fun a b hab => Quotient.sound ((sameCycle_skip φ v φv h a b).1 hab))
  have hF : Function.Bijective F := by
    constructor
    · intro c1 c2 e
      induction c1 using Quotient.inductionOn
      induction c2 using Quotient.inductionOn
      exact Quotient.sound ((sameCycle_skip φ v φv h _ _).2 (Quotient.exact e))
    · intro c
      induction c using Quotient.inductionOn with
      | h d =>
        by_cases hd : d = v
        · refine ⟨Quotient.mk _ ⟨φ v, hv⟩, Quotient.sound ?_⟩
          rw [hd]; exact ⟨-1, by simp⟩
        · exact ⟨Quotient.mk _ ⟨d, hd⟩, rfl⟩
  unfold nc
  exact (Nat.card_congr (Equiv.ofBijective F hF)).symm

/-- multiplying by a transposition with a fixed point merges it into another cycle -/
lemma merge (ψ : Perm D) (u v : D) (huv : u ≠ v) (hv : ψ v = v) :
    nc (ψ * swap u v) + 1 = nc ψ ∧
      (∀ a b, a ≠ v → b ≠ v → ((ψ * swap u v).SameCycle a b ↔ ψ.SameCycle a b)) ∧
      (ψ * swap u v).SameCycle v u := by
  set φ := ψ * swap u v
  have hφu : φ u = v := by simp [φ, hv]
  have hφv : φ v = ψ u := by simp [φ]
  have hψu : ψ u ≠ v := fun e => huv (ψ.injective (e.trans hv.symm))
  have hS : ∀ d, d ≠ v ↔ ψ d ≠ v := fun d => ⟨fun h e => h (ψ.injective (e.trans hv.symm)),
    fun h e => h (e ▸ hv)⟩
  let ψ' : Perm {d // d ≠ v} := ψ.subtypePerm (fun d => (hS d).symm)
  have hskip : ∀ d : {d // d ≠ v}, (ψ' d : D) = if φ d = v then φ v else φ d := by
    intro d
    simp only [ψ', Perm.subtypePerm_apply]
    by_cases hd : (d : D) = u
    · rw [hd, if_pos hφu, hφv]
    · have : φ d = ψ d := by simp [φ, swap_apply_of_ne_of_ne hd d.2]
      rw [this, if_neg ((hS _).1 d.2)]
  refine ⟨?_, ?_, ?_⟩
  · rw [nc_skip φ v (by rw [hφv]; exact hψu) ψ' hskip,
      nc_restrict ψ ψ' (fun d => rfl) (fun d hd => by simp at hd; rw [hd, hv])]
    have : Fintype.card {d // ¬ d ≠ v} = 1 := by
      rw [Fintype.card_eq_one_iff]; exact ⟨⟨v, by simp⟩, fun ⟨d, hd⟩ => by simp at hd; simp [hd]⟩
    rw [this]
  · intro a b ha hb
    rw [← sameCycle_skip φ v ψ' hskip ⟨a, ha⟩ ⟨b, hb⟩, sameCycle_sub ψ ψ' (fun d => rfl)]
  · exact ⟨-1, by rw [zpow_neg, zpow_one, Perm.inv_eq_iff_eq, hφu]⟩

end general

end OMA.P6468

namespace OMA.P6468

open Equiv Finset Function

section relabel
variable {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] (f : D ≃ E)

lemma pc_apply (π : Perm D) (x : E) : f.permCongr π x = f (π (f.symm x)) := rfl

lemma pc_pow (π : Perm D) (n : ℕ) (a : D) : (f.permCongr π ^ n) (f a) = f ((π ^ n) a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, ih, pc_apply, Equiv.symm_apply_apply, pow_succ',
      Perm.mul_apply]

lemma pc_sameCycle (π : Perm D) (a b : D) :
    (f.permCongr π).SameCycle (f a) (f b) ↔ π.SameCycle a b := by
  rw [sameCycle_iff_nat, sameCycle_iff_nat]
  simp only [pc_pow, f.apply_eq_iff_eq]

lemma pc_nc (π : Perm D) : nc (f.permCongr π) = nc π := by
  unfold nc
  exact (Nat.card_congr (Quotient.congr f (fun a b => (pc_sameCycle f π a b).symm))).symm

lemma pc_mul (π ρ : Perm D) : f.permCongr (π * ρ) = f.permCongr π * f.permCongr ρ := by
  ext x; simp [pc_apply]

lemma pc_R (σ α : Perm D) (a b : D) : R (f.permCongr σ) (f.permCongr α) (f a) (f b) ↔ R σ α a b := by
  constructor
  · intro h
    have key : ∀ x y, R (f.permCongr σ) (f.permCongr α) x y → R σ α (f.symm x) (f.symm y) := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih =>
        refine ih.tail ?_
        rcases hst with h | h
        · subst h; exact Or.inl (by simp [pc_apply])
        · subst h; exact Or.inr (by simp [pc_apply])
    simpa using key _ _ h
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      refine ih.tail ?_
      rcases hst with h | h
      · subst h; exact Or.inl (by simp [pc_apply])
      · subst h; exact Or.inr (by simp [pc_apply])

end relabel

section maps
variable {D : Type*} [Fintype D] [DecidableEq D]

/-- darts at vertices of degree two -/
def Pset (σ : Perm D) : Finset D := univ.filter fun d => σ d ≠ d ∧ σ (σ d) = d

/-- a rooted-free labelled map with `e` edges, `e - 2` vertices, four faces, no isthmus and
`k` darts at vertices of degree two -/
def Good (e k : ℕ) (σ α : Perm D) : Prop :=
  α * α = 1 ∧ (∀ d, α d ≠ d) ∧ (∀ d d', R σ α d d') ∧ nc σ + 2 = e ∧ nc (σ * α) = 4 ∧
    ¬ (∃ d, (σ * α).SameCycle d (α d)) ∧ (Pset σ).card = k

open Classical in
noncomputable def NN (D : Type*) [Fintype D] [DecidableEq D] (e k : ℕ) : ℕ :=
  (univ.filter fun p : Perm D × Perm D => Good e k p.1 p.2).card

lemma inv_iff (α : Perm D) : α * α = 1 ↔ ∀ d, α (α d) = d := by
  rw [Perm.ext_iff]; simp

lemma closed_all (σ α : Perm D) (hc : ∀ d d', R σ α d d') (S : Set D)
    (hS : ∀ d ∈ S, σ d ∈ S ∧ α d ∈ S) (a : D) (ha : a ∈ S) (d : D) : d ∈ S := by
  have := hc a d
  induction this with
  | refl => exact ha
  | tail _ h ih =>
    rcases h with h | h
    · subst h; exact (hS _ ih).1
    · subst h; exact (hS _ ih).2

end maps

section relabel2
variable {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] (f : D ≃ E)

lemma pc_Pset (σ : Perm D) : (Pset (f.permCongr σ)).card = (Pset σ).card := by
  have : Pset (f.permCongr σ) = (Pset σ).map f.toEmbedding := by
    ext x
    obtain ⟨y, rfl⟩ := f.surjective x
    simp [Pset, pc_apply]
  rw [this, card_map]

lemma pc_Good (e k : ℕ) (σ α : Perm D) :
    Good e k (f.permCongr σ) (f.permCongr α) ↔ Good e k σ α := by
  unfold Good
  rw [inv_iff, inv_iff, ← pc_mul, pc_nc, pc_nc, pc_Pset]
  have h1 : (∀ d, f.permCongr α (f.permCongr α d) = d) ↔ ∀ d, α (α d) = d := by
    constructor
    · intro h d; have := h (f d); simpa [pc_apply] using this
    · intro h d; simp [pc_apply, h]
  have h2 : (∀ d, f.permCongr α d ≠ d) ↔ ∀ d, α d ≠ d := by
    constructor
    · intro h d; have := h (f d); simpa [pc_apply] using this
    · intro h d e; apply h (f.symm d); simpa [pc_apply, ← f.eq_symm_apply] using e
  have h3 : (∀ d d', R (f.permCongr σ) (f.permCongr α) d d') ↔ ∀ d d', R σ α d d' := by
    constructor
    · intro h d d'; exact (pc_R f σ α d d').1 (h _ _)
    · intro h d d'
      obtain ⟨a, rfl⟩ := f.surjective d
      obtain ⟨b, rfl⟩ := f.surjective d'
      exact (pc_R f σ α a b).2 (h _ _)
  have h4 : (∃ d, (f.permCongr (σ * α)).SameCycle d (f.permCongr α d)) ↔
      ∃ d, (σ * α).SameCycle d (α d) := by
    constructor
    · rintro ⟨d, hd⟩
      obtain ⟨a, rfl⟩ := f.surjective d
      refine ⟨a, (pc_sameCycle f _ a (α a)).1 ?_⟩
      simpa [pc_apply] using hd
    · rintro ⟨a, ha⟩
      refine ⟨f a, ?_⟩
      have := (pc_sameCycle f _ a (α a)).2 ha
      simpa [pc_apply] using this
  rw [h1, h2, h3, h4]

lemma NN_congr (g : D ≃ E) (e k : ℕ) : NN D e k = NN E e k := by
  classical
  unfold NN
  refine card_nbij' (fun p => (g.permCongr p.1, g.permCongr p.2))
    (fun p => (g.symm.permCongr p.1, g.symm.permCongr p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hp ⊢
    exact (pc_Good g e k _ _).2 hp
  · intro p hp
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hp ⊢
    exact (pc_Good g.symm e k _ _).2 hp
  · intro p _; ext x <;> simp [pc_apply]
  · intro p _; ext x <;> simp [pc_apply]

end relabel2

end OMA.P6468

namespace OMA.P6468

open Equiv Finset Function

section corr
variable {D : Type*} [Fintype D] [DecidableEq D] {p q x y : D}

/-- extending by two fixed points adds two cycles -/
lemma nc_two (ψ : Perm D) (ψ' : Perm {d // d ≠ p ∧ d ≠ q}) (hpq : p ≠ q) (hp : ψ p = p) (hq : ψ q = q)
    (h : ∀ d, (ψ' d : D) = ψ d) : nc ψ = nc ψ' + 2 := by
  rw [nc_restrict ψ ψ' h (fun d hd => by
    by_cases h1 : d = p
    · rw [h1, hp]
    · have : d = q := by by_contra h2; exact hd ⟨h1, h2⟩
      rw [this, hq])]
  congr 1
  rw [Fintype.card_subtype]
  have : (univ.filter fun d : D => ¬ (d ≠ p ∧ d ≠ q)) = {p, q} := by
    ext d; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; tauto
  rw [this, card_insert_of_notMem (by simpa using hpq), card_singleton]

variable (σ α : Perm D) (σ' α' : Perm {d // d ≠ p ∧ d ≠ q})
  (hpq : p ≠ q) (hσp : σ p = q) (hσq : σ q = p) (hαp : α p = x) (hαx : α x = p) (hαq : α q = y)
  (hαy : α y = q) (hxp : x ≠ p) (hxq : x ≠ q) (hyp : y ≠ p) (hyq : y ≠ q) (hxy : x ≠ y)
  (hσ' : ∀ d, (σ' d : D) = σ d)
  (hα' : ∀ d, (α' d : D) = if (d : D) = x then y else if (d : D) = y then x else α d)

include hpq hσp hσq hσ' in
lemma corr_nc_σ : nc σ = nc σ' + 1 := by
  have h1 : nc (σ * swap p q) = nc σ' + 2 :=
    nc_two (σ * swap p q) σ' hpq (by simp [hσq]) (by simp [hσp]) (fun d => by
      rw [hσ', Perm.mul_apply, swap_apply_of_ne_of_ne d.2.1 d.2.2])
  have h2 := (merge (σ * swap p q) p q hpq (by simp [hσp])).1
  rw [mul_assoc, swap_mul_self, mul_one] at h2
  omega

include hpq hσp hσq hσ' in
lemma corr_Pset : (Pset σ).card = (Pset σ').card + 2 := by
  have hmem : ∀ d : {d // d ≠ p ∧ d ≠ q}, σ' d ≠ d ∧ σ' (σ' d) = d ↔ σ d ≠ d ∧ σ (σ d) = d := by
    intro d
    have e1 : σ' d = d ↔ σ d = d := by rw [Subtype.ext_iff, hσ']
    have e2 : σ' (σ' d) = d ↔ σ (σ d) = d := by rw [Subtype.ext_iff, hσ', hσ']
    rw [ne_eq, ne_eq, e1, e2]
  have : Pset σ = insert p (insert q ((Pset σ').map (Embedding.subtype _))) := by
    ext d
    simp only [Pset, mem_filter, mem_univ, true_and, mem_insert, mem_map, Embedding.coe_subtype]
    constructor
    · intro hd
      by_cases h1 : d = p
      · exact Or.inl h1
      by_cases h2 : d = q
      · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr ⟨⟨d, h1, h2⟩, (hmem _).2 hd, rfl⟩)
    · rintro (h | h | ⟨d', hd', rfl⟩)
      · subst h; rw [hσp, hσq]; exact ⟨hpq.symm, rfl⟩
      · subst h; rw [hσq, hσp]; exact ⟨hpq, rfl⟩
      · exact (hmem _).1 hd'
  rw [this, card_insert_of_notMem, card_insert_of_notMem, card_map]
  · simp
  · simp only [mem_insert, mem_map, Embedding.coe_subtype, not_or]
    exact ⟨hpq, fun ⟨d, _, hd⟩ => d.2.1 hd⟩

include hpq hσp hσq hαp hαx hαq hαy hxp hxq hyp hyq hxy hσ' hα' in
lemma corr_ψ (d : {d // d ≠ p ∧ d ≠ q}) :
    ((σ' * α') d : D) = (σ * α * swap y p * swap x q) d := by
  simp only [Perm.mul_apply, hσ', hα']
  by_cases h1 : (d : D) = x
  · rw [if_pos h1, h1, swap_apply_left, swap_apply_of_ne_of_ne hyq.symm hpq.symm, hαq]
  · by_cases h2 : (d : D) = y
    · rw [if_neg h1, if_pos h2, h2, swap_apply_of_ne_of_ne hxy.symm hyq, swap_apply_left, hαp]
    · rw [if_neg h1, if_neg h2, swap_apply_of_ne_of_ne h1 d.2.2, swap_apply_of_ne_of_ne h2 d.2.1]

include hpq hσp hσq hαp hαx hαq hαy hxp hxq hyp hyq hxy hσ' hα' in
lemma corr_φ : nc (σ * α) = nc (σ' * α') ∧
    ∀ a b : {d // d ≠ p ∧ d ≠ q}, (σ' * α').SameCycle a b ↔ (σ * α).SameCycle a b := by
  set ψ := σ * α * swap y p * swap x q with hψ
  have hψp : ψ p = p := by
    simp only [hψ, Perm.mul_apply, swap_apply_of_ne_of_ne hxp.symm hpq, swap_apply_right, hαy, hσq]
  have hψq : ψ q = q := by
    simp only [hψ, Perm.mul_apply, swap_apply_right, swap_apply_of_ne_of_ne hxy hxp, hαx, hσp]
  have h0 := nc_two ψ (σ' * α') hpq hψp hψq
    (corr_ψ σ α σ' α' hpq hσp hσq hαp hαx hαq hαy hxp hxq hyp hyq hxy hσ' hα')
  have m1 := merge ψ x q hxq hψq
  have hψ1p : (ψ * swap x q) p = p := by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hxp.symm hpq, hψp]
  have m2 := merge (ψ * swap x q) y p hyp hψ1p
  have e : ψ * swap x q * swap y p = σ * α := by
    simp only [hψ, mul_assoc, swap_mul_self, mul_one]
  rw [e] at m2
  refine ⟨by omega, fun a b => ?_⟩
  rw [sameCycle_sub ψ (σ' * α')
    (corr_ψ σ α σ' α' hpq hσp hσq hαp hαx hαq hαy hxp hxq hyp hyq hxy hσ' hα') a b,
    m2.2.1 a b a.2.1 b.2.1, m1.2.1 a b a.2.2 b.2.2]

include hpq hσp hσq hαp hαx hαq hαy hxp hxq hyp hyq hxy hσ' hα' in
lemma corr_isth : (∃ d, (σ * α).SameCycle d (α d)) ↔ ∃ d, (σ' * α').SameCycle d (α' d) := by
  have sc := (corr_φ σ α σ' α' hpq hσp hσq hαp hαx hαq hαy hxp hxq hyp hyq hxy hσ' hα').2
  have hy : (σ * α).SameCycle y p := ⟨1, by simp [hαy, hσq]⟩
  have hx : (σ * α).SameCycle x q := ⟨1, by simp [hαx, hσp]⟩
  set x' : {d // d ≠ p ∧ d ≠ q} := ⟨x, hxp, hxq⟩
  set y' : {d // d ≠ p ∧ d ≠ q} := ⟨y, hyp, hyq⟩
  have hx' : α' x' = y' := Subtype.ext (by rw [hα']; simp [x', y'])
  have hy' : α' y' = x' := Subtype.ext (by rw [hα']; simp [x', y', hxy.symm])
  constructor
  · rintro ⟨d, hd⟩
    by_cases h1 : d = p
    · subst h1; rw [hαp] at hd
      exact ⟨x', by rw [hx', sc]; exact (hy.trans hd).symm⟩
    by_cases h2 : d = q
    · subst h2; rw [hαq] at hd
      exact ⟨x', by rw [hx', sc]; exact hx.trans hd⟩
    by_cases h3 : d = x
    · subst h3; rw [hαx] at hd
      exact ⟨x', by rw [hx', sc]; exact hd.trans hy.symm⟩
    by_cases h4 : d = y
    · subst h4; rw [hαy] at hd
      exact ⟨x', by rw [hx', sc]; exact (hd.trans hx.symm).symm⟩
    refine ⟨⟨d, h1, h2⟩, ?_⟩
    rw [sc]
    have : (α' ⟨d, h1, h2⟩ : D) = α d := by rw [hα']; simp [h3, h4]
    rw [this]; exact hd
  · rintro ⟨d, hd⟩
    rw [sc] at hd
    by_cases h3 : (d : D) = x
    · have : d = x' := Subtype.ext h3
      subst this; rw [hx'] at hd
      exact ⟨x, by rw [hαx]; exact hd.trans hy⟩
    by_cases h4 : (d : D) = y
    · have : d = y' := Subtype.ext h4
      subst this; rw [hy'] at hd
      exact ⟨y, by rw [hαy]; exact hd.trans hx⟩
    refine ⟨d, ?_⟩
    have : (α' d : D) = α d := by rw [hα']; simp [h3, h4]
    rw [← this]; exact hd

include hpq hσp hσq hαp hαx hαq hαy hxp hxq hyp hyq hxy hσ' hα' in
lemma corr_conn : (∀ d d', R σ α d d') ↔ ∀ a b : {d // d ≠ p ∧ d ≠ q}, R σ' α' a b := by
  set x' : {d // d ≠ p ∧ d ≠ q} := ⟨x, hxp, hxq⟩
  set y' : {d // d ≠ p ∧ d ≠ q} := ⟨y, hyp, hyq⟩
  have hx' : α' x' = y' := Subtype.ext (by rw [hα']; simp [x', y'])
  have hy' : α' y' = x' := Subtype.ext (by rw [hα']; simp [x', y', hxy.symm])
  constructor
  · intro hc
    let proj : D → {d // d ≠ p ∧ d ≠ q} := fun b =>
      if h : b ≠ p ∧ b ≠ q then ⟨b, h⟩ else if b = p then x' else y'
    have pr_of : ∀ b (h : b ≠ p ∧ b ≠ q), proj b = ⟨b, h⟩ := fun b h => by simp [proj, h]
    have pr_p : proj p = x' := by simp [proj]
    have pr_q : proj q = y' := by simp [proj, hpq.symm]
    have pr_x : proj x = x' := pr_of x ⟨hxp, hxq⟩
    have pr_y : proj y = y' := pr_of y ⟨hyp, hyq⟩
    have step : ∀ b c, (c = σ b ∨ c = α b) → R σ' α' (proj b) (proj c) := by
      intro b c hbc
      by_cases h1 : b = p
      · subst h1
        rcases hbc with h | h <;> subst h
        · rw [hσp, pr_p, pr_q]; exact Relation.ReflTransGen.single (Or.inr hx'.symm)
        · rw [hαp, pr_p, pr_x]; exact Relation.ReflTransGen.refl
      by_cases h2 : b = q
      · subst h2
        rcases hbc with h | h <;> subst h
        · rw [hσq, pr_p, pr_q]; exact Relation.ReflTransGen.single (Or.inr hy'.symm)
        · rw [hαq, pr_q, pr_y]; exact Relation.ReflTransGen.refl
      rw [pr_of b ⟨h1, h2⟩]
      rcases hbc with h | h <;> subst h
      · have hs : σ b ≠ p ∧ σ b ≠ q := ⟨fun e => h2 (σ.injective (e.trans hσq.symm)),
          fun e => h1 (σ.injective (e.trans hσp.symm))⟩
        rw [pr_of _ hs]
        exact Relation.ReflTransGen.single (Or.inl (Subtype.ext (by rw [hσ'])))
      · by_cases h3 : b = x
        · have : proj (α b) = ⟨b, h1, h2⟩ := by
            have e1 : α b = p := h3 ▸ hαx
            rw [e1, pr_p]; exact Subtype.ext (by simp [x', h3])
          rw [this]; exact Relation.ReflTransGen.refl
        by_cases h4 : b = y
        · have : proj (α b) = ⟨b, h1, h2⟩ := by
            have e1 : α b = q := h4 ▸ hαy
            rw [e1, pr_q]; exact Subtype.ext (by simp [y', h4])
          rw [this]; exact Relation.ReflTransGen.refl
        have hs : α b ≠ p ∧ α b ≠ q := ⟨fun e => h3 (α.injective (e.trans hαx.symm)),
          fun e => h4 (α.injective (e.trans hαy.symm))⟩
        rw [pr_of _ hs]
        exact Relation.ReflTransGen.single (Or.inr (Subtype.ext (by rw [hα']; simp [h3, h4])))
    have key : ∀ b c, R σ α b c → R σ' α' (proj b) (proj c) := by
      intro b c h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ h ih => exact ih.trans (step _ _ h)
    intro a b
    have := key a b (hc a b)
    rwa [pr_of a a.2, pr_of b b.2] at this
  · intro hc
    have s1 : R σ α x p := Relation.ReflTransGen.single (Or.inr hαx.symm)
    have s2 : R σ α x q := s1.tail (Or.inl hσp.symm)
    have hxy' : R σ α x y := s2.tail (Or.inr hαq.symm)
    have t1 : R σ α y q := Relation.ReflTransGen.single (Or.inr hαy.symm)
    have t2 : R σ α y p := t1.tail (Or.inl hσq.symm)
    have hyx' : R σ α y x := t2.tail (Or.inr hαp.symm)
    have key : ∀ a b, R σ' α' a b → R σ α a b := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ h ih =>
        refine ih.trans ?_
        rcases h with h | h <;> subst h
        · exact Relation.ReflTransGen.single (Or.inl (hσ' b))
        · by_cases h3 : (b : D) = x
          · have : b = x' := Subtype.ext h3
            subst this; rw [hx']; exact hxy'
          by_cases h4 : (b : D) = y
          · have : b = y' := Subtype.ext h4
            subst this; rw [hy']
            exact hyx'
          exact Relation.ReflTransGen.single (Or.inr (by rw [hα']; simp [h3, h4]))
    have fromx : ∀ d, R σ α x d := by
      intro d
      by_cases h1 : d = p
      · subst h1; exact Relation.ReflTransGen.single (Or.inr hαx.symm)
      by_cases h2 : d = q
      · subst h2; exact hxy'.tail (Or.inr hαy.symm)
      exact key x' ⟨d, h1, h2⟩ (hc _ _)
    intro d d'
    exact (R_symm σ α (fromx d)).trans (fromx d')

include hpq hσp hσq hαp hαx hαq hαy hxp hxq hyp hyq hxy hσ' hα' in
lemma corr_inv : α * α = 1 ↔ α' * α' = 1 := by
  rw [inv_iff, inv_iff]
  set x' : {d // d ≠ p ∧ d ≠ q} := ⟨x, hxp, hxq⟩
  set y' : {d // d ≠ p ∧ d ≠ q} := ⟨y, hyp, hyq⟩
  have hx' : α' x' = y' := Subtype.ext (by rw [hα']; simp [x', y'])
  have hy' : α' y' = x' := Subtype.ext (by rw [hα']; simp [x', y', hxy.symm])
  constructor
  · intro h d
    by_cases h3 : (d : D) = x
    · have : d = x' := Subtype.ext h3
      subst this; rw [hx', hy']
    by_cases h4 : (d : D) = y
    · have : d = y' := Subtype.ext h4
      subst this; rw [hy', hx']
    have e1 : (α' d : D) = α d := by rw [hα']; simp [h3, h4]
    have n3 : (α' d : D) ≠ x := fun e => (d.2.1) (by rw [← h d, ← e1, e, hαx])
    have n4 : (α' d : D) ≠ y := fun e => (d.2.2) (by rw [← h d, ← e1, e, hαy])
    apply Subtype.ext
    rw [hα', if_neg n3, if_neg n4, e1, h]
  · intro h d
    by_cases h1 : d = p
    · subst h1; rw [hαp, hαx]
    by_cases h2 : d = q
    · subst h2; rw [hαq, hαy]
    by_cases h3 : d = x
    · subst h3; rw [hαx, hαp]
    by_cases h4 : d = y
    · subst h4; rw [hαy, hαq]
    set d' : {d // d ≠ p ∧ d ≠ q} := ⟨d, h1, h2⟩
    have e1 : (α' d' : D) = α d := by rw [hα']; simp [d', h3, h4]
    have n3 : (α' d' : D) ≠ x := fun e => h4 (by
      have := congrArg Subtype.val (h d'); rw [hα', if_pos e] at this; exact this.symm)
    have n4 : (α' d' : D) ≠ y := fun e => h3 (by
      have := congrArg Subtype.val (h d'); rw [hα', if_neg (by rw [e]; exact hxy.symm), if_pos e] at this
      exact this.symm)
    have := congrArg Subtype.val (h d')
    rw [hα', if_neg n3, if_neg n4, e1] at this
    exact this

include hpq hσp hσq hαp hαx hαq hαy hxp hxq hyp hyq hxy hσ' hα' in
lemma corr_fpf : (∀ d, α d ≠ d) ↔ ∀ d, α' d ≠ d := by
  constructor
  · intro h d e
    have := congrArg Subtype.val e
    rw [hα'] at this
    split_ifs at this with h3 h4
    · exact hxy (h3 ▸ this).symm
    · exact hxy (h4 ▸ this)
    · exact h d this
  · intro h d e
    by_cases h1 : d = p
    · subst h1; exact hxp (hαp ▸ e)
    by_cases h2 : d = q
    · subst h2; exact hyq (hαq ▸ e)
    by_cases h3 : d = x
    · subst h3; exact hxp (hαx ▸ e).symm
    by_cases h4 : d = y
    · subst h4; exact hyq (hαy ▸ e).symm
    apply h ⟨d, h1, h2⟩
    apply Subtype.ext
    rw [hα']; simp [h3, h4, e]

include hpq hσp hσq hαp hαx hαq hαy hxp hxq hyp hyq hxy hσ' hα' in
theorem corr (e k : ℕ) : Good (e + 1) (k + 2) σ α ↔ Good e k σ' α' := by
  have a1 := corr_nc_σ σ σ' hpq hσp hσq hσ'
  have a2 := corr_Pset σ σ' hpq hσp hσq hσ'
  have a3 := (corr_φ σ α σ' α' hpq hσp hσq hαp hαx hαq hαy hxp hxq hyp hyq hxy hσ' hα').1
  unfold Good
  rw [corr_isth σ α σ' α' hpq hσp hσq hαp hαx hαq hαy hxp hxq hyp hyq hxy hσ' hα',
    corr_conn σ α σ' α' hpq hσp hσq hαp hαx hαq hαy hxp hxq hyp hyq hxy hσ' hα',
    corr_inv σ α σ' α' hpq hσp hσq hαp hαx hαq hαy hxp hxq hyp hyq hxy hσ' hα',
    corr_fpf σ α σ' α' hpq hσp hσq hαp hαx hαq hαy hxp hxq hyp hyq hxy hσ' hα', a3, a1, a2]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩; exact ⟨h1, h2, h3, by omega, h5, h6, by omega⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩; exact ⟨h1, h2, h3, by omega, h5, h6, by omega⟩

end corr

end OMA.P6468

namespace OMA.P6468

open Equiv Finset Function

section bij
variable {D : Type} [Fintype D] [DecidableEq D] {p q : D}

lemma pres (π : Perm D) (h1 : π p = q) (h2 : π q = p) :
    ∀ d, (π d ≠ p ∧ π d ≠ q) ↔ (d ≠ p ∧ d ≠ q) := by
  intro d
  constructor
  · rintro ⟨a, b⟩; exact ⟨fun e => b (e ▸ h1), fun e => a (e ▸ h2)⟩
  · rintro ⟨a, b⟩
    exact ⟨fun e => b (π.injective (e.trans h2.symm)), fun e => a (π.injective (e.trans h1.symm))⟩

/-- the edges at the darts `p` and `q` -/
structure Pins (α : Perm D) (p q : D) : Prop where
  xp : α p ≠ p
  xq : α p ≠ q
  yp : α q ≠ p
  yq : α q ≠ q
  xy : α p ≠ α q
  ax : α (α p) = p
  ay : α (α q) = q

/-- the facts about the edges at a degree-two vertex `{p, q}` -/
lemma pins (hpq : p ≠ q) {e k : ℕ} (hD : Fintype.card D = 2 * (e + 1)) (σ α : Perm D)
    (hG : Good (e + 1) (k + 2) σ α) (h1 : σ p = q) (h2 : σ q = p) :
    Pins α p q := by
  obtain ⟨hinv, hfpf, hc, hnc, -, -, -⟩ := hG
  rw [inv_iff] at hinv
  have small : ¬ (α p = q) := by
    intro hpq'
    have hqp : α q = p := by rw [← hpq', hinv]
    have := closed_all σ α hc {p, q} (by
      intro d hd
      rcases hd with rfl | rfl
      · exact ⟨by simp [h1], by simp [hpq']⟩
      · exact ⟨by simp [h2], by simp [hqp]⟩) p (by simp)
    have hle : Fintype.card D ≤ 2 := by
      calc Fintype.card D = (univ : Finset D).card := rfl
        _ ≤ ({p, q} : Finset D).card := card_le_card (fun d _ => by simpa using this d)
        _ ≤ 2 := card_le_two
    omega
  exact ⟨hfpf p, small, fun e => small (by rw [← e, hinv]), hfpf q,
    fun e => hpq (α.injective e), hinv p, hinv q⟩

variable (p q) in
/-- the reduced map on the darts other than `p` and `q` -/
noncomputable def fwd (hpq : p ≠ q) {e k : ℕ} (hD : Fintype.card D = 2 * (e + 1)) (M : Perm D × Perm D)
    (hM : Good (e + 1) (k + 2) M.1 M.2 ∧ M.1 p = q ∧ M.1 q = p) :
    (Perm {d // d ≠ p ∧ d ≠ q} × Perm {d // d ≠ p ∧ d ≠ q}) × {d // d ≠ p ∧ d ≠ q} :=
  have H := pins hpq hD M.1 M.2 hM.1 hM.2.1 hM.2.2
  ((M.1.subtypePerm (pres M.1 hM.2.1 hM.2.2),
    (swap p (M.2 q) * swap q (M.2 p) * M.2).subtypePerm (pres _
      (by rw [Perm.mul_apply, Perm.mul_apply, swap_apply_right, swap_apply_of_ne_of_ne hpq.symm (Ne.symm H.yq)])
      (by rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne H.yq (Ne.symm H.xy), swap_apply_right]))),
    ⟨M.2 p, H.xp, H.xq⟩)

lemma fwd_σ (hpq : p ≠ q) {e k : ℕ} (hD : Fintype.card D = 2 * (e + 1)) (M : Perm D × Perm D) (hM)
    (d : {d // d ≠ p ∧ d ≠ q}) : ((fwd p q hpq (k := k) hD M hM).1.1 d : D) = M.1 d := rfl

lemma fwd_α (hpq : p ≠ q) {e k : ℕ} (hD : Fintype.card D = 2 * (e + 1)) (M : Perm D × Perm D) (hM)
    (d : {d // d ≠ p ∧ d ≠ q}) : ((fwd p q hpq (k := k) hD M hM).1.2 d : D) =
      if (d : D) = M.2 p then M.2 q else if (d : D) = M.2 q then M.2 p else M.2 d := by
  have H := pins hpq hD M.1 M.2 hM.1 hM.2.1 hM.2.2
  show (swap p (M.2 q) * swap q (M.2 p) * M.2) d = _
  rw [Perm.mul_apply, Perm.mul_apply]
  by_cases h1 : (d : D) = M.2 p
  · rw [if_pos h1, h1, H.ax, swap_apply_of_ne_of_ne hpq (Ne.symm H.xp), swap_apply_left]
  by_cases h2 : (d : D) = M.2 q
  · rw [if_neg h1, if_pos h2, h2, H.ay, swap_apply_left, swap_apply_of_ne_of_ne H.xp H.xy]
  rw [if_neg h1, if_neg h2]
  have n1 : M.2 d ≠ p := fun e => h1 (by have := congrArg M.2 e; rwa [(inv_iff M.2).1 hM.1.1] at this)
  have n2 : M.2 d ≠ q := fun e => h2 (by have := congrArg M.2 e; rwa [(inv_iff M.2).1 hM.1.1] at this)
  have n3 : M.2 d ≠ M.2 p := fun e => d.2.1 (M.2.injective e)
  have n4 : M.2 d ≠ M.2 q := fun e => d.2.2 (M.2.injective e)
  rw [swap_apply_of_ne_of_ne n2 n3, swap_apply_of_ne_of_ne n1 n4]

lemma fwd_x (hpq : p ≠ q) {e k : ℕ} (hD : Fintype.card D = 2 * (e + 1)) (M : Perm D × Perm D) (hM) :
    ((fwd p q hpq (k := k) hD M hM).2 : D) = M.2 p := rfl

variable (p q) in
/-- the map with a degree-two vertex `{p, q}` put back on the edge at `x` -/
noncomputable def bwd (r : (Perm {d // d ≠ p ∧ d ≠ q} × Perm {d // d ≠ p ∧ d ≠ q}) × {d // d ≠ p ∧ d ≠ q}) :
    Perm D × Perm D :=
  (Perm.ofSubtype r.1.1 * swap p q,
    swap q r.2 * swap p (r.1.2 r.2) * (Perm.ofSubtype r.1.2 * swap p q))

lemma bwd_σp (hpq : p ≠ q) (r) : (bwd p q r).1 p = q := by
  simp [bwd, Perm.ofSubtype_apply_of_not_mem]
lemma bwd_σq (hpq : p ≠ q) (r) : (bwd p q r).1 q = p := by
  simp [bwd, Perm.ofSubtype_apply_of_not_mem]
lemma bwd_σ (r) (d : {d // d ≠ p ∧ d ≠ q}) : (bwd p q r).1 d = r.1.1 d := by
  simp only [bwd, Perm.mul_apply, swap_apply_of_ne_of_ne d.2.1 d.2.2]
  rw [Perm.ofSubtype_apply_of_mem r.1.1 d.2]

section bwdα
variable (hpq : p ≠ q) (r : (Perm {d // d ≠ p ∧ d ≠ q} × Perm {d // d ≠ p ∧ d ≠ q}) × {d // d ≠ p ∧ d ≠ q})
  (hinv : ∀ d, r.1.2 (r.1.2 d) = d) (hne : r.1.2 r.2 ≠ r.2)
include hpq hinv hne

lemma bwd_αp : (bwd p q r).2 p = r.2 := by
  have h1 : (r.1.2 r.2 : D) ≠ q := (r.1.2 r.2).2.2
  simp only [bwd, Perm.mul_apply, swap_apply_left]
  rw [Perm.ofSubtype_apply_of_not_mem _ (by simp), swap_apply_of_ne_of_ne hpq.symm (Ne.symm h1),
    swap_apply_left]

lemma bwd_αq : (bwd p q r).2 q = r.1.2 r.2 := by
  have h1 : (r.1.2 r.2 : D) ≠ q := (r.1.2 r.2).2.2
  have h2 : (r.1.2 r.2 : D) ≠ r.2 := fun e => hne (Subtype.ext e)
  simp only [bwd, Perm.mul_apply, swap_apply_right]
  rw [Perm.ofSubtype_apply_of_not_mem _ (by simp), swap_apply_left, swap_apply_of_ne_of_ne h1 h2]

lemma bwd_αx : (bwd p q r).2 r.2 = p := by
  simp only [bwd, Perm.mul_apply, swap_apply_of_ne_of_ne r.2.2.1 r.2.2.2]
  rw [Perm.ofSubtype_apply_of_mem r.1.2 r.2.2, swap_apply_right,
    swap_apply_of_ne_of_ne hpq (Ne.symm r.2.2.1)]

lemma bwd_αy : (bwd p q r).2 (r.1.2 r.2) = q := by
  have h1 := (r.1.2 r.2).2
  simp only [bwd, Perm.mul_apply, swap_apply_of_ne_of_ne h1.1 h1.2]
  rw [Perm.ofSubtype_apply_of_mem r.1.2 h1, hinv, swap_apply_of_ne_of_ne r.2.2.1 (fun e => hne (Subtype.ext e.symm)),
    swap_apply_right]

lemma bwd_αd (d : {d // d ≠ p ∧ d ≠ q}) (h3 : d ≠ r.2) (h4 : d ≠ r.1.2 r.2) :
    (bwd p q r).2 d = r.1.2 d := by
  have h1 := (r.1.2 d).2
  have n3 : (r.1.2 d : D) ≠ r.2 := fun e => h4 (by rw [← Subtype.ext e, hinv])
  have n4 : (r.1.2 d : D) ≠ r.1.2 r.2 := fun e => h3 (r.1.2.injective (Subtype.ext e))
  simp only [bwd, Perm.mul_apply, swap_apply_of_ne_of_ne d.2.1 d.2.2]
  rw [Perm.ofSubtype_apply_of_mem r.1.2 d.2, swap_apply_of_ne_of_ne h1.1 n4,
    swap_apply_of_ne_of_ne h1.2 n3]

lemma bwd_hα' (d : {d // d ≠ p ∧ d ≠ q}) :
    (r.1.2 d : D) = if (d : D) = r.2 then (r.1.2 r.2 : D) else if (d : D) = r.1.2 r.2 then (r.2 : D)
      else (bwd p q r).2 d := by
  by_cases h3 : (d : D) = r.2
  · rw [if_pos h3, Subtype.ext h3]
  by_cases h4 : (d : D) = r.1.2 r.2
  · rw [if_neg h3, if_pos h4, Subtype.ext h4, hinv]
  rw [if_neg h3, if_neg h4, bwd_αd hpq r hinv hne d (fun e => h3 (congrArg _ e))
    (fun e => h4 (congrArg _ e))]

end bwdα

lemma fwd_good (hpq : p ≠ q) {e k : ℕ} (hD : Fintype.card D = 2 * (e + 1)) (M : Perm D × Perm D) (hM) :
    Good e k (fwd p q hpq (k := k) hD M hM).1.1 (fwd p q hpq (k := k) hD M hM).1.2 := by
  have H := pins hpq hD M.1 M.2 hM.1 hM.2.1 hM.2.2
  exact (corr M.1 M.2 _ _ hpq hM.2.1 hM.2.2 rfl H.ax rfl H.ay H.xp H.xq H.yp H.yq H.xy
    (fwd_σ hpq hD M hM) (fwd_α hpq hD M hM) e k).1 hM.1

lemma bwd_good (hpq : p ≠ q) {e k : ℕ} (r : (Perm {d // d ≠ p ∧ d ≠ q} × Perm {d // d ≠ p ∧ d ≠ q}) × {d // d ≠ p ∧ d ≠ q})
    (hr : Good e k r.1.1 r.1.2) :
    Good (e + 1) (k + 2) (bwd p q r).1 (bwd p q r).2 ∧ (bwd p q r).1 p = q ∧ (bwd p q r).1 q = p := by
  have hinv := (inv_iff _).1 hr.1
  have hne := hr.2.1 r.2
  have hxy : (r.2 : D) ≠ r.1.2 r.2 := fun e => hne (Subtype.ext e).symm
  refine ⟨(corr (bwd p q r).1 (bwd p q r).2 r.1.1 r.1.2 hpq (bwd_σp hpq r) (bwd_σq hpq r)
    (bwd_αp hpq r hinv hne) (bwd_αx hpq r hinv hne) (bwd_αq hpq r hinv hne) (bwd_αy hpq r hinv hne)
    r.2.2.1 r.2.2.2 (r.1.2 r.2).2.1 (r.1.2 r.2).2.2 hxy (fun d => (bwd_σ r d).symm)
    (bwd_hα' hpq r hinv hne) e k).2 hr, bwd_σp hpq r, bwd_σq hpq r⟩

open Classical in
lemma count_pq (hpq : p ≠ q) {e k : ℕ} (hD : Fintype.card D = 2 * (e + 1)) :
    (univ.filter fun M : Perm D × Perm D => Good (e + 1) (k + 2) M.1 M.2 ∧ M.1 p = q ∧ M.1 q = p).card =
      NN {d // d ≠ p ∧ d ≠ q} e k * Fintype.card {d // d ≠ p ∧ d ≠ q} := by
  unfold NN
  rw [← card_univ (α := {d // d ≠ p ∧ d ≠ q}), ← card_product]
  refine card_bij' (fun M hM => fwd p q hpq hD M (mem_filter.1 hM).2) (fun r _ => bwd p q r) ?_ ?_ ?_ ?_
  · intro M hM
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true]
    exact fwd_good hpq hD M _
  · intro r hr
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hr ⊢
    exact bwd_good hpq r hr
  · intro M hM
    have hM' := (mem_filter.1 hM).2
    set r := fwd p q hpq hD M hM'
    have hr := fwd_good hpq hD M hM'
    have hinv := (inv_iff _).1 hr.1
    have hne := hr.2.1 r.2
    have H := pins hpq hD M.1 M.2 hM'.1 hM'.2.1 hM'.2.2
    have hx : (r.2 : D) = M.2 p := rfl
    have hy : (r.1.2 r.2 : D) = M.2 q := by rw [fwd_α]; simp [hx]
    refine Prod.ext (Equiv.ext fun d => ?_) (Equiv.ext fun d => ?_)
    · by_cases h1 : d = p
      · subst h1; rw [bwd_σp hpq, hM'.2.1]
      by_cases h2 : d = q
      · subst h2; rw [bwd_σq hpq, hM'.2.2]
      exact (bwd_σ r ⟨d, h1, h2⟩).trans (fwd_σ hpq hD M hM' _)
    · by_cases h1 : d = p
      · subst h1; rw [bwd_αp hpq r hinv hne, hx]
      by_cases h2 : d = q
      · subst h2; rw [bwd_αq hpq r hinv hne, hy]
      by_cases h3 : d = M.2 p
      · rw [h3, ← hx, bwd_αx hpq r hinv hne, hx, H.ax]
      by_cases h4 : d = M.2 q
      · rw [h4, ← hy, bwd_αy hpq r hinv hne, hy, H.ay]
      rw [show d = ((⟨d, h1, h2⟩ : {d // d ≠ p ∧ d ≠ q}) : D) from rfl,
        bwd_αd hpq r hinv hne _ (fun e => h3 (by rw [← hx, ← e]))
          (fun e => h4 (by rw [← hy, ← e])), fwd_α]
      simp [h3, h4]
  · intro r hr
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hr
    have hinv := (inv_iff _).1 hr.1
    have hne := hr.2.1 r.2
    have hb := bwd_good hpq r hr
    refine Prod.ext (Prod.ext (Equiv.ext fun d => Subtype.ext ?_) (Equiv.ext fun d => Subtype.ext ?_))
      (Subtype.ext ?_)
    · exact (fwd_σ hpq hD _ hb d).trans (bwd_σ r d)
    · rw [fwd_α hpq hD _ hb d, bwd_αp hpq r hinv hne, bwd_αq hpq r hinv hne,
        bwd_hα' hpq r hinv hne d]
    · exact (fwd_x hpq hD _ hb).trans (bwd_αp hpq r hinv hne)

end bij

end OMA.P6468

namespace OMA.P6468

open Equiv Finset Function

lemma card_D' {D : Type} [Fintype D] [DecidableEq D] {p q : D} (hpq : p ≠ q) :
    Fintype.card {d // d ≠ p ∧ d ≠ q} = Fintype.card D - 2 := by
  rw [Fintype.card_subtype]
  have : (univ.filter fun d : D => d ≠ p ∧ d ≠ q) = (univ.erase p).erase q := by
    ext d; simp [and_comm]
  rw [this, card_erase_of_mem (by simpa using hpq.symm), card_erase_of_mem (mem_univ _), card_univ]
  omega

open Classical in
theorem rec_step {D : Type} [Fintype D] [DecidableEq D] (e k : ℕ) (hD : Fintype.card D = 2 * (e + 1))
    (F : ℕ) (IH : ∀ (E : Type) [Fintype E] [DecidableEq E], Fintype.card E = 2 * e → NN E e k = F) :
    (k + 2) * NN D (e + 1) (k + 2) = 2 * (e + 1) * (2 * e + 1) * (2 * e * F) := by
  set G := univ.filter fun M : Perm D × Perm D => Good (e + 1) (k + 2) M.1 M.2
  have hNN : NN D (e + 1) (k + 2) = G.card := rfl
  have h1 : (k + 2) * G.card = ∑ M ∈ G, (Pset M.1).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun M hM => ?_
    obtain ⟨-, -, -, -, -, -, h⟩ := (mem_filter.1 hM).2
    exact h.symm
  have h2 : ∑ M ∈ G, (Pset M.1).card = ∑ p : D, (G.filter fun M => p ∈ Pset M.1).card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun M _ => ?_
    simp [Pset]
  have h3 : ∀ p : D, (G.filter fun M => p ∈ Pset M.1).card = ∑ q ∈ univ.erase p, 2 * e * F := by
    intro p
    rw [card_eq_sum_card_fiberwise (f := fun M : Perm D × Perm D => M.1 p) (t := univ.erase p)]
    · refine sum_congr rfl fun q hq => ?_
      have hpq : p ≠ q := fun e => (mem_erase.1 hq).1 e.symm
      rw [filter_filter, filter_filter]
      have : (univ.filter fun M : Perm D × Perm D =>
          Good (e + 1) (k + 2) M.1 M.2 ∧ p ∈ Pset M.1 ∧ M.1 p = q) =
          univ.filter fun M : Perm D × Perm D => Good (e + 1) (k + 2) M.1 M.2 ∧ M.1 p = q ∧ M.1 q = p := by
        ext M
        simp only [mem_filter, mem_univ, true_and, Pset]
        constructor
        · rintro ⟨h, ⟨-, h'⟩, h''⟩; exact ⟨h, h'', by rw [← h'']; exact h'⟩
        · rintro ⟨h, h', h''⟩; exact ⟨h, ⟨by rw [h']; exact hpq.symm, by rw [h']; exact h''⟩, h'⟩
      rw [this, count_pq hpq hD, card_D' hpq, IH _ (by rw [card_D' hpq]; omega)]
      rw [hD, show 2 * (e + 1) - 2 = 2 * e by omega]; ring
    · intro M hM
      simp only [coe_filter, mem_filter, mem_univ, true_and, Pset] at hM
      simpa using hM.2.1
  rw [hNN, h1, h2, sum_congr rfl fun p _ => h3 p]
  simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, hD, smul_eq_mul]
  have : 2 * (e + 1) - 1 = 2 * e + 1 := by omega
  rw [this]; ring

end OMA.P6468

namespace OMA.P6468

open Equiv Finset Function

section ct
variable {D : Type*} [Fintype D] [DecidableEq D]

lemma nc_eq_card_cycleType (σ : Perm D) (h : ∀ d, σ d ≠ d) : nc σ = Multiset.card σ.cycleType := by
  classical
  rw [Perm.cycleType_def, Multiset.card_map]
  change _ = σ.cycleFactorsFinset.card
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  unfold nc
  let F : Quotient (Perm.SameCycle.setoid σ) → {c // c ∈ σ.cycleFactorsFinset} :=
    Quotient.lift (fun d => ⟨σ.cycleOf d, Perm.cycleOf_mem_cycleFactorsFinset_iff.2
      (Perm.mem_support.2 (h d))⟩) (fun a b hab => Subtype.ext hab.cycleOf_eq)
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
  · intro c1 c2 e
    induction c1 using Quotient.inductionOn with
    | h a =>
    induction c2 using Quotient.inductionOn with
    | h b =>
    have e' : σ.cycleOf a = σ.cycleOf b := congrArg Subtype.val e
    have hb : b ∈ (σ.cycleOf b).support :=
      Perm.mem_support_cycleOf_iff.2 ⟨Perm.SameCycle.refl _ _, Perm.mem_support.2 (h b)⟩
    rw [← e'] at hb
    exact Quotient.sound (Perm.mem_support_cycleOf_iff.1 hb).1
  · rintro ⟨c, hc⟩
    have hcyc := (Perm.mem_cycleFactorsFinset_iff.1 hc).1
    obtain ⟨a, ha⟩ := hcyc.nonempty_support
    exact ⟨Quotient.mk _ a, Subtype.ext (Perm.cycle_is_cycleOf ha hc).symm⟩

lemma sum_ct (σ : Perm D) (h : ∀ d, σ d ≠ d) : σ.cycleType.sum = Fintype.card D := by
  rw [Perm.sum_cycleType]
  have : σ.support = univ := eq_univ_of_forall fun d => Perm.mem_support.2 (h d)
  rw [this, card_univ]

lemma parts_ge3 (σ : Perm D) (h2 : ∀ d, σ d ≠ d → σ (σ d) ≠ d) : ∀ n ∈ σ.cycleType, 3 ≤ n := by
  intro n hn
  have h := Perm.two_le_of_mem_cycleType hn
  rcases Nat.lt_or_ge n 3 with hlt | hge
  · exfalso
    have hn2 : n = 2 := by omega
    subst hn2
    obtain ⟨c, τ, rfl, hdisj, -, hcard⟩ := Perm.mem_cycleType_iff.1 hn
    obtain ⟨a, b, hab, rfl⟩ := Perm.card_support_eq_two.1 hcard
    have ta : τ a = a := (hdisj a).resolve_left (by simp [hab.symm])
    have tb : τ b = b := (hdisj b).resolve_left (by simp [hab])
    apply h2 a (by simp [ta, hab.symm])
    simp [ta, tb]
  · exact hge

lemma fpf_of_good {e k : ℕ} (σ α : Perm D) (hG : Good e k σ α) : ∀ d, σ d ≠ d := by
  intro d hd
  obtain ⟨hinv, -, -, -, -, hi, -⟩ := hG
  apply hi
  have hs : (σ * α).SameCycle (α d) d := ⟨1, by simp [(inv_iff α).1 hinv, hd]⟩
  exact ⟨d, hs.symm⟩

lemma no2_of_good {e : ℕ} (σ α : Perm D) (hG : Good e 0 σ α) : ∀ d, σ d ≠ d → σ (σ d) ≠ d := by
  intro d h1 h2
  obtain ⟨-, -, -, -, -, -, hP⟩ := hG
  have : d ∈ Pset σ := by simp [Pset, h1, h2]
  rw [card_eq_zero] at hP
  rw [hP] at this
  simp at this

end ct

lemma three_le_sum (l : List ℕ) (h : ∀ n ∈ l, 3 ≤ n) : 3 * l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.sum_cons]
    have := h a (by simp)
    have := ih (fun n hn => h n (by simp [hn]))
    omega

lemma ct_cases (c : Multiset ℕ) (j : ℕ) (hc : Multiset.card c = j) (hs : c.sum = 2 * (j + 2))
    (h3 : ∀ n ∈ c, 3 ≤ n) :
    (j = 1 ∧ c = {6}) ∨ (j = 2 ∧ (c = {4, 4} ∨ c = {3, 5})) ∨ (j = 3 ∧ c = {3, 3, 4}) ∨
      (j = 4 ∧ c = {3, 3, 3, 3}) := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep c
  change Multiset.card (l : Multiset ℕ) = j at hc
  change (l : Multiset ℕ).sum = _ at hs
  rw [Multiset.coe_card] at hc
  rw [Multiset.sum_coe] at hs
  have h3' : ∀ n ∈ l, 3 ≤ n := fun n hn => h3 n (Multiset.mem_coe.2 hn)
  have hb := three_le_sum l h3'
  subst hc
  match l, hs, h3', hb with
  | [], hs, _, _ => simp at hs
  | [a], hs, h3', _ =>
    simp at hs; subst hs; left; exact ⟨rfl, rfl⟩
  | [a, b], hs, h3', _ =>
    have ha := h3' a (by simp); have hb := h3' b (by simp)
    simp at hs
    right; left; refine ⟨rfl, ?_⟩
    have : a = 3 ∨ a = 4 ∨ a = 5 := by omega
    rcases this with rfl | rfl | rfl
    · right; have : b = 5 := by omega
      subst this; rfl
    · left; have : b = 4 := by omega
      subst this; rfl
    · right; have : b = 3 := by omega
      subst this; change (([5, 3] : List ℕ) : Multiset ℕ) = {3, 5}; decide
  | [a, b, c], hs, h3', _ =>
    have ha := h3' a (by simp); have hb := h3' b (by simp); have hc := h3' c (by simp)
    simp at hs
    right; right; left; refine ⟨rfl, ?_⟩
    have : (a = 4 ∧ b = 3 ∧ c = 3) ∨ (a = 3 ∧ b = 4 ∧ c = 3) ∨ (a = 3 ∧ b = 3 ∧ c = 4) := by omega
    rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · change (([4, 3, 3] : List ℕ) : Multiset ℕ) = {3, 3, 4}; decide
    · change (([3, 4, 3] : List ℕ) : Multiset ℕ) = {3, 3, 4}; decide
    · rfl
  | [a, b, c, d], hs, h3', _ =>
    have ha := h3' a (by simp); have hb := h3' b (by simp); have hc := h3' c (by simp)
    have hd := h3' d (by simp)
    simp at hs
    right; right; right; refine ⟨rfl, ?_⟩
    have : a = 3 ∧ b = 3 ∧ c = 3 ∧ d = 3 := by omega
    obtain ⟨rfl, rfl, rfl, rfl⟩ := this
    rfl
  | a :: b :: c :: d :: f :: l, hs, _, hb =>
    simp only [List.length_cons] at hs hb
    omega

end OMA.P6468

namespace OMA.P6468

open Equiv Finset Function

section kern
variable {D : Type*} [Fintype D] [DecidableEq D]

open Classical in
noncomputable def AA (e : ℕ) (σ : Perm D) : ℕ := (univ.filter fun α => Good e 0 σ α).card

open Classical in
lemma NN_eq_sum (e : ℕ) : NN D e 0 = ∑ σ : Perm D, AA e σ := by
  unfold NN AA
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun σ _ => ?_
  rw [card_filter]

lemma AA_conj (e : ℕ) (ρ σ : Perm D) (h : σ.cycleType = ρ.cycleType) : AA e σ = AA e ρ := by
  classical
  obtain ⟨τu, hτu⟩ := Perm.isConj_iff_cycleType_eq.2 h.symm
  set τ : Perm D := (τu : Perm D) with hτdef
  have hτ : τ * ρ = σ * τ := hτu.eq
  have hσ : σ = (τ : D ≃ D).permCongr ρ := by
    ext x
    have := congrArg (fun π : Perm D => π (τ.symm x)) hτ
    simp only [Perm.mul_apply, Equiv.apply_symm_apply] at this
    rw [pc_apply, this]
  subst hσ
  unfold AA
  refine card_nbij' (fun α => (τ : D ≃ D).symm.permCongr α) (fun α => (τ : D ≃ D).permCongr α)
    ?_ ?_ ?_ ?_
  · intro α hα
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hα ⊢
    rw [← pc_Good (τ : D ≃ D)]
    convert hα using 2
    · ext x; simp [pc_apply]
  · intro α hα
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hα ⊢
    exact (pc_Good (τ : D ≃ D) e 0 ρ α).2 hα
  · intro α _; ext x; simp [pc_apply]
  · intro α _; ext x; simp [pc_apply]

lemma good0_ct {e : ℕ} (hD : Fintype.card D = 2 * e) (σ α : Perm D) (hG : Good e 0 σ α) :
    (e = 3 ∧ σ.cycleType = {6}) ∨ (e = 4 ∧ (σ.cycleType = {4, 4} ∨ σ.cycleType = {3, 5})) ∨
      (e = 5 ∧ σ.cycleType = {3, 3, 4}) ∨ (e = 6 ∧ σ.cycleType = {3, 3, 3, 3}) := by
  have hf := fpf_of_good σ α hG
  have h2 := no2_of_good σ α hG
  have hnc := nc_eq_card_cycleType σ hf
  have hs := sum_ct σ hf
  obtain ⟨-, -, -, he, -⟩ := hG
  have := ct_cases σ.cycleType (e - 2) (by omega) (by rw [hs, hD]; omega)
    (parts_ge3 σ (fun d h => h2 d h))
  rcases this with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl ⟨by omega, h'⟩
  · exact Or.inr (Or.inl ⟨by omega, h'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, h'⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, h'⟩))

end kern

lemma group_sum {m : ℕ} (A : Perm (Fin m) → ℕ) (L : Finset (Multiset ℕ)) (rep : Multiset ℕ → Perm (Fin m))
    (h1 : ∀ σ, A σ ≠ 0 → σ.cycleType ∈ L) (h2 : ∀ c ∈ L, ∀ σ, σ.cycleType = c → A σ = A (rep c)) :
    ∑ σ, A σ = ∑ c ∈ L, (univ.filter fun σ : Perm (Fin m) => σ.cycleType = c).card * A (rep c) := by
  rw [← sum_filter_of_ne (p := fun σ => σ.cycleType ∈ L) (fun σ _ h => h1 σ h)]
  rw [← sum_fiberwise_of_maps_to (g := fun σ : Perm (Fin m) => σ.cycleType) (t := L)
    (fun σ hσ => (mem_filter.1 hσ).2)]
  refine sum_congr rfl fun c hc => ?_
  rw [filter_filter]
  have : (univ.filter fun σ : Perm (Fin m) => σ.cycleType ∈ L ∧ σ.cycleType = c) =
      univ.filter fun σ : Perm (Fin m) => σ.cycleType = c := by
    ext σ; simp only [mem_filter, mem_univ, true_and]; constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hc, h⟩
  rw [this, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun σ hσ => h2 c hc σ (mem_filter.1 hσ).2

end OMA.P6468

namespace OMA.P6468

open Equiv Finset Function

lemma AA_rep {m : ℕ} (hm : m ≤ 16) (h1 : 1 ≤ m) (ρ : Perm (Fin m)) (e : ℕ) (hnc : nc ρ + 2 = e)
    (hP : (Pset ρ).card = 0) : AA e ρ = cntL (code ρ) m m (List.finRange m) 0 := by
  rw [← count_eq]
  unfold AA
  congr 1
  ext α
  simp only [mem_filter, mem_univ, true_and]
  rw [okc_iff hm h1]
  unfold Good
  constructor
  · rintro ⟨a, b, c, -, d, f, -⟩; exact ⟨a, b, d, f, c⟩
  · rintro ⟨a, b, d, f, c⟩; exact ⟨a, b, c, hnc, d, f, hP⟩

lemma AA_zero {D : Type*} [Fintype D] [DecidableEq D] {e : ℕ} (σ : Perm D) (h : AA e σ ≠ 0) :
    ∃ α, Good e 0 σ α := by
  classical
  unfold AA at h
  obtain ⟨α, hα⟩ := card_ne_zero.1 h
  exact ⟨α, (mem_filter.1 hα).2⟩

lemma group_sum2 {m : ℕ} (A : Perm (Fin m) → ℕ) (c1 c2 : Multiset ℕ) (hne : c1 ≠ c2) (r1 r2 : Perm (Fin m))
    (h1 : ∀ σ, A σ ≠ 0 → σ.cycleType = c1 ∨ σ.cycleType = c2)
    (h2 : ∀ σ, σ.cycleType = c1 → A σ = A r1) (h3 : ∀ σ, σ.cycleType = c2 → A σ = A r2) :
    ∑ σ, A σ = (univ.filter fun σ : Perm (Fin m) => σ.cycleType = c1).card * A r1 +
      (univ.filter fun σ : Perm (Fin m) => σ.cycleType = c2).card * A r2 := by
  rw [group_sum A {c1, c2} (fun c => if c = c1 then r1 else r2)]
  · rw [sum_pair hne, if_pos rfl, if_neg hne.symm]
  · intro σ h
    rcases h1 σ h with h | h <;> simp [h]
  · intro c hc σ hσ
    rw [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl
    · rw [if_pos rfl]; exact h2 σ hσ
    · rw [if_neg hne.symm]; exact h3 σ hσ

lemma ker3 : NN (Fin 6) 3 0 = 600 := by
  have hct : r6.cycleType = {6} := by decide +kernel
  have hnc : nc r6 = 1 := by
    rw [nc_eq_card_cycleType r6 (by decide), hct]; rfl
  have hA : AA 3 r6 = 5 := by
    rw [AA_rep (by norm_num) (by norm_num) r6 3 (by rw [hnc]) (by decide), r6_code, r6_cnt]
  have hc : (univ.filter fun σ : Perm (Fin 6) => σ.cycleType = {6}).card = 120 := by
    rw [Perm.card_of_cycleType]; decide
  rw [NN_eq_sum, group_sum (AA 3) {{6}} (fun _ => r6)]
  · rw [sum_singleton, hA, hc]
  · intro σ h
    obtain ⟨α, hα⟩ := AA_zero σ h
    rcases good0_ct (by simp) σ α hα with ⟨-, h'⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · simp [h']
    all_goals omega
  · intro c hc σ hσ
    rw [mem_singleton] at hc
    exact AA_conj 3 r6 σ (by rw [hσ, hc, hct])

lemma ker4 : NN (Fin 8) 4 0 = 85680 := by
  have hct44 : r44.cycleType = {4, 4} := by decide +kernel
  have hct35 : r35.cycleType = {3, 5} := by decide +kernel
  have hnc44 : nc r44 = 2 := by
    rw [nc_eq_card_cycleType r44 (by decide), hct44]; rfl
  have hnc35 : nc r35 = 2 := by
    rw [nc_eq_card_cycleType r35 (by decide), hct35]; rfl
  have hne : ({4, 4} : Multiset ℕ) ≠ {3, 5} := by decide
  have hA44 : AA 4 r44 = 36 := by
    rw [AA_rep (by norm_num) (by norm_num) r44 4 (by rw [hnc44]) (by decide), r44_code, r44_cnt]
  have hA35 : AA 4 r35 = 15 := by
    rw [AA_rep (by norm_num) (by norm_num) r35 4 (by rw [hnc35]) (by decide), r35_code, r35_cnt]
  have hc44 : (univ.filter fun σ : Perm (Fin 8) => σ.cycleType = {4, 4}).card = 1260 := by
    rw [Perm.card_of_cycleType]; decide
  have hc35 : (univ.filter fun σ : Perm (Fin 8) => σ.cycleType = {3, 5}).card = 2688 := by
    rw [Perm.card_of_cycleType]; decide
  rw [NN_eq_sum, group_sum2 (AA 4) {4, 4} {3, 5} hne r44 r35, hA44, hA35, hc44, hc35]
  · intro σ h
    obtain ⟨α, hα⟩ := AA_zero σ h
    rcases good0_ct (by simp) σ α hα with ⟨h, -⟩ | ⟨-, h'⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · omega
    · exact h'
    all_goals omega
  · intro σ hσ; exact AA_conj 4 r44 σ (by rw [hσ, hct44])
  · intro σ hσ; exact AA_conj 4 r35 σ (by rw [hσ, hct35])

lemma ker5 : NN (Fin 10) 5 0 = 5443200 := by
  have hct : r334.cycleType = {3, 3, 4} := by decide +kernel
  have hnc : nc r334 = 3 := by
    rw [nc_eq_card_cycleType r334 (by decide), hct]; rfl
  have hA : AA 5 r334 = 108 := by
    rw [AA_rep (by norm_num) (by norm_num) r334 5 (by rw [hnc]) (by decide), r334_code, r334_cnt]
  have hc : (univ.filter fun σ : Perm (Fin 10) => σ.cycleType = {3, 3, 4}).card = 50400 := by
    rw [Perm.card_of_cycleType]; decide
  rw [NN_eq_sum, group_sum (AA 5) {{3, 3, 4}} (fun _ => r334)]
  · rw [sum_singleton, hA, hc]
  · intro σ h
    obtain ⟨α, hα⟩ := AA_zero σ h
    rcases good0_ct (by simp) σ α hα with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h'⟩ | ⟨h, -⟩
    · omega
    · omega
    · simp [h']
    · omega
  · intro c hc σ hσ
    rw [mem_singleton] at hc
    exact AA_conj 5 r334 σ (by rw [hσ, hc, hct])

lemma ker6 : NN (Fin 12) 6 0 = 159667200 := by
  have hct : r3333.cycleType = {3, 3, 3, 3} := by decide +kernel
  have hnc : nc r3333 = 4 := by
    rw [nc_eq_card_cycleType r3333 (by decide), hct]; rfl
  have hA : AA 6 r3333 = 648 := by
    rw [AA_rep (by norm_num) (by norm_num) r3333 6 (by rw [hnc]) (by decide), r3333_code, r3333_cnt]
  have hc : (univ.filter fun σ : Perm (Fin 12) => σ.cycleType = {3, 3, 3, 3}).card = 246400 := by
    rw [Perm.card_of_cycleType]; decide
  rw [NN_eq_sum, group_sum (AA 6) {{3, 3, 3, 3}} (fun _ => r3333)]
  · rw [sum_singleton, hA, hc]
  · intro σ h
    obtain ⟨α, hα⟩ := AA_zero σ h
    rcases good0_ct (by simp) σ α hα with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h'⟩
    · omega
    · omega
    · omega
    · simp [h']
  · intro c hc σ hσ
    rw [mem_singleton] at hc
    exact AA_conj 6 r3333 σ (by rw [hσ, hc, hct])

end OMA.P6468

namespace OMA.P6468

open Equiv Finset Function

def Rv (e : ℕ) : ℕ := if e = 3 then 5 else if e = 4 then 17 else if e = 5 then 15 else if e = 6 then 4 else 0

def F (e k : ℕ) : ℕ := if k % 2 = 1 then 0 else (2 * e - 1).factorial * Rv (e - k / 2) * e.choose (k / 2)

section base
variable {D : Type} [Fintype D] [DecidableEq D]

lemma NN_e0 (k : ℕ) : NN D 0 k = 0 := by
  classical
  unfold NN
  rw [card_eq_zero, filter_eq_empty_iff]
  intro M _ hG
  obtain ⟨-, -, -, this, -⟩ := hG
  omega

lemma NN_k1 (e : ℕ) : NN D e 1 = 0 := by
  classical
  unfold NN
  rw [card_eq_zero, filter_eq_empty_iff]
  intro M _ hG
  obtain ⟨-, -, -, -, -, -, hP⟩ := hG
  obtain ⟨a, ha⟩ := card_eq_one.1 hP
  have h1 : a ∈ Pset M.1 := by rw [ha]; exact mem_singleton_self a
  simp only [Pset, mem_filter, mem_univ, true_and] at h1
  have h2 : M.1 a ∈ Pset M.1 := by
    simp only [Pset, mem_filter, mem_univ, true_and]
    exact ⟨fun e => h1.1 (M.1.injective e), by rw [h1.2]⟩
  rw [ha, mem_singleton] at h2
  exact h1.1 h2

lemma kernel_gen (e : ℕ) (hD : Fintype.card D = 2 * e) : NN D e 0 = (2 * e - 1).factorial * Rv e := by
  classical
  by_cases h3 : e = 3
  · subst h3; rw [NN_congr (Fintype.equivFinOfCardEq (by omega : Fintype.card D = 6)), ker3]; rfl
  by_cases h4 : e = 4
  · subst h4; rw [NN_congr (Fintype.equivFinOfCardEq (by omega : Fintype.card D = 8)), ker4]; rfl
  by_cases h5 : e = 5
  · subst h5; rw [NN_congr (Fintype.equivFinOfCardEq (by omega : Fintype.card D = 10)), ker5]; rfl
  by_cases h6 : e = 6
  · subst h6; rw [NN_congr (Fintype.equivFinOfCardEq (by omega : Fintype.card D = 12)), ker6]; rfl
  have hR : Rv e = 0 := by simp [Rv, h3, h4, h5, h6]
  rw [hR, mul_zero]
  unfold NN
  rw [card_eq_zero, filter_eq_empty_iff]
  intro M _ hG
  rcases good0_ct hD M.1 M.2 hG with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega

end base

lemma F_rec (e k : ℕ) : (k + 2) * F (e + 1) (k + 2) = 2 * (e + 1) * (2 * e + 1) * (2 * e * F e k) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have a1 : (2 * m + 2) % 2 = 0 := by omega
    have a2 : (2 * m) % 2 = 0 := by omega
    have a3 : (2 * m + 2) / 2 = m + 1 := by omega
    have a4 : (2 * m) / 2 = m := by omega
    have a5 : e + 1 - (m + 1) = e - m := by omega
    simp only [F, a1, a2, a3, a4, a5, zero_ne_one, if_false]
    rcases e with _ | f
    · simp [Rv]
    · have b1 : 2 * (f + 1 + 1) - 1 = (2 * f + 1) + 1 + 1 := by omega
      have b2 : 2 * (f + 1) - 1 = 2 * f + 1 := by omega
      rw [b1, b2, Nat.factorial_succ, Nat.factorial_succ]
      have c := Nat.add_one_mul_choose_eq (f + 1) m
      have : (2 * m + 2) * (f + 1 + 1).choose (m + 1) = 2 * ((f + 1 + 1) * (f + 1).choose m) := by
        rw [c]; ring
      calc (2 * m + 2) * ((2 * f + 1 + 1 + 1) * ((2 * f + 1 + 1) * (2 * f + 1).factorial) *
            Rv (f + 1 - m) * (f + 1 + 1).choose (m + 1))
          = ((2 * m + 2) * (f + 1 + 1).choose (m + 1)) * ((2 * f + 1 + 1 + 1) *
            ((2 * f + 1 + 1) * (2 * f + 1).factorial) * Rv (f + 1 - m)) := by ring
        _ = _ := by rw [this]; ring
  · have a1 : (2 * m + 1 + 2) % 2 = 1 := by omega
    have a2 : (2 * m + 1) % 2 = 1 := by omega
    simp [F, a1, a2]

theorem master : ∀ e (D : Type) [Fintype D] [DecidableEq D], Fintype.card D = 2 * e →
    ∀ k, NN D e k = F e k := by
  intro e
  induction e with
  | zero =>
    intro D _ _ _ k
    rw [NN_e0]
    simp [F, Rv]
  | succ e ih =>
    intro D _ _ hD k
    induction k using Nat.strong_induction_on with
    | _ k _ =>
      rcases k with _ | _ | k
      · rw [kernel_gen (e + 1) hD]; simp [F]
      · rw [NN_k1]; simp [F]
      · have h := rec_step e k hD (F e k) (fun E _ _ hE => ih E hE k)
        rw [← F_rec] at h
        exact Nat.eq_of_mul_eq_mul_left (by omega) h

lemma sum_split (f : ℕ → ℕ) (N : ℕ) : ∑ k ∈ range (2 * N + 1), f k =
    ∑ m ∈ range (N + 1), f (2 * m) + ∑ m ∈ range N, f (2 * m + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun m => f (2 * m)) (N + 1), sum_range_succ (fun m => f (2 * m + 1)) N]
    rw [show 2 * N + 1 + 1 = 2 * (N + 1) by ring]
    ring

lemma sum_F (e : ℕ) : ∑ k ∈ range (2 * e + 1), F e k = (2 * e - 1).factorial *
    (5 * e.choose 3 + 17 * e.choose 4 + 15 * e.choose 5 + 4 * e.choose 6) := by
  rw [sum_split]
  have hodd : ∀ m, F e (2 * m + 1) = 0 := fun m => by
    simp [F, show (2 * m + 1) % 2 = 1 by omega]
  have heven : ∀ m, F e (2 * m) = (2 * e - 1).factorial * (Rv (e - m) * e.choose m) := fun m => by
    simp only [F, show (2 * m) % 2 = 0 by omega, show (2 * m) / 2 = m by omega, zero_ne_one, if_false]
    ring
  simp only [hodd, sum_const_zero, add_zero, heven, ← mul_sum]
  congr 1
  have r1 : ∑ m ∈ range (e + 1), Rv (e - m) * e.choose m =
      ∑ m ∈ range (e + 1), (fun j => Rv j * e.choose j) (e + 1 - 1 - m) := by
    refine sum_congr rfl fun m hm => ?_
    have hm' : m ≤ e := by simpa [Nat.lt_succ_iff] using hm
    simp only [show e + 1 - 1 - m = e - m by omega]
    rw [Nat.choose_symm hm']
  rw [r1, sum_range_reflect (fun j => Rv j * e.choose j) (e + 1)]
  have r2 : ∑ j ∈ range (e + 1), Rv j * e.choose j = ∑ j ∈ range (e + 8), Rv j * e.choose j := by
    refine sum_subset (range_subset_range.2 (by omega)) fun j hj hj' => ?_
    simp only [mem_range] at hj hj'
    rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
  have r3 : ∑ j ∈ range 7, Rv j * e.choose j = ∑ j ∈ range (e + 8), Rv j * e.choose j := by
    refine sum_subset (range_subset_range.2 (by omega)) fun j hj hj' => ?_
    simp only [mem_range] at hj hj'
    have : Rv j = 0 := by simp only [Rv]; split_ifs <;> omega
    rw [this, zero_mul]
  rw [r2, ← r3]
  simp [sum_range_succ, Rv]

lemma conn_closure {D : Type*} [Fintype D] [DecidableEq D] (σ α : Perm D) :
    (∀ d d' : D, ∃ g ∈ Subgroup.closure {σ, α}, g d = d') ↔ ∀ d d', R σ α d d' := by
  constructor
  · intro h d d'
    obtain ⟨g, hg, rfl⟩ := h d d'
    induction hg using Subgroup.closure_induction generalizing d with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact Relation.ReflTransGen.single (Or.inl rfl)
      · exact Relation.ReflTransGen.single (Or.inr rfl)
    | one => exact Relation.ReflTransGen.refl
    | mul x y _ _ hx hy => exact (hy d).trans (hx (y d))
    | inv x _ hx =>
      have := hx (x⁻¹ d)
      rw [show x (x⁻¹ d) = d from by simp] at this
      exact R_symm σ α this
  · intro h d d'
    have := h d d'
    induction this with
    | refl => exact ⟨1, Subgroup.one_mem _, rfl⟩
    | tail _ hst ih =>
      obtain ⟨g, hg, hgd⟩ := ih
      rcases hst with h' | h'
      · exact ⟨σ * g, Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) hg, by
          rw [Perm.mul_apply, hgd, h']⟩
      · exact ⟨α * g, Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) hg, by
          rw [Perm.mul_apply, hgd, h']⟩

open OMA.S_oeis_a006468_c2 in
lemma labelled_eq (n : ℕ) : labelled n =
    ∑ k ∈ range (2 * (n + 2) + 1), NN (Fin (2 * (n + 2))) (n + 2) k := by
  classical
  unfold labelled
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [card_eq_sum_card_fiberwise (f := fun M : Perm (Fin (2 * (n + 2))) × Perm (Fin (2 * (n + 2))) =>
    (Pset M.1).card) (t := range (2 * (n + 2) + 1))]
  · refine sum_congr rfl fun k _ => ?_
    unfold NN
    rw [filter_filter]
    refine congrArg card (filter_congr fun M _ => ?_)
    simp only [IsMap, HasIsthmus, Good, conn_closure]
    constructor
    · rintro ⟨⟨⟨a, b, c⟩, d, f, g⟩, h⟩
      have d' : nc M.1 = n := d
      exact ⟨a, b, c, by omega, f, g, h⟩
    · rintro ⟨a, b, c, d, f, g, h⟩
      refine ⟨⟨⟨a, b, c⟩, ?_, f, g⟩, h⟩
      change nc M.1 = n
      omega
  · intro M _
    simp only [coe_range, Set.mem_Iio]
    have := card_le_univ (Pset M.1)
    simp only [Fintype.card_fin] at this
    omega

lemma closed (n : ℕ) : OMA.S_oeis_a006468_c2.labelled n = (2 * (n + 2) - 1).factorial *
    (n * (n + 1) * (n + 2) * (2 * n ^ 3 + 33 * n ^ 2 + 142 * n + 123) / 360) := by
  rw [labelled_eq, sum_congr rfl fun k _ => master (n + 2) (Fin (2 * (n + 2))) (Fintype.card_fin _) k,
    sum_F]
  congr 1
  have h : ∀ k, (((n+2).choose k : ℕ) : ℤ) * (k.factorial : ℤ) =
      (descPochhammer ℤ k).eval ((n + 2 : ℕ) : ℤ) := by
    intro k
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast; ring
  have h3 := h 3; have h4 := h 4; have h5 := h 5; have h6 := h 6
  simp only [descPochhammer_succ_eval, descPochhammer_zero, Polynomial.eval_one, Nat.factorial] at h3 h4 h5 h6
  push_cast at h3 h4 h5 h6
  have hz : (360 * (5 * (n+2).choose 3 + 17 * (n+2).choose 4 + 15 * (n+2).choose 5 +
      4 * (n+2).choose 6) : ℤ) = n * (n + 1) * (n + 2) * (2 * n ^ 3 + 33 * n ^ 2 + 142 * n + 123) := by
    linear_combination 300 * h3 + 255 * h4 + 45 * h5 + 2 * h6
  have hn : 360 * (5 * (n+2).choose 3 + 17 * (n+2).choose 4 + 15 * (n+2).choose 5 +
      4 * (n+2).choose 6) = n * (n + 1) * (n + 2) * (2 * n ^ 3 + 33 * n ^ 2 + 142 * n + 123) := by
    exact_mod_cast hz
  rw [← hn, Nat.mul_div_cancel_left _ (by norm_num)]

theorem solves : ∀ n : ℕ,
    OMA.S_oeis_a006468_c2.labelled n = (2 * (n + 2) - 1).factorial *
      (n * (n + 1) * (n + 2) * (2 * n ^ 3 + 33 * n ^ 2 + 142 * n + 123) / 360) ∧
    OMA.S_oeis_a006468_c2.a n = n * (n + 1) * (n + 2) * (2 * n ^ 3 + 33 * n ^ 2 + 142 * n + 123) / 360 := by
  intro n
  refine ⟨closed n, ?_⟩
  unfold OMA.S_oeis_a006468_c2.a
  rw [closed n, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

end OMA.P6468

theorem OMA.solution : type_of% @OMA.S_oeis_a006468_c2.main := OMA.P6468.solves
