import OMAReductions.R_shellsort_worst_case_pratt_R1

-- Step shellsort-worst-case-pratt.R1.H2
-- Credit: @charlesbreeze
-- Credit: @nlhoahiep for the Shellsort formalization.
-- Source: https://math.mit.edu/~poonen/papers/shell.pdf
-- Credit: @thatoneguy006 for the potential reduction and the single-pass obligations.
-- Source: https://lefttosolve.com/r/187278
-- Lean proof by GPT-6.

open Finset
open OMA.S_shellsort_worst_case_pratt

namespace ChainPass

def sorted (n h : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ i, i + h < n → a i ≤ a (i+h)

def hits (n h r : ℕ) (P : ℕ → Prop) [DecidablePred P] (a : ℕ → ℕ) :=
  (range n).filter (fun i => i % h = r ∧ P (a i))

def same (n h : ℕ) (a b : ℕ → ℕ) : Prop :=
  ∀ r (P : ℕ → Prop) [DecidablePred P], (hits n h r P a).card = (hits n h r P b).card

theorem same.swap {N h j : ℕ} (hj : h ≤ j) (hN : j < N) (a : ℕ → ℕ) :
    same N h a (fun k => if k = j then a (j-h) else if k = j-h then a j else a k) := by
  intro r P d
  let e := Equiv.swap j (j-h)
  have rem : (j-h) % h = j % h := by
    calc
      _ = (j-h+h) % h := (Nat.add_mod_right _ _).symm
      _ = _ := by rw [Nat.sub_add_cancel hj]
  have val (k : ℕ) :
      (if k = j then a (j-h) else if k = j-h then a j else a k) = a (e k) := by
    simp only [e, Equiv.swap_apply_def]
    split_ifs <;> rfl
  symm
  apply Finset.card_equiv e
  intro k
  simp only [hits, mem_filter, mem_range, val]
  by_cases l : k = j
  · subst k
    simp [e, rem, hN, show j-h < N by omega]
  by_cases t : k = j-h
  · subst k
    simp [e, rem, hN, show j-h < N by omega]
  rw [show e k = k from Equiv.swap_apply_of_ne_of_ne l t]

-- During insertion only the comparison ending at j can fail.
-- Once j has a successor, that successor must dominate both entries.
theorem insert {N n h : ℕ} (hp : 0 < h) (hn : n ≤ N) (m j : ℕ) (a : ℕ → ℕ)
    (hj : j < n) (fuel : j < m)
    (ok : ∀ i, i + h < n → i + h ≠ j → a i ≤ a (i+h))
    (bridge : h ≤ j → j + h < n → a (j-h) ≤ a (j+h)) :
    sorted n h (sift h m j a).1 ∧ same N h a (sift h m j a).1 := by
  induction m generalizing j a with
  | zero => omega
  | succ m ih =>
    rw [sift]
    by_cases step : h ≤ j
    · rw [if_pos step]
      by_cases inv : a j < a (j-h)
      · rw [if_pos inv]
        let c := fun k => if k = j then a (j-h) else if k = j-h then a j else a k
        have cj : c j = a (j-h) := by simp [c]
        have ck : c (j-h) = a j := by simp [c, show j-h ≠ j by omega]
        have rest (k : ℕ) (u : k ≠ j) (v : k ≠ j-h) : c k = a k := by simp [c,u,v]
        have ok' : ∀ i, i+h < n → i+h ≠ j-h → c i ≤ c (i+h) := by
          intro i hi ne
          by_cases atj : i = j
          · subst i
            rw [cj, rest (j+h) (by omega) (by omega)]
            exact bridge step hi
          by_cases atp : i = j-h
          · subst i
            rw [Nat.sub_add_cancel step, cj, ck]
            exact inv.le
          rw [rest i atj atp, rest (i+h) (by omega) ne]
          exact ok i hi (by omega)
        have bridge' : h ≤ j-h → j-h+h < n → c (j-h-h) ≤ c (j-h+h) := by
          intro hk _
          rw [Nat.sub_add_cancel step, cj, rest _ (by omega) (by omega)]
          simpa only [Nat.sub_add_cancel hk] using ok (j-h-h) (by omega) (by omega)
        obtain ⟨ord, cnt⟩ := ih (j-h) c (by omega) (by omega) ok' bridge'
        refine ⟨ord, ?_⟩
        intro r P d
        exact (same.swap step (hj.trans_le hn) a r P).trans (cnt r P)
      · rw [if_neg inv]
        refine ⟨?_, fun _ _ _ => rfl⟩
        intro i hi
        by_cases eq : i+h = j
        · subst j
          rw [Nat.add_sub_cancel] at inv
          exact le_of_not_gt inv
        exact ok i hi eq
    · rw [if_neg step]
      exact ⟨fun i hi => ok i hi (by omega), fun _ _ _ => rfl⟩

theorem prefixPass {N h : ℕ} (hp : 0 < h) (a : ℕ → ℕ) (n : ℕ) (hn : n ≤ N) :
    sorted n h (pass n h a).1 ∧ same N h a (pass n h a).1 := by
  induction n with
  | zero => exact ⟨fun i hi => by omega, fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨ord, cnt⟩ := ih (by omega)
    simp only [OMA.S_shellsort_worst_case_pratt.pass, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    by_cases le : h ≤ n
    · simp only [if_pos le]
      obtain ⟨ord', cnt'⟩ := insert hp hn (n+1) n (pass n h a).1 (by omega) (by omega)
        (fun i hi ne => ord i (by omega)) (fun _ hk => by omega)
      refine ⟨ord', ?_⟩
      intro r P d
      exact (cnt r P).trans (cnt' r P)
    · simp only [if_neg le]
      exact ⟨fun i hi => by omega, cnt⟩

lemma monotoneChain {n h : ℕ} {a : ℕ → ℕ} (ord : sorted n h a)
    {x y : ℕ} (xy : x ≤ y) (yn : y < n) (res : x % h = y % h) : a x ≤ a y := by
  obtain ⟨t,rfl⟩ := (Nat.modEq_iff_exists_eq_add xy).mp res
  clear res xy
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, ← add_assoc] at yn ⊢
    exact (ih (by omega)).trans (ord _ yn)

-- Translate high values by g. In the input, the translated high positions
-- and the low positions of the second chain are disjoint. A violation of
-- g-order in the output makes their union cover both input sets, with an
-- overlap at the offending index. Each set kept its cardinality.
lemma preserve {n h : ℕ} {a b : ℕ → ℕ} (ord : sorted n h b) (cnt : same n h a b)
    (g : ℕ) (orig : sorted n g a) : sorted n g b := by
  intro i hi
  by_contra! bad
  let v := b (i+g)
  let U (x : ℕ → ℕ) := (hits n h (i%h) (fun w => v < w) x).image (· + g)
  let V (x : ℕ → ℕ) := hits n h ((i+g)%h) (fun w => w ≤ v) x
  have ucard : (U a).card = (U b).card := by
    have inject : Function.Injective (fun k : ℕ => k+g) := fun _ _ => Nat.add_right_cancel
    simp only [U, card_image_of_injective _ inject]
    exact cnt _ _
  have vcard : (V a).card = (V b).card := cnt _ _
  have sep : Disjoint (U a) (V a) := by
    rw [disjoint_left]
    intro j hj hk
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
    have hv := (mem_filter.mp hx).2.2
    have lo := (mem_filter.mp hk).2.2
    exact (not_lt_of_ge ((orig x (mem_range.mp (mem_filter.mp hk).1)).trans lo)) hv
  have overlap : i+g ∈ U b ∩ V b := by
    refine mem_inter.mpr ⟨mem_image.mpr ⟨i, ?_, rfl⟩, ?_⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega), rfl, bad⟩
    · exact mem_filter.mpr ⟨mem_range.mpr hi, rfl, le_rfl⟩
  have cover (j : ℕ) (hj : j < n+g) (eq : j % h = (i+g) % h) : j ∈ U b ∪ V b := by
    rcases le_total j (i+g) with le | le
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_range.mpr (le.trans_lt hi), eq, monotoneChain ord le hi eq⟩)
    have rem : (j-g) % h = i % h := Nat.ModEq.add_right_cancel' g
      (by rw [Nat.sub_add_cancel (show g ≤ j by omega)]; exact eq)
    have gt : v < b (j-g) := bad.trans_le (monotoneChain ord (by omega) (by omega) rem.symm)
    exact mem_union_left _ (mem_image.mpr ⟨j-g, mem_filter.mpr
      ⟨mem_range.mpr (by omega), rem, gt⟩, Nat.sub_add_cancel (by omega)⟩)
  have sub : U a ∪ V a ⊆ U b ∪ V b := by
    intro j hj
    rcases mem_union.mp hj with hx | hy
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
      exact cover _ (Nat.add_lt_add_right (mem_range.mp (mem_filter.mp hk).1) g)
        (Nat.ModEq.add_right g (mem_filter.mp hk).2.1)
    · exact cover j (by have := mem_range.mp (mem_filter.mp hy).1; omega) (mem_filter.mp hy).2.1
  have c := card_le_card sub
  rw [card_union_of_disjoint sep, ucard, vcard] at c
  have strict := card_pos.mpr (show (U b ∩ V b).Nonempty from ⟨_, overlap⟩)
  have eq := card_union_add_card_inter (U b) (V b)
  omega

end ChainPass

theorem OMA.solution : OMA.R_shellsort_worst_case_pratt_R1.H2 := by
  intro n h a hp
  obtain ⟨ord, cnt⟩ := ChainPass.prefixPass hp a n le_rfl
  exact ⟨ord, fun r v => cnt r (· = v), fun g hg => ChainPass.preserve ord cnt g hg⟩
