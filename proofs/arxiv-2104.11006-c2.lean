import OMAStatements.S_arxiv_2104_11006_c2
import Mathlib

/-!
The permutation symmetry group of the orthogonal array linear program, arXiv:2104.11006, Section 5.

Plan. `NN t` is the space of all functions whose `t`-marginals vanish.
* `mem_iff_NN`: a permutation is a symmetry exactly when it preserves `NN t`, since a constant is a
  feasible point with positive entries.
* `Phi t w y` is `s ^ k` times the entry of the projection onto the orthogonal complement of `NN t`
  (`Phi_orth`, `delta_sub`). `mem_iff_Phi`: the symmetries are the permutations that preserve `Phi`.
* `F_neg` computes `Phi` off the diagonal. Its largest value there is taken exactly at words that
  differ in one place, for two levels and even `t` also at words that differ in every place
  (`top_of_adj`, `adj_of_top_three`, `of_top_two`, `top_of_opp`).
* `hamming_aut`: a permutation that preserves the relation of differing in one place permutes places and levels.
  `folded_aut`: the same for the folded cube with the `k + 1` generators `nn i`.
* `Phi_natural`, `Phi_act`: these maps are symmetries.
* `mem_pred`, `mem_full`: the cases `t = k - 1` with two levels, and `t = k`.
* `wreathHom`, `columnHom`, `blockHom` give the isomorphisms.
-/

namespace OMA.P_arxiv_2104_11006_c2

open Finset
open OMA.S_arxiv_2104_11006_c2

section kernel
variable {k s : ℕ}

/-- `F t f` is the sum of the products of `f` over all sets of at most `t` places. -/
noncomputable def F (t : ℕ) (f : Fin k → ℝ) : ℝ :=
  ∑ S : Finset (Fin k), if S.card ≤ t then ∏ m ∈ S, f m else 0

noncomputable def cc (a b : Fin s) : ℝ := (if a = b then (s : ℝ) else 0) - 1

/-- the kernel of `s ^ k` times the projection -/
noncomputable def Phi (t : ℕ) (w y : Word k s) : ℝ := F t fun m => cc (w m) (y m)

def fib (J : Finset (Fin k)) (w : Word k s) : Finset (Word k s) :=
  univ.filter (fun y : Word k s => ∀ i ∈ J, y i = w i)

def NN (t : ℕ) (x : Word k s → ℝ) : Prop :=
  ∀ J : Finset (Fin k), J.card = t → ∀ w : Word k s, ∑ y ∈ fib J w, x y = 0

lemma cc_comm (a b : Fin s) : cc a b = cc b a := by simp [cc, eq_comm]

lemma Phi_comm (t : ℕ) (w y : Word k s) : Phi t w y = Phi t y w := by
  unfold Phi; congr 1; funext m; exact cc_comm _ _

lemma sum_cc (a : Fin s) : ∑ b, cc a b = 0 := by
  simp [cc, sum_sub_distrib]

lemma fib_eq (J : Finset (Fin k)) (w : Word k s) :
    fib J w = Fintype.piFinset fun i => if i ∈ J then {w i} else univ := by
  ext y
  simp only [fib, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  by_cases h : i ∈ J <;> simp [h]

lemma card_fib (J : Finset (Fin k)) (w : Word k s) : (fib J w).card = s ^ (k - J.card) := by
  rw [fib_eq, Fintype.card_piFinset]
  have : ∀ i, (if i ∈ J then ({w i} : Finset (Fin s)) else univ).card = if i ∈ J then 1 else s := by
    intro i; by_cases h : i ∈ J <;> simp [h]
  simp only [this]
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  rw [filter_not, card_sdiff_of_subset (filter_subset _ _)]
  simp

lemma prod_one_add_cc (w y : Word k s) :
    ∏ m, (1 + cc (w m) (y m)) = if w = y then (s : ℝ) ^ k else 0 := by
  by_cases h : w = y
  · subst h; simp [cc]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ i) (by simp [cc, hi])

lemma prod_one_add_F (f : Fin k → ℝ) : ∏ m, (1 + f m) = ∑ S : Finset (Fin k), ∏ m ∈ S, f m := by
  rw [prod_one_add]; simp

/-- (i): a function of the places in `J` is orthogonal to `NN` -/
lemma orth_of_dep (t : ℕ) (x : Word k s → ℝ) (hx : NN t x) (J : Finset (Fin k)) (hJ : J.card = t)
    (g : Word k s → ℝ) (hg : ∀ y z, (∀ i ∈ J, y i = z i) → g y = g z) :
    ∑ y, g y * x y = 0 := by
  classical
  rw [← sum_fiberwise univ (fun y : Word k s => fun i : J => y i) fun y => g y * x y]
  refine sum_eq_zero fun j _ => ?_
  by_cases hne : (univ.filter fun y : Word k s => (fun i : J => y i) = j).Nonempty
  · obtain ⟨u, hu⟩ := hne
    have hu := (mem_filter.1 hu).2
    have : (univ.filter fun y : Word k s => (fun i : J => y i) = j) = fib J u := by
      ext y
      simp only [fib, mem_filter, mem_univ, true_and, ← hu, funext_iff, Subtype.forall]
    rw [this]
    have h2 : ∀ y ∈ fib J u, g y * x y = g u * x y := fun y hy => by
      rw [hg y u (mem_filter.1 hy).2]
    rw [sum_congr rfl h2, ← mul_sum, hx J hJ u, mul_zero]
  · rw [not_nonempty_iff_eq_empty.1 hne, sum_empty]

lemma Phi_orth (t : ℕ) (ht : t ≤ k) (x : Word k s → ℝ) (hx : NN t x) (w : Word k s) :
    ∑ y, Phi t w y * x y = 0 := by
  unfold Phi F
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun S _ => ?_
  by_cases hS : S.card ≤ t
  · simp only [if_pos hS]
    obtain ⟨J, hSJ, hJ⟩ := exists_superset_card_eq hS (by simpa using ht)
    refine orth_of_dep t x hx J hJ (fun y => ∏ m ∈ S, cc (w m) (y m)) fun y z h => ?_
    exact prod_congr rfl fun m hm => by rw [h m (hSJ hm)]
  · simp [if_neg hS]

/-- (ii) -/
lemma delta_sub (t : ℕ) (w : Word k s) :
    NN t fun y => (if w = y then (s : ℝ) ^ k else 0) - Phi t w y := by
  intro J hJ u
  have h : ∀ y : Word k s, (if w = y then (s : ℝ) ^ k else 0) - Phi t w y =
      ∑ S : Finset (Fin k), if S.card ≤ t then 0 else ∏ m ∈ S, cc (w m) (y m) := by
    intro y
    rw [← prod_one_add_cc, prod_one_add_F, Phi, F, ← sum_sub_distrib]
    refine sum_congr rfl fun S _ => ?_
    split_ifs <;> simp
  simp only [h]
  rw [sum_comm]
  refine sum_eq_zero fun S _ => ?_
  by_cases hS : S.card ≤ t
  · simp [hS]
  simp only [if_neg hS]
  obtain ⟨m, hm, hmJ⟩ : ∃ m ∈ S, m ∉ J := by
    by_contra hcon
    push Not at hcon
    exact hS (hJ ▸ card_le_card hcon)
  have h2 : ∀ y : Word k s, ∏ m ∈ S, cc (w m) (y m) =
      ∏ i, (fun (i : Fin k) (a : Fin s) => if i ∈ S then cc (w i) a else 1) i (y i) := by
    intro y; simp [prod_ite_mem]
  simp only [h2]
  rw [fib_eq]
  refine (prod_univ_sum (fun i => if i ∈ J then {u i} else univ)
    (fun (i : Fin k) (a : Fin s) => if i ∈ S then cc (w i) a else 1)).symm.trans ?_
  refine prod_eq_zero (mem_univ m) ?_
  simp [hmJ, hm, sum_cc]

lemma NN.sub {t : ℕ} {x y : Word k s → ℝ} (hx : NN t x) (hy : NN t y) : NN t (x - y) := by
  intro J hJ w
  simp [sum_sub_distrib, hx J hJ w, hy J hJ w]

lemma NN_iff (t : ℕ) (ht : t ≤ k) (hs : 1 ≤ s) (x : Word k s → ℝ) :
    NN t x ↔ ∀ w, ∑ y, Phi t w y * x y = 0 := by
  refine ⟨fun h w => Phi_orth t ht x h w, fun h J hJ u => ?_⟩
  have h1 : ∀ y, (s : ℝ) ^ k * x y =
      ∑ w, x w * ((if w = y then (s : ℝ) ^ k else 0) - Phi t w y) := by
    intro y
    simp only [mul_sub, sum_sub_distrib]
    have : ∑ w, x w * Phi t w y = 0 := by
      rw [← h y]; exact sum_congr rfl fun w _ => by rw [Phi_comm, mul_comm]
    rw [this]; simp [mul_comm]
  have h2 : (s : ℝ) ^ k * ∑ y ∈ fib J u, x y = 0 := by
    rw [mul_sum, sum_congr rfl fun y _ => h1 y, sum_comm]
    refine sum_eq_zero fun w _ => ?_
    rw [← mul_sum, delta_sub t w J hJ u, mul_zero]
  have : (s : ℝ) ^ k ≠ 0 := by positivity
  exact (mul_eq_zero.1 h2).resolve_left this

/-- the affine span of the feasible set -/
lemma mem_iff_NN (t l : ℕ) (hl : 1 ≤ l) (hs : 1 ≤ s) (e : Equiv.Perm (Word k s)) :
    e ∈ lpGroup k s t l ↔ ∀ x : Word k s → ℝ, NN t x ↔ NN t (x ∘ e) := by
  set c : ℝ := l / (s : ℝ) ^ (k - t) with hc
  have hsp : (0 : ℝ) < (s : ℝ) ^ (k - t) := by positivity
  have hcp : 0 < c := by positivity
  have hconst : ∀ J : Finset (Fin k), J.card = t → ∀ w : Word k s, ∑ y ∈ fib J w, c = l := by
    intro J hJ w
    rw [sum_const, card_fib, hJ, hc, nsmul_eq_mul]
    push_cast
    field_simp
  -- feasible points and `NN`
  have h1 : ∀ x : Word k s → ℝ, Feasible t l x ↔ (∀ w, 0 ≤ x w) ∧ NN t fun y => x y - c := by
    intro x
    refine and_congr_right fun _ => forall₃_congr fun J hJ w => ?_
    rw [sum_sub_distrib, hconst J hJ w, sub_eq_zero]
    rfl
  have h2 : ∀ x : Word k s → ℝ, NN t x → ∃ ε : ℝ, 0 < ε ∧ ∀ w, 0 ≤ c + ε * x w := by
    intro x _
    set B := ∑ w, |x w| with hB
    have hB0 : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨c / (B + 1), by positivity, fun w => ?_⟩
    have h3 : |x w| ≤ B := single_le_sum (f := fun w => |x w|) (fun _ _ => abs_nonneg _) (mem_univ w)
    have h4 := neg_abs_le (x w)
    have h5 : c / (B + 1) * (B + 1) = c := by field_simp
    have h6 : 0 < c / (B + 1) := by positivity
    nlinarith
  have key : ∀ e : Equiv.Perm (Word k s), e ∈ lpGroup k s t l → ∀ x, NN t x → NN t (x ∘ e) := by
    intro e he x hx
    obtain ⟨ε, h3, h4⟩ := h2 x hx
    have h5 : Feasible t l fun w => c + ε * x w := by
      rw [h1]
      refine ⟨h4, fun J hJ w => ?_⟩
      simp only [add_sub_cancel_left]
      rw [← mul_sum, hx J hJ w, mul_zero]
    have h6 := ((h1 _).1 ((he _).1 h5)).2
    intro J hJ w
    have h7 := h6 J hJ w
    simp only [Function.comp_apply, add_sub_cancel_left] at h7
    rw [← mul_sum] at h7
    exact (mul_eq_zero.1 h7).resolve_left h3.ne'
  constructor
  · intro he x
    refine ⟨key e he x, fun hx => ?_⟩
    have := key e⁻¹ (inv_mem he) _ hx
    rwa [Function.comp_assoc, ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one,
      Function.comp_id] at this
  · intro h x
    rw [h1, h1]
    refine and_congr ⟨fun h3 w => h3 (e w), fun h3 w => ?_⟩ (h _)
    simpa using h3 (e.symm w)

lemma mem_iff_Phi (t l : ℕ) (ht : t ≤ k) (hl : 1 ≤ l) (hs : 1 ≤ s) (e : Equiv.Perm (Word k s)) :
    e ∈ lpGroup k s t l ↔ ∀ w y, Phi t (e w) (e y) = Phi t w y := by
  rw [mem_iff_NN t l hl hs]
  constructor
  · intro h w
    set d : Word k s → ℝ := fun y => Phi t (e w) (e y) - Phi t w y with hd
    have h1 : NN t d := by
      have a1 := delta_sub t w
      have a2 := (h _).1 (delta_sub t (e w))
      have := a1.sub a2
      convert this using 1
      funext y
      simp [hd]
    have h2 : ∑ y, Phi t w y * d y = 0 := Phi_orth t ht d h1 w
    have h3 : ∑ y, Phi t (e w) (e y) * d y = 0 := by
      have a1 : NN t (d ∘ ⇑e⁻¹) := by
        rw [h, Function.comp_assoc, ← Equiv.Perm.coe_mul, inv_mul_cancel, Equiv.Perm.coe_one,
          Function.comp_id]
        exact h1
      rw [← Phi_orth t ht _ a1 (e w), ← Equiv.sum_comp e fun z => Phi t (e w) z * (d ∘ ⇑e⁻¹) z]
      exact sum_congr rfl fun y _ => by simp
    have h4 : ∑ y, d y * d y = 0 := by
      have a1 : ∑ y, d y * d y = ∑ y, Phi t (e w) (e y) * d y - ∑ y, Phi t w y * d y := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun y _ => by simp only [hd]; ring
      rw [a1, h2, h3, sub_zero]
    intro y
    have h5 := (sum_eq_zero_iff_of_nonneg fun y _ => mul_self_nonneg (d y)).1 h4 y (mem_univ y)
    have h6 : d y = 0 := mul_self_eq_zero.1 h5
    simp only [hd] at h6
    linarith
  · intro h x
    rw [NN_iff t ht hs, NN_iff t ht hs]
    have h1 : ∀ w, ∑ y, Phi t w y * (x ∘ e) y = ∑ y, Phi t (e w) y * x y := by
      intro w
      rw [← Equiv.sum_comp e fun y => Phi t (e w) y * x y]
      exact sum_congr rfl fun y _ => by rw [h]; rfl
    simp only [h1]
    exact ⟨fun h2 w => h2 _, fun h2 w => by simpa using h2 (e.symm w)⟩

/-- one place where the words differ cancels all sizes but `t` -/
lemma F_neg (t : ℕ) (f : Fin k → ℝ) (m : Fin k) (hm : f m = -1) :
    F t f = ∑ S ∈ powersetCard t (univ.erase m), ∏ i ∈ S, f i := by
  unfold F
  have h1 : (univ : Finset (Finset (Fin k))) = (insert m (univ.erase m)).powerset := by
    rw [insert_erase (mem_univ m), powerset_univ]
  rw [h1, sum_powerset_insert (notMem_erase m _), ← sum_add_distrib]
  have h2 : powersetCard t (univ.erase m) = (univ.erase m).powerset.filter fun S => S.card = t := by
    ext S; simp [mem_powersetCard]
  rw [h2, sum_filter]
  refine sum_congr rfl fun S hS => ?_
  have h3 : m ∉ S := fun h => by simpa using mem_powerset.1 hS h
  rw [card_insert_of_notMem h3, prod_insert h3, hm]
  rcases lt_trichotomy S.card t with h | h | h
  · rw [if_pos h.le, if_pos (by omega), if_neg h.ne]; ring
  · rw [if_pos h.le, if_neg (by omega), if_pos h]; ring
  · rw [if_neg (by omega), if_neg (by omega), if_neg h.ne']; ring

lemma F_full (f : Fin k → ℝ) : F k f = ∏ m, (1 + f m) := by
  rw [prod_one_add_F]
  exact sum_congr rfl fun S _ => if_pos (by simpa using card_le_univ S)

lemma F_pred (t : ℕ) (ht : t + 1 = k) (f : Fin k → ℝ) : F t f = ∏ m, (1 + f m) - ∏ m, f m := by
  rw [prod_one_add_F, F, eq_sub_iff_add_eq, ← sum_erase_add _ _ (mem_univ (univ : Finset (Fin k))),
    ← sum_erase_add _ _ (mem_univ (univ : Finset (Fin k))), if_neg (by simp; omega), add_zero]
  congr 1
  refine sum_congr rfl fun S hS => if_pos ?_
  have : S.card < (univ : Finset (Fin k)).card :=
    card_lt_card (ssubset_univ_iff.2 (ne_of_mem_erase hS))
  simp at this; omega

end kernel

section values
variable {k s : ℕ}

/-- the largest value off the diagonal -/
noncomputable def top (k s t : ℕ) : ℝ := (powersetCard t (univ : Finset (Fin (k - 1)))).card * ((s : ℝ) - 1) ^ t

def Adj (w y : Word k s) : Prop := ∃ i, w i ≠ y i ∧ ∀ j, j ≠ i → w j = y j

def Opp (w y : Word k s) : Prop := ∀ i, w i ≠ y i

lemma cc_self (a : Fin s) : cc a a = (s : ℝ) - 1 := by simp [cc]
lemma cc_ne {a b : Fin s} (h : a ≠ b) : cc a b = -1 := by simp [cc, h]

lemma abs_cc (hs : 2 ≤ s) (a b : Fin s) : |cc a b| ≤ (s : ℝ) - 1 := by
  have h2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  by_cases h : a = b
  · subst h; rw [cc_self, abs_of_nonneg (by linarith)]
  · rw [cc_ne h, abs_neg, abs_one]; linarith

lemma prod_cc_le (hs : 2 ≤ s) (w y : Word k s) (S : Finset (Fin k)) :
    ∏ i ∈ S, cc (w i) (y i) ≤ ((s : ℝ) - 1) ^ S.card := by
  refine (le_abs_self _).trans ?_
  rw [abs_prod, ← prod_const]
  exact prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => abs_cc hs _ _

lemma Phi_top_iff (hs : 2 ≤ s) (t : ℕ) (w y : Word k s) (m : Fin k) (hm : w m ≠ y m) :
    Phi t w y = top k s t ↔ ∀ S : Finset (Fin k), S.card = t → m ∉ S →
      ∏ i ∈ S, cc (w i) (y i) = ((s : ℝ) - 1) ^ t := by
  unfold Phi
  rw [F_neg t (fun m => cc (w m) (y m)) m (cc_ne hm)]
  have h1 : top k s t = ∑ S ∈ powersetCard t (univ.erase m), ((s : ℝ) - 1) ^ t := by
    rw [sum_const, nsmul_eq_mul, top, card_powersetCard, card_powersetCard,
      card_erase_of_mem (mem_univ m)]
    simp
  have h2 : ∀ S ∈ powersetCard t (univ.erase m),
      ∏ i ∈ S, cc (w i) (y i) ≤ ((s : ℝ) - 1) ^ t := fun S hS => by
    have := prod_cc_le hs w y S
    rwa [(mem_powersetCard.1 hS).2] at this
  rw [h1, sum_eq_sum_iff_of_le h2]
  constructor
  · intro h S hS hmS
    exact h S (mem_powersetCard.2 ⟨fun i hi => mem_erase.2 ⟨fun h => hmS (h ▸ hi), mem_univ _⟩, hS⟩)
  · intro h S hS
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 hS
    exact h S h4 fun h5 => by simpa using h3 h5

lemma top_of_adj (hs : 2 ≤ s) (t : ℕ) (w y : Word k s) (h : Adj w y) : Phi t w y = top k s t := by
  obtain ⟨m, hm, h⟩ := h
  rw [Phi_top_iff hs t w y m hm]
  intro S hS hmS
  rw [← hS, ← prod_const]
  exact prod_congr rfl fun i hi => by rw [h i fun h => hmS (h ▸ hi), cc_self]

lemma exists_set (t : ℕ) (m a : Fin k) (hma : a ≠ m) (ht : 1 ≤ t) (htk : t < k) :
    ∃ S : Finset (Fin k), S.card = t ∧ m ∉ S ∧ a ∈ S := by
  obtain ⟨S, h1, h2, h3⟩ := exists_subsuperset_card_eq
    (s := {a}) (t := (univ : Finset (Fin k)).erase m) (n := t)
    (by simpa using hma) (by simpa using ht)
    (by rw [card_erase_of_mem (mem_univ m)]; simp; omega)
  exact ⟨S, h3, fun h => by simpa using h2 h, h1 (mem_singleton_self a)⟩

lemma exists_set' (t : ℕ) (m a b : Fin k) (hma : a ≠ m) (hmb : b ≠ m) (hab : a ≠ b)
    (ht : 1 ≤ t) (htk : t + 2 ≤ k) :
    ∃ S : Finset (Fin k), S.card = t ∧ m ∉ S ∧ a ∈ S ∧ b ∉ S := by
  obtain ⟨S, h1, h2, h3⟩ := exists_subsuperset_card_eq
    (s := {a}) (t := ((univ : Finset (Fin k)).erase m).erase b) (n := t)
    (by simp [hma, hab]) (by simpa using ht)
    (by rw [card_erase_of_mem (by simp [hmb]), card_erase_of_mem (mem_univ m)]; simp; omega)
  exact ⟨S, h3, fun h => by simpa using h2 h, h1 (mem_singleton_self a), fun h => by
    simpa using h2 h⟩

lemma adj_of_top_three (hs : 3 ≤ s) (t : ℕ) (ht : 1 ≤ t) (htk : t < k) (w y : Word k s)
    (hne : w ≠ y) (h : Phi t w y = top k s t) : Adj w y := by
  obtain ⟨m, hm⟩ := Function.ne_iff.1 hne
  rw [Phi_top_iff (by omega) t w y m hm] at h
  refine ⟨m, hm, fun a ha => ?_⟩
  by_contra hcon
  obtain ⟨S, h1, h2, h3⟩ := exists_set t m a ha ht htk
  have h4 := h S h1 h2
  have h5 := prod_cc_le (by omega) w y (S.erase a)
  rw [← mul_prod_erase S _ h3, cc_ne hcon] at h4
  have hs' : (3 : ℝ) ≤ s := by exact_mod_cast hs
  rw [card_erase_of_mem h3, h1] at h5
  have h6 : |∏ i ∈ S.erase a, cc (w i) (y i)| ≤ ((s : ℝ) - 1) ^ (t - 1) := by
    rw [abs_prod, ← h1, ← card_erase_of_mem h3, ← prod_const]
    exact prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => abs_cc (by omega) _ _
  have h7 : ((s : ℝ) - 1) ^ t = ((s : ℝ) - 1) ^ (t - 1) * ((s : ℝ) - 1) := by
    rw [← pow_succ]; congr 1; omega
  have h8 : 0 < ((s : ℝ) - 1) ^ (t - 1) := pow_pos (by linarith) _
  have h9 := (abs_le.1 h6).1
  rw [h7] at h4
  nlinarith

lemma cc_two (a b : Fin 2) : cc a b = if a = b then 1 else -1 := by
  unfold cc; split_ifs <;> norm_num

lemma of_top_two (t : ℕ) (ht : 1 ≤ t) (htk : t + 2 ≤ k) (w y : Word k 2)
    (hne : w ≠ y) (h : Phi t w y = top k 2 t) : Adj w y ∨ Opp w y ∧ Even t := by
  obtain ⟨m, hm⟩ := Function.ne_iff.1 hne
  rw [Phi_top_iff le_rfl t w y m hm] at h
  have h0 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [h0, one_pow] at h
  by_cases hadj : ∀ j, j ≠ m → w j = y j
  · exact Or.inl ⟨m, hm, hadj⟩
  right
  push Not at hadj
  obtain ⟨a, ham, ha⟩ := hadj
  have hopp : Opp w y := by
    intro b hb
    have hbm : b ≠ m := fun h => hm (h ▸ hb)
    have hab : a ≠ b := fun h => ha (h ▸ hb)
    obtain ⟨S, h1, h2, h3, h4⟩ := exists_set' t m a b ham hbm hab ht htk
    have e1 := h S h1 h2
    have h5 : b ∉ S.erase a := fun h => h4 (mem_of_mem_erase h)
    have e2 := h (insert b (S.erase a)) (by
      rw [card_insert_of_notMem h5, card_erase_of_mem h3, h1]; omega) (by
      simp [hbm.symm, h2])
    rw [← mul_prod_erase S _ h3, cc_ne ha] at e1
    rw [prod_insert h5, hb, cc_self, h0] at e2
    linarith
  refine ⟨hopp, ?_⟩
  obtain ⟨S, h1, h2, -⟩ := exists_set t m a ham ht (by omega)
  have e1 := h S h1 h2
  rw [prod_congr rfl fun i _ => cc_ne (hopp i), prod_const, h1] at e1
  by_contra hcon
  rw [Nat.not_even_iff_odd] at hcon
  rw [hcon.neg_one_pow] at e1
  norm_num at e1

lemma top_of_opp (t : ℕ) (hk : 0 < k) (ht : Even t) (w y : Word k 2) (h : Opp w y) :
    Phi t w y = top k 2 t := by
  rw [Phi_top_iff le_rfl t w y ⟨0, hk⟩ (h _)]
  intro S hS _
  rw [prod_congr rfl fun i _ => cc_ne (h i), prod_const, hS, ht.neg_one_pow]
  norm_num

/-- the sign of a bit -/
noncomputable def sg (a : Fin 2) : ℝ := if a = 0 then 1 else -1

lemma cc_sg (a b : Fin 2) : cc a b = sg (a + b) := by
  rw [cc_two, sg]
  refine if_congr ?_ rfl rfl
  revert a b; decide

lemma sg_add (a b : Fin 2) : sg (a + b) = sg a * sg b := by
  revert a b
  simp [Fin.forall_fin_two, sg]

lemma sg_sum (S : Finset (Fin k)) (v : Word k 2) : ∏ i ∈ S, sg (v i) = sg (∑ i ∈ S, v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sg]
  | insert a S ha ih => rw [prod_insert ha, sum_insert ha, sg_add, ih]

lemma sg_inj {a b : Fin 2} (h : sg a = sg b) : a = b := by
  revert a b
  simp [Fin.forall_fin_two, sg]
  norm_num

/-- `t = k - 1`, two levels -/
lemma Phi_pred (t : ℕ) (ht : t + 1 = k) (w y : Word k 2) :
    Phi t w y = (if w = y then (2 : ℝ) ^ k else 0) - sg (parity w + parity y) := by
  rw [Phi, F_pred t ht, prod_one_add_cc]
  congr 1
  simp only [cc_sg]
  rw [sg_sum univ fun m => w m + y m, sum_add_distrib]
  rfl

theorem mem_pred (t l : ℕ) (ht : t + 1 = k) (hl : 1 ≤ l) (e : Equiv.Perm (Word k 2)) :
    e ∈ lpGroup k 2 t l ↔ ∀ w y, parity (e w) = parity (e y) ↔ parity w = parity y := by
  rw [mem_iff_Phi t l (by omega) hl (by norm_num)]
  refine forall₂_congr fun w y => ?_
  rw [Phi_pred t ht, Phi_pred t ht]
  simp only [e.injective.eq_iff, sub_right_inj]
  have h : ∀ a b c d : Fin 2, a + b = c + d ↔ (a = b ↔ c = d) := by decide
  rw [← h]
  exact ⟨sg_inj, fun h => by rw [h]⟩

theorem mem_full (l : ℕ) (hl : 1 ≤ l) : lpGroup k s k l = ⊤ := by
  rw [eq_top_iff]
  intro e _
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · intro x
    have : ∀ w, e w = w := by
      intro w
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact Subsingleton.elim _ _
      · exact (w ⟨0, hk⟩).elim0
    have : ⇑e = id := funext this
    rw [this]; rfl
  · rw [mem_iff_Phi k l le_rfl hl hs]
    intro w y
    simp only [Phi, F_full, prod_one_add_cc, e.injective.eq_iff]

end values

section hamming
variable {k s : ℕ}

def hd (w y : Word k s) : ℕ := (univ.filter fun i => w i ≠ y i).card

lemma hd_split (x y : Word k s) (m : Fin k) :
    hd x y = ((univ.erase m).filter fun i => x i ≠ y i).card + if x m ≠ y m then 1 else 0 := by
  unfold hd
  conv_lhs => rw [← insert_erase (mem_univ m), filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · simp

/-- two words that agree off `m`, seen from a third one -/
lemma hd_swap (x y y' : Word k s) (m : Fin k) (h : ∀ j, j ≠ m → y j = y' j) :
    hd x y + (if x m ≠ y' m then 1 else 0) = hd x y' + if x m ≠ y m then 1 else 0 := by
  rw [hd_split x y m, hd_split x y' m]
  have : ((univ.erase m).filter fun i => x i ≠ y i) = (univ.erase m).filter fun i => x i ≠ y' i :=
    filter_congr fun i hi => by rw [h i (ne_of_mem_erase hi)]
  rw [this]; omega

lemma hd_self (x : Word k s) : hd x x = 0 := by simp [hd]

lemma hd_eq_zero {x y : Word k s} (h : hd x y = 0) : x = y := by
  unfold hd at h
  rw [card_eq_zero, filter_eq_empty_iff] at h
  funext i
  simpa using h (mem_univ i)

lemma hd_tri (x y z : Word k s) : hd x z ≤ hd x y + hd y z := by
  unfold hd
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro i hi
  simp only [mem_union, mem_filter, mem_univ, true_and] at hi ⊢
  by_contra hcon
  push Not at hcon
  exact hi (hcon.1.trans hcon.2)

lemma hd_adj {x y : Word k s} (h : Adj x y) : hd x y = 1 := by
  obtain ⟨m, hm, h⟩ := h
  have := hd_swap x y x m fun j hj => (h j hj).symm
  rw [hd_self] at this
  simpa [hm] using this

lemma hd_le (e : Word k s → Word k s) (h : ∀ w y, Adj w y → Adj (e w) (e y)) (n : ℕ) :
    ∀ w y, hd w y = n → hd (e w) (e y) ≤ n := by
  induction n with
  | zero => intro w y hwy; rw [hd_eq_zero hwy, hd_self]
  | succ n ih =>
    intro w y hwy
    have hne : (univ.filter fun i => w i ≠ y i).Nonempty := card_pos.1 (by unfold hd at hwy; omega)
    obtain ⟨m, hm⟩ := hne
    have hm := (mem_filter.1 hm).2
    set z := Function.update w m (y m) with hz
    have hwz : Adj w z := ⟨m, by simpa [hz] using hm, fun j hj => by simp [hz, hj]⟩
    have h1 := hd_swap y w z m fun j hj => by simp [hz, hj]
    have hc : ∀ a b : Word k s, hd a b = hd b a := fun a b => by
      unfold hd; congr 1; ext i; simp [eq_comm]
    have h2 : hd z y = n := by
      rw [hc y w, hc y z, hwy] at h1
      have h3 : z m = y m := by simp [hz]
      rw [h3, if_neg (by simp), if_pos (Ne.symm hm)] at h1
      omega
    have := hd_tri (e w) (e z) (e y)
    have := hd_adj (h w z hwz)
    have := ih z y h2
    omega

theorem hamming_aut (hs : 2 ≤ s) (e : Equiv.Perm (Word k s))
    (h : ∀ w y, Adj (e w) (e y) ↔ Adj w y) :
    ∃ (p : Equiv.Perm (Fin k)) (a : Fin k → Equiv.Perm (Fin s)), ∀ w i, e w i = a i (w (p i)) := by
  have iso : ∀ w y, hd (e w) (e y) = hd w y := by
    intro w y
    refine le_antisymm (hd_le e (fun w y => (h w y).2) _ w y rfl) ?_
    have := hd_le e.symm (fun w y hwy => by rw [← h]; simpa using hwy) _ (e w) (e y) rfl
    simpa using this
  let z0 : Fin s := ⟨0, by omega⟩
  let z1 : Fin s := ⟨1, by omega⟩
  have h01 : z1 ≠ z0 := by simp [z0, z1]
  let o : Word k s := fun _ => z0
  let pt : Fin k → Fin s → Word k s := fun i a => Function.update o i a
  have pt0 : ∀ i, pt i z0 = o := fun i => Function.update_eq_self i o
  have ptoff : ∀ i a j, j ≠ i → pt i a j = z0 := fun i a j hj => by simp [pt, hj, o]
  have pton : ∀ i a, pt i a i = a := fun i a => by simp [pt]
  have ad : ∀ i a, a ≠ z0 → Adj o (pt i a) := fun i a ha =>
    ⟨i, by rw [pton]; exact ha.symm, fun j hj => (ptoff i a j hj).symm⟩
  -- the place that the image of `pt i a` changes
  have hq : ∀ i, ∃ m, ∀ a, a ≠ z0 → e o m ≠ e (pt i a) m ∧ ∀ j, j ≠ m → e o j = e (pt i a) j := by
    intro i
    obtain ⟨m, hm1, hm2⟩ := (h _ _).2 (ad i z1 h01)
    refine ⟨m, fun a ha => ?_⟩
    obtain ⟨m', h1, h2⟩ := (h _ _).2 (ad i a ha)
    have : m' = m := by
      by_contra hne
      have ha1 : a ≠ z1 := by
        rintro rfl
        exact h1 (hm2 m' hne)
      have h3 : Adj (pt i z1) (pt i a) := ⟨i, by rw [pton, pton]; exact ha1.symm, fun j hj => by
        rw [ptoff i _ j hj, ptoff i _ j hj]⟩
      obtain ⟨m2, h4, h5⟩ := (h _ _).2 h3
      by_cases hc : m = m2
      · exact h1 ((hm2 m' hne).trans (h5 m' (by rintro rfl; exact hne hc.symm)))
      · exact hm1 ((h2 m (Ne.symm hne)).trans (h5 m hc).symm)
    exact this ▸ ⟨h1, h2⟩
  choose q hq using hq
  have qoff : ∀ i a j, j ≠ q i → e o j = e (pt i a) j := by
    intro i a j hj
    by_cases ha : a = z0
    · rw [ha, pt0]
    · exact (hq i a ha).2 j hj
  have qinj : Function.Injective q := by
    intro i i' hii
    by_contra hne
    have h1 : hd (e (pt i z1)) (e (pt i' z1)) ≤ 1 := by
      have := hd_swap (e (pt i z1)) (e (pt i' z1)) (e (pt i z1)) (q i) fun j hj => by
        rw [← qoff i z1 j hj, ← qoff i' z1 j (hii ▸ hj)]
      rw [hd_self] at this
      split_ifs at this <;> omega
    rw [iso] at h1
    have h2 : 1 < hd (pt i z1) (pt i' z1) := by
      unfold hd
      rw [one_lt_card]
      refine ⟨i, ?_, i', ?_, hne⟩
      · simp [pton, ptoff i' z1 i hne, h01]
      · simp [pton, ptoff i z1 i' (Ne.symm hne), h01.symm]
    omega
  let α : Fin k → Fin s → Fin s := fun i a => e (pt i a) (q i)
  have αinj : ∀ i, Function.Injective (α i) := by
    intro i a b hab
    have : e (pt i a) = e (pt i b) := by
      funext j
      by_cases hj : j = q i
      · subst hj; exact hab
      · rw [← qoff i a j hj, ← qoff i b j hj]
    have := congrFun (e.injective this) i
    rwa [pton, pton] at this
  have key : ∀ w i, e w (q i) = α i (w i) := by
    intro w i
    -- the same comparison before and after `e`
    have c1 : ∀ a, hd w (pt i a) + (if w i ≠ z0 then 1 else 0) = hd w o + if w i ≠ a then 1 else 0 := by
      intro a
      have := hd_swap w (pt i a) o i fun j hj => ptoff i a j hj
      rwa [pton] at this
    have c2 : ∀ a, hd w (pt i a) + (if e w (q i) ≠ α i z0 then 1 else 0) =
        hd w o + if e w (q i) ≠ α i a then 1 else 0 := by
      intro a
      have := hd_swap (e w) (e (pt i a)) (e o) (q i) fun j hj => (qoff i a j hj).symm
      rw [iso, iso] at this
      simp only [α, pt0]
      exact this
    obtain ⟨b, hb⟩ := (Finite.injective_iff_surjective.1 (αinj i)) (e w (q i))
    have d1 := c1 b
    have d2 := c2 b
    have d3 := c1 (w i)
    have d4 := c2 (w i)
    rw [← hb] at d2 d4 ⊢
    simp only [(αinj i).ne_iff] at d2 d4
    by_cases e1 : w i = z0 <;> by_cases e2 : b = z0 <;> by_cases e3 : b = w i
    all_goals first
      | rw [e3]
      | (exfalso; simp [e1, e2, e3, Ne.symm e3, eq_comm] at d1 d2 d3 d4 <;> omega)
      | (exfalso; exact e3 (e2.trans e1.symm))
  have qb : Function.Bijective q := Finite.injective_iff_bijective.1 qinj
  refine ⟨(Equiv.ofBijective q qb).symm, fun i => Equiv.ofBijective (α ((Equiv.ofBijective q qb).symm i))
    (Finite.injective_iff_bijective.1 (αinj _)), fun w i => ?_⟩
  have h1 := key w ((Equiv.ofBijective q qb).symm i)
  rw [show q ((Equiv.ofBijective q qb).symm i) = i from (Equiv.ofBijective q qb).apply_symm_apply i] at h1
  exact h1

end hamming

section folded
variable {k : ℕ}

/-- a word with the reference column `0` in front -/
def ref (w : Word k 2) : Fin (k + 1) → Fin 2 := Fin.cons 0 w

lemma ref_zero (w : Word k 2) : ref w 0 = 0 := rfl
lemma ref_succ (w : Word k 2) (i : Fin k) : ref w i.succ = w i := rfl

lemma ref_add (v w : Word k 2) (j : Fin (k + 1)) : ref (v + w) j = ref v j + ref w j := by
  refine Fin.cases ?_ (fun i => rfl) j
  simp [ref_zero]

lemma act_eq (p : Equiv.Perm (Fin (k + 1))) (w : Word k 2) (i : Fin k) :
    act p w i = ref w (p⁻¹ i.succ) + ref w (p⁻¹ 0) := rfl

lemma add_self2 : ∀ a : Fin 2, a + a = 0 := by decide
lemma wadd_self (w : Word k 2) : w + w = 0 := by funext i; exact add_self2 _

lemma wadd_cancel (v w : Word k 2) : v + w + w = v := by rw [add_assoc, wadd_self, add_zero]

lemma ref_act (p : Equiv.Perm (Fin (k + 1))) (w : Word k 2) (j : Fin (k + 1)) :
    ref (act p w) j = ref w (p⁻¹ j) + ref w (p⁻¹ 0) := by
  refine Fin.cases ?_ (fun i => rfl) j
  rw [ref_zero, add_self2]

lemma act_mul (p q : Equiv.Perm (Fin (k + 1))) (w : Word k 2) :
    act (p * q) w = act p (act q w) := by
  funext i
  rw [act_eq, act_eq, ref_act, ref_act, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  exact (by decide : ∀ a b c : Fin 2, a + b = (a + c) + (b + c)) _ _ _

lemma act_one (w : Word k 2) : act 1 w = w := by
  funext i
  rw [act_eq]
  simp [ref_zero, ref_succ]

lemma act_add (p : Equiv.Perm (Fin (k + 1))) (v w : Word k 2) :
    act p (v + w) = act p v + act p w := by
  funext i
  rw [Pi.add_apply, act_eq, act_eq, act_eq, ref_add, ref_add]
  exact add_add_add_comm _ _ _ _

lemma act_zero (p : Equiv.Perm (Fin (k + 1))) : act p (0 : Word k 2) = 0 := by
  have := act_add p (0 : Word k 2) 0
  rw [add_zero] at this
  rw [this, wadd_self]

/-- the bit pattern with a single one -/
def dl (i j : Fin (k + 1)) : Fin 2 := if i = j then 1 else 0

/-- the `k + 1` generators: all ones, and the words with a single one -/
def nn (i : Fin (k + 1)) : Word k 2 := fun j => dl i j.succ + dl i 0

lemma ref_nn (i j : Fin (k + 1)) : ref (nn i) j = dl i j + dl i 0 := by
  refine Fin.cases ?_ (fun i => rfl) j
  rw [ref_zero, add_self2]

lemma act_nn (p : Equiv.Perm (Fin (k + 1))) (i : Fin (k + 1)) : act p (nn i) = nn (p i) := by
  have h : ∀ j, dl i (p⁻¹ j) = dl (p i) j := fun j => by
    unfold dl
    refine if_congr ?_ rfl rfl
    rw [Equiv.Perm.eq_inv_iff_eq]
  funext j
  rw [act_eq, ref_nn, ref_nn, h, h]
  exact (by decide : ∀ a b c : Fin 2, (a + c) + (b + c) = a + b) _ _ _

lemma rel4 (hk : 4 ≤ k) (a b c d : Fin (k + 1)) (h : nn a + nn b = nn c + nn d) :
    (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h1 : ∀ j, dl a j + dl b j + dl c j + dl d j = dl a 0 + dl b 0 + dl c 0 + dl d 0 := by
    intro j
    refine Fin.cases rfl (fun i => ?_) j
    have := congrFun h i
    simp only [Pi.add_apply, nn] at this
    revert this
    generalize dl a i.succ = a1; generalize dl b i.succ = b1; generalize dl c i.succ = c1
    generalize dl d i.succ = d1; generalize dl a 0 = a0; generalize dl b 0 = b0
    generalize dl c 0 = c0; generalize dl d 0 = d0
    revert a1 b1 c1 d1 a0 b0 c0 d0
    decide
  obtain ⟨u, hu⟩ : ∃ u, u ∉ ({a, b, c, d} : Finset (Fin (k + 1))) := by
    by_contra hcon
    push Not at hcon
    have h2 : (univ : Finset (Fin (k + 1))).card ≤ ({a, b, c, d} : Finset (Fin (k + 1))).card :=
      card_le_card fun x _ => hcon x
    have h3 : ({a, b, c, d} : Finset (Fin (k + 1))).card ≤ 4 := card_le_four
    simp at h2
    omega
  simp only [mem_insert, mem_singleton, not_or] at hu
  have h2 : ∀ j, dl a j + dl b j + dl c j + dl d j = 0 := by
    intro j
    rw [h1 j, ← h1 u]
    simp [dl, Ne.symm hu.1, Ne.symm hu.2.1, Ne.symm hu.2.2.1, Ne.symm hu.2.2.2]
  have ha := h2 a
  have hb := h2 b
  have hc := h2 c
  have dc : ∀ i j : Fin (k + 1), dl i j = dl j i := fun i j => by simp [dl, eq_comm]
  rw [dc b a, dc c a, dc d a] at ha
  rw [dc c b, dc d b] at hb
  rw [dc d c] at hc
  clear h h1 h2 hu dc
  unfold dl at ha hb hc
  by_cases h3 : a = b <;> by_cases h4 : a = c <;> by_cases h5 : a = d <;>
    by_cases h6 : b = c <;> by_cases h7 : b = d <;> by_cases h8 : c = d <;>
    simp_all

lemma nn_inj (hk : 4 ≤ k) : Function.Injective (nn : Fin (k + 1) → Word k 2) := by
  intro a b h
  rcases rel4 hk a b a a (by rw [h]) with h | h | h
  · exact h.1
  · exact h.2.symm
  · exact h.2.symm

/-- the neighbours in the folded cube -/
lemma nbr_iff (hk : 1 ≤ k) (w y : Word k 2) : (Adj w y ∨ Opp w y) ↔ ∃ i, y = w + nn i := by
  have h2 : ∀ a b : Fin 2, a ≠ b ↔ b = a + 1 := by decide
  constructor
  · rintro (⟨m, h1, h3⟩ | h)
    · refine ⟨m.succ, funext fun j => ?_⟩
      by_cases hj : j = m
      · subst hj
        rw [(h2 _ _).1 h1]
        simp [nn, dl]
      · rw [← h3 j hj]
        simp [nn, dl, Ne.symm hj]
    · refine ⟨0, funext fun j => ?_⟩
      rw [(h2 _ _).1 (h j)]
      simp [nn, dl, (Fin.succ_ne_zero j).symm]
  · rintro ⟨i, rfl⟩
    refine Fin.cases (Or.inr fun j => ?_) (fun m => Or.inl ⟨m, ?_, fun j hj => ?_⟩) i
    · rw [h2]; simp [nn, dl, (Fin.succ_ne_zero j).symm]
    · rw [h2]; simp [nn, dl]
    · simp [nn, dl, Ne.symm hj]

theorem folded_aut (hk : 4 ≤ k) (e : Equiv.Perm (Word k 2))
    (h : ∀ w y, (Adj w y ∨ Opp w y) → (Adj (e w) (e y) ∨ Opp (e w) (e y))) :
    ∃ (p : Equiv.Perm (Fin (k + 1))) (a : Word k 2), ∀ w, e w = a + act p w := by
  have h1 : ∀ x i, ∃ j, e (x + nn i) = e x + nn j := fun x i =>
    (nbr_iff (by omega) _ _).1 (h _ _ ((nbr_iff (by omega) _ _).2 ⟨i, rfl⟩))
  choose p hp using h1
  have inj := nn_inj hk
  have canc : ∀ a b c : Word k 2, a + b = a + c → b = c := fun a b c h => add_left_cancel h
  have pinj : ∀ x, Function.Injective (p x) := by
    intro x i j hij
    have : e (x + nn i) = e (x + nn j) := by rw [hp, hp, hij]
    exact inj (canc _ _ _ (e.injective this))
  have step : ∀ x i, p (x + nn i) = p x := by
    intro x i
    funext j
    by_cases hij : j = i
    · subst hij
      have h2 := hp (x + nn j) j
      rw [wadd_cancel, hp x j] at h2
      have h3 : e x + (nn (p x j) + nn (p (x + nn j) j)) = e x + 0 := by
        rw [← add_assoc, ← h2, add_zero]
      have h4 := canc _ _ _ h3
      apply inj
      rw [← wadd_cancel (nn (p (x + nn j) j)) (nn (p x j)), add_comm (nn (p (x + nn j) j)), h4,
        zero_add]
    · have h2 : e (x + nn i + nn j) = e x + (nn (p x i) + nn (p (x + nn i) j)) := by
        rw [hp, hp, add_assoc]
      have h3 : e (x + nn i + nn j) = e x + (nn (p x j) + nn (p (x + nn j) i)) := by
        rw [add_right_comm, hp, hp, add_assoc]
      rcases rel4 hk _ _ _ _ (canc _ _ _ (h2.symm.trans h3)) with h4 | h4 | h4
      · exfalso
        rw [← h4.1, wadd_self, add_zero] at h2
        have h5 := e.injective h2
        rw [add_assoc] at h5
        have h6 : nn i + nn j = 0 := by
          have : x + (nn i + nn j) = x + 0 := by rw [h5, add_zero]
          exact canc _ _ _ this
        apply hij
        apply inj
        rw [← wadd_cancel (nn j) (nn i), add_comm (nn j), h6, zero_add]
      · exact absurd (pinj x h4.1).symm hij
      · exact h4.2
  let P : Equiv.Perm (Fin (k + 1)) :=
    Equiv.ofBijective (p 0) (Finite.injective_iff_bijective.1 (pinj 0))
  have all : ∀ S : Finset (Fin k), p (∑ i ∈ S, nn i.succ) = p 0 ∧
      e (∑ i ∈ S, nn i.succ) = e 0 + act P (∑ i ∈ S, nn i.succ) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [act_zero]
    | insert a S ha ih =>
      rw [sum_insert ha, add_comm (nn a.succ)]
      refine ⟨(step _ _).trans ih.1, ?_⟩
      rw [hp, ih.1, ih.2, act_add, act_nn, add_assoc]
      rfl
  refine ⟨P, e 0, fun w => ?_⟩
  have hw : w = ∑ i ∈ univ.filter (fun i => w i = 1), nn i.succ := by
    funext j
    rw [Finset.sum_apply]
    have : ∀ i : Fin k, nn i.succ j = if i = j then 1 else 0 := by
      intro i; simp [nn, dl]
    simp only [this, sum_ite_eq', mem_filter, mem_univ, true_and]
    split_ifs with h
    · exact h
    · revert h; generalize w j = a; revert a; decide
  rw [hw]
  exact (all _).2

end folded

section invariance
variable {k s : ℕ}

lemma F_comp (t : ℕ) (f : Fin k → ℝ) (p : Equiv.Perm (Fin k)) : F t (f ∘ p) = F t f := by
  unfold F
  refine Fintype.sum_equiv p.finsetCongr _ _ fun S => ?_
  simp [Equiv.finsetCongr_apply, card_map, prod_map]

lemma Phi_natural (t : ℕ) (e : Equiv.Perm (Word k s)) (p : Equiv.Perm (Fin k))
    (a : Fin k → Equiv.Perm (Fin s)) (h : ∀ w i, e w i = a i (w (p i))) (w y : Word k s) :
    Phi t (e w) (e y) = Phi t w y := by
  unfold Phi
  rw [← F_comp t (fun m => cc (w m) (y m)) p]
  congr 1
  funext m
  simp only [h, Function.comp_apply, cc, (a m).injective.eq_iff]

/-- the same sum over the even sets of the `k + 1` columns -/
noncomputable def Ev (t : ℕ) (v : Fin (k + 1) → Fin 2) : ℝ :=
  ∑ T : Finset (Fin (k + 1)), if Even T.card ∧ T.card ≤ t then ∏ m ∈ T, sg (v m) else 0

lemma F_Ev (t : ℕ) (ht : Even t) (v : Word k 2) : F t (fun m => sg (v m)) = Ev t (ref v) := by
  unfold F Ev
  have h1 : (univ : Finset (Finset (Fin (k + 1)))) =
      (insert 0 ((univ : Finset (Fin k)).map (Fin.succEmb k))).powerset := by
    rw [← powerset_univ, Fin.univ_succ, cons_eq_insert]
    rfl
  have h0 : (0 : Fin (k + 1)) ∉ (univ : Finset (Fin k)).map (Fin.succEmb k) := by
    simp [Fin.succ_ne_zero]
  rw [h1, sum_powerset_insert h0, ← sum_add_distrib]
  refine (sum_bij (fun (S : Finset (Fin k)) _ => S.map (Fin.succEmb k)) (fun S _ => ?_)
    (fun S _ T _ h => map_injective _ h) (fun T hT => ?_) (fun S _ => ?_))
  · exact mem_powerset.2 (map_subset_map.2 (subset_univ S))
  · obtain ⟨S, -, hS⟩ := subset_map_iff.1 (mem_powerset.1 hT)
    exact ⟨S, mem_univ _, hS.symm⟩
  · have h2 : (0 : Fin (k + 1)) ∉ S.map (Fin.succEmb k) := by simp [Fin.succ_ne_zero]
    rw [card_insert_of_notMem h2, prod_insert h2, card_map, prod_map]
    have h3 : sg (ref v 0) = 1 := by simp [ref_zero, sg]
    have h4 : ∀ m, sg (ref v (Fin.succEmb k m)) = sg (v m) := fun m => rfl
    simp only [h3, h4, one_mul]
    rcases Nat.even_or_odd S.card with h | h
    · have h5 : ¬ Even (S.card + 1) := by rw [Nat.even_add_one]; exact not_not.2 h
      simp [h, h5]
    · have h5 : Even (S.card + 1) := h.add_one
      have h6 : ¬ Even S.card := Nat.not_even_iff_odd.2 h
      have h7 : S.card + 1 ≤ t ↔ S.card ≤ t := by
        refine ⟨fun h => by omega, fun h8 => ?_⟩
        rcases h8.lt_or_eq with h9 | h9
        · exact h9
        · exact absurd (h9 ▸ ht) h6
      simp [h5, h6, h7]

lemma Ev_shift (t : ℕ) (v : Fin (k + 1) → Fin 2) (p : Equiv.Perm (Fin (k + 1))) (c : Fin 2) :
    Ev t (fun j => v (p j) + c) = Ev t v := by
  unfold Ev
  refine Fintype.sum_equiv p.finsetCongr _ _ fun T => ?_
  simp only [Equiv.finsetCongr_apply, card_map, prod_map]
  by_cases h : Even T.card ∧ T.card ≤ t
  · rw [if_pos h, if_pos h]
    simp only [sg_add, prod_mul_distrib, prod_const]
    have : sg c ^ T.card = 1 := by
      unfold sg
      split_ifs
      · simp
      · exact h.1.neg_one_pow
    rw [this, mul_one]
    rfl
  · rw [if_neg h, if_neg h]

lemma Phi_act (t : ℕ) (ht : Even t) (e : Equiv.Perm (Word k 2)) (p : Equiv.Perm (Fin (k + 1)))
    (a : Word k 2) (h : ∀ w, e w = a + act p w) (w y : Word k 2) :
    Phi t (e w) (e y) = Phi t w y := by
  have h1 : ∀ w y : Word k 2, Phi t w y = Ev t (ref (w + y)) := by
    intro w y
    rw [← F_Ev t ht]
    unfold Phi
    congr 1
    funext m
    exact cc_sg _ _
  rw [h1, h1]
  have h2 : e w + e y = act p (w + y) := by
    rw [h, h, act_add, add_add_add_comm, wadd_self, zero_add]
  rw [h2]
  have h3 : ref (act p (w + y)) = fun j => ref (w + y) (p⁻¹ j) + ref (w + y) (p⁻¹ 0) :=
    funext fun j => ref_act p _ j
  rw [h3, Ev_shift]

end invariance

section groups
variable {k s : ℕ}

lemma iso_of {H X : Type*} [Group H] (G : Subgroup (Equiv.Perm X)) (Ψ : H →* Equiv.Perm X)
    (hi : Function.Injective Ψ) (hG : ∀ e, e ∈ G ↔ ∃ g, Ψ g = e) : Nonempty (G ≃* H) := by
  have : G = Ψ.range := by
    ext e; rw [hG, MonoidHom.mem_range]
  rw [this]
  exact ⟨(MonoidHom.ofInjective hi).symm⟩

/-- the wreath product acts on words -/
def wreathHom (k s : ℕ) : Wreath k s →* Equiv.Perm (Word k s) :=
  letI : MulAction (Wreath k s) (Word k s) :=
    { smul := fun g w => fun i => g.left i (w (g.right⁻¹ i))
      one_smul := fun w => rfl
      mul_smul := fun g h w => by
        funext i
        change (g * h).left i (w ((g * h).right⁻¹ i)) =
          g.left i (h.left (g.right⁻¹ i) (w (h.right⁻¹ (g.right⁻¹ i))))
        rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right, mul_inv_rev]
        rfl }
  MulAction.toPermHom _ _

lemma wreathHom_apply (g : Wreath k s) (w : Word k s) (i : Fin k) :
    wreathHom k s g w i = g.left i (w (g.right⁻¹ i)) := rfl

lemma wreathHom_inj (hs : 2 ≤ s) : Function.Injective (wreathHom k s) := by
  intro g h hgh
  have h1 : ∀ (w : Word k s) (i : Fin k), g.left i (w (g.right⁻¹ i)) = h.left i (w (h.right⁻¹ i)) := by
    intro w i
    rw [← wreathHom_apply, ← wreathHom_apply, hgh]
  have h2 : ∀ i, g.left i = h.left i := fun i => Equiv.ext fun a => h1 (fun _ => a) i
  have h3 : g.right⁻¹ = h.right⁻¹ := by
    refine Equiv.ext fun i => ?_
    by_contra hne
    have := h1 (fun j => if j = g.right⁻¹ i then ⟨1, by omega⟩ else ⟨0, by omega⟩) i
    rw [h2] at this
    have := (h.left i).injective this
    rw [if_pos rfl, if_neg (Ne.symm hne)] at this
    simp at this
  exact SemidirectProduct.ext (funext h2) (inv_injective h3)

lemma wreath_range (e : Equiv.Perm (Word k s)) :
    (∃ (p : Equiv.Perm (Fin k)) (a : Fin k → Equiv.Perm (Fin s)), ∀ w i, e w i = a i (w (p i))) ↔
      ∃ g, wreathHom k s g = e := by
  constructor
  · rintro ⟨p, a, h⟩
    refine ⟨⟨a, p⁻¹⟩, Equiv.ext fun w => funext fun i => ?_⟩
    rw [wreathHom_apply, h, inv_inv]
  · rintro ⟨g, rfl⟩
    exact ⟨g.right⁻¹, g.left, fun w i => rfl⟩

/-- the group `S_2 ^ k : S_(k + 1)` acts on binary words -/
def columnHom (k : ℕ) : ColumnGroup k →* Equiv.Perm (Word k 2) :=
  letI : MulAction (ColumnGroup k) (Word k 2) :=
    { smul := fun g w => g.left.toAdd + act g.right w
      one_smul := fun w => by
        change (0 : Word k 2) + act 1 w = w
        rw [act_one, zero_add]
      mul_smul := fun g h w => by
        change (g * h).left.toAdd + act (g * h).right w =
          g.left.toAdd + act g.right (h.left.toAdd + act h.right w)
        rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right, act_mul, act_add, ← add_assoc]
        rfl }
  MulAction.toPermHom _ _

lemma columnHom_apply (g : ColumnGroup k) (w : Word k 2) :
    columnHom k g w = g.left.toAdd + act g.right w := rfl

lemma columnHom_inj (hk : 4 ≤ k) : Function.Injective (columnHom k) := by
  intro g h hgh
  have h1 : ∀ w : Word k 2, g.left.toAdd + act g.right w = h.left.toAdd + act h.right w := by
    intro w
    rw [← columnHom_apply, ← columnHom_apply, hgh]
  have h2 : g.left.toAdd = h.left.toAdd := by
    have := h1 0
    rwa [act_zero, act_zero, add_zero, add_zero] at this
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective h2) (Equiv.ext fun i => ?_)
  have := h1 (nn i)
  rw [h2, act_nn, act_nn] at this
  exact nn_inj hk (add_left_cancel this)

lemma column_range (e : Equiv.Perm (Word k 2)) :
    (∃ (p : Equiv.Perm (Fin (k + 1))) (a : Word k 2), ∀ w, e w = a + act p w) ↔
      ∃ g, columnHom k g = e := by
  constructor
  · rintro ⟨p, a, h⟩
    refine ⟨⟨Multiplicative.ofAdd a, p⟩, Equiv.ext fun w => ?_⟩
    rw [columnHom_apply, h]; rfl
  · rintro ⟨g, rfl⟩
    exact ⟨g.right, g.left.toAdd, fun w => rfl⟩

/-- the imprimitive action of the wreath product on `m` blocks of size `n` -/
def blockHom (m n : ℕ) : Wreath m n →* Equiv.Perm (Fin m × Fin n) :=
  letI : MulAction (Wreath m n) (Fin m × Fin n) :=
    { smul := fun g x => (g.right x.1, g.left (g.right x.1) x.2)
      one_smul := fun x => rfl
      mul_smul := fun g h x => by
        change ((g * h).right x.1, (g * h).left ((g * h).right x.1) x.2) =
          (g.right (h.right x.1), g.left (g.right (h.right x.1)) (h.left (h.right x.1) x.2))
        rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right]
        have : (g.left * (permCopies m n g.right) h.left) ((g.right * h.right) x.1) =
            g.left (g.right (h.right x.1)) * h.left (g.right⁻¹ (g.right (h.right x.1))) := rfl
        rw [this, show g.right⁻¹ (g.right (h.right x.1)) = h.right x.1 from g.right.symm_apply_apply _]
        rfl }
  MulAction.toPermHom _ _

lemma blockHom_apply (m n : ℕ) (g : Wreath m n) (x : Fin m × Fin n) :
    blockHom m n g x = (g.right x.1, g.left (g.right x.1) x.2) := rfl

lemma blockHom_inj (m n : ℕ) (hn : 1 ≤ n) : Function.Injective (blockHom m n) := by
  intro g h hgh
  have h1 : ∀ x : Fin m × Fin n, (g.right x.1, g.left (g.right x.1) x.2) = (h.right x.1, h.left (h.right x.1) x.2) := by
    intro x
    rw [← blockHom_apply, ← blockHom_apply, hgh]
  have h2 : g.right = h.right := Equiv.ext fun i => congrArg Prod.fst (h1 (i, ⟨0, hn⟩))
  refine SemidirectProduct.ext (funext fun i => Equiv.ext fun a => ?_) h2
  have := congrArg Prod.snd (h1 (g.right⁻¹ i, a))
  simp only [← h2] at this
  rw [show g.right (g.right⁻¹ i) = i from g.right.apply_symm_apply i] at this
  exact this

lemma block_range (m n : ℕ) (hn : 1 ≤ n) (e : Equiv.Perm (Fin m × Fin n)) :
    (∀ x y, (e x).1 = (e y).1 ↔ x.1 = y.1) ↔ ∃ g, blockHom m n g = e := by
  constructor
  · intro h
    let z : Fin n := ⟨0, hn⟩
    let π : Fin m → Fin m := fun i => (e (i, z)).1
    have hπ : ∀ x, (e x).1 = π x.1 := fun x => (h x (x.1, z)).2 rfl
    have πi : Function.Injective π := fun i j hij => (h (i, z) (j, z)).1 hij
    let P : Equiv.Perm (Fin m) := Equiv.ofBijective π (Finite.injective_iff_bijective.1 πi)
    let f : Fin m → Fin n → Fin n := fun i a => (e (P⁻¹ i, a)).2
    have fi : ∀ i, Function.Injective (f i) := by
      intro i a b hab
      have : e (P⁻¹ i, a) = e (P⁻¹ i, b) := Prod.ext ((h (P⁻¹ i, a) (P⁻¹ i, b)).2 rfl) hab
      exact congrArg Prod.snd (e.injective this)
    refine ⟨⟨fun i => Equiv.ofBijective (f i) (Finite.injective_iff_bijective.1 (fi i)), P⟩,
      Equiv.ext fun x => ?_⟩
    rw [blockHom_apply]
    refine Prod.ext (hπ x).symm ?_
    change (e (P⁻¹ (P x.1), x.2)).2 = (e x).2
    rw [show P⁻¹ (P x.1) = x.1 from P.symm_apply_apply _]
  · rintro ⟨g, rfl⟩ x y
    rw [blockHom_apply, blockHom_apply]
    exact g.right.injective.eq_iff

/-- binary words, split by parity -/
def parEquiv (n : ℕ) : Word (n + 1) 2 ≃ Fin 2 × Word n 2 where
  toFun w := (parity w, Fin.tail w)
  invFun x := Fin.cons (x.1 + parity x.2) x.2
  left_inv w := by
    refine funext fun j => Fin.cases ?_ (fun i => rfl) j
    change parity w + parity (Fin.tail w) = w 0
    have : parity w = w 0 + parity (Fin.tail w) := Fin.sum_univ_succ w
    rw [this, add_assoc, add_self2, add_zero]
  right_inv x := by
    refine Prod.ext ?_ (Fin.tail_cons (α := fun _ => Fin 2) (x.1 + parity x.2) x.2)
    change parity (Fin.cons (x.1 + parity x.2) x.2 : Word (n + 1) 2) = x.1
    have : parity (Fin.cons (x.1 + parity x.2) x.2 : Word (n + 1) 2) =
        (x.1 + parity x.2) + parity x.2 := by
      unfold parity
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
    rw [this, add_assoc, add_self2, add_zero]

theorem pred_iso (t l n : ℕ) (ht : t = n) (hl : 1 ≤ l) :
    Nonempty (lpGroup (n + 1) 2 t l ≃* Wreath 2 (2 ^ n)) := by
  have hc : Fintype.card (Word n 2) = 2 ^ n := by simp
  let ε : Word (n + 1) 2 ≃ Fin 2 × Fin (2 ^ n) :=
    (parEquiv n).trans ((Equiv.refl _).prodCongr (Fintype.equivFinOfCardEq hc))
  have hε : ∀ w, (ε w).1 = parity w := fun w => rfl
  let c : Equiv.Perm (Fin 2 × Fin (2 ^ n)) ≃* Equiv.Perm (Word (n + 1) 2) := ε.symm.permCongrHom
  have hcap : ∀ e w, c e w = ε.symm (e (ε w)) := fun e w => rfl
  refine iso_of _ (c.toMonoidHom.comp (blockHom 2 (2 ^ n)))
    (c.injective.comp (blockHom_inj _ _ Nat.one_le_two_pow)) fun e => ?_
  rw [mem_pred t l (by omega) hl]
  have h1 : (∃ g, (c.toMonoidHom.comp (blockHom 2 (2 ^ n))) g = e) ↔
      ∃ g, blockHom 2 (2 ^ n) g = c.symm e := by
    refine exists_congr fun g => ?_
    rw [MulEquiv.eq_symm_apply]; rfl
  rw [h1, ← block_range _ _ Nat.one_le_two_pow]
  have h2 : ∀ x, c.symm e x = ε (e (ε.symm x)) := fun x => rfl
  simp only [h2, hε]
  constructor
  · intro h x y
    rw [h, ← hε, ← hε, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · intro h w y
    have := h (ε w) (ε y)
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hε, hε] at this

end groups

lemma adj_ne {k s : ℕ} {w y : Word k s} (h : Adj w y) : w ≠ y := by
  obtain ⟨m, hm, -⟩ := h
  exact fun h => hm (congrFun h m)

theorem case_wreath (k s t l : ℕ) (ht : 1 ≤ t) (htk : t < k) (hl : 1 ≤ l)
    (h : 3 ≤ s ∨ (s = 2 ∧ Odd t ∧ t + 2 ≤ k)) (e : Equiv.Perm (Word k s)) :
    e ∈ lpGroup k s t l ↔ ∃ (p : Equiv.Perm (Fin k)) (a : Fin k → Equiv.Perm (Fin s)),
      ∀ w i, e w i = a i (w (p i)) := by
  have hs : 2 ≤ s := by omega
  rw [mem_iff_Phi t l htk.le hl (by omega)]
  constructor
  · intro he
    have key : ∀ w y : Word k s, Adj w y ↔ w ≠ y ∧ Phi t w y = top k s t := by
      intro w y
      refine ⟨fun h => ⟨adj_ne h, top_of_adj hs t w y h⟩, fun ⟨h1, h2⟩ => ?_⟩
      rcases h with h | ⟨rfl, h3, h4⟩
      · exact adj_of_top_three h t ht htk w y h1 h2
      · rcases of_top_two t ht h4 w y h1 h2 with h5 | h5
        · exact h5
        · exact absurd h5.2 (Nat.not_even_iff_odd.2 h3)
    refine hamming_aut hs e fun w y => ?_
    rw [key, key, he, e.injective.ne_iff]
  · rintro ⟨p, a, h⟩ w y
    exact Phi_natural t e p a h w y

theorem case_column (k t l : ℕ) (ht : 1 ≤ t) (htk : t + 2 ≤ k) (hl : 1 ≤ l) (h : Even t)
    (e : Equiv.Perm (Word k 2)) :
    e ∈ lpGroup k 2 t l ↔ ∃ (p : Equiv.Perm (Fin (k + 1))) (a : Word k 2),
      ∀ w, e w = a + act p w := by
  have hk : 4 ≤ k := by obtain ⟨r, hr⟩ := h; omega
  rw [mem_iff_Phi t l (by omega) hl (by norm_num)]
  constructor
  · intro he
    refine folded_aut hk e fun w y hwy => ?_
    have h1 : w ≠ y ∧ Phi t w y = top k 2 t := by
      rcases hwy with h1 | h1
      · exact ⟨adj_ne h1, top_of_adj le_rfl t w y h1⟩
      · exact ⟨fun h2 => h1 ⟨0, by omega⟩ (congrFun h2 _), top_of_opp t (by omega) h w y h1⟩
    rw [← he, ← e.injective.ne_iff] at h1
    exact (of_top_two t ht htk _ _ h1.1 h1.2).imp_right And.left
  · rintro ⟨p, a, h1⟩ w y
    exact Phi_act t h e p a h1 w y

theorem final :
    (∀ k s t l : ℕ, 1 ≤ t → t < k → 1 ≤ l → (3 ≤ s ∨ (s = 2 ∧ Odd t ∧ t + 2 ≤ k)) →
      (∀ e : Equiv.Perm (Word k s), e ∈ lpGroup k s t l ↔
        ∃ (p : Equiv.Perm (Fin k)) (a : Fin k → Equiv.Perm (Fin s)),
          ∀ w i, e w i = a i (w (p i))) ∧
      Nonempty (lpGroup k s t l ≃* Wreath k s)) ∧
    (∀ k t l : ℕ, 1 ≤ t → t + 2 ≤ k → 1 ≤ l → Even t →
      (∀ e : Equiv.Perm (Word k 2), e ∈ lpGroup k 2 t l ↔
        ∃ (p : Equiv.Perm (Fin (k + 1))) (a : Word k 2), ∀ w, e w = a + act p w) ∧
      Nonempty (lpGroup k 2 t l ≃* ColumnGroup k)) ∧
    (∀ k t l : ℕ, 1 ≤ t → t + 1 = k → 1 ≤ l →
      (∀ e : Equiv.Perm (Word k 2), e ∈ lpGroup k 2 t l ↔
        ∀ w y, parity (e w) = parity (e y) ↔ parity w = parity y) ∧
      Nonempty (lpGroup k 2 t l ≃* Wreath 2 (2 ^ (k - 1)))) ∧
    (∀ k s l : ℕ, 1 ≤ l → lpGroup k s k l = ⊤) := by
  refine ⟨fun k s t l ht htk hl h => ⟨case_wreath k s t l ht htk hl h, ?_⟩,
    fun k t l ht htk hl h => ⟨case_column k t l ht htk hl h, ?_⟩,
    fun k t l _ htk hl => ⟨mem_pred t l htk hl, ?_⟩, fun k s l hl => mem_full l hl⟩
  · exact iso_of _ (wreathHom k s) (wreathHom_inj (by omega)) fun e =>
      (case_wreath k s t l ht htk hl h e).trans (wreath_range e)
  · have hk : 4 ≤ k := by obtain ⟨r, hr⟩ := h; omega
    exact iso_of _ (columnHom k) (columnHom_inj hk) fun e =>
      (case_column k t l ht htk hl h e).trans (column_range e)
  · subst htk
    exact pred_iso t l t rfl hl

end OMA.P_arxiv_2104_11006_c2

open OMA.S_arxiv_2104_11006_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11006_c2.main := by
  exact OMA.P_arxiv_2104_11006_c2.final
