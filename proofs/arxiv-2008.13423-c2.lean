import OMAStatements.S_arxiv_2008_13423_c2
import Mathlib

/-!
# Proof: the normalizer chain in the Sylow 2-subgroup of Sym(2 ^ n)

A map on binary words is written `x_i -> x_i + e_i(x)`, where `e_i` is a polynomial over `ZMod 2`. The monomial
`x^I` has the weight `wt I`, the sum of the letter numbers in `I` (counted from 1). `G n s` is the set of the maps for
which `e_i` uses only letters before `i` and only monomials with at most one letter or with `wt I + s <= i`.

1. `G n s` is a group, since substituting such a map keeps weights (`compU`), and it normalizes `G n (s + 1)`, since
   the difference `f(e x) - f(x)` loses at least one unit of weight (`compD`, `le_norm`).
2. A permutation `h` that normalizes `G n (s + 1)` keeps the first difference of two words, by comparing the sizes of
   orbits on pairs (`norm_Tri`), so it is triangular. Its part at `i < n` is read off from the conjugate of
   `x_(i+1) -> x_(i+1) + x_i` (`low`), and its last part from the changes `x_b -> x_b + x_(b-1)` and
   `x_1 -> x_1 + 1` (`top`). So `h` is in `G n s` when `s + 3 <= n` (`norm_eq`).
3. The chain is therefore `N_k = G n (n - 2 - k)` (`chain_eq`), and the monomials that are new at step `k` correspond
   to the partitions of `1, ..., k + 2` into at least two distinct parts (`card_b`, `card_step`, `sum_b`).

The description of `N_k` in step 3 is from arXiv:2009.11149, where it is written with rigid commutators.
-/

namespace OMA.P_arxiv_2008_13423_c2

open Finset OMA.S_arxiv_2008_13423_c2

variable {n : ℕ}

abbrev Fn (n : ℕ) := Word n → ZMod 2

def mono (I : Finset (Fin n)) : Fn n := fun x => ∏ i ∈ I, x i
def ind (K : Finset (Fin n)) : Word n := fun i => if i ∈ K then 1 else 0
def coef (I : Finset (Fin n)) : Fn n →ₗ[ZMod 2] ZMod 2 := ∑ K ∈ I.powerset, LinearMap.proj (ind K)
def wt (I : Finset (Fin n)) : ℕ := ∑ i ∈ I, (i.val + 1)

theorem z2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
theorem z2ne {a b : ZMod 2} (h : a ≠ b) : a = b + 1 := by revert a b; decide

theorem coef_apply (I : Finset (Fin n)) (f : Fn n) : coef I f = ∑ K ∈ I.powerset, f (ind K) := by
  simp [coef]

theorem mono_apply (I : Finset (Fin n)) (x : Word n) :
    mono I x = if ∀ i ∈ I, x i = 1 then 1 else 0 := by
  unfold mono
  split_ifs with h
  · exact Finset.prod_eq_one h
  · push Not at h
    obtain ⟨i, hi, hx⟩ := h
    exact Finset.prod_eq_zero hi ((z2 (x i)).resolve_right hx)

theorem mono_ind (I K : Finset (Fin n)) : mono I (ind K) = if I ⊆ K then 1 else 0 := by
  rw [mono_apply]
  congr 1
  simp [ind, Finset.subset_iff]

theorem sum_pow (I J : Finset (Fin n)) :
    ∑ K ∈ I.powerset, (if J ⊆ K then (1 : ZMod 2) else 0) = if I = J then 1 else 0 := by
  rw [Finset.sum_boole]
  have : I.powerset.filter (fun K => J ⊆ K) = Finset.Icc J I := by
    ext K; simp [and_comm]
  rw [this]
  by_cases h : J ⊆ I
  · rw [Finset.card_Icc_finset h]
    by_cases e : I = J
    · simp [e]
    · rw [if_neg e]
      have : J.card < I.card := Finset.card_lt_card (h.ssubset_of_ne (Ne.symm e))
      have h2 : I.card - J.card ≠ 0 := by omega
      push_cast
      have : (2 : ZMod 2) = 0 := by decide
      rw [this, zero_pow h2]
  · rw [Finset.Icc_eq_empty h, if_neg (by rintro rfl; exact h le_rfl)]
    simp

theorem coef_mono (I J : Finset (Fin n)) : coef I (mono J) = if I = J then 1 else 0 := by
  rw [coef_apply, ← sum_pow]
  exact Finset.sum_congr rfl fun K _ => mono_ind J K

theorem word_ind (x : Word n) : x = ind (univ.filter fun i => x i = 1) := by
  ext i
  rcases z2 (x i) with h | h <;> simp [ind, h]

theorem expand (f : Fn n) : f = ∑ I, coef I f • mono I := by
  ext x
  rw [word_ind x]
  generalize (univ.filter fun i => x i = 1) = S
  rw [Finset.sum_apply]
  have : ∀ I : Finset (Fin n), (coef I f • mono I) (ind S)
      = ∑ K, if K ⊆ I ∧ I ⊆ S then f (ind K) else 0 := by
    intro I
    rw [Pi.smul_apply, mono_ind, coef_apply, smul_eq_mul]
    by_cases h : I ⊆ S
    · simp only [h, if_true, mul_one, and_true]
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
    · simp [h]
  simp only [this]
  rw [Finset.sum_comm]
  have h2 : ∀ K : Finset (Fin n), (∑ I, if K ⊆ I ∧ I ⊆ S then f (ind K) else 0)
      = if S = K then f (ind K) else 0 := by
    intro K
    have := congrArg (fun t => t * f (ind K)) (sum_pow S K)
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_mul] at this
    rw [← this, ← Finset.sum_subset (Finset.subset_univ S.powerset)]
    · refine Finset.sum_congr rfl fun I hI => ?_
      simp [Finset.mem_powerset.1 hI]
    · intro I _ hI
      rw [Finset.mem_powerset] at hI
      simp [hI]
  simp only [h2]
  simp

def U (P : Finset (Fin n) → Prop) : Submodule (ZMod 2) (Fn n) where
  carrier := {f | ∀ I, ¬ P I → coef I f = 0}
  zero_mem' := fun I _ => map_zero _
  add_mem' := fun {f g} hf hg I h => by rw [map_add, hf I h, hg I h, add_zero]
  smul_mem' := fun c f hf I h => by rw [map_smul, hf I h, smul_zero]

theorem mem_U {P : Finset (Fin n) → Prop} {f : Fn n} : f ∈ U P ↔ ∀ I, ¬ P I → coef I f = 0 := Iff.rfl

theorem mono_mem {P : Finset (Fin n) → Prop} {I : Finset (Fin n)} (h : P I) : mono I ∈ U P := by
  intro J hJ
  rw [coef_mono, if_neg]
  rintro rfl
  exact hJ h

theorem U_mono {P Q : Finset (Fin n) → Prop} (h : ∀ I, P I → Q I) {f : Fn n} (hf : f ∈ U P) :
    f ∈ U Q := fun I hI => hf I fun k => hI (h I k)

theorem U_and {P Q R : Finset (Fin n) → Prop} (h : ∀ I, P I → Q I → R I) {f : Fn n}
    (hf : f ∈ U P) (hg : f ∈ U Q) : f ∈ U R := by
  intro I hI
  by_cases hP : P I
  · exact hg I fun k => hI (h I hP k)
  · exact hf I hP

theorem U_map {P Q : Finset (Fin n) → Prop} (L : Fn n →ₗ[ZMod 2] Fn n)
    (h : ∀ I, P I → L (mono I) ∈ U Q) {f : Fn n} (hf : f ∈ U P) : L f ∈ U Q := by
  rw [expand f, map_sum]
  refine Submodule.sum_mem _ fun I _ => ?_
  rw [map_smul]
  by_cases hP : P I
  · exact Submodule.smul_mem _ _ (h I hP)
  · rw [hf I hP, zero_smul]; exact Submodule.zero_mem _

theorem mono_mul (I J : Finset (Fin n)) : mono I * mono J = mono (I ∪ J) := by
  ext x
  rw [Pi.mul_apply, mono_apply, mono_apply, mono_apply]
  have e : (∀ i ∈ I ∪ J, x i = 1) ↔ (∀ i ∈ I, x i = 1) ∧ ∀ i ∈ J, x i = 1 := by
    simp only [Finset.mem_union, or_imp, forall_and]
  rw [if_congr e rfl rfl]
  rcases em (∀ i ∈ I, x i = 1) with hp | hp <;> rcases em (∀ i ∈ J, x i = 1) with hq | hq
  · rw [if_pos hp, if_pos hq, if_pos ⟨hp, hq⟩, mul_one]
  · rw [if_neg hq, if_neg (fun k : _ ∧ _ => hq k.2), mul_zero]
  · rw [if_neg hp, if_neg (fun k : _ ∧ _ => hp k.1), zero_mul]
  · rw [if_neg hp, if_neg (fun k : _ ∧ _ => hp k.1), zero_mul]

theorem U_mul {P Q R : Finset (Fin n) → Prop} (h : ∀ I J, P I → Q J → R (I ∪ J)) {f g : Fn n}
    (hf : f ∈ U P) (hg : g ∈ U Q) : f * g ∈ U R := by
  refine U_map (P := P) (LinearMap.mulRight (ZMod 2) g) (fun I hI => ?_) hf
  refine U_map (P := Q) (LinearMap.mulLeft (ZMod 2) (mono I)) (fun J hJ => ?_) hg
  rw [LinearMap.mulLeft_apply, mono_mul]
  exact mono_mem (h I J hI hJ)

theorem wt_union (I J : Finset (Fin n)) : wt (I ∪ J) ≤ wt I + wt J := by
  unfold wt
  rw [← Finset.sum_union_inter]
  exact Nat.le_add_right _ _

/-- functions of weight at most `d - c` -/
abbrev FS (n c d : ℕ) := U (fun I : Finset (Fin n) => wt I + c ≤ d)

theorem FS_mul {c d a : ℕ} {f g : Fn n} (hf : f ∈ FS n 0 a) (hg : g ∈ FS n c d) :
    f * g ∈ FS n c (a + d) := by
  refine U_mul (fun I J hI hJ => ?_) hf hg
  have := wt_union I J
  omega

def X (j : Fin n) : Fn n := fun x => x j

theorem X_eq (j : Fin n) : X j = mono {j} := by ext x; simp [X, mono]

theorem wt_single (j : Fin n) : wt {j} = j.val + 1 := by simp [wt]

theorem X_FS (j : Fin n) : X j ∈ FS n 0 (j.val + 1) := by
  rw [X_eq]; exact mono_mem (by rw [wt_single])

def lt (i : Fin n) (I : Finset (Fin n)) : Prop := ∀ j ∈ I, j < i

theorem lt_mul {i : Fin n} {f g : Fn n} (hf : f ∈ U (lt i)) (hg : g ∈ U (lt i)) : f * g ∈ U (lt i) :=
  U_mul (fun I J hI hJ j hj => (Finset.mem_union.1 hj).elim (hI j) (hJ j)) hf hg

theorem one_mem_lt (i : Fin n) : (1 : Fn n) ∈ U (lt i) := by
  have : (1 : Fn n) = mono ∅ := by ext; simp [mono]
  rw [this]; exact mono_mem (fun j hj => absurd hj (Finset.notMem_empty j))

theorem prod_lt {i : Fin n} (I : Finset (Fin n)) (F : Fin n → Fn n) (h : ∀ j ∈ I, F j ∈ U (lt i)) :
    ∏ j ∈ I, F j ∈ U (lt i) :=
  Finset.prod_induction F (· ∈ U (lt i)) (fun _ _ => lt_mul) (one_mem_lt i) h

theorem prod_FS (I : Finset (Fin n)) (a b : Fin n → Fn n) (ha : ∀ j ∈ I, a j ∈ FS n 0 (j.val + 1))
    (hb : ∀ j ∈ I, b j ∈ FS n 0 (j.val + 1)) : ∏ j ∈ I, (a j + b j) ∈ FS n 0 (wt I) := by
  induction I using Finset.induction_on with
  | empty =>
    have : (1 : Fn n) = mono ∅ := by ext; simp [mono]
    rw [Finset.prod_empty, this]; exact mono_mem le_rfl
  | insert j I hj ih =>
    rw [Finset.prod_insert hj, wt, Finset.sum_insert hj]
    exact FS_mul (Submodule.add_mem _ (ha j (Finset.mem_insert_self _ _)) (hb j (Finset.mem_insert_self _ _)))
      (ih (fun k hk => ha k (Finset.mem_insert_of_mem hk)) fun k hk => hb k (Finset.mem_insert_of_mem hk))

theorem prod_FS1 (I : Finset (Fin n)) (a b : Fin n → Fn n) (ha : ∀ j ∈ I, a j ∈ FS n 0 (j.val + 1))
    (hb : ∀ j ∈ I, b j ∈ FS n 1 (j.val + 1)) :
    ∏ j ∈ I, (a j + b j) - ∏ j ∈ I, a j ∈ FS n 1 (wt I) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert j I hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, wt, Finset.sum_insert hj]
    have e : (a j + b j) * ∏ k ∈ I, (a k + b k) - a j * ∏ k ∈ I, a k
        = a j * (∏ k ∈ I, (a k + b k) - ∏ k ∈ I, a k) + (∏ k ∈ I, (a k + b k)) * b j := by ring
    rw [e]
    have hb' : ∀ k ∈ I, b k ∈ FS n 0 (k.val + 1) := fun k hk =>
      U_mono (fun J hJ => by omega) (hb k (Finset.mem_insert_of_mem hk))
    have ha' : ∀ k ∈ I, a k ∈ FS n 0 (k.val + 1) := fun k hk => ha k (Finset.mem_insert_of_mem hk)
    refine Submodule.add_mem _ (FS_mul (ha j (Finset.mem_insert_self _ _))
      (ih ha' fun k hk => hb k (Finset.mem_insert_of_mem hk))) ?_
    have := FS_mul (prod_FS I a b ha' hb') (hb j (Finset.mem_insert_self _ _))
    rwa [add_comm (wt I)] at this

def part (e : Word n → Word n) (i : Fin n) : Fn n := fun x => e x i + x i

theorem two_add (a b : ZMod 2) : a + b + b = a := by revert a b; decide

theorem part_eq (e : Word n → Word n) (i : Fin n) (x : Word n) : e x i = x i + part e i x := by
  unfold part; generalize e x i = a; generalize x i = b; revert a b; decide

/-- the monomials allowed in letter `i` -/
def P (s : ℕ) (i : Fin n) (I : Finset (Fin n)) : Prop :=
  lt i I ∧ (I.card ≤ 1 ∨ wt I + s ≤ i.val + 1)

theorem mono_comp (I : Finset (Fin n)) (e : Word n → Word n) :
    (fun x => mono I (e x)) = ∏ j ∈ I, (X j + part e j) := by
  ext x
  rw [Finset.prod_apply]
  exact Finset.prod_congr rfl fun j _ => part_eq e j x

theorem mono_X (I : Finset (Fin n)) : mono I = ∏ j ∈ I, X j := by
  ext x; rw [Finset.prod_apply]; rfl

theorem P_lt {s : ℕ} {i : Fin n} {f : Fn n} (h : f ∈ U (P s i)) : f ∈ U (lt i) :=
  U_mono (fun _ h => h.1) h

theorem lt_up {i j : Fin n} (h : j < i) {f : Fn n} (hf : f ∈ U (lt j)) : f ∈ U (lt i) :=
  U_mono (fun _ hI k hk => (hI k hk).trans h) hf

theorem X_lt {i j : Fin n} (h : j < i) : X j ∈ U (lt i) := by
  rw [X_eq]; exact mono_mem (fun k hk => by rw [Finset.mem_singleton.1 hk]; exact h)

theorem card1 {I : Finset (Fin n)} (h : I.card ≤ 1) : I = ∅ ∨ ∃ j, I = {j} := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
  · exact Or.inl (Finset.card_eq_zero.1 h)
  · exact Or.inr (Finset.card_eq_one.1 h)

theorem wt_card1 {j : Fin n} {I : Finset (Fin n)} (hl : lt j I) (hc : I.card ≤ 1) :
    wt I + 1 ≤ j.val + 1 := by
  rcases card1 hc with rfl | ⟨a, rfl⟩
  · simp [wt]
  · rw [wt_single]
    have : a.val < j.val := hl a (Finset.mem_singleton_self a)
    omega

theorem P_FS0 {s : ℕ} {j : Fin n} {f : Fn n} (h : f ∈ U (P s j)) : f ∈ FS n 0 (j.val + 1) := by
  refine U_mono (fun I hI => ?_) h
  rcases hI.2 with h1 | h1
  · have := wt_card1 hI.1 h1; omega
  · omega

theorem P_FS1 {s : ℕ} {j : Fin n} {f : Fn n} (h : f ∈ U (P (s + 1) j)) : f ∈ FS n 1 (j.val + 1) := by
  refine U_mono (fun I hI => ?_) h
  rcases hI.2 with h1 | h1
  · exact wt_card1 hI.1 h1
  · omega

theorem P_up {s s' : ℕ} {i j : Fin n} (h : j < i) (hs : s' ≤ s + 1) {f : Fn n}
    (hf : f ∈ U (P s j)) : f ∈ U (P s' i) := by
  refine U_mono (fun I hI => ⟨fun k hk => (hI.1 k hk).trans h, hI.2.imp id fun h1 => ?_⟩) hf
  have : j.val < i.val := h
  omega

theorem compU {s s' : ℕ} {i : Fin n} (hs : s' ≤ s + 1) (e : Word n → Word n)
    (he : ∀ j < i, part e j ∈ U (P s j)) {f : Fn n} (hf : f ∈ U (P s' i)) :
    (fun x => f (e x)) ∈ U (P s' i) := by
  refine U_map (P := P s' i) (LinearMap.funLeft (ZMod 2) (ZMod 2) e) (fun I hI => ?_) hf
  change (fun x => mono I (e x)) ∈ _
  rcases hI.2 with hc | hw
  · rcases card1 hc with rfl | ⟨j, rfl⟩
    · have : (fun x => mono ∅ (e x)) = (mono ∅ : Fn n) := by ext; simp [mono]
      rw [this]; exact mono_mem hI
    · rw [mono_comp, Finset.prod_singleton]
      refine Submodule.add_mem _ (by rw [X_eq]; exact mono_mem hI) ?_
      have hj := hI.1 j (Finset.mem_singleton_self j)
      exact P_up hj hs (he j hj)
  · rw [mono_comp]
    refine U_and (P := lt i) (Q := fun J => wt J + 0 ≤ wt I) (fun J h1 h2 => ⟨h1, Or.inr (by omega)⟩) ?_ ?_
    · exact prod_lt I _ fun j hj => Submodule.add_mem _ (X_lt (hI.1 j hj))
        (lt_up (hI.1 j hj) (P_lt (he j (hI.1 j hj))))
    · exact prod_FS I _ _ (fun j _ => X_FS j) fun j hj => P_FS0 (he j (hI.1 j hj))

theorem compD {s : ℕ} {i : Fin n} (e : Word n → Word n)
    (he : ∀ j < i, part e j ∈ U (P (s + 1) j)) {f : Fn n} (hf : f ∈ U (P s i)) :
    (fun x => f (e x) - f x) ∈ U (P (s + 1) i) := by
  refine U_map (P := P s i) (LinearMap.funLeft (ZMod 2) (ZMod 2) e - LinearMap.id) (fun I hI => ?_) hf
  change (fun x => mono I (e x)) - mono I ∈ _
  rcases hI.2 with hc | hw
  · rcases card1 hc with rfl | ⟨j, rfl⟩
    · have : (fun x => mono ∅ (e x)) = (mono ∅ : Fn n) := by ext; simp [mono]
      rw [this, sub_self]; exact Submodule.zero_mem _
    · rw [mono_comp, Finset.prod_singleton, X_eq, add_sub_cancel_left]
      have hj := hI.1 j (Finset.mem_singleton_self j)
      exact P_up hj (by omega) (he j hj)
  · rw [mono_comp]
    refine U_and (P := lt i) (Q := fun J => wt J + 1 ≤ wt I) (fun J h1 h2 => ⟨h1, Or.inr (by omega)⟩) ?_ ?_
    · exact Submodule.sub_mem _ (prod_lt I _ fun j hj => Submodule.add_mem _ (X_lt (hI.1 j hj))
        (lt_up (hI.1 j hj) (P_lt (he j (hI.1 j hj))))) (mono_mem hI.1)
    · rw [mono_X]
      exact prod_FS1 I _ _ (fun j _ => X_FS j) fun j hj => P_FS1 (he j (hI.1 j hj))

/-- The groups that make up the chain. -/
def Gm (n s : ℕ) : Submonoid (Equiv.Perm (Word n)) where
  carrier := {e | ∀ i, part e i ∈ U (P s i)}
  one_mem' := by
    intro i
    have : part (1 : Equiv.Perm (Word n)) i = 0 := by
      ext x; exact CharTwo.add_self_eq_zero (x i)
    rw [this]; exact Submodule.zero_mem _
  mul_mem' := by
    intro a b ha hb i
    have : part (a * b : Equiv.Perm (Word n)) i = (fun x => part a i (b x)) + part b i := by
      ext x
      change a (b x) i + x i = (a (b x) i + b x i) + (b x i + x i)
      generalize a (b x) i = p; generalize b x i = q; generalize x i = r
      revert p q r; decide
    rw [this]
    exact Submodule.add_mem _ (compU (by omega) b (fun j _ => hb j) (ha i)) (hb i)

def G (n s : ℕ) : Subgroup (Equiv.Perm (Word n)) :=
  { Gm n s with
    inv_mem' := by
      intro x hx
      change x⁻¹ ∈ Gm n s
      rw [inv_eq_of_mul_eq_one_left (a := x ^ (orderOf x - 1)) (b := x)
        (by rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one])]
      exact Submonoid.pow_mem _ hx _ }

theorem mem_G {s : ℕ} {e : Equiv.Perm (Word n)} : e ∈ G n s ↔ ∀ i, part e i ∈ U (P s i) := Iff.rfl

theorem G_conj {s : ℕ} {h g : Equiv.Perm (Word n)} (hh : h ∈ G n s) (hg : g ∈ G n (s + 1)) :
    h * g * h⁻¹ ∈ G n (s + 1) := by
  intro i
  have hi := (G n s).inv_mem hh
  have : part (h * g * h⁻¹ : Equiv.Perm (Word n)) i
      = fun y => (part g i + fun x => part h i (g x) - part h i x) (h⁻¹ y) := by
    ext y
    have hy : y = h (h⁻¹ y) := (h.apply_symm_apply y).symm
    change h (g (h⁻¹ y)) i + y i = (g (h⁻¹ y) i + (h⁻¹ y) i) +
      ((h (g (h⁻¹ y)) i + g (h⁻¹ y) i) - (h (h⁻¹ y) i + (h⁻¹ y) i))
    rw [← hy]
    generalize h (g (h⁻¹ y)) i = a; generalize g (h⁻¹ y) i = b
    generalize (h⁻¹ y) i = c; generalize y i = d
    revert a b c d; decide
  rw [this]
  exact compU le_rfl _ (fun j _ => hi j) (Submodule.add_mem _ (hg i) (compD g (fun j _ => hg j) (hh i)))

theorem G_le (s : ℕ) : G n (s + 1) ≤ G n s := fun _ h i =>
  U_mono (fun _ hI => ⟨hI.1, hI.2.imp id fun h => by omega⟩) (h i)

theorem le_norm (s : ℕ) : G n s ≤ Subgroup.normalizer (G n (s + 1) : Set (Equiv.Perm (Word n))) := by
  intro h hh
  rw [Subgroup.mem_normalizer_iff]
  intro g
  refine ⟨fun hg => G_conj hh hg, fun hg => ?_⟩
  have := G_conj ((G n s).inv_mem hh) hg
  rwa [inv_inv, show h⁻¹ * (h * g * h⁻¹) * h = g by group] at this

/-- first difference at `j` -/
def FD (j : Fin n) (x y : Word n) : Prop := (∀ i < j, x i = y i) ∧ x j ≠ y j

theorem exists_FD {x y : Word n} (h : x ≠ y) : ∃ j, FD j x y := by
  have : (univ.filter fun i => x i ≠ y i).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact ⟨i, by simp [hi]⟩
  refine ⟨_, fun i hi => ?_, (Finset.mem_filter.1 (Finset.min'_mem _ this)).2⟩
  by_contra k
  exact absurd (Finset.min'_le _ i (by simp [k])) (not_le.2 hi)

theorem FD_unique {i j : Fin n} {x y : Word n} (h : FD i x y) (h' : FD j x y) : i = j := by
  rcases lt_trichotomy i j with k | k | k
  · exact absurd (h'.1 i k) h.2
  · exact k
  · exact absurd (h.1 j k) h'.2

/-- `f` depends only on the letters before `i` -/
theorem lt_iff {i : Fin n} {f : Fn n} :
    f ∈ U (lt i) ↔ ∀ x y : Word n, (∀ j < i, x j = y j) → f x = f y := by
  constructor
  · intro h x y hxy
    rw [expand f, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hI : lt i I
    · rw [Pi.smul_apply, Pi.smul_apply]
      congr 1
      exact Finset.prod_congr rfl fun j hj => hxy j (hI j hj)
    · rw [h I hI, zero_smul]; rfl
  · intro h I hI
    unfold lt at hI; push Not at hI
    obtain ⟨j, hj, hij⟩ := hI
    rw [coef_apply]
    refine Finset.sum_involution (fun K _ => if j ∈ K then K.erase j else insert j K) ?_ ?_ ?_ ?_
    · intro K hK
      have : f (ind (if j ∈ K then K.erase j else insert j K)) = f (ind K) := by
        refine h _ _ fun l hl => ?_
        have : l ≠ j := (hl.trans_le hij).ne
        split_ifs <;> simp [ind, this]
      rw [this]; exact CharTwo.add_self_eq_zero _
    · intro K hK _
      split_ifs with hjK
      · exact fun e => Finset.notMem_erase j K (by rw [e]; exact hjK)
      · exact fun e => hjK (e ▸ Finset.mem_insert_self j K)
    · intro K hK
      rw [Finset.mem_powerset] at hK ⊢
      split_ifs
      · exact (Finset.erase_subset _ _).trans hK
      · exact Finset.insert_subset hj hK
    · intro K hK
      by_cases hjK : j ∈ K
      · simp [hjK]
      · simp [hjK]

/-- triangular maps -/
def Tri (e : Word n → Word n) : Prop := ∀ i, part e i ∈ U (lt i)

theorem Tri_agree {e : Word n → Word n} (h : Tri e) {i : Fin n} {x y : Word n}
    (hxy : ∀ j < i, x j = y j) : e x i + x i = e y i + y i := lt_iff.1 (h i) x y hxy

theorem Tri_FD {e : Word n → Word n} (h : Tri e) {i : Fin n} {x y : Word n}
    (hxy : FD i x y) : FD i (e x) (e y) := by
  constructor
  · intro j hj
    have h1 := Tri_agree h (i := j) (x := x) (y := y) fun k hk => hxy.1 k (hk.trans hj)
    rw [hxy.1 j hj] at h1
    exact add_right_cancel h1
  · intro k
    have h1 := Tri_agree h (i := i) (x := x) (y := y) hxy.1
    rw [k] at h1
    exact hxy.2 (add_left_cancel h1)

theorem Tri_of_FD {e : Word n → Word n} (h : ∀ i x y, FD i x y → FD i (e x) (e y)) : Tri e := by
  intro i
  rw [lt_iff]
  intro x y hxy
  by_cases hi : x i = y i
  · have : e x i = e y i := by
      by_cases he : x = y
      · rw [he]
      · obtain ⟨j, hj⟩ := exists_FD he
        have hij : i < j := by
          by_contra k
          rcases (not_lt.1 k).lt_or_eq with k | k
          · exact hj.2 (hxy j k)
          · exact hj.2 (k ▸ hi)
        exact (h j x y hj).1 i hij
    change e x i + x i = e y i + y i
    rw [this, hi]
  · have := (h i x y ⟨hxy, hi⟩).2
    change e x i + x i = e y i + y i
    rw [z2ne this, z2ne hi]
    generalize e y i = a; generalize y i = b; revert a b; decide

theorem FD_of_Tri {e : Word n → Word n} (h : Tri e) {i : Fin n} {x y : Word n}
    (hxy : FD i (e x) (e y)) : FD i x y := by
  have : x ≠ y := by rintro rfl; exact hxy.2 rfl
  obtain ⟨j, hj⟩ := exists_FD this
  rwa [FD_unique hxy (Tri_FD h hj)]

theorem Tri_bij {e : Word n → Word n} (h : Tri e) : Function.Bijective e := by
  refine Finite.injective_iff_bijective.1 fun x y hxy => ?_
  by_contra k
  obtain ⟨j, hj⟩ := exists_FD k
  exact (Tri_FD h hj).2 (congrFun hxy j)

theorem Tri_sylow (e : Equiv.Perm (Word n)) : e ∈ sylow n ↔ Tri e := by
  have key : ∀ m (x y : Word n) j, FD j x y → (Agree m x y ↔ m ≤ j.val) := by
    intro m x y j hj
    constructor
    · intro h; by_contra k; exact hj.2 (h j (not_le.1 k))
    · intro h i hi; exact hj.1 i (show i.val < j.val from lt_of_lt_of_le hi h)
  constructor
  · intro h
    refine Tri_of_FD fun i x y hxy => ?_
    have hne : e x ≠ e y := fun k => by
      have := e.injective k; subst this; exact hxy.2 rfl
    obtain ⟨j, hj⟩ := exists_FD hne
    have : ∀ m, m ≤ j.val ↔ m ≤ i.val := fun m =>
      (key m _ _ j hj).symm.trans ((h m x y).trans (key m _ _ i hxy))
    have hij : i = j := Fin.ext (le_antisymm ((this _).2 le_rfl) ((this _).1 le_rfl))
    rwa [hij]
  · intro h m x y
    by_cases hxy : x = y
    · subst hxy; exact iff_of_true (fun _ _ => rfl) (fun _ _ => rfl)
    · obtain ⟨j, hj⟩ := exists_FD hxy
      rw [key m _ _ j hj, key m _ _ j (Tri_FD h hj)]

theorem G_Tri {s : ℕ} {e : Equiv.Perm (Word n)} (h : e ∈ G n s) : Tri e := fun i => P_lt (h i)

/-- a map with triangular parts in the right spaces is an element of `G` -/
theorem exists_G {s : ℕ} (F : Fin n → Fn n) (h : ∀ i, F i ∈ U (P s i)) :
    ∃ e ∈ G n s, ∀ x i, e x i = x i + F i x := by
  have hp : ∀ i, part (fun x i => x i + F i x) i = F i := by
    intro i; ext x
    change x i + F i x + x i = F i x
    generalize x i = a; generalize F i x = b; revert a b; decide
  have ht : Tri (fun (x : Word n) i => x i + F i x) := fun i => by rw [hp]; exact P_lt (h i)
  refine ⟨Equiv.ofBijective _ (Tri_bij ht), fun i => ?_, fun x i => rfl⟩
  change part (fun x i => x i + F i x) i ∈ _
  rw [hp]; exact h i

theorem const_P {s : ℕ} (i : Fin n) (c : ZMod 2) : (fun _ => c : Fn n) ∈ U (P s i) := by
  have : (fun _ => c : Fn n) = c • mono ∅ := by ext; simp [mono]
  rw [this]
  exact Submodule.smul_mem _ _ (mono_mem ⟨fun j hj => absurd hj (Finset.notMem_empty j), Or.inl (by simp)⟩)

theorem X_P {s : ℕ} {i j : Fin n} (h : j < i) : X j ∈ U (P s i) := by
  rw [X_eq]
  exact mono_mem ⟨fun k hk => by rw [Finset.mem_singleton.1 hk]; exact h, Or.inl (by simp)⟩

/-- the group moves any `y` to any `y'` with the same first difference from `x`, fixing `x` -/
theorem transit (s : ℕ) {j : Fin n} {x y y' : Word n} (h : FD j x y) (h' : FD j x y') :
    ∃ g ∈ G n s, g x = x ∧ g y = y' := by
  obtain ⟨g, hg, he⟩ := exists_G (s := s) (n := n)
    (fun i => if j < i then (y i + y' i) • (X j + fun _ => x j) else 0) (by
      intro i
      split_ifs with hi
      · exact Submodule.smul_mem _ _ (Submodule.add_mem _ (X_P hi) (const_P i _))
      · exact Submodule.zero_mem _)
  refine ⟨g, hg, ?_, ?_⟩
  · ext i
    rw [he]
    split_ifs
    · change x i + (y i + y' i) * (x j + x j) = x i
      rw [CharTwo.add_self_eq_zero, mul_zero, add_zero]
    · exact add_zero _
  · ext i
    rw [he]
    split_ifs with hi
    · change y i + (y i + y' i) * (y j + x j) = y' i
      rw [z2ne h.2]
      generalize y i = a; generalize y' i = b; generalize y j = c; revert a b c; decide
    · change y i + 0 = y' i
      rw [add_zero]
      rcases (not_lt.1 hi).lt_or_eq with k | k
      · rw [← h.1 i k, h'.1 i k]
      · rw [k]
        have h1 := h.2; have h2 := h'.2
        revert h1 h2; generalize x j = a; generalize y j = b; generalize y' j = c
        revert a b c; decide

open Classical in
noncomputable def cj (j : Fin n) (x : Word n) : ℕ := (univ.filter fun y => FD j x y).card

theorem cj_zero (j : Fin n) (x : Word n) : cj j x = cj j 0 := by
  classical
  refine Finset.card_bij (fun y _ => x + y) ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨mem_univ _, fun i hi => ?_, fun k => hy.2.2 ?_⟩
    · change 0 = x i + y i
      rw [hy.2.1 i hi, CharTwo.add_self_eq_zero]
    · have : 0 = x j + y j := k
      revert this; generalize x j = a; generalize y j = b; revert a b; decide
  · intro a _ b _ h; exact add_left_cancel h
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨x + y, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨mem_univ _, fun i hi => ?_, fun k => hy.2.2 ?_⟩
      · have : (0 : ZMod 2) = y i := hy.2.1 i hi
        change x i = x i + y i
        rw [← this, add_zero]
      · have : x j = x j + y j := k
        change 0 = y j
        revert this; generalize x j = a; generalize y j = b; revert a b; decide
    · ext i
      change x i + (x i + y i) = y i
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

theorem cj_anti {i j : Fin n} (h : i < j) : cj j 0 < cj i (0 : Word n) := by
  classical
  have hinj : Function.Injective fun y : Word n => y + Pi.single i 1 := fun a b h => add_right_cancel h
  unfold cj
  rw [← Finset.card_image_of_injective _ hinj]
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨mem_univ _, fun k hk => ?_, fun k => ?_⟩
    · have : (0 : ZMod 2) = y k := hy.2.1 k (hk.trans h)
      simp [← this, hk.ne]
    · have : (0 : ZMod 2) = y i := hy.2.1 i h
      have k' : (0 : ZMod 2) = y i + (Pi.single i 1 : Word n) i := k
      rw [← this, Pi.single_eq_same] at k'
      revert k'; decide
  · intro hs
    have : (Pi.single i 1 : Word n) ∈ univ.filter fun y => FD i 0 y := by
      rw [Finset.mem_filter]
      refine ⟨mem_univ _, fun k hk => ?_, ?_⟩
      · simp [hk.ne]
      · simp
    obtain ⟨y, hy, hy2⟩ := Finset.mem_image.1 (hs this)
    rw [Finset.mem_filter] at hy
    have : y = 0 := by
      ext k
      have := congrFun hy2 k
      have h3 : y k + (Pi.single i 1 : Word n) k = (Pi.single i 1 : Word n) k := this
      exact add_eq_right.1 h3
    subst this
    exact hy.2.2 rfl

theorem norm_FD_le {s : ℕ} {h : Equiv.Perm (Word n)}
    (hh : ∀ g ∈ G n s, h * g * h⁻¹ ∈ G n s) {i j : Fin n} {x y : Word n} (hxy : FD i x y)
    (hj : FD j (h x) (h y)) : cj i x ≤ cj j (h x) := by
  classical
  refine Finset.card_le_card_of_injOn h ?_ h.injective.injOn
  intro z hz
  rw [Finset.mem_coe, Finset.mem_filter] at hz ⊢
  refine ⟨mem_univ _, ?_⟩
  obtain ⟨g, hg, h1, h2⟩ := transit s hxy hz.2
  have := Tri_FD (G_Tri (hh g hg)) hj
  have e : ∀ w, (h * g * h⁻¹) (h w) = h (g w) := fun w => by
    change h (g (h⁻¹ (h w))) = _
    rw [show h⁻¹ (h w) = w from h.symm_apply_apply w]
  rwa [e, e, h1, h2] at this

theorem norm_Tri {s : ℕ} {h : Equiv.Perm (Word n)}
    (hh : ∀ g ∈ G n s, h * g * h⁻¹ ∈ G n s) (hh' : ∀ g ∈ G n s, h⁻¹ * g * h ∈ G n s) : Tri h := by
  refine Tri_of_FD fun i x y hxy => ?_
  have hne : h x ≠ h y := fun k => by
    have := h.injective k; subst this; exact hxy.2 rfl
  obtain ⟨j, hj⟩ := exists_FD hne
  have h1 := norm_FD_le hh hxy hj
  have e : ∀ w, h⁻¹ (h w) = w := fun w => h.symm_apply_apply w
  have h2 := norm_FD_le (h := h⁻¹) (s := s) (by simpa using hh') hj (by rw [e, e]; exact hxy)
  rw [e] at h2
  rw [cj_zero i x, cj_zero j (h x)] at h1 h2
  rcases lt_trichotomy i j with k | k | k
  · have := cj_anti k; omega
  · rwa [k]
  · have := cj_anti k; omega

theorem Tri_inv_agree {e : Word n → Word n} (h : Tri e) {i : Fin n} {x y : Word n}
    (hxy : ∀ j < i, e x j = e y j) : ∀ j < i, x j = y j := by
  intro l hl
  by_cases k : x = y
  · rw [k]
  · obtain ⟨j, hj⟩ := exists_FD k
    have h1 := Tri_FD h hj
    have : i ≤ j := by
      by_contra c
      exact h1.2 (hxy j (not_le.1 c))
    exact hj.1 l (hl.trans_le this)

theorem low {s : ℕ} {h : Equiv.Perm (Word n)} (ht : Tri h)
    (hh : ∀ g ∈ G n (s + 1), h⁻¹ * g * h ∈ G n (s + 1)) (i : Fin n) (hi : i.val + 1 < n) :
    part h i ∈ U (P s i) := by
  obtain ⟨k, hk⟩ : ∃ k : Fin n, k.val = i.val + 1 := ⟨⟨i.val + 1, hi⟩, rfl⟩
  have hik : i < k := by change i.val < k.val; omega
  obtain ⟨g, hg, he⟩ := exists_G (s := s + 1) (n := n) (fun l => if l = k then X i else 0) (by
    intro l
    split_ifs with hl
    · rw [hl]; exact X_P hik
    · exact Submodule.zero_mem _)
  have hu := hh g hg k
  have e : part (h⁻¹ * g * h : Equiv.Perm (Word n)) k = X i + part h i := by
    ext x
    set u := (h⁻¹ * g * h : Equiv.Perm (Word n)) x with hu
    have hux : h u = g (h x) := by
      rw [hu]; exact h.apply_symm_apply _
    have h1 : ∀ j < k, h u j = h x j := by
      intro j hj
      rw [hux, he, if_neg hj.ne]; exact add_zero _
    have h2 := Tri_agree ht (Tri_inv_agree ht h1)
    have h3 : h u k = h x k + h x i := by rw [hux, he, if_pos rfl]; rfl
    rw [h3] at h2
    change u k + x k = x i + (h x i + x i)
    revert h2
    generalize h x k = a; generalize h x i = b; generalize u k = c; generalize x k = d
    generalize x i = f
    revert a b c d f; decide
  rw [e] at hu
  have h4 : part h i ∈ U (P (s + 1) k) := by
    have := Submodule.sub_mem _ hu (X_P (s := s + 1) hik)
    rwa [add_sub_cancel_left] at this
  refine U_and (fun I h1 h2 => ⟨h1, h2.2.imp id fun h3 => by omega⟩) (ht i) h4

theorem top_diff {s : ℕ} {h : Equiv.Perm (Word n)}
    (hh : ∀ g ∈ G n (s + 1), h * g * h⁻¹ ∈ G n (s + 1)) (l : Fin n)
    (hl : ∀ j < l, part h j ∈ U (P s j)) {g : Equiv.Perm (Word n)} (hg : g ∈ G n (s + 1))
    (hgl : ∀ x, g x l = x l) : (fun x => part h l (g x) - part h l x) ∈ U (P (s + 1) l) := by
  have := compU (s := s) le_rfl h hl (hh g hg l)
  convert this using 1
  ext x
  have e : (h * g * h⁻¹) (h x) = h (g x) := by
    change h (g (h⁻¹ (h x))) = _
    rw [show h⁻¹ (h x) = x from h.symm_apply_apply x]
  change (h (g x) l + g x l) - (h x l + x l) = (h * g * h⁻¹) (h x) l + h x l
  rw [e, hgl]
  generalize h (g x) l = a; generalize h x l = b; generalize x l = c
  revert a b c; decide

theorem coef_diff (J : Finset (Fin n)) (g : Word n → Word n) (p : Fn n) :
    coef J (fun x => p (g x) - p x) = ∑ K, coef K p * coef J (fun x => mono K (g x) - mono K x) := by
  have : ∀ q : Fn n, coef J (fun x => q (g x) - q x)
      = (coef J ∘ₗ (LinearMap.funLeft (ZMod 2) (ZMod 2) g - LinearMap.id)) q := fun q => rfl
  rw [this]
  conv_lhs => rw [expand p]
  rw [map_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [map_smul, this, smul_eq_mul]

theorem wt_insert {a : Fin n} {I : Finset (Fin n)} (h : a ∉ I) : wt (insert a I) = a.val + 1 + wt I :=
  Finset.sum_insert h

theorem wt_erase {a : Fin n} {I : Finset (Fin n)} (h : a ∈ I) : a.val + 1 + wt (I.erase a) = wt I :=
  Finset.add_sum_erase I (fun i => i.val + 1) h

theorem mono_insert {a : Fin n} {I : Finset (Fin n)} (x : Word n) :
    mono (insert a I) x = x a * mono I x := by
  have := congrFun (mono_mul {a} I) x
  rw [Finset.insert_eq, ← this, ← X_eq]; rfl

theorem mono_move {b : Fin n} (K : Finset (Fin n)) (g : Word n → Word n) (c : Fn n)
    (hb : ∀ x, g x b = x b + c x) (ho : ∀ x i, i ≠ b → g x i = x i) :
    (fun x => mono K (g x) - mono K x) = if b ∈ K then c * mono (K.erase b) else 0 := by
  ext x
  by_cases h : b ∈ K
  · rw [if_pos h]
    have h1 : mono K (g x) = g x b * mono (K.erase b) (g x) := (Finset.mul_prod_erase _ _ h).symm
    have h2 : mono K x = x b * mono (K.erase b) x := (Finset.mul_prod_erase _ _ h).symm
    have h3 : mono (K.erase b) (g x) = mono (K.erase b) x :=
      Finset.prod_congr rfl fun i hi => ho x i (Finset.ne_of_mem_erase hi)
    rw [h1, h2, h3, hb, Pi.mul_apply]; ring
  · rw [if_neg h]
    have h3 : mono K (g x) = mono K x :=
      Finset.prod_congr rfl fun i hi => ho x i fun e => h (e ▸ hi)
    rw [h3, sub_self]; rfl

theorem top {s : ℕ} (hs : s + 3 ≤ n) (l : Fin n) (hl : l.val + 1 = n) (p : Fn n) (hp : p ∈ U (lt l))
    (hd : ∀ g ∈ G n (s + 1), (∀ x, g x l = x l) → (fun x => p (g x) - p x) ∈ U (P (s + 1) l)) :
    p ∈ U (P s l) := by
  suffices ∀ d : ℕ, ∀ I : Finset (Fin n), wt (univ : Finset (Fin n)) - wt I = d → ¬ P s l I → coef I p = 0 from
    fun I hI => this _ I rfl hI
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro I hdI hI
  by_cases hlt : lt l I
  swap
  · exact hp I hlt
  have hc : 2 ≤ I.card := by by_contra k; exact hI ⟨hlt, Or.inl (by omega)⟩
  have hw : l.val + 1 < wt I + s := by by_contra k; exact hI ⟨hlt, Or.inr (by omega)⟩
  by_cases hstep : ∃ b ∈ I, ∃ a : Fin n, a.val + 1 = b.val ∧ a ∉ I
  · obtain ⟨b, hb, a, hab, ha⟩ := hstep
    have hne : a ≠ b := fun e => by rw [e] at hab; omega
    have halt : a < b := by change a.val < b.val; omega
    have hbl : l ≠ b := (hlt b hb).ne'
    obtain ⟨g, hg, he⟩ := exists_G (s := s + 1) (n := n) (fun i => if i = b then X a else 0) (by
      intro i
      split_ifs with hi
      · rw [hi]; exact X_P halt
      · exact Submodule.zero_mem _)
    have h0 := hd g hg (fun x => by rw [he, if_neg hbl]; exact add_zero _)
    have haE : a ∉ I.erase b := fun k => ha (Finset.mem_of_mem_erase k)
    have h1 := h0 (insert a (I.erase b)) (by
      rintro ⟨-, h2 | h2⟩
      · rw [Finset.card_insert_of_notMem haE, Finset.card_erase_of_mem hb] at h2
        omega
      · rw [wt_insert haE] at h2
        have := wt_erase hb
        omega)
    rw [coef_diff, Finset.sum_eq_single I] at h1
    · rw [mono_move I g (X a) (fun x => by rw [he, if_pos rfl]) (fun x i hi => by
        rw [he, if_neg hi]; exact add_zero _), if_pos hb, X_eq, mono_mul, ← Finset.insert_eq, coef_mono,
        if_pos rfl, mul_one] at h1
      exact h1
    · intro K _ hK
      rw [mono_move K g (X a) (fun x => by rw [he, if_pos rfl]) (fun x i hi => by
        rw [he, if_neg hi]; exact add_zero _)]
      split_ifs with hbK
      · rw [X_eq, mono_mul, ← Finset.insert_eq, coef_mono]
        split_ifs with hE
        · have hKI : K = insert a I := by
            have hE' : ∀ z, (z = a ∨ (z ≠ b ∧ z ∈ I)) ↔ (z = a ∨ (z ≠ b ∧ z ∈ K)) := fun z => by
              have := Finset.ext_iff.1 hE z
              simpa using this
            have h5 : ∀ z, z ≠ a → (z ∈ I ↔ z ∈ K) := by
              intro z hz
              by_cases hzb : z = b
              · subst hzb; exact iff_of_true hb hbK
              · have := hE' z
                simpa [hz, hzb] using this
            have haK : a ∈ K := by
              by_contra k
              refine hK (Finset.ext fun z => ?_)
              by_cases hz : z = a
              · subst hz; exact iff_of_false k ha
              · exact (h5 z hz).symm
            ext z
            rw [Finset.mem_insert]
            by_cases hz : z = a
            · subst hz; exact iff_of_true haK (Or.inl rfl)
            · rw [← h5 z hz]; simp [hz]
          have hwK := wt_insert ha
          have hle : wt (insert a I) ≤ wt (univ : Finset (Fin n)) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          rw [hKI, ih (wt univ - wt (insert a I)) (by omega) _ rfl, zero_mul]
          rintro ⟨-, h2 | h2⟩
          · rw [Finset.card_insert_of_notMem ha] at h2; omega
          · omega
        · exact mul_zero _
      · rw [map_zero, mul_zero]
    · intro k; exact absurd (Finset.mem_univ _) k
  · push Not at hstep
    have hdown : ∀ m : ℕ, ∀ b ∈ I, ∀ a : Fin n, a.val + m = b.val → a ∈ I := by
      intro m
      induction m with
      | zero => intro b hb a h; rwa [show a = b from Fin.ext h]
      | succ m ihm =>
        intro b hb a h
        have hb' := b.isLt
        exact ihm ⟨a.val + m, by omega⟩ (hstep b hb _ (by simp only; omega)) a rfl
    obtain ⟨z, hz⟩ : ∃ z : Fin n, z.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
    obtain ⟨b, hb⟩ : I.Nonempty := Finset.card_pos.1 (by omega)
    have hzI : z ∈ I := hdown b.val b hb z (by omega)
    have hbd : ∀ c ∈ I, c.val + 1 ≤ I.card := by
      intro c hc
      rw [← Fin.card_Iic c]
      refine Finset.card_le_card fun a ha => hdown (c.val - a.val) c hc a ?_
      have : a.val ≤ c.val := (Finset.mem_Iic.1 ha : a ≤ c)
      omega
    have hwz := wt_erase hzI
    have hcz := Finset.card_erase_of_mem hzI
    have hc3 : 3 ≤ I.card := by
      by_contra k
      have h2 : I.card = 2 := by omega
      have : wt (I.erase z) ≤ (I.erase z).card • 2 :=
        Finset.sum_le_card_nsmul _ _ _ fun c hc => h2 ▸ hbd c (Finset.mem_of_mem_erase hc)
      rw [hcz, h2] at this
      simp at this
      omega
    have hzl : l ≠ z := (hlt z hzI).ne'
    obtain ⟨g, hg, he⟩ := exists_G (s := s + 1) (n := n) (fun i => if i = z then fun _ => 1 else 0) (by
      intro i
      split_ifs with hi
      · exact const_P i 1
      · exact Submodule.zero_mem _)
    have h0 := hd g hg (fun x => by rw [he, if_neg hzl]; exact add_zero _)
    have h1 := h0 (I.erase z) (by
      rintro ⟨-, h2 | h2⟩ <;> omega)
    have hmv : ∀ K, (fun x => mono K (g x) - mono K x) = if z ∈ K then mono (K.erase z) else 0 := by
      intro K
      rw [mono_move K g 1 (fun x => by rw [he, if_pos rfl]; rfl) (fun x i hi => by
        rw [he, if_neg hi]; exact add_zero _), one_mul]
    rw [coef_diff, Finset.sum_eq_single I] at h1
    · rwa [hmv, if_pos hzI, coef_mono, if_pos rfl, mul_one] at h1
    · intro K _ hK
      rw [hmv]
      split_ifs with hzK
      · rw [coef_mono, if_neg, mul_zero]
        intro hE
        exact hK (by rw [← Finset.insert_erase hzK, ← hE, Finset.insert_erase hzI])
      · rw [map_zero, mul_zero]
    · intro k; exact absurd (Finset.mem_univ _) k

theorem norm_eq {s : ℕ} (hs : s + 3 ≤ n) :
    Subgroup.normalizer (G n (s + 1) : Set (Equiv.Perm (Word n))) = G n s := by
  refine le_antisymm (fun h hh => ?_) (le_norm s)
  have h1 : ∀ g ∈ G n (s + 1), h * g * h⁻¹ ∈ G n (s + 1) := fun g hg =>
    (Subgroup.mem_normalizer_iff.1 hh g).1 hg
  have h2 : ∀ g ∈ G n (s + 1), h⁻¹ * g * h ∈ G n (s + 1) := fun g hg => by
    have := (Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ hh) g).1 hg
    rwa [inv_inv] at this
  have ht := norm_Tri h1 h2
  intro i
  by_cases hi : i.val + 1 < n
  · exact low ht h2 i hi
  · have hin : i.val + 1 = n := by have := i.isLt; omega
    refine top hs i hin _ (ht i) fun g hg hgl => top_diff h1 i (fun j hj => low ht h2 j ?_) hg hgl
    have : j.val < i.val := hj
    omega

theorem U_empty {f : Fn n} (h : f ∈ U (fun I : Finset (Fin n) => I = ∅)) (x y : Word n) : f x = f y := by
  rw [expand f, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : I = ∅
  · subst hI; simp [mono]
  · rw [h I hI, zero_smul]; rfl

theorem aff_const {f : Fn n} (h : f ∈ U (fun I : Finset (Fin n) => I.card ≤ 1)) (a : Word n) :
    (fun x => f (x + a) - f x) ∈ U (fun I : Finset (Fin n) => I = ∅) := by
  refine U_map (P := fun I : Finset (Fin n) => I.card ≤ 1)
    (LinearMap.funLeft (ZMod 2) (ZMod 2) (fun x : Word n => x + a) - LinearMap.id) (fun I hI => ?_) h
  change (fun x => mono I (x + a) - mono I x) ∈ _
  rcases card1 hI with rfl | ⟨j, rfl⟩
  · have : (fun x : Word n => mono ∅ (x + a) - mono ∅ x) = 0 := by ext x; simp [mono]
    rw [this]; exact Submodule.zero_mem _
  · have : (fun x : Word n => mono {j} (x + a) - mono {j} x) = a j • mono ∅ := by
      ext x; simp [mono]
    rw [this]; exact Submodule.smul_mem _ _ (mono_mem rfl)

theorem wt_two {I : Finset (Fin n)} (h : 2 ≤ I.card) : 3 ≤ wt I := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h
  have h1 := wt_erase ha
  have h2 := wt_erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩)
  have : a.val ≠ b.val := fun k => hab (Fin.ext k)
  omega

theorem conj_trans {s : ℕ} (hs : s + 2 = n) {e : Equiv.Perm (Word n)} (he : e ∈ G n s)
    {t : Equiv.Perm (Word n)} (ht : t ∈ translations n) : e * t * e⁻¹ ∈ translations n := by
  obtain ⟨a, ha⟩ := ht
  have h1 : ∀ i, part e i ∈ U (fun I : Finset (Fin n) => I.card ≤ 1) := fun i =>
    U_mono (fun I hI => by
      by_contra k
      rcases hI.2 with h | h
      · exact k h
      · have := wt_two (I := I) (by omega)
        have := i.isLt
        omega) (he i)
  have h2 := fun i => U_empty (aff_const (h1 i) a)
  refine ⟨fun i => (part e i (0 + a) - part e i 0) + a i, fun y => ?_⟩
  ext i
  obtain ⟨x, rfl⟩ : ∃ x, e x = y := e.surjective y
  change e (t (e⁻¹ (e x))) i = e x i + _
  rw [show e⁻¹ (e x) = x from e.symm_apply_apply x, ha]
  have h3 : (e (x + a) i + (x i + a i)) - (e x i + x i) = part e i (0 + a) - part e i 0 := h2 i x 0
  change _ = e x i + ((part e i (0 + a) - part e i 0) + a i)
  rw [← h3]
  generalize e (x + a) i = p; generalize x i = q; generalize a i = r; generalize e x i = u
  revert p q r u; decide

theorem of_norm {e : Equiv.Perm (Word n)}
    (h : ∀ t ∈ translations n, e * t * e⁻¹ ∈ translations n) (i : Fin n) :
    part e i ∈ U (fun I : Finset (Fin n) => I.card ≤ 1) := by
  intro I hI
  obtain ⟨j, hj⟩ : I.Nonempty := Finset.card_pos.1 (by omega)
  have hc := Finset.card_erase_of_mem hj
  obtain ⟨b, hb⟩ := h ⟨fun x => x + ind {j}, fun x => x + ind {j},
    fun x => by ext k; exact two_add _ _, fun x => by ext k; exact two_add _ _⟩ ⟨ind {j}, fun _ => rfl⟩
  have key : ∀ x, part e i (x + ind {j}) + part e i x = b i + ind {j} i := by
    intro x
    have h1 := congrFun (hb (e x)) i
    have h2 : (e (x + ind {j})) i = e x i + b i := by
      rw [← Pi.add_apply (e x) b, ← h1]
      change _ = e ((e⁻¹ (e x)) + ind {j}) i
      rw [show e⁻¹ (e x) = x from e.symm_apply_apply x]
    change (e (x + ind {j}) i + (x i + ind {j} i)) + (e x i + x i) = _
    rw [h2]
    generalize x i = q; generalize ind {j} i = r; generalize e x i = u; generalize b i = v
    revert q r u v; decide
  rw [coef_apply, ← Finset.insert_erase hj, Finset.sum_powerset_insert (Finset.notMem_erase j I),
    ← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => b i + ind {j} i), Finset.sum_const,
    Finset.card_powerset]
  · obtain ⟨m, hm⟩ : ∃ m, (I.erase j).card = m + 1 := ⟨(I.erase j).card - 1, by omega⟩
    rw [hm, pow_succ, mul_smul]
    have : ∀ c : ZMod 2, 2 • c = 0 := by decide
    rw [this, smul_zero]
  · intro K hK
    rw [← key (ind K), add_comm]
    congr 2
    have hjK : j ∉ K := fun k => Finset.notMem_erase j I (Finset.mem_powerset.1 hK k)
    ext k
    by_cases hk : k = j
    · subst hk; simp [ind, hjK]
    · simp [ind, hk]

theorem chain_zero {s : ℕ} (hs : s + 2 = n) : chain n 0 = G n s := by
  ext e
  change e ∈ Subgroup.normalizer (translations n : Set (Equiv.Perm (Word n))) ⊓ sylow n ↔ _
  rw [Subgroup.mem_inf, Subgroup.mem_normalizer_iff, Tri_sylow]
  constructor
  · rintro ⟨h1, h2⟩ i
    exact U_and (fun I a b => ⟨a, Or.inl b⟩) (h2 i) (of_norm (fun t ht => (h1 t).1 ht) i)
  · intro h
    refine ⟨fun t => ⟨fun ht => conj_trans hs h ht, fun ht => ?_⟩, G_Tri h⟩
    have := conj_trans hs ((G n s).inv_mem h) ht
    rwa [inv_inv, show e⁻¹ * (e * t * e⁻¹) * e = t by group] at this

theorem chain_eq (k : ℕ) : ∀ s, s + 2 + k = n → chain n k = G n s := by
  induction k with
  | zero => intro s hs; exact chain_zero hs
  | succ k ih =>
    intro s hs
    change Subgroup.normalizer (chain n k : Set (Equiv.Perm (Word n))) = _
    rw [ih (s + 1) (by omega)]
    exact norm_eq (by omega)

open Classical in
theorem card_U (Q : Finset (Fin n) → Prop) : Nat.card (U Q) = 2 ^ (univ.filter Q).card := by
  have hb : Function.Bijective (fun (f : U Q) (I : {I // Q I}) => coef I.1 f.1) := by
    constructor
    · intro f g h
      refine Subtype.ext ?_
      rw [expand f.1, expand g.1]
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases hI : Q I
      · rw [show coef I f.1 = coef I g.1 from congrFun h ⟨I, hI⟩]
      · rw [f.2 I hI, g.2 I hI]
    · intro c
      have hm : ∀ J, coef J (∑ I, (if h : Q I then c ⟨I, h⟩ else 0) • mono I)
          = if h : Q J then c ⟨J, h⟩ else 0 := by
        intro J
        rw [map_sum, Finset.sum_eq_single J]
        · rw [map_smul, coef_mono, if_pos rfl, smul_eq_mul, mul_one]
        · intro I _ hI
          rw [map_smul, coef_mono, if_neg hI.symm, smul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      refine ⟨⟨_, fun J hJ => (hm J).trans (dif_neg hJ)⟩, ?_⟩
      ext I
      change coef I.1 _ = _
      rw [hm, dif_pos I.2]
  rw [Nat.card_eq_of_bijective _ hb, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Fintype.card_subtype]

open Classical in
theorem card_G (s : ℕ) : Nat.card (G n s) = 2 ^ ∑ i : Fin n, (univ.filter (P s i)).card := by
  have hb : Function.Bijective (fun (e : G n s) (i : Fin n) => (⟨part e.1 i, e.2 i⟩ : U (P s i))) := by
    constructor
    · intro e f h
      refine Subtype.ext (Equiv.ext fun x => ?_)
      ext i
      have := congrFun (Subtype.ext_iff.1 (congrFun h i)) x
      exact add_right_cancel this
    · intro F
      obtain ⟨e, he, h⟩ := exists_G (s := s) (fun i => (F i).1) fun i => (F i).2
      refine ⟨⟨e, he⟩, ?_⟩
      ext i x
      change e x i + x i = (F i).1 x
      rw [h]
      generalize x i = a; generalize (F i).1 x = b; revert a b; decide
  rw [Nat.card_eq_of_bijective _ hb, Nat.card_pi, Finset.prod_congr rfl fun i _ => card_U (P s i),
    Finset.prod_pow_eq_pow_sum]

/-- the partition with the parts `j + 1`, for `j` in `I` -/
def toPart (m : ℕ) (I : Finset (Fin n)) (h : wt I = m) : Nat.Partition m where
  parts := I.val.map fun j => j.val + 1
  parts_pos := by
    intro i hi
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hi
    exact Nat.succ_pos _
  parts_sum := by rw [← h]; rfl

open Classical in
theorem card_b (i : Fin n) (m : ℕ) (hm : m ≤ i.val + 1) :
    (univ.filter fun I : Finset (Fin n) => lt i I ∧ 2 ≤ I.card ∧ wt I = m).card = b m := by
  have hinj : Function.Injective fun j : Fin n => j.val + 1 := fun a b h => Fin.ext (Nat.succ.inj h)
  unfold b
  refine Finset.card_bij (fun I hI => toPart m I (Finset.mem_filter.1 hI).2.2.2) ?_ ?_ ?_
  · intro I hI
    rw [Finset.mem_filter] at hI
    rw [Finset.mem_filter]
    constructor
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      exact I.nodup.map hinj
    · change 2 ≤ (I.val.map _).card
      rw [Multiset.card_map]; exact hI.2.2.1
  · intro I _ J _ h
    have := congrArg Nat.Partition.parts h
    exact Finset.val_injective (Multiset.map_injective hinj this)
  · intro p hp
    rw [Finset.mem_filter] at hp
    have hnd : p.parts.Nodup := (Finset.mem_filter.1 hp.1).2
    have hle : ∀ a ∈ p.parts, a < m := by
      intro a ha
      have hs := p.parts_sum
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
      rw [ht, Multiset.sum_cons] at hs
      have hc := hp.2
      rw [ht, Multiset.card_cons] at hc
      obtain ⟨c, hc'⟩ : ∃ c, c ∈ t := Multiset.card_pos_iff_exists_mem.1 (by omega)
      have := Multiset.le_sum_of_mem hc'
      have := p.parts_pos (i := c) (by rw [ht]; exact Multiset.mem_cons_of_mem hc')
      omega
    obtain ⟨I, hI⟩ : ∃ I : Finset (Fin n), ∀ j, j ∈ I ↔ j.val + 1 ∈ p.parts :=
      ⟨univ.filter fun j => j.val + 1 ∈ p.parts, fun j => by simp⟩
    have hmap : I.val.map (fun j => j.val + 1) = p.parts := by
      refine (Multiset.Nodup.ext (I.nodup.map hinj) hnd).2 fun a => ?_
      rw [Multiset.mem_map]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact (hI j).1 hj
      · intro ha
        have h1 := hle a ha
        have h2 := p.parts_pos ha
        have h3 := i.isLt
        refine ⟨⟨a - 1, by omega⟩, (hI _).2 ?_, ?_⟩
        · change a - 1 + 1 ∈ _
          rwa [Nat.sub_add_cancel h2]
        · exact Nat.sub_add_cancel h2
    have hwt : wt I = m := by
      rw [← p.parts_sum, ← hmap]; rfl
    refine ⟨I, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j hj => ?_, ?_, hwt⟩
      · have := hle _ ((hI j).1 hj)
        change j.val < i.val
        omega
      · have := hp.2
        rwa [← hmap, Multiset.card_map] at this
    · exact Nat.Partition.ext hmap

theorem b_zero : b 0 = 0 := by
  unfold b
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ h
  obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < p.parts.card)
  have h1 := Multiset.le_sum_of_mem hc
  have h2 := p.parts_pos hc
  rw [p.parts_sum] at h1
  omega

open Classical in
theorem card_step (s : ℕ) (i : Fin n) :
    (univ.filter (P s i)).card = (univ.filter (P (s + 1) i)).card + b (i.val + 1 - s) := by
  have h : (univ.filter fun I : Finset (Fin n) => lt i I ∧ 2 ≤ I.card ∧ wt I + s = i.val + 1).card
      = b (i.val + 1 - s) := by
    rcases le_or_gt s (i.val + 1) with hs | hs
    · rw [← card_b i (i.val + 1 - s) (Nat.sub_le _ _)]
      refine congrArg _ (Finset.filter_congr fun I _ => ?_)
      rw [show (wt I + s = i.val + 1) ↔ (wt I = i.val + 1 - s) by omega]
    · rw [Nat.sub_eq_zero_of_le hs.le, b_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro I _ ⟨-, -, h⟩
      omega
  rw [← h, ← Finset.card_union_of_disjoint]
  · refine congrArg _ (Finset.ext fun I => ?_)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hc : I.card ≤ 1
      · exact Or.inl ⟨h1, Or.inl hc⟩
      · by_cases hw : wt I + (s + 1) ≤ i.val + 1
        · exact Or.inl ⟨h1, Or.inr hw⟩
        · exact Or.inr ⟨h1, by omega, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, h2.imp id fun h => by omega⟩
      · exact ⟨h1, Or.inr h3.le⟩
  · rw [Finset.disjoint_filter]
    rintro I _ ⟨-, h1⟩ ⟨-, h2, h3⟩
    omega

theorem sum_b (s m : ℕ) : ∑ i ∈ range (s + m), b (i + 1 - s) = ∑ j ∈ Icc 1 m, b j := by
  induction m with
  | zero =>
    rw [add_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [Nat.sub_eq_zero_of_le hi, b_zero]
  | succ m ih =>
    rw [← add_assoc, Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
    congr 2
    omega

theorem final : ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
    chain n (k - 1) ≤ chain n k ∧
    (chain n (k - 1)).relIndex (chain n k) = 2 ^ ∑ j ∈ Icc 1 (k + 2), b j := by
  classical
  intro n k hk hn
  obtain ⟨s, rfl⟩ : ∃ s, n = s + (k + 2) := ⟨n - (k + 2), by omega⟩
  rw [chain_eq k s (by omega), chain_eq (k - 1) (s + 1) (by omega)]
  refine ⟨G_le s, ?_⟩
  have h1 := Subgroup.relIndex_mul_relIndex ⊥ (G (s + (k + 2)) (s + 1)) (G (s + (k + 2)) s) bot_le (G_le s)
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, card_G, card_G s,
    Finset.sum_congr rfl fun i _ => card_step s i, Finset.sum_add_distrib, pow_add] at h1
  have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) h1
  rw [h2, Fin.sum_univ_eq_sum_range (fun i => b (i + 1 - s)), sum_b]

end OMA.P_arxiv_2008_13423_c2

open OMA.S_arxiv_2008_13423_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2008_13423_c2.main := by
  exact OMA.P_arxiv_2008_13423_c2.final
