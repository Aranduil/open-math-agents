import OMAStatements.S_arxiv_2501_12055_c2
import Mathlib

/-!
Proof for arxiv-2501.12055-c2.

Forests are coded on `ℕ` as parent maps `f v = some (u, j)` (label `v` hangs under the `j`-th
odd child of its grandparent `u`); the forests on `0, ..., n - 1` are built by inserting the
largest label `n` in one of the `1 + k n` slots, and `toRF` transports the sums of the statement
to this coding (every statistic of the statement is translated in a lemma).

1. Insertion of the largest label gives, for all forests, the recurrences
   `B(n+1) = opBar (B n) (H n)` and `H(n+1) = opHat (B n) (H n)` of the bar and hat sums of
   `X ^ (non-root leaves)`, whose sum is the advance operator, so `B n + H n = A n`.
2. For the plain (restricted) forests, put `R(n)` for the sum of
   `X ^ s * (1 + X) ^ (n - 1 - 2 s)` over plain bar forests and of `X ^ s * (1 + X) ^ (n - 2 s)`
   over plain hat forests (`s` the number of non-root leaves, which equals the number of old
   leaves there). The same two recurrences hold for these sums. The proof is the bijection of
   the Consensus Board's claude seat (job_f8e22e34c2824261), checked exhaustively by computer
   before formalizing: a plain forest on `n + 1` labels either stays plain when `n` is removed
   (then `n` is a new root, a child of an old leaf, or a child of a label in the set `P` of
   labels that are not non-root leaves and have no leaf grandchild, `|P| = n - 2 s`), or it comes
   from a plain forest `H` on `n` labels, a label `q ∈ P` and a slot `j` by the move `Psi`: `v`
   is the largest grandchild of `q`, or the next root after `q` when `q` is a clean root; the
   grandchildren of `v` move to `q` and `n` is put under `v`. `PsiInv` undoes it, and both
   inverse laws, plainness, the statistic and the bar/hat class are proved.
3. Induction from `n = 1` gives `B = R` and the same for hat; grouping by the number of old
   leaves gives the gamma sums, and each term is fixed by `reflect (n - 1)` (bar) or by
   `X * reflect (n - 1)` (hat), which gives the two reflect relations.
-/


namespace OMA.P2501
open Polynomial Finset OMA.S_arxiv_2501_12055_c2
open Classical

abbrev RF := ℕ → Option (ℕ × ℕ)

def Valid (k n : ℕ) (f : RF) : Prop :=
  (∀ v, n ≤ v → f v = none) ∧ ∀ v u j, f v = some (u, j) → u < v ∧ j < k

/-- Slots for a new label `n`. -/
noncomputable def slots (k n : ℕ) : Finset (Option (ℕ × ℕ)) :=
  insert none ((range n ×ˢ range k).image some)

noncomputable def forests (k : ℕ) : ℕ → Finset RF
  | 0 => {fun _ => none}
  | n + 1 => (forests k n).biUnion fun g => (slots k n).image fun c => Function.update g n c

lemma mem_slots {k n : ℕ} {c : Option (ℕ × ℕ)} :
    c ∈ slots k n ↔ ∀ u j, c = some (u, j) → u < n ∧ j < k := by
  unfold slots
  constructor
  · intro h u j hc
    subst hc
    simp only [mem_insert, mem_image, mem_product, mem_range] at h
    rcases h with h | ⟨⟨a, b⟩, ⟨ha, hb⟩, he⟩
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨ha, hb⟩
  · intro h
    rcases c with _ | ⟨u, j⟩
    · simp
    · have := h u j rfl
      simp only [mem_insert, mem_image, mem_product, mem_range]
      right
      exact ⟨(u, j), this, rfl⟩

lemma valid_succ {k n : ℕ} {f : RF} :
    Valid k (n + 1) f ↔ Valid k n (Function.update f n none) ∧ f n ∈ slots k n := by
  rw [mem_slots]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun v hv => ?_, fun v u j hv => ?_⟩, fun u j hc => ?_⟩
    · rcases Nat.eq_or_lt_of_le hv with rfl | hv
      · simp
      · rw [Function.update_of_ne (by omega)]; exact h1 v hv
    · by_cases hvn : v = n
      · subst hvn; simp at hv
      · rw [Function.update_of_ne hvn] at hv; exact h2 v u j hv
    · exact h2 n u j hc
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun v hv => ?_, fun v u j hv => ?_⟩
    · have := h1 v (by omega)
      rwa [Function.update_of_ne (by omega)] at this
    · by_cases hvn : v = n
      · subst hvn; exact h3 u j hv
      · apply h2 v u j
        rwa [Function.update_of_ne hvn]

lemma update_self_none {f : RF} {n : ℕ} (h : f n = none) : Function.update f n none = f := by
  funext v; by_cases hv : v = n
  · subst hv; simp [h]
  · simp [Function.update_of_ne hv]

lemma mem_forests {k n : ℕ} {f : RF} : f ∈ forests k n ↔ Valid k n f := by
  induction n generalizing f with
  | zero =>
    simp only [forests, mem_singleton]
    constructor
    · rintro rfl; exact ⟨fun _ _ => rfl, fun v u j h => by simp at h⟩
    · rintro ⟨h1, -⟩; funext v; exact h1 v (Nat.zero_le _)
  | succ n ih =>
    rw [valid_succ]
    simp only [forests, mem_biUnion, mem_image]
    constructor
    · rintro ⟨g, hg, c, hc, rfl⟩
      have hg' := ih.1 hg
      have hgn : g n = none := hg'.1 n le_rfl
      refine ⟨?_, by simpa using hc⟩
      rw [Function.update_idem, update_self_none hgn]; exact hg'
    · rintro ⟨h1, h2⟩
      refine ⟨_, ih.2 h1, f n, h2, ?_⟩
      funext v; by_cases hv : v = n
      · subst hv; simp
      · simp [Function.update_of_ne hv]

/-- Sums over forests on `n + 1` labels split by the slot of the label `n`. -/
lemma sum_forests_succ {M : Type*} [AddCommMonoid M] (k n : ℕ) (φ : RF → M) :
    ∑ f ∈ forests k (n + 1), φ f =
      ∑ g ∈ forests k n, ∑ c ∈ slots k n, φ (Function.update g n c) := by
  simp only [forests]
  rw [sum_biUnion]
  · refine sum_congr rfl fun g hg => ?_
    rw [sum_image]
    intro c _ c' _ h
    have := congrFun h n
    simpa using this
  · intro g hg g' hg' hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro f hf hf'
    simp only [mem_image] at hf hf'
    obtain ⟨c, -, rfl⟩ := hf
    obtain ⟨c', -, he⟩ := hf'
    apply hne
    have hgn : g n = none := (mem_forests.1 hg).1 n le_rfl
    have hgn' : g' n = none := (mem_forests.1 hg').1 n le_rfl
    have := congrArg (fun f => Function.update f n none) he
    simp only [Function.update_idem] at this
    rw [update_self_none hgn, update_self_none hgn'] at this
    exact this.symm

/-! ### From the statement's forests to `RF` -/

variable {k n : ℕ}

def toRF (F : Forest k n) : RF := fun v =>
  if h : v < n then (F ⟨v, h⟩).map (fun q => ((q.1 : ℕ), (q.2 : ℕ))) else none

lemma toRF_valid (F : Forest k n) : Valid k n (toRF F) := by
  refine ⟨fun v hv => by simp [toRF, show ¬ v < n by omega], fun v u j h => ?_⟩
  unfold toRF at h
  split_ifs at h with hv
  · rcases hF : F ⟨v, hv⟩ with _ | ⟨a, b⟩
    · simp [hF] at h
    · simp only [hF, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨a.2, b.2⟩

lemma toRF_injective : Function.Injective (toRF (k := k) (n := n)) := by
  intro F F' h
  funext v
  have := congrFun h v
  simp only [toRF, v.2, dite_true] at this
  rcases hF : F v with _ | ⟨a, b⟩ <;> rcases hF' : F' v with _ | ⟨a', b'⟩ <;>
    simp [hF, hF'] at this ⊢
  · obtain ⟨h1, h2⟩ := this
    exact ⟨Fin.ext h1, Fin.ext h2⟩

lemma toRF_surj (f : RF) (hf : Valid k n f) : ∃ F : Forest k n, toRF F = f := by
  refine ⟨fun v => match h : f v with
    | none => none
    | some (u, j) => some (⟨u, (hf.2 v u j h).1⟩, ⟨j, (hf.2 v u j h).2⟩), ?_⟩
  funext v
  by_cases hv : v < n
  · simp only [toRF, hv, dite_true]
    split <;> simp_all
  · simp only [toRF, hv, dite_false]; exact (hf.1 v (by omega)).symm

lemma toRF_apply_lt (F : Forest k n) (v : Fin n) :
    toRF F v = (F v).map (fun q => ((q.1 : ℕ), (q.2 : ℕ))) := by
  simp [toRF, v.2]

/-- Transport of sums. -/
lemma sum_transport {M : Type*} [AddCommMonoid M] (φ : RF → M) :
    ∑ F : Forest k n, φ (toRF F) = ∑ f ∈ forests k n, φ f := by
  refine sum_nbij toRF (fun F _ => mem_forests.2 (toRF_valid F))
    (fun F _ F' _ h => toRF_injective h) (fun f hf => ?_) (fun _ _ => rfl)
  obtain ⟨F, rfl⟩ := toRF_surj f (mem_forests.1 hf)
  exact ⟨F, mem_univ _, rfl⟩

end OMA.P2501

namespace OMA.P2501
open Polynomial Finset OMA.S_arxiv_2501_12055_c2
open Classical

/-! ### Predicates on `RF` -/

def gcR (f : RF) (w u : ℕ) : Prop := ∃ j, f w = some (u, j)
def leafR (f : RF) (v : ℕ) : Prop := ∀ w, ¬ gcR f w v
def isMax (f : RF) (u v : ℕ) : Prop := gcR f v u ∧ ∀ w, gcR f w u → w ≤ v
def allLast (k : ℕ) (f : RF) (r : ℕ) : Prop := ∀ w j, f w = some (r, j) → j = k - 1
def nextOK (n : ℕ) (f : RF) (r w : ℕ) : Prop := ∀ r', r < r' → r' < n → f r' = none → w < r'
def isMaxRoot (n : ℕ) (f : RF) (r : ℕ) : Prop :=
  r < n ∧ f r = none ∧ ∀ r', r' < n → f r' = none → r' ≤ r
def barR (k n : ℕ) (f : RF) : Prop := ∀ r, isMaxRoot n f r → allLast k f r
def YR (f : RF) : Prop := ∀ u w w', gcR f w u → gcR f w' u → w < w' → ¬ leafR f w
def RR (k n : ℕ) (f : RF) : Prop :=
  ∀ r w, r < n → f r = none → isMax f r w → leafR f w → allLast k f r → nextOK n f r w → False
def restr (k n : ℕ) (f : RF) : Prop := YR f ∧ RR k n f
noncomputable def statR (n : ℕ) (f : RF) : ℕ :=
  ((range n).filter fun v => f v ≠ none ∧ leafR f v).card
noncomputable def OLR (n : ℕ) (f : RF) : ℕ :=
  ((range n).filter fun v => leafR f v ∧ ∃ u, isMax f u v).card

variable {k n : ℕ}

lemma gcR_lt {f : RF} (hf : Valid k n f) {w u : ℕ} (h : gcR f w u) : u < w ∧ w < n := by
  obtain ⟨j, hj⟩ := h
  refine ⟨(hf.2 w u j hj).1, ?_⟩
  by_contra hc
  rw [hf.1 w (by omega)] at hj
  cases hj

lemma gcR_unique {f : RF} {w u u' : ℕ} (h : gcR f w u) (h' : gcR f w u') : u = u' := by
  obtain ⟨j, hj⟩ := h; obtain ⟨j', hj'⟩ := h'
  rw [hj] at hj'; simp only [Option.some.injEq, Prod.mk.injEq] at hj'; exact hj'.1

/-! ### Transport of the statement's predicates -/

lemma card_fin_eq (P : ℕ → Prop) :
    Nat.card {v : Fin n // P v} = ((range n).filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine card_nbij (fun v => (v : ℕ)) (fun v hv => ?_) (fun a _ b _ h => Fin.ext h) (fun a ha => ?_)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, mem_range] at hv ⊢
    exact ⟨v.2, hv⟩
  · simp only [coe_filter, mem_range] at ha
    refine ⟨⟨a, ha.1⟩, ?_, rfl⟩
    simp only [coe_filter, mem_univ, true_and]
    exact ha.2

section transport
variable (F : Forest k n)

lemma hangs_iff (w : Fin n) (u j : ℕ) : Hangs F w u j ↔ toRF F w = some (u, j) := by
  rw [toRF_apply_lt]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩; simp [hq]
  · intro h
    rcases hq : F w with _ | q
    · simp [hq] at h
    · simp only [hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨q, hq, h.1, h.2⟩

lemma grandchild_iff (w : Fin n) (u : ℕ) : IsGrandChild F w u ↔ gcR (toRF F) w u := by
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨q.2, by rw [toRF_apply_lt, hq]; rfl⟩
  · rintro ⟨j, hj⟩
    obtain ⟨q, hq, h1, -⟩ := (hangs_iff F w u j).2 hj
    exact ⟨q, hq, h1⟩

lemma root_iff (r : ℕ) : IsRoot F r ↔ r < n ∧ toRF F r = none := by
  constructor
  · rintro ⟨h, hr⟩; refine ⟨h, ?_⟩; simp [toRF, h, hr]
  · rintro ⟨h, hr⟩; refine ⟨h, ?_⟩; simpa [toRF, h] using hr

lemma leaf_iff (v : Fin n) : IsLeaf F v ↔ leafR (toRF F) v := by
  constructor
  · intro h w hw
    have hl := (gcR_lt (toRF_valid F) hw).2
    exact h ⟨w, hl⟩ ((grandchild_iff F ⟨w, hl⟩ v).2 hw)
  · intro h w hw
    exact h w ((grandchild_iff F w v).1 hw)

lemma old_iff (v : Fin n) : IsOld F v ↔ ∃ u, isMax (toRF F) u v := by
  constructor
  · rintro ⟨q, hq, hmax⟩
    refine ⟨q.1, ⟨q.2, by rw [toRF_apply_lt, hq]; rfl⟩, fun w hw => ?_⟩
    have hl := (gcR_lt (toRF_valid F) hw).2
    exact hmax ⟨w, hl⟩ ((grandchild_iff F ⟨w, hl⟩ _).2 hw)
  · rintro ⟨u, hu, hmax⟩
    obtain ⟨q, hq, h1⟩ := (grandchild_iff F v u).2 hu
    refine ⟨q, hq, fun w hw => ?_⟩
    rw [h1] at hw
    exact hmax w ((grandchild_iff F w u).1 hw)

lemma ne_none_iff (v : Fin n) : F v ≠ none ↔ toRF F v ≠ none := by
  rw [toRF_apply_lt]; simp

lemma plain_iff : Plain F ↔ restr k n (toRF F) := by
  set f := toRF F
  have hv := toRF_valid F
  -- no young leaf ↔ YR
  have hY : (∀ v, IsLeaf F v → ¬ IsYoung F v) ↔ YR f := by
    constructor
    · intro h u w w' hw hw' hlt hleaf
      have hwn := (gcR_lt hv hw).2
      apply h ⟨w, hwn⟩ ((leaf_iff F ⟨w, hwn⟩).2 hleaf)
      refine ⟨?_, fun hold => ?_⟩
      · rw [ne_none_iff]; obtain ⟨j, hj⟩ := hw; simp [f, hj]
      · obtain ⟨u', hu', hmax⟩ := (old_iff F ⟨w, hwn⟩).1 hold
        have := gcR_unique hw hu'; subst this
        have := hmax w' hw'; simp at this; omega
    · intro h v hleaf ⟨hne, hnold⟩
      apply hnold
      rw [ne_none_iff] at hne
      obtain ⟨⟨u, j⟩, hq⟩ := Option.ne_none_iff_exists'.1 hne
      rw [old_iff]
      refine ⟨u, ⟨j, hq⟩, fun w hw => ?_⟩
      by_contra hlt; push_neg at hlt
      exact h u v w ⟨j, hq⟩ hw hlt ((leaf_iff F v).1 hleaf)
  unfold Plain restr
  rw [hY]
  constructor
  · rintro ⟨hy, hr⟩
    refine ⟨hy, fun r w hrn hroot hmax hleaf hlast hnext => ?_⟩
    have hwn := (gcR_lt hv hmax.1).2
    apply hr ⟨w, hwn⟩
    refine ⟨(leaf_iff F ⟨w, hwn⟩).2 hleaf, (old_iff F ⟨w, hwn⟩).2 ⟨r, hmax⟩, r,
      (root_iff F r).2 ⟨hrn, hroot⟩, (grandchild_iff F ⟨w, hwn⟩ r).2 hmax.1, ?_, ?_, ?_⟩
    · intro w' hw' hl'
      have hw'R := (grandchild_iff F w' r).1 hw'
      have hle := hmax.2 w' hw'R
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · exact absurd ((leaf_iff F w').1 hl') (hy r w' w hw'R hmax.1 hlt)
      · exact Fin.ext heq
    · intro w' j hh
      exact hlast w' j ((hangs_iff F w' r j).1 hh)
    · intro r' hr' hlt
      obtain ⟨hr'n, hr'0⟩ := (root_iff F r').1 hr'
      exact hnext r' hlt hr'n hr'0
  · rintro ⟨hy, hr⟩
    refine ⟨hy, fun u hu => ?_⟩
    obtain ⟨hleaf, hold, r, hroot, hgc, -, hlast, hnext⟩ := hu
    obtain ⟨hrn, hr0⟩ := (root_iff F r).1 hroot
    obtain ⟨u', hu'⟩ := (old_iff F u).1 hold
    have := gcR_unique ((grandchild_iff F u r).1 hgc) hu'.1; subst this
    refine hr r u hrn hr0 hu' ((leaf_iff F u).1 hleaf) (fun w j hj => ?_) (fun r' h1 h2 h3 => ?_)
    · have hwn := (gcR_lt hv ⟨j, hj⟩).2
      exact hlast ⟨w, hwn⟩ j ((hangs_iff F ⟨w, hwn⟩ r j).2 hj)
    · exact hnext r' ((root_iff F r').2 ⟨h2, h3⟩) h1

lemma inBar_iff : InBar F ↔ barR k n (toRF F) := by
  constructor
  · intro h r ⟨hrn, hr0, hmax⟩ w j hw
    have hwn := (gcR_lt (toRF_valid F) ⟨j, hw⟩).2
    refine h r ((root_iff F r).2 ⟨hrn, hr0⟩) (fun r' hr' => ?_) ⟨w, hwn⟩ j
      ((hangs_iff F ⟨w, hwn⟩ r j).2 hw)
    obtain ⟨a, b⟩ := (root_iff F r').1 hr'; exact hmax r' a b
  · intro h r hr hmax w j hw
    obtain ⟨hrn, hr0⟩ := (root_iff F r).1 hr
    exact h r ⟨hrn, hr0, fun r' a b => hmax r' ((root_iff F r').2 ⟨a, b⟩)⟩ w j
      ((hangs_iff F w r j).1 hw)

lemma stat_eq : lleafSubSi F = statR n (toRF F) := by
  unfold lleafSubSi statR
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun v => by rw [ne_none_iff, leaf_iff]),
    card_fin_eq (n := n) (fun v => toRF F v ≠ none ∧ leafR (toRF F) v)]
  congr 1; ext; simp

lemma OL_eq : oldLeaves F = OLR n (toRF F) := by
  unfold oldLeaves OLR
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun v => by rw [old_iff, leaf_iff]),
    card_fin_eq (n := n) (fun v => leafR (toRF F) v ∧ ∃ u, isMax (toRF F) u v)]
  congr 1; ext; simp

end transport
end OMA.P2501

namespace OMA.P2501
open Polynomial Finset OMA.S_arxiv_2501_12055_c2
open Classical

variable {k n : ℕ}

/-! ### Inserting the label `n` -/

lemma upd_ne (g : RF) (c : Option (ℕ × ℕ)) {v : ℕ} (hv : v ≠ n) :
    Function.update g n c v = g v :=
  Function.update_of_ne hv _ _

lemma gn_none {g : RF} (hg : Valid k n g) : g n = none := hg.1 n le_rfl

lemma gcR_upd {g : RF} (hg : Valid k n g) (c : Option (ℕ × ℕ)) (w u : ℕ) :
    gcR (Function.update g n c) w u ↔ gcR g w u ∨ (w = n ∧ ∃ j, c = some (u, j)) := by
  by_cases hw : w = n
  · rw [hw]
    simp only [gcR, Function.update_self, gn_none hg, true_and]
    simp
  · simp only [gcR, upd_ne g c hw, hw, false_and, or_false]

lemma leafR_upd {g : RF} (hg : Valid k n g) (c : Option (ℕ × ℕ)) (v : ℕ) :
    leafR (Function.update g n c) v ↔ leafR g v ∧ ∀ j, c ≠ some (v, j) := by
  unfold leafR
  simp only [gcR_upd hg c]
  constructor
  · intro h
    refine ⟨fun w hw => h w (Or.inl hw), fun j hj => h n (Or.inr ⟨rfl, j, hj⟩)⟩
  · rintro ⟨h1, h2⟩ w (hw | ⟨-, j, hj⟩)
    · exact h1 w hw
    · exact h2 j hj

lemma leafR_upd_n {g : RF} (hg : Valid k n g) (c : Option (ℕ × ℕ))
    (hc : ∀ j, c ≠ some (n, j)) : leafR (Function.update g n c) n := by
  rw [leafR_upd hg c]
  refine ⟨fun w ⟨j, hj⟩ => ?_, hc⟩
  have := (hg.2 w n j hj).1
  rw [hg.1 w (by omega)] at hj; cases hj

/-- `δ`: does attaching under `u` add a non-root leaf? -/
noncomputable def dl (g : RF) (u : ℕ) : ℕ := if g u ≠ none ∧ leafR g u then 0 else 1

lemma statR_upd_none {g : RF} (hg : Valid k n g) :
    statR (n + 1) (Function.update g n none) = statR n g := by
  unfold statR
  rw [range_add_one, filter_insert, if_neg (by simp)]
  congr 1
  refine filter_congr fun v hv => ?_
  rw [mem_range] at hv
  rw [upd_ne g none (by omega), leafR_upd hg none v]
  simp

lemma statR_upd_some {g : RF} (hg : Valid k n g) {u j : ℕ} (hu : u < n) :
    statR (n + 1) (Function.update g n (some (u, j))) = statR n g + dl g u := by
  have hc : ∀ j', some (u, j) ≠ some (n, j') := by
    intro j' h; simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
  unfold statR
  rw [range_add_one, filter_insert, if_pos ⟨by simp, leafR_upd_n hg _ hc⟩,
    card_insert_of_notMem (by simp)]
  have hfil : (range n).filter (fun v => Function.update g n (some (u, j)) v ≠ none ∧
      leafR (Function.update g n (some (u, j))) v) =
      (range n).filter (fun v => (g v ≠ none ∧ leafR g v) ∧ v ≠ u) := by
    refine filter_congr fun v hv => ?_
    rw [mem_range] at hv
    rw [upd_ne g _ (by omega), leafR_upd hg _ v]
    simp only [ne_eq, Option.some.injEq, Prod.mk.injEq, not_and, forall_eq', and_assoc]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨a, b, fun h => c j h.symm rfl⟩
    · rintro ⟨a, b, c⟩; exact ⟨a, b, fun j1 h _ => c h.symm⟩
  rw [hfil]
  unfold dl
  split_ifs with hl
  · have : (range n).filter (fun v => (g v ≠ none ∧ leafR g v) ∧ v ≠ u) =
        ((range n).filter fun v => g v ≠ none ∧ leafR g v).erase u := by
      ext v; simp only [mem_filter, mem_erase]; tauto
    rw [this, card_erase_of_mem (by simp [hu, hl])]
    have : 0 < ((range n).filter fun v => g v ≠ none ∧ leafR g v).card :=
      card_pos.2 ⟨u, by simp [hu, hl]⟩
    omega
  · congr 2
    refine filter_congr fun v _ => ?_
    constructor
    · exact fun h => h.1
    · intro h; refine ⟨h, fun hvu => hl ?_⟩; rw [← hvu]; exact h

lemma root0 {g : RF} (hg : Valid k n g) : g 0 = none := by
  rcases h : g 0 with _ | ⟨u, j⟩
  · rfl
  · have := (hg.2 0 u j h).1; omega

/-- The greatest root exists. -/
lemma exists_maxRoot {g : RF} (hg : Valid k n g) (hn : 1 ≤ n) : ∃ r, isMaxRoot n g r := by
  let S := (range n).filter fun r => g r = none
  have hS : S.Nonempty := ⟨0, by simp [S, root0 hg]; omega⟩
  refine ⟨S.max' hS, ?_⟩
  have hm := S.max'_mem hS
  simp only [S, mem_filter, mem_range] at hm
  exact ⟨hm.1, hm.2, fun r' h1 h2 => S.le_max' r' (by simp [S, h1, h2])⟩

lemma maxRoot_unique {g : RF} {r r' : ℕ} (h : isMaxRoot n g r) (h' : isMaxRoot n g r') : r = r' :=
  le_antisymm (h'.2.2 r h.1 h.2.1) (h.2.2 r' h'.1 h'.2.1)

lemma barR_iff_of_maxRoot {g : RF} {r : ℕ} (hr : isMaxRoot n g r) :
    barR k n g ↔ allLast k g r :=
  ⟨fun h => h r hr, fun h r' hr' => maxRoot_unique hr hr' ▸ h⟩

lemma barR_upd_none {g : RF} (hg : Valid k n g) :
    barR k (n + 1) (Function.update g n none) := by
  intro r hr w j hw
  have hrn : r = n := by
    apply le_antisymm (by have := hr.1; omega)
    exact hr.2.2 n (by omega) (by simp)
  rw [hrn] at hw
  exfalso
  by_cases hwn : w = n
  · rw [hwn] at hw; simp at hw
  · rw [upd_ne _ _ hwn] at hw
    have := (hg.2 w _ j hw).1
    rw [hg.1 w (by omega)] at hw; cases hw

lemma maxRoot_upd_some {g : RF} {r u j : ℕ} (hr : isMaxRoot n g r) :
    isMaxRoot (n + 1) (Function.update g n (some (u, j))) r := by
  refine ⟨by have := hr.1; omega, by rw [upd_ne g _ (by have := hr.1; omega)]; exact hr.2.1,
    fun r' h1 h2 => ?_⟩
  by_cases hr'n : r' = n
  · rw [hr'n] at h2; simp at h2
  · rw [upd_ne g _ hr'n] at h2; exact hr.2.2 r' (by omega) h2

lemma barR_upd_some {g : RF} (hg : Valid k n g) {u j r : ℕ} (hr : isMaxRoot n g r) :
    barR k (n + 1) (Function.update g n (some (u, j))) ↔ allLast k g r ∧ (u = r → j = k - 1) := by
  rw [barR_iff_of_maxRoot (maxRoot_upd_some hr)]
  constructor
  · intro h
    refine ⟨fun w j' hw => h w j' ?_, fun hur => h n j (by simp [hur])⟩
    rwa [upd_ne g _ (by rintro rfl; rw [gn_none hg] at hw; cases hw)]
  · rintro ⟨h1, h2⟩ w j' hw
    by_cases hwn : w = n
    · rw [hwn] at hw; simp at hw; obtain ⟨rfl, rfl⟩ := hw; exact h2 rfl
    · rw [upd_ne g _ hwn] at hw; exact h1 w j' hw

end OMA.P2501

namespace OMA.P2501
open Polynomial Finset OMA.S_arxiv_2501_12055_c2
open Classical

variable {k n : ℕ}

noncomputable def opBar (k n : ℕ) (a b : ℤ[X]) : ℤ[X] :=
  a + b + C (k : ℤ) * X * derivative a + C ((k : ℤ) * ((n : ℤ) - 1) + 1) * X * a -
    C (k : ℤ) * X ^ 2 * derivative a

noncomputable def opHat (k n : ℕ) (a b : ℤ[X]) : ℤ[X] :=
  C ((k : ℤ) - 1) * X * a + C (k : ℤ) * X * derivative b + C ((k : ℤ) * n) * X * b -
    C (k : ℤ) * X ^ 2 * derivative b

lemma opBar_sum {ι : Type*} (s : Finset ι) (A B : ι → ℤ[X]) :
    opBar k n (∑ i ∈ s, A i) (∑ i ∈ s, B i) = ∑ i ∈ s, opBar k n (A i) (B i) := by
  simp only [opBar, derivative_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]

lemma opHat_sum {ι : Type*} (s : Finset ι) (A B : ι → ℤ[X]) :
    opHat k n (∑ i ∈ s, A i) (∑ i ∈ s, B i) = ∑ i ∈ s, opHat k n (A i) (B i) := by
  simp only [opHat, derivative_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]

lemma X_mul_derivative_X_pow (s : ℕ) : X * derivative ((X : ℤ[X]) ^ s) = (s : ℤ[X]) * X ^ s := by
  rw [derivative_X_pow]
  rcases s with _ | s
  · simp
  · simp only [Nat.add_sub_cancel, map_natCast]; ring

lemma opBar_pow_zero (s : ℕ) :
    opBar k n (X ^ s) 0 = X ^ s + ((k : ℤ[X]) * (s : ℤ[X])) * X ^ s +
      ((k : ℤ[X]) * ((n : ℤ[X]) - 1) + 1 - (k : ℤ[X]) * (s : ℤ[X])) * X ^ (s + 1) := by
  have h := X_mul_derivative_X_pow s
  unfold opBar
  have h2 : C (k : ℤ) * X ^ 2 * derivative ((X : ℤ[X]) ^ s) = (k : ℤ[X]) * (s : ℤ[X]) * X ^ (s + 1) := by
    rw [show C (k : ℤ) * X ^ 2 * derivative ((X : ℤ[X]) ^ s) =
      C (k : ℤ) * X * (X * derivative (X ^ s)) by ring, h]; simp; ring
  have h1 : C (k : ℤ) * X * derivative ((X : ℤ[X]) ^ s) = (k : ℤ[X]) * (s : ℤ[X]) * X ^ s := by
    rw [mul_assoc, h]; simp; ring
  rw [h1, h2]; simp; ring

lemma opBar_zero_pow (s : ℕ) : opBar k n 0 (X ^ s) = X ^ s := by simp [opBar]

lemma opHat_pow_zero (s : ℕ) : opHat k n (X ^ s) 0 = ((k : ℤ[X]) - 1) * X ^ (s + 1) := by
  simp [opHat]; ring

lemma opHat_zero_pow (s : ℕ) :
    opHat k n 0 (X ^ s) = ((k : ℤ[X]) * (s : ℤ[X])) * X ^ s +
      ((k : ℤ[X]) * (n : ℤ[X]) - (k : ℤ[X]) * (s : ℤ[X])) * X ^ (s + 1) := by
  have h := X_mul_derivative_X_pow s
  unfold opHat
  have h2 : C (k : ℤ) * X ^ 2 * derivative ((X : ℤ[X]) ^ s) = (k : ℤ[X]) * (s : ℤ[X]) * X ^ (s + 1) := by
    rw [show C (k : ℤ) * X ^ 2 * derivative ((X : ℤ[X]) ^ s) =
      C (k : ℤ) * X * (X * derivative (X ^ s)) by ring, h]; simp; ring
  have h1 : C (k : ℤ) * X * derivative ((X : ℤ[X]) ^ s) = (k : ℤ[X]) * (s : ℤ[X]) * X ^ s := by
    rw [mul_assoc, h]; simp; ring
  rw [h1, h2]; simp; ring

/-- Splitting a sum of `X ^ (s + δ)`. -/
lemma sum_pow_dl (g : RF) (U : Finset ℕ) (s : ℕ) :
    ∑ u ∈ U, (X : ℤ[X]) ^ (s + dl g u) =
      ((U.filter fun u => g u ≠ none ∧ leafR g u).card : ℤ[X]) * X ^ s +
      ((U.filter fun u => ¬ (g u ≠ none ∧ leafR g u)).card : ℤ[X]) * X ^ (s + 1) := by
  have : ∀ u, (X : ℤ[X]) ^ (s + dl g u) =
      if g u ≠ none ∧ leafR g u then X ^ s else X ^ (s + 1) := by
    intro u; unfold dl; split_ifs <;> simp
  simp only [this]
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]

lemma statR_le {g : RF} (hg : Valid k n g) (hn : 1 ≤ n) : statR n g + 1 ≤ n := by
  unfold statR
  have : (range n).filter (fun v => g v ≠ none ∧ leafR g v) ⊆ (range n).erase 0 := by
    intro v hv; simp only [mem_filter] at hv; simp only [mem_erase]
    refine ⟨fun h => hv.2.1 (h ▸ root0 hg), hv.1⟩
  have := card_le_card this
  rw [card_erase_of_mem (by simp; omega), card_range] at this
  omega

/-- The count of non-root leaves away from a root. -/
lemma card_erase_root {g : RF} (hg : Valid k n g) {r : ℕ} (hr : r < n) (hr0 : g r = none) :
    (((range n).erase r).filter fun u => g u ≠ none ∧ leafR g u).card = statR n g ∧
    (((range n).erase r).filter fun u => ¬ (g u ≠ none ∧ leafR g u)).card + statR n g + 1 = n := by
  have h1 : ((range n).erase r).filter (fun u => g u ≠ none ∧ leafR g u) =
      (range n).filter fun u => g u ≠ none ∧ leafR g u := by
    ext u; simp only [mem_filter, mem_erase]
    constructor
    · exact fun h => ⟨h.1.2, h.2⟩
    · intro h; exact ⟨⟨fun hu => h.2.1 (hu ▸ hr0), h.1⟩, h.2⟩
  refine ⟨by rw [h1]; rfl, ?_⟩
  have := card_filter_add_card_filter_not (s := (range n).erase r)
    (fun u => g u ≠ none ∧ leafR g u)
  rw [card_erase_of_mem (by simpa using hr), card_range, h1] at this
  unfold statR; omega

lemma sum_slots {M : Type*} [AddCommMonoid M] (φ : Option (ℕ × ℕ) → M) :
    ∑ c ∈ slots k n, φ c = φ none + ∑ u ∈ range n, ∑ j ∈ range k, φ (some (u, j)) := by
  unfold slots
  rw [sum_insert (by simp), sum_image (by intro a _ b _ h; simpa using h), sum_product]

lemma dl_root {g : RF} {r : ℕ} (hr0 : g r = none) : dl g r = 1 := by
  simp [dl, hr0]

/-- The bar part of the children of `g`. -/
lemma children_bar {g : RF} (hg : Valid k n g) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∑ c ∈ slots k n, (if barR k (n + 1) (Function.update g n c) then
      (X : ℤ[X]) ^ statR (n + 1) (Function.update g n c) else 0) =
    if barR k n g then opBar k n (X ^ statR n g) 0 else opBar k n 0 (X ^ statR n g) := by
  obtain ⟨r, hr⟩ := exists_maxRoot hg hn
  rw [sum_slots, if_pos (barR_upd_none hg), statR_upd_none hg, barR_iff_of_maxRoot hr]
  have hsum : ∀ u ∈ range n, ∑ j ∈ range k, (if barR k (n + 1) (Function.update g n (some (u, j)))
      then (X : ℤ[X]) ^ statR (n + 1) (Function.update g n (some (u, j))) else 0) =
      ∑ j ∈ range k, (if allLast k g r ∧ (u = r → j = k - 1) then
        (X : ℤ[X]) ^ (statR n g + dl g u) else 0) := by
    intro u hu
    refine sum_congr rfl fun j _ => ?_
    rw [barR_upd_some hg hr, statR_upd_some hg (mem_range.1 hu)]
    split_ifs <;> rfl
  rw [sum_congr rfl hsum]
  set s := statR n g
  by_cases hl : allLast k g r
  · rw [if_pos hl, opBar_pow_zero]
    simp only [hl, true_and]
    rw [← add_sum_erase _ _ (mem_range.2 hr.1)]
    have hr1 : ∑ j ∈ range k, (if r = r → j = k - 1 then (X : ℤ[X]) ^ (s + dl g r) else 0) =
        X ^ (s + 1) := by
      simp only [forall_const]
      rw [sum_ite_eq' (range k) (k - 1), if_pos (by simp; omega), dl_root hr.2.1]
    have hr2 : ∀ u ∈ (range n).erase r, ∑ j ∈ range k,
        (if u = r → j = k - 1 then (X : ℤ[X]) ^ (s + dl g u) else 0) =
        (k : ℤ[X]) * X ^ (s + dl g u) := by
      intro u hu
      have : u ≠ r := (mem_erase.1 hu).1
      simp [this]
    rw [hr1, sum_congr rfl hr2, ← mul_sum, sum_pow_dl]
    obtain ⟨c1, c2⟩ := card_erase_root hg hr.1 hr.2.1
    rw [c1]
    set m := (((range n).erase r).filter fun u => ¬ (g u ≠ none ∧ leafR g u)).card
    have hm : (m : ℤ[X]) = (n : ℤ[X]) - s - 1 := by
      have := congrArg (fun x : ℕ => (x : ℤ[X])) c2
      simp only [Nat.cast_add, Nat.cast_one] at this
      linear_combination this
    rw [hm]; ring
  · rw [if_neg hl, opBar_zero_pow]
    simp [hl]

/-- The hat part of the children of `g`. -/
lemma children_hat {g : RF} (hg : Valid k n g) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∑ c ∈ slots k n, (if ¬ barR k (n + 1) (Function.update g n c) then
      (X : ℤ[X]) ^ statR (n + 1) (Function.update g n c) else 0) =
    if barR k n g then opHat k n (X ^ statR n g) 0 else opHat k n 0 (X ^ statR n g) := by
  obtain ⟨r, hr⟩ := exists_maxRoot hg hn
  rw [sum_slots, if_neg (not_not.2 (barR_upd_none hg)), barR_iff_of_maxRoot hr, zero_add]
  have hsum : ∀ u ∈ range n, ∑ j ∈ range k, (if ¬ barR k (n + 1) (Function.update g n (some (u, j)))
      then (X : ℤ[X]) ^ statR (n + 1) (Function.update g n (some (u, j))) else 0) =
      ∑ j ∈ range k, (if ¬ (allLast k g r ∧ (u = r → j = k - 1)) then
        (X : ℤ[X]) ^ (statR n g + dl g u) else 0) := by
    intro u hu
    refine sum_congr rfl fun j _ => ?_
    rw [barR_upd_some hg hr, statR_upd_some hg (mem_range.1 hu)]
    split_ifs <;> rfl
  rw [sum_congr rfl hsum]
  set s := statR n g
  by_cases hl : allLast k g r
  · rw [if_pos hl, opHat_pow_zero]
    simp only [hl, true_and]
    rw [← add_sum_erase _ _ (mem_range.2 hr.1)]
    have hr1 : ∑ j ∈ range k, (if ¬ (r = r → j = k - 1) then (X : ℤ[X]) ^ (s + dl g r) else 0) =
        ((k : ℤ[X]) - 1) * X ^ (s + 1) := by
      simp only [forall_const, dl_root hr.2.1]
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
      congr 1
      have : (range k).filter (fun j => ¬ j = k - 1) = (range k).erase (k - 1) := by
        ext j; simp [and_comm]
      rw [this, card_erase_of_mem (by simp; omega), card_range]
      push_cast [Nat.cast_sub hk]; ring
    have hr2 : ∀ u ∈ (range n).erase r, ∑ j ∈ range k,
        (if ¬ (u = r → j = k - 1) then (X : ℤ[X]) ^ (s + dl g u) else 0) = 0 := by
      intro u hu
      have : u ≠ r := (mem_erase.1 hu).1
      simp [this]
    rw [hr1, sum_congr rfl hr2, sum_const_zero, add_zero]
  · rw [if_neg hl, opHat_zero_pow]
    simp only [hl, false_and, not_false_eq_true, if_true, sum_const, card_range, nsmul_eq_mul]
    rw [← mul_sum, sum_pow_dl]
    have hc := card_filter_add_card_filter_not (s := range n) (fun u => g u ≠ none ∧ leafR g u)
    rw [card_range] at hc
    change (statR n g) + _ = n at hc
    set m := ((range n).filter fun u => ¬ (g u ≠ none ∧ leafR g u)).card
    have hm : (m : ℤ[X]) = (n : ℤ[X]) - s := by
      have := congrArg (fun x : ℕ => (x : ℤ[X])) hc
      simp only [Nat.cast_add] at this
      linear_combination this
    change (k : ℤ[X]) * ((statR n g : ℤ[X]) * X ^ s + (m : ℤ[X]) * X ^ (s + 1)) = _
    rw [hm]; ring

end OMA.P2501

namespace OMA.P2501
open Polynomial Finset OMA.S_arxiv_2501_12055_c2
open Classical

noncomputable def BS (k n : ℕ) : ℤ[X] :=
  ∑ f ∈ forests k n, if barR k n f then (X : ℤ[X]) ^ statR n f else 0
noncomputable def HS (k n : ℕ) : ℤ[X] :=
  ∑ f ∈ forests k n, if ¬ barR k n f then (X : ℤ[X]) ^ statR n f else 0

lemma BS_succ {k n : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    BS k (n + 1) = opBar k n (BS k n) (HS k n) := by
  unfold BS HS
  rw [opBar_sum, sum_forests_succ]
  refine sum_congr rfl fun g hg => ?_
  rw [children_bar (mem_forests.1 hg) hn hk]
  split_ifs <;> rfl

lemma HS_succ {k n : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    HS k (n + 1) = opHat k n (BS k n) (HS k n) := by
  unfold BS HS
  rw [opHat_sum, sum_forests_succ]
  refine sum_congr rfl fun g hg => ?_
  rw [children_hat (mem_forests.1 hg) hn hk]
  split_ifs <;> rfl

lemma sumBar_eq (k n : ℕ) : sumBar k n = BS k n := by
  unfold sumBar BS
  rw [sum_filter, ← sum_transport]
  refine sum_congr rfl fun F _ => ?_
  rw [stat_eq]
  by_cases h : InBar F
  · rw [if_pos h, if_pos ((inBar_iff F).1 h)]
  · rw [if_neg h, if_neg (fun h' => h ((inBar_iff F).2 h'))]

lemma sumHat_eq (k n : ℕ) : sumHat k n = HS k n := by
  unfold sumHat HS
  rw [sum_filter, ← sum_transport]
  refine sum_congr rfl fun F _ => ?_
  rw [stat_eq]
  by_cases h : InBar F
  · rw [if_neg (not_not.2 h), if_neg (not_not.2 ((inBar_iff F).1 h))]
  · rw [if_pos h, if_pos (fun h' => h ((inBar_iff F).2 h'))]

lemma op_add_eq_advance (k n : ℕ) (a b : ℤ[X]) :
    opBar k n a b + opHat k n a b = advance k n (a + b) := by
  unfold opBar opHat advance
  simp only [derivative_add, map_add, map_sub, map_one, map_mul, map_natCast]
  ring

lemma forests_one (k : ℕ) : forests k 1 = {fun _ => none} := by
  ext f
  rw [mem_forests, mem_singleton]
  constructor
  · intro hf; funext v
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · exact root0 hf
    · exact hf.1 v hv
  · rintro rfl; exact ⟨fun _ _ => rfl, fun v u j h => by simp at h⟩

lemma BS_one (k : ℕ) : BS k 1 = 1 ∧ HS k 1 = 0 := by
  have hb : barR k 1 (fun _ => none) := by
    intro r hr w j hw; simp at hw
  have hs : statR 1 (fun _ => none) = 0 := by simp [statR]
  unfold BS HS
  rw [forests_one, sum_singleton, sum_singleton, if_pos hb, if_neg (not_not.2 hb), hs]
  simp

lemma BS_add_HS (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) : BS k n + HS k n = eulerian k n := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨h1, h2⟩ := BS_one k
    rw [h1, h2]; simp [eulerian, advance]
  | succ n hn ih =>
    rw [BS_succ hn hk, HS_succ hn hk, op_add_eq_advance, ih]
    rfl

end OMA.P2501

namespace OMA.P2501
open Polynomial Finset OMA.S_arxiv_2501_12055_c2
open Classical

variable {k n : ℕ}

def nrl (f : RF) (v : ℕ) : Prop := f v ≠ none ∧ leafR f v

lemma nrl_of_gc_leaf {f : RF} {w u : ℕ} (hw : gcR f w u) (hl : leafR f w) : nrl f w := by
  obtain ⟨j, hj⟩ := hw; exact ⟨by simp [hj], hl⟩

lemma isMax_of_YR {f : RF} (hy : YR f) {w u : ℕ} (hw : gcR f w u) (hl : leafR f w) :
    isMax f u w := by
  refine ⟨hw, fun w' hw' => ?_⟩
  by_contra h; push_neg at h
  exact hy u w w' hw hw' h hl

lemma OLR_eq_stat {f : RF} (hy : YR f) : OLR n f = statR n f := by
  unfold OLR statR
  congr 1
  refine filter_congr fun v _ => ?_
  constructor
  · rintro ⟨hl, u, hu⟩
    obtain ⟨j, hj⟩ := hu.1
    exact ⟨by simp [hj], hl⟩
  · rintro ⟨hne, hl⟩
    obtain ⟨⟨u, j⟩, hq⟩ := Option.ne_none_iff_exists'.1 hne
    exact ⟨hl, u, isMax_of_YR hy ⟨j, hq⟩ hl⟩

/-- The set `P` of the board's proof: labels that are not non-root leaves and have no leaf
grand child. -/
noncomputable def Pset (n : ℕ) (f : RF) : Finset ℕ :=
  (range n).filter fun u => ¬ nrl f u ∧ ∀ w, gcR f w u → ¬ leafR f w

lemma card_Pset {f : RF} (hf : Valid k n f) (hy : YR f) :
    (Pset n f).card + 2 * statR n f = n := by
  set NR := (range n).filter fun v => f v ≠ none ∧ leafR f v
  set Q := (range n).filter fun u => ∃ w, gcR f w u ∧ leafR f w
  have hNR : NR.card = statR n f := rfl
  have hQ : Q.card = NR.card := by
    symm
    refine card_nbij (fun v => ((f v).getD (0, 0)).1) (fun v hv => ?_) (fun v hv v' hv' h => ?_)
      (fun u hu => ?_)
    · simp only [NR, coe_filter, mem_range, Set.mem_setOf_eq] at hv
      obtain ⟨hvn, hne, hl⟩ := hv
      obtain ⟨⟨u, j⟩, hq⟩ := Option.ne_none_iff_exists'.1 hne
      simp only [Q, coe_filter, mem_range, Set.mem_setOf_eq, hq, Option.getD_some]
      exact ⟨by have := (hf.2 v u j hq).1; omega, v, ⟨j, hq⟩, hl⟩
    · simp only [NR, coe_filter, mem_range, Set.mem_setOf_eq] at hv hv'
      obtain ⟨-, hne, hl⟩ := hv
      obtain ⟨-, hne', hl'⟩ := hv'
      obtain ⟨⟨u, j⟩, hq⟩ := Option.ne_none_iff_exists'.1 hne
      obtain ⟨⟨u', j'⟩, hq'⟩ := Option.ne_none_iff_exists'.1 hne'
      simp only [hq, hq', Option.getD_some] at h
      subst h
      have h1 := (isMax_of_YR hy ⟨j, hq⟩ hl).2 v' ⟨j', hq'⟩
      have h2 := (isMax_of_YR hy ⟨j', hq'⟩ hl').2 v ⟨j, hq⟩
      omega
    · simp only [Q, coe_filter, mem_range, Set.mem_setOf_eq] at hu
      obtain ⟨-, w, ⟨j, hj⟩, hl⟩ := hu
      refine ⟨w, ?_, by simp [hj]⟩
      simp only [NR, coe_filter, mem_range, Set.mem_setOf_eq]
      exact ⟨(gcR_lt hf ⟨j, hj⟩).2, by simp [hj], hl⟩
  -- range n splits into Pset, NR, Q
  have hsplit : (Pset n f).card + NR.card + Q.card = n := by
    have h1 : Disjoint (Pset n f) NR := by
      rw [disjoint_left]; intro u hu hu'
      simp only [Pset, NR, mem_filter] at hu hu'; exact hu.2.1 hu'.2
    have h2 : Disjoint (Pset n f ∪ NR) Q := by
      rw [disjoint_left]; intro u hu hu'
      simp only [Pset, NR, Q, mem_union, mem_filter] at hu hu'
      obtain ⟨-, w, hw, hl⟩ := hu'
      rcases hu with ⟨-, -, h⟩ | ⟨-, -, h⟩
      · exact h w hw hl
      · exact h w hw
    have h3 : Pset n f ∪ NR ∪ Q = range n := by
      ext u; simp only [Pset, NR, Q, mem_union, mem_filter]
      constructor
      · rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) <;> exact h
      · intro hu
        by_cases h1 : nrl f u
        · exact Or.inl (Or.inr ⟨hu, h1⟩)
        · by_cases h2 : ∃ w, gcR f w u ∧ leafR f w
          · exact Or.inr ⟨hu, h2⟩
          · push_neg at h2; exact Or.inl (Or.inl ⟨hu, h1, h2⟩)
    rw [← card_union_of_disjoint h1, ← card_union_of_disjoint h2, h3, card_range]
  omega

lemma maxRoot_mem_Pset {f : RF} (hr : restr k n f) (hb : barR k n f) {r : ℕ}
    (hm : isMaxRoot n f r) : r ∈ Pset n f := by
  simp only [Pset, mem_filter, mem_range]
  refine ⟨hm.1, fun h => h.1 hm.2.1, fun w hw hl => ?_⟩
  exact hr.2 r w hm.1 hm.2.1 (isMax_of_YR hr.1 hw hl) hl (hb r hm)
    (fun r' h1 h2 h3 => absurd (hm.2.2 r' h2 h3) (by omega))

end OMA.P2501

namespace OMA.P2501
open Polynomial Finset OMA.S_arxiv_2501_12055_c2
open Classical

variable {k n : ℕ}

lemma gcR_lt' {g : RF} (hg : Valid k n g) {w u : ℕ} (h : gcR g w u) : u < w ∧ w < n := by
  obtain ⟨j, hj⟩ := h
  refine ⟨(hg.2 w u j hj).1, ?_⟩
  by_contra hw; push_neg at hw; rw [hg.1 w hw] at hj; exact absurd hj (by simp)

lemma not_gcR_n {g : RF} (hg : Valid k n g) (u : ℕ) : ¬ gcR g n u := fun h =>
  absurd (gcR_lt' hg h).2 (lt_irrefl n)

lemma not_gcR_of_n {g : RF} (hg : Valid k n g) (w : ℕ) : ¬ gcR g w n := fun h => by
  have := gcR_lt' hg h; omega

lemma gcR_upd_none {g : RF} (hg : Valid k n g) (w u : ℕ) :
    gcR (Function.update g n none) w u ↔ gcR g w u := by
  rw [gcR_upd hg]; simp

lemma leafR_upd_none {g : RF} (hg : Valid k n g) (v : ℕ) :
    leafR (Function.update g n none) v ↔ leafR g v := by
  rw [leafR_upd hg]; simp

lemma gcR_upd_some {g : RF} (hg : Valid k n g) (v j w u : ℕ) :
    gcR (Function.update g n (some (v, j))) w u ↔ gcR g w u ∨ (w = n ∧ u = v) := by
  rw [gcR_upd hg]
  constructor
  · rintro (h | ⟨h1, j', h2⟩)
    · exact Or.inl h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h2; exact Or.inr ⟨h1, h2.1.symm⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, j, by rw [h2]⟩

lemma leafR_upd_some {g : RF} (hg : Valid k n g) (v j u : ℕ) :
    leafR (Function.update g n (some (v, j))) u ↔ leafR g u ∧ u ≠ v := by
  rw [leafR_upd hg]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 j (by rw [h])⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j' h => ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h2 h.1.symm

lemma isMax_upd_none {g : RF} (hg : Valid k n g) (u w : ℕ) :
    isMax (Function.update g n none) u w ↔ isMax g u w := by
  unfold isMax; simp only [gcR_upd_none hg]

lemma isMax_upd_some_self {g : RF} (hg : Valid k n g) {v j : ℕ} (hv : v < n) (w : ℕ) :
    isMax (Function.update g n (some (v, j))) v w ↔ w = n := by
  unfold isMax; simp only [gcR_upd_some hg]
  constructor
  · rintro ⟨h1, h2⟩
    have := h2 n (Or.inr ⟨rfl, trivial⟩)
    rcases h1 with h1 | ⟨h1, -⟩
    · have := (gcR_lt' hg h1).2; omega
    · exact h1
  · rintro rfl
    refine ⟨Or.inr ⟨rfl, trivial⟩, fun w' hw' => ?_⟩
    rcases hw' with h | ⟨h, -⟩
    · exact (gcR_lt' hg h).2.le
    · exact h.le

lemma isMax_upd_some_ne {g : RF} (hg : Valid k n g) {v j u : ℕ} (hu : u ≠ v) (w : ℕ) :
    isMax (Function.update g n (some (v, j))) u w ↔ isMax g u w := by
  unfold isMax; simp only [gcR_upd_some hg, hu, and_false, or_false]

lemma allLast_upd_none {g : RF} (hg : Valid k n g) (r : ℕ) :
    allLast k (Function.update g n none) r ↔ allLast k g r := by
  unfold allLast
  constructor
  · intro h w c hw
    have hwn : w ≠ n := by rintro rfl; rw [gn_none hg] at hw; simp at hw
    exact h w c (by rw [upd_ne g _ hwn]; exact hw)
  · intro h w c hw
    by_cases hwn : w = n
    · subst hwn; simp at hw
    · exact h w c (by rwa [upd_ne g _ hwn] at hw)

lemma allLast_upd_some {g : RF} (hg : Valid k n g) (v j r : ℕ) :
    allLast k (Function.update g n (some (v, j))) r ↔ allLast k g r ∧ (r = v → j = k - 1) := by
  unfold allLast
  constructor
  · intro h
    refine ⟨fun w c hw => ?_, fun hr => h n j (by simp [hr])⟩
    have hwn : w ≠ n := by rintro rfl; rw [gn_none hg] at hw; simp at hw
    exact h w c (by rw [upd_ne g _ hwn]; exact hw)
  · rintro ⟨h1, h2⟩ w c hw
    by_cases hwn : w = n
    · subst hwn; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw; exact h2 rfl
    · exact h1 w c (by rwa [upd_ne g _ hwn] at hw)

lemma nextOK_upd_some {g : RF} (v j r w : ℕ) :
    nextOK (n + 1) (Function.update g n (some (v, j))) r w ↔ nextOK n g r w := by
  unfold nextOK
  constructor
  · intro h r' h1 h2 h3
    exact h r' h1 (by omega) (by rw [upd_ne g _ (by omega)]; exact h3)
  · intro h r' h1 h2 h3
    by_cases hr : r' = n
    · subst hr; simp at h3
    · exact h r' h1 (by omega) (by rwa [upd_ne g _ hr] at h3)

lemma nextOK_upd_none {g : RF} (r w : ℕ) :
    nextOK (n + 1) (Function.update g n none) r w ↔ nextOK n g r w ∧ (r < n → w < n) := by
  unfold nextOK
  constructor
  · intro h
    refine ⟨fun r' h1 h2 h3 => h r' h1 (by omega) (by rw [upd_ne g _ (by omega)]; exact h3),
      fun hr => h n hr (by omega) (by simp)⟩
  · rintro ⟨h, h'⟩ r' h1 h2 h3
    by_cases hr : r' = n
    · subst hr; exact h' h1
    · exact h r' h1 (by omega) (by rwa [upd_ne g _ hr] at h3)

lemma restr_upd_none {g : RF} (hg : Valid k n g) :
    restr k (n + 1) (Function.update g n none) ↔ restr k n g := by
  unfold restr YR RR
  simp only [gcR_upd_none hg, leafR_upd_none hg, isMax_upd_none hg, allLast_upd_none hg,
    nextOK_upd_none]
  refine and_congr Iff.rfl ⟨fun h r w hr h0 hm hl ha hn => ?_, fun h r w hr h0 hm hl ha hn => ?_⟩
  · exact h r w (by omega) (by rw [upd_ne g _ (by omega)]; exact h0) hm hl ha
      ⟨hn, fun _ => (gcR_lt' hg hm.1).2⟩
  · by_cases hrn : r = n
    · subst hrn; exact not_gcR_of_n hg w hm.1
    · exact h r w (by omega) (by rwa [upd_ne g _ hrn] at h0) hm hl ha hn.1

end OMA.P2501

namespace OMA.P2501
open Polynomial Finset OMA.S_arxiv_2501_12055_c2
open Classical

variable {k n : ℕ}

lemma restr_upd_some {g : RF} (hg : Valid k n g) (hr : restr k n g) {v j : ℕ} (hv : v < n) :
    restr k (n + 1) (Function.update g n (some (v, j))) ↔
      nrl g v ∨ (v ∈ Pset n g ∧ ¬ (isMaxRoot n g v ∧ allLast k g v ∧ j = k - 1)) := by
  have hvn : v ≠ n := by omega
  constructor
  · rintro ⟨hY, hR⟩
    by_cases hl : nrl g v
    · exact Or.inl hl
    right
    refine ⟨?_, ?_⟩
    · simp only [Pset, mem_filter, mem_range]
      refine ⟨hv, hl, fun w hw hlw => ?_⟩
      have h1 := hY v w n ((gcR_upd_some hg v j w v).2 (Or.inl hw))
        ((gcR_upd_some hg v j n v).2 (Or.inr ⟨rfl, rfl⟩)) (gcR_lt' hg hw).2
      exact h1 ((leafR_upd_some hg v j w).2 ⟨hlw, by have := (gcR_lt' hg hw).1; omega⟩)
    · rintro ⟨hm, ha, hjk⟩
      refine hR v n (by omega) (by rw [upd_ne g _ hvn]; exact hm.2.1)
        ((isMax_upd_some_self hg hv n).2 rfl) (leafR_upd_n hg _ (fun j' h => by simp at h; omega))
        ((allLast_upd_some hg v j v).2 ⟨ha, fun _ => hjk⟩) ((nextOK_upd_some v j v n).2 ?_)
      intro r' h1 h2 h3
      have := hm.2.2 r' h2 h3; omega
  · rintro (hl | ⟨hP, hx⟩)
    · obtain ⟨hv0, hvl⟩ := hl
      refine ⟨fun u w w' hw hw' hww' hlw => ?_, fun r w hrn hr0 hm hlw ha hn => ?_⟩
      · rw [gcR_upd_some hg] at hw hw'
        rw [leafR_upd_some hg] at hlw
        rcases hw with hw | ⟨rfl, rfl⟩
        · rcases hw' with hw' | ⟨rfl, rfl⟩
          · exact hr.1 u w w' hw hw' hww' hlw.1
          · exact hvl w hw
        · rcases hw' with hw' | ⟨rfl, -⟩
          · have := (gcR_lt' hg hw').2; omega
          · omega
      · have hrn' : r ≠ n := by rintro rfl; simp at hr0
        rw [upd_ne g _ hrn'] at hr0
        have hrv : r ≠ v := by rintro rfl; exact hv0 hr0
        rw [isMax_upd_some_ne hg hrv] at hm
        rw [leafR_upd_some hg] at hlw
        rw [allLast_upd_some hg] at ha
        rw [nextOK_upd_some] at hn
        exact hr.2 r w (by omega) hr0 hm hlw.1 ha.1 hn
    · simp only [Pset, mem_filter, mem_range] at hP
      obtain ⟨-, hnl, hPl⟩ := hP
      refine ⟨fun u w w' hw hw' hww' hlw => ?_, fun r w hrn hr0 hm hlw ha hn => ?_⟩
      · rw [gcR_upd_some hg] at hw hw'
        rw [leafR_upd_some hg] at hlw
        rcases hw with hw | ⟨rfl, rfl⟩
        · rcases hw' with hw' | ⟨rfl, rfl⟩
          · exact hr.1 u w w' hw hw' hww' hlw.1
          · exact hPl w hw hlw.1
        · rcases hw' with hw' | ⟨rfl, -⟩
          · have := (gcR_lt' hg hw').2; omega
          · omega
      · have hrn' : r ≠ n := by rintro rfl; simp at hr0
        rw [upd_ne g _ hrn'] at hr0
        rw [leafR_upd_some hg] at hlw
        rw [allLast_upd_some hg] at ha
        rw [nextOK_upd_some] at hn
        by_cases hrv : r = v
        · subst hrv
          rw [isMax_upd_some_self hg hv] at hm
          refine hx ⟨⟨hv, hr0, fun r' h1 h2 => ?_⟩, ha.1, ha.2 rfl⟩
          by_contra h3; push_neg at h3
          have := hn r' h3 h1 h2; omega
        · rw [isMax_upd_some_ne hg hrv] at hm
          exact hr.2 r w (by omega) hr0 hm hlw.1 ha.1 hn

lemma nrl_not_root {g : RF} {v : ℕ} (h : nrl g v) {r : ℕ} (hr : isMaxRoot n g r) : v ≠ r := by
  rintro rfl; exact h.1 hr.2.1

lemma dl_nrl {g : RF} {v : ℕ} (h : nrl g v) : dl g v = 0 := by simp [dl, h.1, h.2]
lemma dl_not_nrl {g : RF} {v : ℕ} (h : ¬ nrl g v) : dl g v = 1 := by
  unfold dl; exact if_neg h

lemma not_nrl_of_Pset {g : RF} {v : ℕ} (h : v ∈ Pset n g) : ¬ nrl g v := by
  simp only [Pset, mem_filter] at h; exact h.2.1

lemma sum_range_k_ite (k : ℕ) (P : ℕ → Prop) (x : ℤ[X]) :
    ∑ j ∈ range k, (if P j then x else 0) = (((range k).filter P).card : ℤ[X]) * x := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]

lemma card_ne_last (hk : 1 ≤ k) : ((range k).filter fun j => ¬ j = k - 1).card = k - 1 := by
  have : (range k).filter (fun j => ¬ j = k - 1) = (range k).erase (k - 1) := by
    ext j; simp [and_comm]
  rw [this, card_erase_of_mem (by simp; omega), card_range]

lemma card_eq_last (hk : 1 ≤ k) : ((range k).filter fun j => j = k - 1).card = 1 := by
  rw [filter_eq' (range k) (k - 1), if_pos (by simp; omega), card_singleton]

/-- Children of a restricted forest that stay restricted: the bar part. -/
lemma part1_bar {g : RF} (hg : Valid k n g) (hr : restr k n g) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (ψ : ℕ → ℤ[X]) :
    ∑ c ∈ slots k n, (if restr k (n + 1) (Function.update g n c) ∧
      barR k (n + 1) (Function.update g n c) then ψ (statR (n + 1) (Function.update g n c))
      else 0) =
    if barR k n g then (1 + (k : ℤ[X]) * statR n g) * ψ (statR n g) +
      ((k : ℤ[X]) * (((Pset n g).card : ℤ[X]) - 1)) * ψ (statR n g + 1)
    else ψ (statR n g) := by
  obtain ⟨r, hrm⟩ := exists_maxRoot hg hn
  rw [sum_slots, if_pos ⟨(restr_upd_none hg).2 hr, barR_upd_none hg⟩, statR_upd_none hg]
  have key : ∀ u ∈ range n, ∑ j ∈ range k, (if restr k (n + 1)
      (Function.update g n (some (u, j))) ∧ barR k (n + 1) (Function.update g n (some (u, j)))
      then ψ (statR (n + 1) (Function.update g n (some (u, j)))) else 0) =
      (if nrl g u then (if barR k n g then (k : ℤ[X]) * ψ (statR n g) else 0) else 0) +
      (if u ∈ Pset n g then (if barR k n g ∧ u ≠ r then (k : ℤ[X]) * ψ (statR n g + 1) else 0) else 0) := by
    intro u hu
    have hun := mem_range.1 hu
    simp only [restr_upd_some hg hr hun, barR_upd_some hg hrm, statR_upd_some hg hun]
    by_cases h1 : nrl g u
    · have hP : u ∉ Pset n g := fun h => not_nrl_of_Pset h h1
      have hur := nrl_not_root h1 hrm
      rw [if_pos h1, if_neg hP, add_zero, dl_nrl h1, add_zero, barR_iff_of_maxRoot hrm]
      simp only [h1, true_or, true_and, hur, false_imp_iff, and_true]
      split_ifs <;> simp
    · rw [if_neg h1, zero_add, dl_not_nrl h1]
      by_cases h2 : u ∈ Pset n g
      · rw [if_pos h2, barR_iff_of_maxRoot hrm]
        simp only [h1, h2, false_or, true_and]
        have hmr : isMaxRoot n g u ↔ u = r :=
          ⟨fun h => maxRoot_unique h hrm, fun h => h ▸ hrm⟩
        simp only [hmr]
        by_cases ha : allLast k g r
        · by_cases hur : u = r
          · subst hur
            rw [if_neg (by simp)]
            refine sum_eq_zero fun j _ => if_neg ?_
            tauto
          · rw [if_pos ⟨ha, hur⟩]
            rw [sum_congr rfl (fun j _ => if_pos (by tauto)), sum_const, card_range, nsmul_eq_mul]
        · simp [ha]
      · rw [if_neg h2]
        simp [h1, h2]
  have hPs : (range n).filter (fun u => u ∈ Pset n g) = Pset n g := by
    ext u; simp only [mem_filter, mem_range, Pset]; tauto
  have hnrl : ((range n).filter fun u => nrl g u).card = statR n g := by
    unfold statR; exact congrArg card (filter_congr fun x _ => Iff.rfl)
  have hA : ∀ A : ℤ[X], ∑ u ∈ range n, (if nrl g u then A else 0) = (statR n g : ℤ[X]) * A := by
    intro A; rw [← sum_filter, sum_const, hnrl, nsmul_eq_mul]
  have hB : ∀ B : ℕ → ℤ[X], ∑ u ∈ range n, (if u ∈ Pset n g then B u else 0) =
      ∑ u ∈ Pset n g, B u := by
    intro B; rw [← sum_filter, hPs]
  rw [sum_congr rfl key, sum_add_distrib, hA, hB]
  by_cases hb : barR k n g
  · simp only [if_pos hb, true_and]
    have hrP : r ∈ Pset n g := maxRoot_mem_Pset hr hb hrm
    rw [← add_sum_erase _ _ hrP, if_neg (by simp)]
    rw [sum_congr rfl (fun u hu => if_pos ⟨hb, (mem_erase.1 hu).1⟩), sum_const,
      card_erase_of_mem hrP, nsmul_eq_mul]
    have : 1 ≤ (Pset n g).card := card_pos.2 ⟨r, hrP⟩
    push_cast [Nat.cast_sub this]; ring
  · simp [hb]

/-- Children of a restricted forest that stay restricted: the hat part. -/
lemma part1_hat {g : RF} (hg : Valid k n g) (hr : restr k n g) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (ψ : ℕ → ℤ[X]) :
    ∑ c ∈ slots k n, (if restr k (n + 1) (Function.update g n c) ∧
      ¬ barR k (n + 1) (Function.update g n c) then ψ (statR (n + 1) (Function.update g n c))
      else 0) =
    if barR k n g then ((k : ℤ[X]) - 1) * ψ (statR n g + 1)
    else ((k : ℤ[X]) * statR n g) * ψ (statR n g) +
      ((k : ℤ[X]) * (Pset n g).card) * ψ (statR n g + 1) := by
  obtain ⟨r, hrm⟩ := exists_maxRoot hg hn
  rw [sum_slots, if_neg (fun h => h.2 (barR_upd_none hg)), zero_add]
  have key : ∀ u ∈ range n, ∑ j ∈ range k, (if restr k (n + 1)
      (Function.update g n (some (u, j))) ∧ ¬ barR k (n + 1) (Function.update g n (some (u, j)))
      then ψ (statR (n + 1) (Function.update g n (some (u, j)))) else 0) =
      (if nrl g u then (if barR k n g then 0 else (k : ℤ[X]) * ψ (statR n g)) else 0) +
      (if u ∈ Pset n g then (if barR k n g then (if u = r then ((k : ℤ[X]) - 1) * ψ (statR n g + 1)
        else 0) else (k : ℤ[X]) * ψ (statR n g + 1)) else 0) := by
    intro u hu
    have hun := mem_range.1 hu
    simp only [restr_upd_some hg hr hun, barR_upd_some hg hrm, statR_upd_some hg hun]
    by_cases h1 : nrl g u
    · have hP : u ∉ Pset n g := fun h => not_nrl_of_Pset h h1
      have hur := nrl_not_root h1 hrm
      rw [if_pos h1, if_neg hP, add_zero, dl_nrl h1, add_zero, barR_iff_of_maxRoot hrm]
      simp only [h1, true_or, true_and, hur, false_imp_iff, and_true]
      split_ifs <;> simp
    · rw [if_neg h1, zero_add, dl_not_nrl h1]
      by_cases h2 : u ∈ Pset n g
      · rw [if_pos h2, barR_iff_of_maxRoot hrm]
        simp only [h1, h2, false_or, true_and]
        have hmr : isMaxRoot n g u ↔ u = r :=
          ⟨fun h => maxRoot_unique h hrm, fun h => h ▸ hrm⟩
        simp only [hmr]
        by_cases ha : allLast k g r
        · by_cases hur : u = r
          · subst hur
            simp only [ha, true_and, forall_const, if_true]
            rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
            congr 1
            have : ((range k).filter (fun j => ¬ j = k - 1 ∧ ¬ j = k - 1)).card = k - 1 := by
              rw [filter_congr (fun j _ => (and_self_iff : (¬ j = k - 1 ∧ ¬ j = k - 1) ↔ _))]
              exact card_ne_last hk
            rw [this]; push_cast [Nat.cast_sub hk]; ring
          · simp [hur, ha]
        · simp only [ha, if_false]
          rw [sum_congr rfl (fun j _ => if_pos (by refine ⟨fun h => ha (h.1 ▸ h.2.1), ?_⟩; simp)), sum_const,
            card_range, nsmul_eq_mul]
      · rw [if_neg h2]
        simp [h1, h2]
  have hPs : (range n).filter (fun u => u ∈ Pset n g) = Pset n g := by
    ext u; simp only [mem_filter, mem_range, Pset]; tauto
  have hnrl : ((range n).filter fun u => nrl g u).card = statR n g := by
    unfold statR; exact congrArg card (filter_congr fun x _ => Iff.rfl)
  have hA : ∀ A : ℤ[X], ∑ u ∈ range n, (if nrl g u then A else 0) = (statR n g : ℤ[X]) * A := by
    intro A; rw [← sum_filter, sum_const, hnrl, nsmul_eq_mul]
  have hB : ∀ B : ℕ → ℤ[X], ∑ u ∈ range n, (if u ∈ Pset n g then B u else 0) =
      ∑ u ∈ Pset n g, B u := by
    intro B; rw [← sum_filter, hPs]
  rw [sum_congr rfl key, sum_add_distrib, hA, hB]
  by_cases hb : barR k n g
  · simp only [if_pos hb, mul_zero, zero_add]
    have hrP : r ∈ Pset n g := maxRoot_mem_Pset hr hb hrm
    rw [sum_ite_eq' (Pset n g) r, if_pos hrP]
  · simp only [if_neg hb, sum_const, nsmul_eq_mul]
    ring

end OMA.P2501

namespace OMA.P2501
open Polynomial Finset OMA.S_arxiv_2501_12055_c2
open Classical

variable {k n : ℕ}

/-! ### The move bijection: forward map -/

def cleanR (k n : ℕ) (H : RF) (q : ℕ) : Prop :=
  H q = none ∧ ∀ w, gcR H w q →
    ¬ leafR H w ∧ (∀ c, H w = some (q, c) → c = k - 1) ∧ nextOK n H q w

noncomputable def mxc (n : ℕ) (H : RF) (q : ℕ) : ℕ := ((range n).filter fun w => gcR H w q).sup id
noncomputable def nxt (n : ℕ) (H : RF) (q : ℕ) : ℕ := sInf {r' | q < r' ∧ r' < n ∧ H r' = none}
noncomputable def vOf (k n : ℕ) (H : RF) (q : ℕ) : ℕ :=
  if cleanR k n H q then nxt n H q else mxc n H q

noncomputable def fwdG (k : ℕ) (H : RF) (q v : ℕ) (cl : Prop) : RF := fun w =>
  if cl ∧ w = v then some (q, k - 1) else (H w).map fun p => if p.1 = v then (q, p.2) else p

noncomputable def Psi (k n : ℕ) (H : RF) (q j : ℕ) : RF :=
  Function.update (fwdG k H q (vOf k n H q) (cleanR k n H q)) n (some (vOf k n H q, j))

structure FSpec (k n : ℕ) (H : RF) (q v : ℕ) (cl : Prop) : Prop where
  k1 : 1 ≤ k
  valid : Valid k n H
  rs : restr k n H
  qP : q ∈ Pset n H
  qv : q < v
  vn : v < n
  cl_iff : cl ↔ cleanR k n H q
  clean_v : cl → H v = none ∧ ∀ r', q < r' → r' < n → H r' = none → v ≤ r'
  nclean_v : ¬ cl → isMax H q v

section
variable {H : RF} {q v : ℕ} {cl : Prop}

lemma Pset_noleaf {g : RF} {q w : ℕ} (hq : q ∈ Pset n g) (hw : gcR g w q) : ¬ leafR g w := by
  simp only [Pset, mem_filter] at hq; exact hq.2.2 w hw

lemma Pset_lt {g : RF} {q : ℕ} (hq : q ∈ Pset n g) : q < n := by
  simp only [Pset, mem_filter, mem_range] at hq; exact hq.1

lemma fG_some (hs : FSpec k n H q v cl) (w u c : ℕ) :
    fwdG k H q v cl w = some (u, c) ↔ (cl ∧ w = v ∧ u = q ∧ c = k - 1) ∨
      (¬ (cl ∧ w = v) ∧ ((H w = some (u, c) ∧ u ≠ v) ∨ (u = q ∧ H w = some (v, c)))) := by
  unfold fwdG
  by_cases h : cl ∧ w = v
  · rw [if_pos h]; simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨h.1, h.2, rfl, rfl⟩
    · rintro (⟨-, -, h1, h2⟩ | ⟨h', -⟩)
      · exact ⟨h1.symm, h2.symm⟩
      · exact absurd h h'
  · rw [if_neg h]
    rcases hw : H w with _ | ⟨u', c'⟩
    · simp only [Option.map_none, reduceCtorEq, false_iff, false_and, and_false, or_false,
        not_or, not_and]
      exact fun h1 h2 _ _ => h ⟨h1, h2⟩
    · simp only [Option.map_some, Option.some.injEq]
      split_ifs with hu <;> constructor <;> intro hh <;> aesop

lemma fG_none (w : ℕ) : fwdG k H q v cl w = none ↔ ¬ (cl ∧ w = v) ∧ H w = none := by
  unfold fwdG
  by_cases h : cl ∧ w = v
  · simp [h]
  · simp [h]

lemma fG_gc (hs : FSpec k n H q v cl) (w u : ℕ) :
    gcR (fwdG k H q v cl) w u ↔
      (cl ∧ w = v ∧ u = q) ∨ (gcR H w u ∧ u ≠ v) ∨ (u = q ∧ gcR H w v) := by
  unfold gcR
  simp only [fG_some hs]
  constructor
  · rintro ⟨c, ⟨h1, h2, h3, -⟩ | ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨⟨c, h1⟩, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, c, h2⟩)
  · rintro (⟨h1, h2, h3⟩ | ⟨⟨c, h1⟩, h2⟩ | ⟨h1, c, h2⟩)
    · exact ⟨k - 1, Or.inl ⟨h1, h2, h3, rfl⟩⟩
    · refine ⟨c, Or.inr ⟨fun h => ?_, Or.inl ⟨h1, h2⟩⟩⟩
      rw [h.2, (hs.clean_v h.1).1] at h1; simp at h1
    · refine ⟨c, Or.inr ⟨fun h => ?_, Or.inr ⟨h1, h2⟩⟩⟩
      rw [h.2] at h2; have := (hs.valid.2 v v c h2).1; omega

lemma fG_valid (hs : FSpec k n H q v cl) : Valid k n (fwdG k H q v cl) := by
  refine ⟨fun w hw => (fG_none w).2 ⟨fun h => by have := hs.vn; omega, hs.valid.1 w hw⟩,
    fun w u c h => ?_⟩
  rw [fG_some hs] at h
  rcases h with ⟨-, rfl, rfl, rfl⟩ | ⟨-, ⟨h1, -⟩ | ⟨rfl, h1⟩⟩
  · exact ⟨hs.qv, by have := hs.k1; omega⟩
  · exact hs.valid.2 w u c h1
  · have := hs.valid.2 w v c h1; exact ⟨by have := hs.qv; omega, this.2⟩

lemma fG_gc_v (hs : FSpec k n H q v cl) (w : ℕ) : ¬ gcR (fwdG k H q v cl) w v := by
  rw [fG_gc hs]
  have := hs.qv
  rintro (⟨-, -, h⟩ | ⟨-, h⟩ | ⟨h, -⟩)
  · omega
  · exact h rfl
  · omega

lemma fG_gc_q (hs : FSpec k n H q v cl) (w : ℕ) :
    gcR (fwdG k H q v cl) w q ↔ (cl ∧ w = v) ∨ gcR H w q ∨ gcR H w v := by
  rw [fG_gc hs]
  have : q ≠ v := by have := hs.qv; omega
  simp only [this, ne_eq, not_false_eq_true, and_true, true_and]

lemma fG_gc_ne (hs : FSpec k n H q v cl) {u : ℕ} (huv : u ≠ v) (huq : u ≠ q) (w : ℕ) :
    gcR (fwdG k H q v cl) w u ↔ gcR H w u := by
  rw [fG_gc hs]; simp [huv, huq]

lemma fG_leaf_ne (hs : FSpec k n H q v cl) {u : ℕ} (huv : u ≠ v) (huq : u ≠ q) :
    leafR (fwdG k H q v cl) u ↔ leafR H u := by
  unfold leafR; simp only [fG_gc_ne hs huv huq]

lemma fG_leaf_v (hs : FSpec k n H q v cl) : leafR (fwdG k H q v cl) v := fG_gc_v hs

lemma fG_v_child (hs : FSpec k n H q v cl) : gcR (fwdG k H q v cl) v q := by
  rw [fG_gc_q hs]
  by_cases hc : cl
  · exact Or.inl ⟨hc, rfl⟩
  · exact Or.inr (Or.inl (hs.nclean_v hc).1)

lemma fG_not_leaf_q (hs : FSpec k n H q v cl) : ¬ leafR (fwdG k H q v cl) q :=
  fun h => h v (fG_v_child hs)

lemma H_v_ne_none_of_nclean (hs : FSpec k n H q v cl) (hc : ¬ cl) : H v ≠ none := by
  obtain ⟨c, hc'⟩ := (hs.nclean_v hc).1; rw [hc']; simp

lemma fG_root_ne_v (hs : FSpec k n H q v cl) {r : ℕ} (h0 : fwdG k H q v cl r = none) : r ≠ v := by
  rintro rfl
  rw [fG_none] at h0
  by_cases hc : cl
  · exact h0.1 ⟨hc, rfl⟩
  · exact H_v_ne_none_of_nclean hs hc h0.2

lemma cleanR_of (hs : FSpec k n H q v cl) (hc : cl) : cleanR k n H q := hs.cl_iff.1 hc

/-- The RR condition for `fwdG`, away from `v`. -/
lemma fG_RR (hs : FSpec k n H q v cl) {r w : ℕ} (hrn : r < n)
    (h0 : fwdG k H q v cl r = none) (hm : isMax (fwdG k H q v cl) r w)
    (hl : leafR (fwdG k H q v cl) w) (hwv : w ≠ v) (ha : allLast k (fwdG k H q v cl) r)
    (hn : nextOK n (fwdG k H q v cl) r w) : False := by
  have hrv := fG_root_ne_v hs h0
  have hH0 : H r = none := ((fG_none r).1 h0).2
  have hGv := fG_valid hs
  have hwr : r < w := (gcR_lt' hGv hm.1).1
  have hwn : w < n := (gcR_lt' hGv hm.1).2
  by_cases hrq : r = q
  · subst hrq
    have hwq : w ≠ r := by omega
    rw [fG_leaf_ne hs hwv hwq] at hl
    have hmw := hm.1
    rw [fG_gc_q hs] at hmw
    rcases hmw with ⟨-, h⟩ | h | h
    · exact hwv h
    · exact Pset_noleaf hs.qP h hl
    · by_cases hc : cl
      · obtain ⟨hv0, hmin⟩ := hs.clean_v hc
        refine hs.rs.2 v w hs.vn hv0 ⟨h, fun w' hw' => hm.2 w' ((fG_gc_q hs w').2 (Or.inr
          (Or.inr hw')))⟩ hl (fun w' c hw' => ha w' c ?_) (fun r' h1 h2 h3 => ?_)
        · rw [fG_some hs]
          refine Or.inr ⟨fun h' => ?_, Or.inr ⟨rfl, hw'⟩⟩
          rw [h'.2, hv0] at hw'; simp at hw'
        · have h4 : r' ≠ v := by omega
          exact hn r' (by have := hs.qv; omega) h2 ((fG_none r').2 ⟨fun h' => h4 h'.2, h3⟩)
      · apply hc
        refine hs.cl_iff.2 ⟨hH0, fun w0 hw0 => ⟨Pset_noleaf hs.qP hw0, fun c hc0 => ?_,
          fun r' h1 h2 h3 => ?_⟩⟩
        · refine ha w0 c ((fG_some hs w0 r c).2 (Or.inr ⟨fun h' => hc h'.1, Or.inl ⟨hc0, ?_⟩⟩))
          have := hs.qv; omega
        · have h5 := hn r' h1 h2 ((fG_none r').2 ⟨fun h' => hc h'.1, h3⟩)
          have h6 := (hs.nclean_v hc).2 w0 hw0
          have h7 := (gcR_lt' hs.valid h).1
          omega
  · have hmH : isMax H r w := by
      unfold isMax at hm ⊢
      simp only [fG_gc_ne hs hrv hrq] at hm; exact hm
    have hwq : w ≠ q := by
      rintro rfl; exact fG_not_leaf_q hs hl
    rw [fG_leaf_ne hs hwv hwq] at hl
    refine hs.rs.2 r w hrn hH0 hmH hl (fun w' c hw' => ha w' c ?_) (fun r' h1 h2 h3 => ?_)
    · rw [fG_some hs]
      refine Or.inr ⟨fun h' => ?_, Or.inl ⟨hw', hrv⟩⟩
      obtain ⟨hv0, -⟩ := hs.clean_v h'.1
      rw [h'.2, hv0] at hw'; simp at hw'
    · by_cases h4 : cl ∧ r' = v
      · obtain ⟨hv0, hmin⟩ := hs.clean_v h4.1
        have hrq' : r < q := by
          by_contra hh
          have := hmin r (by omega) hrn hH0
          omega
        have hq0 : fwdG k H q v cl q = none :=
          (fG_none q).2 ⟨fun h' => by have := hs.qv; omega, (cleanR_of hs h4.1).1⟩
        have := hn q hrq' (Pset_lt hs.qP) hq0
        have := hs.qv
        omega
      · exact hn r' h1 h2 ((fG_none r').2 ⟨h4, h3⟩)

/-- The YR condition for `fwdG`, away from `v`. -/
lemma fG_YR (hs : FSpec k n H q v cl) {u w w' : ℕ} (hw : gcR (fwdG k H q v cl) w u)
    (hw' : gcR (fwdG k H q v cl) w' u) (hlt : w < w') (hwv : w ≠ v)
    (hl : leafR (fwdG k H q v cl) w) : False := by
  have hGv := fG_valid hs
  by_cases huv : u = v
  · subst huv; exact fG_gc_v hs w hw
  by_cases huq : u = q
  · subst huq
    have hwq : w ≠ u := by have := (gcR_lt' hGv hw).1; omega
    rw [fG_leaf_ne hs hwv hwq] at hl
    rw [fG_gc_q hs] at hw hw'
    rcases hw with ⟨-, h⟩ | h | h
    · exact hwv h
    · exact Pset_noleaf hs.qP h hl
    · have hvw := (gcR_lt' hs.valid h).1
      rcases hw' with ⟨-, rfl⟩ | h' | h'
      · omega
      · by_cases hc : cl
        · have h6 := ((cleanR_of hs hc).2 w' h').2.2 v hs.qv hs.vn (hs.clean_v hc).1
          omega
        · have := (hs.nclean_v hc).2 w' h'; omega
      · exact hs.rs.1 v w w' h h' hlt hl
  · rw [fG_gc_ne hs huv huq] at hw hw'
    have hwq : w ≠ q := by rintro rfl; exact fG_not_leaf_q hs hl
    rw [fG_leaf_ne hs hwv hwq] at hl
    exact hs.rs.1 u w w' hw hw' hlt hl

lemma Psi_restr (hs : FSpec k n H q v cl) (j : ℕ) :
    restr k (n + 1) (Function.update (fwdG k H q v cl) n (some (v, j))) := by
  have hGv := fG_valid hs
  refine ⟨fun u w w' hw hw' hlt hl => ?_, fun r w hr h0 hm hl ha hn => ?_⟩
  · rw [gcR_upd_some hGv] at hw hw'
    rw [leafR_upd_some hGv] at hl
    rcases hw with hw | ⟨rfl, rfl⟩
    · rcases hw' with hw' | ⟨rfl, rfl⟩
      · exact fG_YR hs hw hw' hlt hl.2 hl.1
      · exact fG_gc_v hs w hw
    · rcases hw' with hw' | ⟨h, -⟩
      · have := (gcR_lt' hGv hw').2; omega
      · omega
  · have hrn : r ≠ n := by rintro rfl; simp at h0
    rw [upd_ne _ _ hrn] at h0
    have hrv := fG_root_ne_v hs h0
    rw [isMax_upd_some_ne hGv hrv] at hm
    rw [leafR_upd_some hGv] at hl
    rw [allLast_upd_some hGv] at ha
    rw [nextOK_upd_some] at hn
    exact fG_RR hs (by omega) h0 hm hl.1 hl.2 ha.1 hn

lemma Psi_not_restr (hs : FSpec k n H q v cl) : ¬ restr k n (fwdG k H q v cl) := by
  rintro ⟨hY, hR⟩
  by_cases hc : cl
  · by_cases hex : ∃ w', gcR H w' v
    · obtain ⟨w', hw'⟩ := hex
      exact hY q v w' (fG_v_child hs) ((fG_gc_q hs w').2 (Or.inr (Or.inr hw')))
        (gcR_lt' hs.valid hw').1 (fG_leaf_v hs)
    · push_neg at hex
      obtain ⟨hv0, hmin⟩ := hs.clean_v hc
      have hcl := cleanR_of hs hc
      refine hR q v (Pset_lt hs.qP) ((fG_none q).2 ⟨fun h => by have := hs.qv; omega, hcl.1⟩)
        ⟨fG_v_child hs, fun w hw => ?_⟩ (fG_leaf_v hs) (fun w c hw => ?_) (fun r' h1 h2 h3 => ?_)
      · rw [fG_gc_q hs] at hw
        rcases hw with ⟨-, rfl⟩ | h | h
        · exact le_rfl
        · exact (hcl.2 w h).2.2 v hs.qv hs.vn hv0 |>.le
        · exact absurd h (hex w)
      · rw [fG_some hs] at hw
        rcases hw with ⟨-, -, -, rfl⟩ | ⟨-, ⟨h1, -⟩ | ⟨-, h1⟩⟩
        · rfl
        · exact (hcl.2 w ⟨c, h1⟩).2.1 c h1
        · exact absurd ⟨c, h1⟩ (hex w)
      · rw [fG_none] at h3
        have := hmin r' h1 h2 h3.2
        have : r' ≠ v := fun h => h3.1 ⟨hc, h⟩
        omega
  · have hmv := hs.nclean_v hc
    have hnl : ¬ leafR H v := Pset_noleaf hs.qP hmv.1
    unfold leafR at hnl; push_neg at hnl
    obtain ⟨w', hw'⟩ := hnl
    exact hY q v w' (fG_v_child hs) ((fG_gc_q hs w').2 (Or.inr (Or.inr hw')))
      (gcR_lt' hs.valid hw').1 (fG_leaf_v hs)

end

end OMA.P2501

namespace OMA.P2501
open Polynomial Finset OMA.S_arxiv_2501_12055_c2
open Classical

variable {k n : ℕ}

lemma vOf_spec {H : RF} {q : ℕ} (hk : 1 ≤ k) (hH : Valid k n H) (hR : restr k n H)
    (hq : q ∈ Pset n H) (hx : ¬ (barR k n H ∧ isMaxRoot n H q)) :
    FSpec k n H q (vOf k n H q) (cleanR k n H q) := by
  by_cases hc : cleanR k n H q
  · have hv : vOf k n H q = nxt n H q := by unfold vOf; rw [if_pos hc]
    set S := {r' | q < r' ∧ r' < n ∧ H r' = none}
    have hS : S.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      apply hx
      have hm : isMaxRoot n H q := ⟨Pset_lt hq, hc.1, fun r' h1 h2 => by
        by_contra h3; push_neg at h3
        have : r' ∈ S := ⟨h3, h1, h2⟩
        rw [hne] at this; exact this⟩
      exact ⟨(barR_iff_of_maxRoot hm).2 fun w c hw => (hc.2 w ⟨c, hw⟩).2.1 c hw, hm⟩
    have hmem : nxt n H q ∈ S := Nat.sInf_mem hS
    rw [hv]
    exact ⟨hk, hH, hR, hq, hmem.1, hmem.2.1, Iff.rfl, fun _ => ⟨hmem.2.2,
      fun r' h1 h2 h3 => Nat.sInf_le ⟨h1, h2, h3⟩⟩, fun h => absurd hc h⟩
  · have hv : vOf k n H q = mxc n H q := by unfold vOf; rw [if_neg hc]
    set T := (range n).filter fun w => gcR H w q
    have hT : T.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      apply hc
      have hleaf : ∀ w, ¬ gcR H w q := fun w hw => by
        have : w ∈ T := mem_filter.2 ⟨mem_range.2 (gcR_lt' hH hw).2, hw⟩
        rw [hne] at this; simp at this
      have hq0 : H q = none := by
        simp only [Pset, mem_filter] at hq
        by_contra h; exact hq.2.1 ⟨h, hleaf⟩
      exact ⟨hq0, fun w hw => absurd hw (hleaf w)⟩
    obtain ⟨x, hx1, hx2⟩ := exists_mem_eq_sup T hT id
    have hmx : mxc n H q = x := hx2
    rw [hv, hmx]
    have hxq : gcR H x q := (mem_filter.1 hx1).2
    refine ⟨hk, hH, hR, hq, (gcR_lt' hH hxq).1, (gcR_lt' hH hxq).2, Iff.rfl,
      fun h => absurd h hc, fun _ => ⟨hxq, fun w hw => ?_⟩⟩
    have : w ∈ T := mem_filter.2 ⟨mem_range.2 (gcR_lt' hH hw).2, hw⟩
    have := le_sup (f := id) this
    rw [hx2] at this; exact this

section
variable {H : RF} {q v : ℕ} {cl : Prop}

lemma fG_nrl_v (hs : FSpec k n H q v cl) : nrl (fwdG k H q v cl) v := by
  obtain ⟨c, hc⟩ := fG_v_child hs
  exact ⟨by rw [hc]; simp, fG_leaf_v hs⟩

lemma fG_nrl_ne (hs : FSpec k n H q v cl) {w : ℕ} (hwv : w ≠ v) :
    nrl (fwdG k H q v cl) w ↔ nrl H w := by
  by_cases hwq : w = q
  · subst hwq
    simp only [nrl]
    constructor
    · rintro ⟨-, h⟩; exact absurd h (fG_not_leaf_q hs)
    · intro h; exact absurd h (not_nrl_of_Pset hs.qP)
  · unfold nrl
    rw [fG_leaf_ne hs hwv hwq]
    have : fwdG k H q v cl w = none ↔ H w = none := by
      rw [fG_none]; constructor
      · exact fun h => h.2
      · exact fun h => ⟨fun h' => hwv h'.2, h⟩
    rw [ne_eq, ne_eq, this]

lemma H_not_nrl_v (hs : FSpec k n H q v cl) : ¬ nrl H v := by
  rintro ⟨h1, h2⟩
  by_cases hc : cl
  · exact h1 (hs.clean_v hc).1
  · exact Pset_noleaf hs.qP (hs.nclean_v hc).1 h2

lemma statR_eq_card (n : ℕ) (f : RF) : statR n f = ((range n).filter fun w => nrl f w).card := by
  unfold statR; exact congrArg card (filter_congr fun x _ => Iff.rfl)

lemma fG_stat (hs : FSpec k n H q v cl) : statR n (fwdG k H q v cl) = statR n H + 1 := by
  rw [statR_eq_card, statR_eq_card]
  have : (range n).filter (fun w => nrl (fwdG k H q v cl) w) =
      insert v ((range n).filter fun w => nrl H w) := by
    ext w
    simp only [mem_filter, mem_insert, mem_range]
    by_cases hwv : w = v
    · subst hwv; simp only [true_or, iff_true]; exact ⟨hs.vn, fG_nrl_v hs⟩
    · simp only [hwv, false_or, fG_nrl_ne hs hwv]
  rw [this, card_insert_of_notMem (fun h => H_not_nrl_v hs (mem_filter.1 h).2)]

lemma Psi_stat (hs : FSpec k n H q v cl) (j : ℕ) :
    statR (n + 1) (Function.update (fwdG k H q v cl) n (some (v, j))) = statR n H + 1 := by
  rw [statR_upd_some (fG_valid hs) hs.vn, dl_nrl (fG_nrl_v hs), add_zero, fG_stat hs]

lemma allLast_fG_ne (hs : FSpec k n H q v cl) {u : ℕ} (huv : u ≠ v) (huq : u ≠ q) :
    allLast k (fwdG k H q v cl) u ↔ allLast k H u := by
  unfold allLast
  constructor
  · intro h w c hw
    refine h w c ((fG_some hs w u c).2 (Or.inr ⟨fun h' => ?_, Or.inl ⟨hw, huv⟩⟩))
    rw [h'.2, (hs.clean_v h'.1).1] at hw; simp at hw
  · intro h w c hw
    rw [fG_some hs] at hw
    rcases hw with ⟨-, -, h1, -⟩ | ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩
    · exact absurd h1 huq
    · exact h w c h1
    · exact absurd h1 huq

lemma allLast_H_of_fG_q (hs : FSpec k n H q v cl) (h : allLast k (fwdG k H q v cl) q) :
    allLast k H q ∧ allLast k H v := by
  have hqv : q ≠ v := by have := hs.qv; omega
  refine ⟨fun w c hw => h w c ((fG_some hs w q c).2 (Or.inr ⟨fun h' => ?_, Or.inl ⟨hw, hqv⟩⟩)),
    fun w c hw => h w c ((fG_some hs w q c).2 (Or.inr ⟨fun h' => ?_, Or.inr ⟨rfl, hw⟩⟩))⟩
  · rw [h'.2, (hs.clean_v h'.1).1] at hw; simp at hw
  · rw [h'.2, (hs.clean_v h'.1).1] at hw; simp at hw

lemma fG_bar (hs : FSpec k n H q v cl) (hn : 1 ≤ n)
    (hx : ¬ (barR k n H ∧ isMaxRoot n H q)) :
    barR k n (fwdG k H q v cl) ↔ barR k n H := by
  obtain ⟨rH, hrH⟩ := exists_maxRoot hs.valid hn
  have hGv := fG_valid hs
  rw [barR_iff_of_maxRoot hrH]
  have hqv : q ≠ v := by have := hs.qv; omega
  by_cases hc : cl
  · obtain ⟨hv0, hmin⟩ := hs.clean_v hc
    have hcl := cleanR_of hs hc
    have hvr : v ≤ rH := hrH.2.2 v hs.vn hv0
    by_cases hvr' : v = rH
    · subst hvr'
      have hmq : isMaxRoot n (fwdG k H q v cl) q := by
        refine ⟨Pset_lt hs.qP, (fG_none q).2 ⟨fun h => hqv h.2, hcl.1⟩, fun r' h1 h2 => ?_⟩
        rw [fG_none] at h2
        have hr'v : r' ≠ v := fun h => h2.1 ⟨hc, h⟩
        have := hrH.2.2 r' h1 h2.2
        by_contra h3; push_neg at h3
        have := hmin r' h3 h1 h2.2; omega
      rw [barR_iff_of_maxRoot hmq]
      constructor
      · intro h; exact (allLast_H_of_fG_q hs h).2
      · intro h w c hw
        rw [fG_some hs] at hw
        rcases hw with ⟨-, -, -, rfl⟩ | ⟨-, ⟨h1, -⟩ | ⟨-, h1⟩⟩
        · rfl
        · exact (hcl.2 w ⟨c, h1⟩).2.1 c h1
        · exact h w c h1
    · have hmr : isMaxRoot n (fwdG k H q v cl) rH := by
        refine ⟨hrH.1, (fG_none rH).2 ⟨fun h => hvr' h.2.symm, hrH.2.1⟩, fun r' h1 h2 => ?_⟩
        rw [fG_none] at h2; exact hrH.2.2 r' h1 h2.2
      rw [barR_iff_of_maxRoot hmr]
      exact allLast_fG_ne hs (fun h => hvr' h.symm) (by have := hs.qv; omega)
  · have hHv := H_v_ne_none_of_nclean hs hc
    have hrv : rH ≠ v := by rintro rfl; exact hHv hrH.2.1
    have hmr : isMaxRoot n (fwdG k H q v cl) rH := by
      refine ⟨hrH.1, (fG_none rH).2 ⟨fun h => hc h.1, hrH.2.1⟩, fun r' h1 h2 => ?_⟩
      rw [fG_none] at h2; exact hrH.2.2 r' h1 h2.2
    rw [barR_iff_of_maxRoot hmr]
    by_cases hrq : rH = q
    · subst hrq
      have hnb : ¬ allLast k H rH := fun h => hx ⟨(barR_iff_of_maxRoot hrH).2 h, hrH⟩
      exact ⟨fun h => absurd (allLast_H_of_fG_q hs h).1 hnb, fun h => absurd h hnb⟩
    · exact allLast_fG_ne hs hrv hrq

lemma Psi_bar (hs : FSpec k n H q v cl) (hn : 1 ≤ n) (hx : ¬ (barR k n H ∧ isMaxRoot n H q))
    (j : ℕ) :
    barR k (n + 1) (Function.update (fwdG k H q v cl) n (some (v, j))) ↔ barR k n H := by
  obtain ⟨rG, hrG⟩ := exists_maxRoot (fG_valid hs) hn
  rw [barR_upd_some (fG_valid hs) hrG, ← barR_iff_of_maxRoot hrG, fG_bar hs hn hx]
  have : v ≠ rG := by
    rintro rfl; obtain ⟨c, hc⟩ := fG_v_child hs; rw [hrG.2.1] at hc; simp at hc
  simp [this]

end

/-! ### The move bijection: backward map -/

def EG (k n : ℕ) (G : RF) (r v : ℕ) : Prop :=
  G r = none ∧ (∀ w c, G w = some (r, c) → w ≤ v → c = k - 1) ∧ nextOK n G r v

noncomputable def bwdG (G : RF) (r v : ℕ) (E : Prop) : RF := fun w =>
  if E ∧ w = v then none else (G w).map fun p => if p.1 = r ∧ v < w then (v, p.2) else p

noncomputable def PsiInv (k n : ℕ) (F : RF) : RF × ℕ × ℕ :=
  ((bwdG (Function.update F n none) ((Function.update F n none
      ((F n).getD (0, 0)).1).getD (0, 0)).1 ((F n).getD (0, 0)).1
    (EG k n (Function.update F n none) ((Function.update F n none
      ((F n).getD (0, 0)).1).getD (0, 0)).1 ((F n).getD (0, 0)).1)),
   ((Function.update F n none ((F n).getD (0, 0)).1).getD (0, 0)).1, ((F n).getD (0, 0)).2)

section
variable {H : RF} {q v : ℕ} {cl : Prop}

lemma fG_EG (hs : FSpec k n H q v cl) : EG k n (fwdG k H q v cl) q v ↔ cl := by
  have hqv : q ≠ v := by have := hs.qv; omega
  constructor
  · rintro ⟨h0, hc, hnx⟩
    by_contra hcl
    apply hcl
    have hq0 : H q = none := ((fG_none q).1 h0).2
    refine hs.cl_iff.2 ⟨hq0, fun w hw => ⟨Pset_noleaf hs.qP hw, fun c hwc => ?_, ?_⟩⟩
    · exact hc w c ((fG_some hs w q c).2 (Or.inr ⟨fun h => hcl h.1, Or.inl ⟨hwc, hqv⟩⟩))
        ((hs.nclean_v hcl).2 w hw)
    · intro r' h1 h2 h3
      have := hnx r' h1 h2 ((fG_none r').2 ⟨fun h => hcl h.1, h3⟩)
      have := (hs.nclean_v hcl).2 w hw
      omega
  · intro hc
    obtain ⟨hv0, hmin⟩ := hs.clean_v hc
    have hcl := cleanR_of hs hc
    refine ⟨(fG_none q).2 ⟨fun h => hqv h.2, hcl.1⟩, fun w c hw hwv => ?_, fun r' h1 h2 h3 => ?_⟩
    · rw [fG_some hs] at hw
      rcases hw with ⟨-, -, -, rfl⟩ | ⟨-, ⟨h1, -⟩ | ⟨-, h1⟩⟩
      · rfl
      · exact (hcl.2 w ⟨c, h1⟩).2.1 c h1
      · have := (hs.valid.2 w v c h1).1; omega
    · rw [fG_none] at h3
      have := hmin r' h1 h2 h3.2
      have : r' ≠ v := fun h => h3.1 ⟨hc, h⟩
      omega

lemma bwd_fG (hs : FSpec k n H q v cl) :
    bwdG (fwdG k H q v cl) q v (EG k n (fwdG k H q v cl) q v) = H := by
  funext w
  unfold bwdG
  rw [fG_EG hs]
  by_cases h : cl ∧ w = v
  · rw [if_pos h, h.2, (hs.clean_v h.1).1]
  · rw [if_neg h]
    unfold fwdG
    rw [if_neg h]
    rcases hw : H w with _ | ⟨u, c⟩
    · rfl
    · simp only [Option.map_some, Option.some.injEq]
      by_cases hu : u = v
      · subst hu
        have := (hs.valid.2 w u c hw).1
        simp [this]
      · simp only [hu, if_false]
        have : ¬ (u = q ∧ v < w) := by
          rintro ⟨rfl, hvw⟩
          by_cases hc : cl
          · have := ((cleanR_of hs hc).2 w ⟨c, hw⟩).2.2 v hs.qv hs.vn (hs.clean_v hc).1
            omega
          · have := (hs.nclean_v hc).2 w ⟨c, hw⟩; omega
        simp [this]

lemma PsiInv_fG (hs : FSpec k n H q v cl) (j : ℕ) :
    PsiInv k n (Function.update (fwdG k H q v cl) n (some (v, j))) = (H, q, j) := by
  have hGv := fG_valid hs
  have h1 : Function.update (Function.update (fwdG k H q v cl) n (some (v, j))) n none =
      fwdG k H q v cl := by
    rw [Function.update_idem]; exact update_self_none (gn_none hGv)
  obtain ⟨c, hc⟩ := fG_v_child hs
  unfold PsiInv
  simp only [Function.update_self, Option.getD_some, h1, hc]
  rw [bwd_fG hs]

end

end OMA.P2501

namespace OMA.P2501
open Polynomial Finset OMA.S_arxiv_2501_12055_c2
open Classical

variable {k n : ℕ}

/-- If removing the largest label leaves a forest that the insertion lemmas cover, it is
restricted. -/
lemma restr_of_upd {G : RF} (hG : Valid k n G) {v j : ℕ} (hv : v < n)
    (hF : restr k (n + 1) (Function.update G n (some (v, j))))
    (hgood : (∃ w, gcR G w v) ∨ G v = none ∨
      (∃ r, isMax G r v ∧ ¬ (G r = none ∧ allLast k G r ∧ nextOK n G r v))) :
    restr k n G := by
  obtain ⟨hY, hR⟩ := hF
  have hvn : v ≠ n := by omega
  refine ⟨fun u w w' hw hw' hlt hl => ?_, fun r w hr h0 hm hl ha hn => ?_⟩
  · have h1 := hY u w w' ((gcR_upd_some hG v j w u).2 (Or.inl hw))
      ((gcR_upd_some hG v j w' u).2 (Or.inl hw'))
    rw [leafR_upd_some hG] at h1
    have hwv : w = v := by by_contra h; exact h1 hlt ⟨hl, h⟩
    subst hwv
    rcases hgood with ⟨x, hx⟩ | h0 | ⟨r, hm, -⟩
    · exact hl x hx
    · obtain ⟨c, hc⟩ := hw; rw [h0] at hc; simp at hc
    · have := gcR_unique hw hm.1; subst this
      have := hm.2 w' hw'; omega
  · by_cases hrv : r = v
    · subst hrv
      have h1 := hY r w n ((gcR_upd_some hG r j w r).2 (Or.inl hm.1))
        ((gcR_upd_some hG r j n r).2 (Or.inr ⟨rfl, rfl⟩)) (gcR_lt' hG hm.1).2
      rw [leafR_upd_some hG] at h1
      exact h1 ⟨hl, by have := (gcR_lt' hG hm.1).1; omega⟩
    · by_cases hwv : w = v
      · subst hwv
        rcases hgood with ⟨x, hx⟩ | h0' | ⟨r0, hm0, hx0⟩
        · exact hl x hx
        · obtain ⟨c, hc⟩ := hm.1; rw [h0'] at hc; simp at hc
        · have := gcR_unique hm0.1 hm.1; subst this
          exact hx0 ⟨h0, ha, hn⟩
      · exact hR r w (by omega) (by rw [upd_ne G _ (by omega)]; exact h0)
          ((isMax_upd_some_ne hG hrv w).2 hm) ((leafR_upd_some hG v j w).2 ⟨hl, hwv⟩)
          ((allLast_upd_some hG v j r).2 ⟨ha, fun h => absurd h hrv⟩)
          ((nextOK_upd_some v j r w).2 hn)

structure BSpec (k n : ℕ) (G : RF) (r v cv : ℕ) : Prop where
  k1 : 1 ≤ k
  valid : Valid k n G
  vn : v < n
  Gv : G v = some (r, cv)
  vleaf : leafR G v
  excl : isMax G r v → G r = none ∧ allLast k G r ∧ nextOK n G r v
  Y : ∀ u w w', gcR G w u → gcR G w' u → w < w' → w ≠ v → ¬ leafR G w
  R : ∀ r' w, r' < n → G r' = none → isMax G r' w → leafR G w → allLast k G r' →
    nextOK n G r' w → w = v

lemma bspec_of {F : RF} (hF : Valid k (n + 1) F) (hR : restr k (n + 1) F)
    (hG : ¬ restr k n (Function.update F n none)) :
    ∃ v j r cv, F n = some (v, j) ∧ j < k ∧ BSpec k n (Function.update F n none) r v cv := by
  obtain ⟨hGv, hslot⟩ := valid_succ.1 hF
  set G := Function.update F n none
  have hFG : F = Function.update G n (F n) := by
    simp only [G, Function.update_idem, Function.update_eq_self]
  rcases hFn : F n with _ | ⟨v, j⟩
  · rw [hFn] at hFG; rw [hFG] at hR; exact absurd ((restr_upd_none hGv).1 hR) hG
  rw [hFn] at hFG hslot
  obtain ⟨hv, hj⟩ := mem_slots.1 hslot v j rfl
  rw [hFG] at hR
  have hng : ¬ ((∃ w, gcR G w v) ∨ G v = none ∨
      (∃ r, isMax G r v ∧ ¬ (G r = none ∧ allLast k G r ∧ nextOK n G r v))) :=
    fun h => hG (restr_of_upd hGv hv hR h)
  push_neg at hng
  obtain ⟨h1, h2, h3⟩ := hng
  obtain ⟨⟨r, cv⟩, hrc⟩ := Option.ne_none_iff_exists'.1 h2
  obtain ⟨hY, hRR⟩ := hR
  refine ⟨v, j, r, cv, rfl, hj, ⟨by omega, hGv, hv, hrc, h1, fun hm => h3 r hm, ?_, ?_⟩⟩
  · intro u w w' hw hw' hlt hwv hl
    exact hY u w w' ((gcR_upd_some hGv v j w u).2 (Or.inl hw))
      ((gcR_upd_some hGv v j w' u).2 (Or.inl hw')) hlt ((leafR_upd_some hGv v j w).2 ⟨hl, hwv⟩)
  · intro r' w hr' h0 hm hl ha hn
    by_contra hwv
    have hrv : r' ≠ v := by rintro rfl; rw [hrc] at h0; simp at h0
    exact hRR r' w (by omega) (by rw [upd_ne G _ (by omega)]; exact h0)
      ((isMax_upd_some_ne hGv hrv w).2 hm) ((leafR_upd_some hGv v j w).2 ⟨hl, hwv⟩)
      ((allLast_upd_some hGv v j r').2 ⟨ha, fun h => absurd h hrv⟩)
      ((nextOK_upd_some v j r' w).2 hn)

section
variable {G : RF} {r v cv : ℕ}

lemma BSpec.rv (bs : BSpec k n G r v cv) : r < v := (bs.valid.2 v r cv bs.Gv).1
lemma BSpec.vr (bs : BSpec k n G r v cv) : gcR G v r := ⟨cv, bs.Gv⟩

lemma bG_some (E : Prop) (w u c : ℕ) :
    bwdG G r v E w = some (u, c) ↔ ¬ (E ∧ w = v) ∧
      ((G w = some (u, c) ∧ ¬ (u = r ∧ v < w)) ∨ (u = v ∧ v < w ∧ G w = some (r, c))) := by
  unfold bwdG
  by_cases h : E ∧ w = v
  · simp [h]
  · rw [if_neg h]
    rcases hw : G w with _ | ⟨u', c'⟩
    · simp
    · simp only [Option.map_some, Option.some.injEq]
      by_cases hu : u' = r ∧ v < w
      · rw [if_pos hu]; obtain ⟨rfl, hvw⟩ := hu
        constructor
        · intro hh; simp only [Prod.mk.injEq] at hh; obtain ⟨rfl, rfl⟩ := hh
          exact ⟨h, Or.inr ⟨rfl, hvw, rfl⟩⟩
        · rintro ⟨-, ⟨hh, h2⟩ | ⟨rfl, -, hh⟩⟩
          · simp only [Prod.mk.injEq] at hh; obtain ⟨rfl, rfl⟩ := hh; exact absurd ⟨rfl, hvw⟩ h2
          · simp only [Prod.mk.injEq] at hh ⊢; exact ⟨trivial, hh.2⟩
      · rw [if_neg hu]
        constructor
        · intro hh; simp only [Prod.mk.injEq] at hh; obtain ⟨rfl, rfl⟩ := hh
          exact ⟨h, Or.inl ⟨rfl, hu⟩⟩
        · rintro ⟨-, ⟨hh, -⟩ | ⟨rfl, hvw, hh⟩⟩
          · exact hh
          · simp only [Prod.mk.injEq] at hh; exact absurd ⟨hh.1, hvw⟩ hu

lemma bG_none (E : Prop) (w : ℕ) : bwdG G r v E w = none ↔ (E ∧ w = v) ∨ G w = none := by
  unfold bwdG
  by_cases h : E ∧ w = v
  · simp [h]
  · simp [h]

lemma bG_gc (E : Prop) (w u : ℕ) :
    gcR (bwdG G r v E) w u ↔ (gcR G w u ∧ ¬ (u = r ∧ v < w) ∧ ¬ (E ∧ w = v)) ∨
      (u = v ∧ v < w ∧ gcR G w r) := by
  unfold gcR
  simp only [bG_some]
  constructor
  · rintro ⟨c, hne, ⟨h1, h2⟩ | ⟨rfl, h2, h3⟩⟩
    · exact Or.inl ⟨⟨c, h1⟩, h2, hne⟩
    · exact Or.inr ⟨rfl, h2, c, h3⟩
  · rintro (⟨⟨c, h1⟩, h2, h3⟩ | ⟨rfl, h2, c, h3⟩)
    · exact ⟨c, h3, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨c, fun h => by omega, Or.inr ⟨rfl, h2, h3⟩⟩

lemma bG_gc_v (bs : BSpec k n G r v cv) (E : Prop) (w : ℕ) :
    gcR (bwdG G r v E) w v ↔ v < w ∧ gcR G w r := by
  rw [bG_gc]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h1, h2⟩)
    · exact absurd h (bs.vleaf w)
    · exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact Or.inr ⟨rfl, h1, h2⟩

lemma bG_gc_r (bs : BSpec k n G r v cv) (E : Prop) (w : ℕ) :
    gcR (bwdG G r v E) w r ↔ (gcR G w r ∧ w < v) ∨ (w = v ∧ ¬ E) := by
  rw [bG_gc]
  have hrv := bs.rv
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h, -⟩)
    · by_cases hw : w = v
      · subst hw; exact Or.inr ⟨rfl, fun h => h3 ⟨h, rfl⟩⟩
      · exact Or.inl ⟨h1, by push_neg at h2; have := h2 rfl; omega⟩
    · omega
  · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩)
    · exact Or.inl ⟨h1, by omega, fun h => by omega⟩
    · exact Or.inl ⟨bs.vr, by omega, fun h => h2 h.1⟩

lemma bG_gc_ne (bs : BSpec k n G r v cv) (E : Prop) {u : ℕ} (huv : u ≠ v) (hur : u ≠ r)
    (w : ℕ) : gcR (bwdG G r v E) w u ↔ gcR G w u := by
  rw [bG_gc]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd h huv
  · intro h
    refine Or.inl ⟨h, fun h' => hur h'.1, fun h' => ?_⟩
    rw [h'.2] at h; exact hur (gcR_unique h bs.vr)

lemma bG_leaf_ne (bs : BSpec k n G r v cv) (E : Prop) {u : ℕ} (huv : u ≠ v) (hur : u ≠ r) :
    leafR (bwdG G r v E) u ↔ leafR G u := by
  unfold leafR; simp only [bG_gc_ne bs E huv hur]

lemma bG_not_leaf_r (bs : BSpec k n G r v cv) {E : Prop} (hE : ¬ E) :
    ¬ leafR (bwdG G r v E) r := fun h => h v ((bG_gc_r bs E v).2 (Or.inr ⟨rfl, hE⟩))

lemma bG_valid (bs : BSpec k n G r v cv) (E : Prop) : Valid k n (bwdG G r v E) := by
  refine ⟨fun w hw => (bG_none E w).2 (Or.inr (bs.valid.1 w hw)), fun w u c h => ?_⟩
  rw [bG_some] at h
  rcases h with ⟨-, ⟨h1, -⟩ | ⟨rfl, h2, h3⟩⟩
  · exact bs.valid.2 w u c h1
  · exact ⟨h2, (bs.valid.2 w r c h3).2⟩

lemma bG_root_of (E : Prop) {w : ℕ} (h : G w = none) : bwdG G r v E w = none :=
  (bG_none E w).2 (Or.inr h)

lemma bG_E_r (bs : BSpec k n G r v cv) (hE : EG k n G r v) : G r = none := hE.1

lemma bG_some_r (bs : BSpec k n G r v cv) (E : Prop) {w c : ℕ} (h : G w = some (r, c))
    (hw : w ≤ v) (hne : ¬ (E ∧ w = v)) : bwdG G r v E w = some (r, c) :=
  (bG_some E w r c).2 ⟨hne, Or.inl ⟨h, fun h' => by omega⟩⟩

lemma bG_YR (bs : BSpec k n G r v cv) : YR (bwdG G r v (EG k n G r v)) := by
  set E := EG k n G r v
  have hrv := bs.rv
  intro u w w' hw hw' hlt hl
  by_cases huv : u = v
  · subst huv
    rw [bG_gc_v bs] at hw hw'
    rw [bG_leaf_ne bs E (by omega) (by omega)] at hl
    exact bs.Y r w w' hw.2 hw'.2 hlt (by omega) hl
  by_cases hur : u = r
  · subst hur
    rw [bG_gc_r bs] at hw hw'
    have hw'v : w' ≤ v := by rcases hw' with ⟨-, h⟩ | ⟨h, -⟩ <;> omega
    rcases hw with ⟨h1, h2⟩ | ⟨rfl, -⟩
    · rw [bG_leaf_ne bs E (by omega) (by have := (gcR_lt' bs.valid h1).1; omega)] at hl
      exact bs.Y u w v h1 bs.vr h2 (by omega) hl
    · omega
  · rw [bG_gc_ne bs E huv hur] at hw hw'
    have hwv : w ≠ v := by rintro rfl; exact hur (gcR_unique bs.vr hw).symm
    by_cases hwr : w = r
    · subst hwr
      have hE : ¬ E := by
        rintro ⟨h0, -⟩; obtain ⟨c, hc⟩ := hw; rw [h0] at hc; simp at hc
      exact bG_not_leaf_r bs hE hl
    · rw [bG_leaf_ne bs E hwv hwr] at hl
      exact bs.Y u w w' hw hw' hlt hwv hl

end

end OMA.P2501

namespace OMA.P2501
open Polynomial Finset OMA.S_arxiv_2501_12055_c2
open Classical

variable {k n : ℕ}

section
variable {G : RF} {r v cv : ℕ}

lemma bG_some_r' (bs : BSpec k n G r v cv) {E : Prop} {w c : ℕ} (h : G w = some (r, c))
    (hw : w ≤ v) (hE : ¬ E) : bwdG G r v E w = some (r, c) :=
  bG_some_r bs E h hw (fun h' => hE h'.1)

lemma bG_E_of (bs : BSpec k n G r v cv) {E : Prop} (hr0 : G r = none)
    (ha : ∀ w c, bwdG G r v E w = some (r, c) → c = k - 1)
    (hn : nextOK n (bwdG G r v E) r v) (hE : ¬ E) : EG k n G r v := by
  refine ⟨hr0, fun w c hw hwv => ha w c (bG_some_r' bs hw hwv hE), fun r'' h1 h2 h3 => ?_⟩
  exact hn r'' h1 h2 (bG_root_of E h3)

lemma bG_RR (bs : BSpec k n G r v cv) : RR k n (bwdG G r v (EG k n G r v)) := by
  set E := EG k n G r v
  have hrv := bs.rv
  intro r' w hr' h0 hm hl ha hn
  rw [bG_none] at h0
  by_cases hr'v : r' = v
  · subst hr'v
    have hE : E := by
      rcases h0 with ⟨h, -⟩ | h
      · exact h
      · rw [bs.Gv] at h; simp at h
    have hw := hm.1
    rw [bG_gc_v bs] at hw
    rw [bG_leaf_ne bs E (by omega) (by omega)] at hl
    have := bs.R r w (by omega) hE.1 ⟨hw.2, fun w' hw' => ?_⟩ hl (fun w' c hw' => ?_)
      (fun r'' h1 h2 h3 => ?_)
    · omega
    · by_cases h : w' ≤ r'
      · omega
      · exact hm.2 w' ((bG_gc_v bs E w').2 ⟨by omega, hw'⟩)
    · by_cases h : w' ≤ r'
      · exact hE.2.1 w' c hw' h
      · exact ha w' c ((bG_some E w' r' c).2 ⟨fun h' => by omega, Or.inr ⟨rfl, by omega, hw'⟩⟩)
    · have := hE.2.2 r'' h1 h2 h3
      exact hn r'' this h2 (bG_root_of E h3)
  · have hG0 : G r' = none := by
      rcases h0 with ⟨-, h⟩ | h
      · exact absurd h hr'v
      · exact h
    by_cases hr'r : r' = r
    · subst hr'r
      by_cases hE : E
      · have hw := hm.1
        rw [bG_gc_r bs] at hw
        rcases hw with ⟨h1, h2⟩ | ⟨-, h⟩
        · rw [bG_leaf_ne bs E (by omega) (by have := (gcR_lt' bs.valid h1).1; omega)] at hl
          exact bs.Y r' w v h1 bs.vr h2 (by omega) hl
        · exact h hE
      · have hwv : w = v := by
          have h1 := hm.2 v ((bG_gc_r bs E v).2 (Or.inr ⟨rfl, hE⟩))
          have h2 := hm.1
          rw [bG_gc_r bs] at h2
          rcases h2 with ⟨-, h⟩ | ⟨h, -⟩ <;> omega
        subst hwv
        exact hE (bG_E_of bs hG0 ha hn hE)
    · have hmG : isMax G r' w := by
        unfold isMax at hm ⊢
        simp only [bG_gc_ne bs E hr'v hr'r] at hm; exact hm
      have hwv : w ≠ v := by rintro rfl; exact hr'r (gcR_unique hmG.1 bs.vr)
      have hwr : w ≠ r := by
        rintro rfl
        have hE : ¬ E := by
          rintro ⟨h0', -⟩; obtain ⟨c, hc⟩ := hmG.1; rw [h0'] at hc; simp at hc
        exact bG_not_leaf_r bs hE hl
      rw [bG_leaf_ne bs E hwv hwr] at hl
      refine hwv (bs.R r' w hr' hG0 hmG hl (fun w' c hw' => ha w' c ?_)
        (fun r'' h1 h2 h3 => hn r'' h1 h2 (bG_root_of E h3)))
      refine (bG_some E w' r' c).2 ⟨fun h' => ?_, Or.inl ⟨hw', fun h' => hr'r h'.1⟩⟩
      rw [h'.2] at hw'; rw [bs.Gv] at hw'; simp only [Option.some.injEq, Prod.mk.injEq] at hw'
      exact hr'r hw'.1.symm

lemma bG_restr (bs : BSpec k n G r v cv) : restr k n (bwdG G r v (EG k n G r v)) :=
  ⟨bG_YR bs, bG_RR bs⟩

lemma bG_Pset (bs : BSpec k n G r v cv) : r ∈ Pset n (bwdG G r v (EG k n G r v)) := by
  set E := EG k n G r v
  have hrv := bs.rv
  simp only [Pset, mem_filter, mem_range]
  refine ⟨by have := bs.vn; omega, ?_, fun w hw hl => ?_⟩
  · rintro ⟨h1, h2⟩
    have hE : ¬ E := by
      intro hE; exact h1 (bG_root_of E hE.1)
    exact bG_not_leaf_r bs hE h2
  · rw [bG_gc_r bs] at hw
    rcases hw with ⟨h1, h2⟩ | ⟨rfl, hE⟩
    · rw [bG_leaf_ne bs E (by omega) (by have := (gcR_lt' bs.valid h1).1; omega)] at hl
      exact bs.Y r w v h1 bs.vr h2 (by omega) hl
    · apply hE
      have hm : isMax G r w := ⟨bs.vr, fun w' hw' => by
        by_contra h; push_neg at h
        exact hl w' ((bG_gc_v bs E w').2 ⟨h, hw'⟩)⟩
      obtain ⟨h1, h2, h3⟩ := bs.excl hm
      exact ⟨h1, fun w' c hw' _ => h2 w' c hw', h3⟩

lemma bG_excl (bs : BSpec k n G r v cv) :
    ¬ (barR k n (bwdG G r v (EG k n G r v)) ∧ isMaxRoot n (bwdG G r v (EG k n G r v)) r) := by
  set E := EG k n G r v
  have hrv := bs.rv
  rintro ⟨hb, hm⟩
  by_cases hE : E
  · have := hm.2.2 v bs.vn ((bG_none E v).2 (Or.inl ⟨hE, rfl⟩)); omega
  · have hG0 : G r = none := by
      have := hm.2.1; rw [bG_none] at this
      rcases this with ⟨-, h⟩ | h
      · omega
      · exact h
    refine hE (bG_E_of bs hG0 (fun w c hw => (barR_iff_of_maxRoot hm).1 hb w c hw)
      (fun r'' h1 h2 h3 => ?_) hE)
    have := hm.2.2 r'' h2 h3; omega

lemma bG_clean (bs : BSpec k n G r v cv) :
    cleanR k n (bwdG G r v (EG k n G r v)) r ↔ EG k n G r v := by
  set E := EG k n G r v
  have hrv := bs.rv
  constructor
  · intro hc
    by_contra hE
    have hG0 : G r = none := by
      have := hc.1; rw [bG_none] at this
      rcases this with ⟨-, h⟩ | h
      · omega
      · exact h
    have hvc : gcR (bwdG G r v E) v r := (bG_gc_r bs E v).2 (Or.inr ⟨rfl, hE⟩)
    exact hE (bG_E_of bs hG0 (fun w c hw => (hc.2 w ⟨c, hw⟩).2.1 c hw) (hc.2 v hvc).2.2 hE)
  · intro hE
    refine ⟨bG_root_of E hE.1, fun w hw => ?_⟩
    rw [bG_gc_r bs] at hw
    rcases hw with ⟨h1, h2⟩ | ⟨-, h⟩
    · have hwr : w ≠ r := by have := (gcR_lt' bs.valid h1).1; omega
      refine ⟨?_, fun c hc => ?_, fun r'' h3 h4 h5 => ?_⟩
      · rw [bG_leaf_ne bs E (by omega) hwr]
        exact bs.Y r w v h1 bs.vr h2 (by omega)
      · rw [bG_some] at hc
        rcases hc with ⟨-, ⟨hc, -⟩ | ⟨h, -⟩⟩
        · exact hE.2.1 w c hc h2.le
        · omega
      · rw [bG_none] at h5
        rcases h5 with ⟨-, rfl⟩ | h5
        · exact h2
        · have := hE.2.2 r'' h3 h4 h5; omega
    · exact absurd hE h

lemma bG_vOf (bs : BSpec k n G r v cv) : vOf k n (bwdG G r v (EG k n G r v)) r = v := by
  set E := EG k n G r v
  have hrv := bs.rv
  unfold vOf
  split_ifs with hc
  · have hE := (bG_clean bs).1 hc
    unfold nxt
    have hmem : v ∈ {r' | r < r' ∧ r' < n ∧ bwdG G r v E r' = none} :=
      ⟨hrv, bs.vn, (bG_none E v).2 (Or.inl ⟨hE, rfl⟩)⟩
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨v, hmem⟩ fun r'' ⟨h1, h2, h3⟩ => ?_)
    rw [bG_none] at h3
    rcases h3 with ⟨-, rfl⟩ | h3
    · exact le_rfl
    · exact (hE.2.2 r'' h1 h2 h3).le
  · have hE : ¬ E := fun h => hc ((bG_clean bs).2 h)
    unfold mxc
    refine le_antisymm (Finset.sup_le fun w hw => ?_) ?_
    · have := (mem_filter.1 hw).2
      rw [bG_gc_r bs] at this
      rcases this with ⟨-, h⟩ | ⟨h, -⟩
      · exact h.le
      · exact h.le
    · exact le_sup (f := id) (mem_filter.2 ⟨mem_range.2 bs.vn,
        (bG_gc_r bs E v).2 (Or.inr ⟨rfl, hE⟩)⟩)

lemma fwd_bG (bs : BSpec k n G r v cv) :
    fwdG k (bwdG G r v (EG k n G r v)) r v (cleanR k n (bwdG G r v (EG k n G r v)) r) = G := by
  set E := EG k n G r v
  have hce : cleanR k n (bwdG G r v E) r = E := propext (bG_clean bs)
  rw [hce]
  funext w
  unfold fwdG
  by_cases h : E ∧ w = v
  · rw [if_pos h, h.2, bs.Gv, h.1.2.1 v cv bs.Gv le_rfl]
  · rw [if_neg h]
    unfold bwdG
    rw [if_neg h]
    rcases hw : G w with _ | ⟨u, c⟩
    · rfl
    · simp only [Option.map_some, Option.some.injEq]
      by_cases hu : u = r ∧ v < w
      · rw [if_pos hu]; simp [hu.1]
      · rw [if_neg hu]
        have : u ≠ v := by rintro rfl; exact bs.vleaf w ⟨c, hw⟩
        simp [this]

end

lemma Psi_PsiInv {F : RF} (hF : Valid k (n + 1) F) (hR : restr k (n + 1) F)
    (hG : ¬ restr k n (Function.update F n none)) :
    Psi k n (PsiInv k n F).1 (PsiInv k n F).2.1 (PsiInv k n F).2.2 = F := by
  obtain ⟨v, j, r, cv, hFn, hj, bs⟩ := bspec_of hF hR hG
  have hP : PsiInv k n F = (bwdG (Function.update F n none) r v
      (EG k n (Function.update F n none) r v), r, j) := by
    unfold PsiInv; simp only [hFn, Option.getD_some, bs.Gv]
  rw [hP]
  unfold Psi
  simp only
  rw [bG_vOf bs, fwd_bG bs]
  rw [Function.update_idem, ← hFn, Function.update_eq_self]

lemma PsiInv_mem {F : RF} (hF : Valid k (n + 1) F) (hR : restr k (n + 1) F)
    (hG : ¬ restr k n (Function.update F n none)) :
    let x := PsiInv k n F
    Valid k n x.1 ∧ restr k n x.1 ∧ x.2.1 ∈ Pset n x.1 ∧ x.2.2 < k ∧
      ¬ (barR k n x.1 ∧ isMaxRoot n x.1 x.2.1) := by
  obtain ⟨v, j, r, cv, hFn, hj, bs⟩ := bspec_of hF hR hG
  have hP : PsiInv k n F = (bwdG (Function.update F n none) r v
      (EG k n (Function.update F n none) r v), r, j) := by
    unfold PsiInv; simp only [hFn, Option.getD_some, bs.Gv]
  simp only [hP]
  exact ⟨bG_valid bs _, bG_restr bs, bG_Pset bs, hj, bG_excl bs⟩

end OMA.P2501

namespace OMA.P2501
open Polynomial Finset OMA.S_arxiv_2501_12055_c2
open Classical

lemma xderiv_term (s m : ℕ) : (X : ℤ[X]) * derivative (X ^ s * (1 + X) ^ (m + 1)) =
    (s : ℤ[X]) * (X ^ s * (1 + X) ^ (m + 1)) + ((m : ℤ[X]) + 1) * (X ^ (s + 1) * (1 + X) ^ m) := by
  have h1 := X_mul_derivative_X_pow s
  rw [derivative_mul, derivative_pow_succ]
  simp only [derivative_add, derivative_one, derivative_X, zero_add, mul_one, map_add,
    map_natCast, map_one]
  linear_combination ((1 + X) ^ (m + 1)) * h1

lemma opBar_unfold (k n : ℕ) (a : ℤ[X]) : opBar k n a 0 =
    a + (k : ℤ[X]) * (X * derivative a) * (1 - X) + ((k : ℤ[X]) * ((n : ℤ[X]) - 1) + 1) * X * a := by
  unfold opBar
  simp only [map_add, map_mul, map_sub, map_one, map_natCast]
  ring

lemma opHat_unfold (k n : ℕ) (b : ℤ[X]) : opHat k n 0 b =
    (k : ℤ[X]) * (X * derivative b) * (1 - X) + (k : ℤ[X]) * (n : ℤ[X]) * X * b := by
  unfold opHat
  simp only [map_add, map_mul, map_sub, map_one, map_natCast]
  ring

lemma opBar_term {k n : ℕ} (s m : ℕ) (hn : n = m + 1 + 2 * s) :
    opBar k n (X ^ s * (1 + X) ^ m) 0 = (1 + (k : ℤ[X]) * (s : ℤ[X])) * (X ^ s * (1 + X) ^ (m + 1)) +
      2 * (k : ℤ[X]) * (m : ℤ[X]) * (X ^ (s + 1) * (1 + X) ^ (m - 1)) := by
  rw [opBar_unfold]
  subst hn
  rcases m with _ | m
  · have h1 := X_mul_derivative_X_pow s
    simp only [pow_zero, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero,
      Nat.cast_one, zero_add, mul_zero, zero_mul, add_zero]
    rw [h1]; ring
  · have hd := xderiv_term s m
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.add_sub_cancel]
    rw [hd]; ring

lemma opHat_term_zero {k n : ℕ} (s m : ℕ) :
    opHat k n (X ^ s * (1 + X) ^ m) 0 = ((k : ℤ[X]) - 1) * (X ^ (s + 1) * (1 + X) ^ m) := by
  simp [opHat]; ring

lemma opHat_term {k n : ℕ} (s m : ℕ) (hn : n = m + 2 * s) :
    opHat k n 0 (X ^ s * (1 + X) ^ m) = (k : ℤ[X]) * (s : ℤ[X]) * (X ^ s * (1 + X) ^ (m + 1)) +
      2 * (k : ℤ[X]) * (m : ℤ[X]) * (X ^ (s + 1) * (1 + X) ^ (m - 1)) := by
  rw [opHat_unfold]
  subst hn
  rcases m with _ | m
  · have h1 := X_mul_derivative_X_pow s
    simp only [pow_zero, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero,
      zero_add, mul_zero, zero_mul, add_zero]
    rw [h1]; ring
  · have hd := xderiv_term s m
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.add_sub_cancel]
    rw [hd]; ring

end OMA.P2501

namespace OMA.P2501
open Polynomial Finset OMA.S_arxiv_2501_12055_c2
open Classical

variable {k n : ℕ}

noncomputable def GB (k n : ℕ) : ℤ[X] :=
  ∑ f ∈ forests k n, if restr k n f ∧ barR k n f then
    (X : ℤ[X]) ^ statR n f * (1 + X) ^ (n - 1 - 2 * statR n f) else 0
noncomputable def GH (k n : ℕ) : ℤ[X] :=
  ∑ f ∈ forests k n, if restr k n f ∧ ¬ barR k n f then
    (X : ℤ[X]) ^ statR n f * (1 + X) ^ (n - 2 * statR n f) else 0

noncomputable def Dset (k n : ℕ) : Finset RF :=
  (forests k (n + 1)).filter fun F => restr k (n + 1) F ∧ ¬ restr k n (Function.update F n none)

noncomputable def Tset (k n : ℕ) : Finset (RF × ℕ × ℕ) :=
  ((forests k n) ×ˢ ((range n) ×ˢ (range k))).filter fun x =>
    restr k n x.1 ∧ x.2.1 ∈ Pset n x.1 ∧ ¬ (barR k n x.1 ∧ isMaxRoot n x.1 x.2.1)

lemma split_sum (P : RF → Prop) [DecidablePred P] (φ : RF → ℤ[X]) :
    ∑ F ∈ forests k (n + 1), (if restr k (n + 1) F ∧ P F then φ F else 0) =
      ∑ g ∈ forests k n, (if restr k n g then ∑ c ∈ slots k n,
        (if restr k (n + 1) (Function.update g n c) ∧ P (Function.update g n c) then
          φ (Function.update g n c) else 0) else 0) +
      ∑ F ∈ Dset k n, (if P F then φ F else 0) := by
  have hpt : ∀ F, (if restr k (n + 1) F ∧ P F then φ F else 0) =
      (if restr k n (Function.update F n none) then
        (if restr k (n + 1) F ∧ P F then φ F else 0) else 0) +
      (if restr k (n + 1) F ∧ ¬ restr k n (Function.update F n none) then
        (if P F then φ F else 0) else 0) := by
    intro F; split_ifs <;> simp_all
  rw [sum_congr rfl (fun F _ => hpt F), sum_add_distrib, sum_forests_succ, Dset, sum_filter]
  congr 1
  refine sum_congr rfl fun g hg => ?_
  have hgv := mem_forests.1 hg
  have : ∀ c, Function.update (Function.update g n c) n none = g := fun c => by
    rw [Function.update_idem]; exact update_self_none (gn_none hgv)
  simp only [this]
  split_ifs <;> simp

lemma Psi_eq (H : RF) (q j : ℕ) :
    Psi k n H q j = Function.update (fwdG k H q (vOf k n H q) (cleanR k n H q)) n
      (some (vOf k n H q, j)) := rfl

lemma Psi_valid' {H : RF} {q v : ℕ} {cl : Prop} (hs : FSpec k n H q v cl) {j : ℕ} (hj : j < k) :
    Valid k (n + 1) (Function.update (fwdG k H q v cl) n (some (v, j))) := by
  refine valid_succ.2 ⟨?_, ?_⟩
  · rw [Function.update_idem, update_self_none (gn_none (fG_valid hs))]; exact fG_valid hs
  · rw [Function.update_self]
    refine mem_slots.2 fun u j' h => ?_
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨hs.vn, hj⟩

lemma spec_of_T (hk : 1 ≤ k) {x : RF × ℕ × ℕ} (hx : x ∈ Tset k n) :
    FSpec k n x.1 x.2.1 (vOf k n x.1 x.2.1) (cleanR k n x.1 x.2.1) ∧ x.2.2 < k := by
  simp only [Tset, mem_filter, mem_product, mem_range] at hx
  obtain ⟨⟨h1, -, h2⟩, h3, h4, h5⟩ := hx
  exact ⟨vOf_spec hk (mem_forests.1 h1) h3 h4 h5, h2⟩

lemma sum_D_eq_T (hk : 1 ≤ k) (ψ : RF → ℤ[X]) :
    ∑ F ∈ Dset k n, ψ F = ∑ x ∈ Tset k n, ψ (Psi k n x.1 x.2.1 x.2.2) := by
  symm
  refine sum_nbij' (fun x => Psi k n x.1 x.2.1 x.2.2) (PsiInv k n) (fun x hx => ?_)
    (fun F hF => ?_) (fun x hx => ?_) (fun F hF => ?_) (fun _ _ => rfl)
  · obtain ⟨hs, hj⟩ := spec_of_T hk hx
    simp only [Dset, mem_filter, mem_forests]
    rw [Psi_eq, Function.update_idem, update_self_none (gn_none (fG_valid hs))]
    exact ⟨Psi_valid' hs hj, Psi_restr hs _, Psi_not_restr hs⟩
  · simp only [Dset, mem_filter, mem_forests] at hF
    obtain ⟨h1, h2, h3⟩ := hF
    obtain ⟨a1, a2, a3, a4, a5⟩ := PsiInv_mem h1 h2 h3
    simp only [Tset, mem_filter, mem_product, mem_range, mem_forests]
    exact ⟨⟨a1, Pset_lt a3, a4⟩, a2, a3, a5⟩
  · obtain ⟨hs, -⟩ := spec_of_T hk hx
    show PsiInv k n (Psi k n x.1 x.2.1 x.2.2) = x
    rw [Psi_eq, PsiInv_fG hs]
  · simp only [Dset, mem_filter, mem_forests] at hF
    exact Psi_PsiInv hF.1 hF.2.1 hF.2.2

lemma sum_T (f : RF × ℕ × ℕ → ℤ[X]) :
    ∑ x ∈ Tset k n, f x = ∑ g ∈ forests k n, (if restr k n g then ∑ q ∈ range n, ∑ j ∈ range k,
      (if q ∈ Pset n g ∧ ¬ (barR k n g ∧ isMaxRoot n g q) then f (g, q, j) else 0) else 0) := by
  rw [Tset, sum_filter, sum_product]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_product]
  split_ifs with hg
  · simp only [hg, true_and]
  · simp [hg]

lemma card_tags {g : RF} (hg : Valid k n g) (hr : restr k n g) (hn : 1 ≤ n) :
    ((range n).filter fun q => q ∈ Pset n g ∧ ¬ (barR k n g ∧ isMaxRoot n g q)).card +
      (if barR k n g then 1 else 0) = (Pset n g).card := by
  obtain ⟨r, hrm⟩ := exists_maxRoot hg hn
  by_cases hb : barR k n g
  · rw [if_pos hb]
    have hrP := maxRoot_mem_Pset hr hb hrm
    have : (range n).filter (fun q => q ∈ Pset n g ∧ ¬ (barR k n g ∧ isMaxRoot n g q)) =
        (Pset n g).erase r := by
      ext q
      simp only [mem_filter, mem_range, mem_erase, hb, true_and]
      constructor
      · rintro ⟨-, h1, h2⟩; exact ⟨fun h => h2 (h ▸ hrm), h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨Pset_lt h2, h2, fun h => h1 (maxRoot_unique h hrm)⟩
    rw [this, card_erase_of_mem hrP]
    have := card_pos.2 ⟨r, hrP⟩; omega
  · rw [if_neg hb, add_zero]
    congr 1; ext q
    simp only [mem_filter, mem_range, hb, false_and, not_false_eq_true, and_true]
    exact ⟨fun h => h.2, fun h => ⟨Pset_lt h, h⟩⟩


lemma inner_T_bar {g : RF} (hk : 1 ≤ k) (hg : Valid k n g) (hr : restr k n g) (hn : 1 ≤ n)
    (ψ : ℕ → ℤ[X]) :
    ∑ q ∈ range n, ∑ j ∈ range k, (if q ∈ Pset n g ∧ ¬ (barR k n g ∧ isMaxRoot n g q) then
      (if barR k (n + 1) (Psi k n g q j) then ψ (statR (n + 1) (Psi k n g q j)) else 0) else 0) =
    if barR k n g then (k : ℤ[X]) * (((Pset n g).card : ℤ[X]) - 1) * ψ (statR n g + 1) else 0 := by
  have key : ∀ q ∈ range n, ∑ j ∈ range k, (if q ∈ Pset n g ∧ ¬ (barR k n g ∧ isMaxRoot n g q)
      then (if barR k (n + 1) (Psi k n g q j) then ψ (statR (n + 1) (Psi k n g q j)) else 0)
      else 0) = if q ∈ Pset n g ∧ ¬ (barR k n g ∧ isMaxRoot n g q) then
        (if barR k n g then (k : ℤ[X]) * ψ (statR n g + 1) else 0) else 0 := by
    intro q _
    split_ifs with h1 h2
    · have hs := vOf_spec hk hg hr h1.1 h1.2
      rw [sum_congr rfl (fun j _ => by rw [Psi_eq, Psi_bar hs hn h1.2, if_pos h2, Psi_stat hs]),
        sum_const, card_range, nsmul_eq_mul]
    · have hs := vOf_spec hk hg hr h1.1 h1.2
      refine sum_eq_zero fun j _ => ?_
      rw [Psi_eq, Psi_bar hs hn h1.2, if_neg h2]
    · simp
  rw [sum_congr rfl key, ← sum_filter]
  have hc := card_tags hg hr hn
  split_ifs with hb
  · rw [if_pos hb] at hc
    rw [sum_const, nsmul_eq_mul]
    have : (((range n).filter fun q => q ∈ Pset n g ∧ ¬ (barR k n g ∧ isMaxRoot n g q)).card :
        ℤ[X]) = ((Pset n g).card : ℤ[X]) - 1 := by
      rw [← hc]; push_cast; ring
    rw [this]; ring
  · simp

lemma inner_T_hat {g : RF} (hk : 1 ≤ k) (hg : Valid k n g) (hr : restr k n g) (hn : 1 ≤ n)
    (ψ : ℕ → ℤ[X]) :
    ∑ q ∈ range n, ∑ j ∈ range k, (if q ∈ Pset n g ∧ ¬ (barR k n g ∧ isMaxRoot n g q) then
      (if ¬ barR k (n + 1) (Psi k n g q j) then ψ (statR (n + 1) (Psi k n g q j)) else 0)
      else 0) =
    if barR k n g then 0 else (k : ℤ[X]) * ((Pset n g).card : ℤ[X]) * ψ (statR n g + 1) := by
  have key : ∀ q ∈ range n, ∑ j ∈ range k, (if q ∈ Pset n g ∧ ¬ (barR k n g ∧ isMaxRoot n g q)
      then (if ¬ barR k (n + 1) (Psi k n g q j) then ψ (statR (n + 1) (Psi k n g q j)) else 0)
      else 0) = if q ∈ Pset n g ∧ ¬ (barR k n g ∧ isMaxRoot n g q) then
        (if barR k n g then 0 else (k : ℤ[X]) * ψ (statR n g + 1)) else 0 := by
    intro q _
    split_ifs with h1 h2
    · have hs := vOf_spec hk hg hr h1.1 h1.2
      refine sum_eq_zero fun j _ => ?_
      rw [Psi_eq, Psi_bar hs hn h1.2, if_neg (not_not.2 h2)]
    · have hs := vOf_spec hk hg hr h1.1 h1.2
      rw [sum_congr rfl (fun j _ => by rw [Psi_eq, Psi_bar hs hn h1.2, if_pos h2, Psi_stat hs]),
        sum_const, card_range, nsmul_eq_mul]
    · simp
  rw [sum_congr rfl key, ← sum_filter]
  have hc := card_tags hg hr hn
  split_ifs with hb
  · simp
  · rw [if_neg hb, add_zero] at hc
    rw [sum_const, nsmul_eq_mul, hc]; ring

end OMA.P2501

namespace OMA.P2501
open Polynomial Finset OMA.S_arxiv_2501_12055_c2
open Classical

variable {k n : ℕ}

lemma opBar_zero_zero : opBar k n 0 0 = 0 := by simp [opBar]
lemma opHat_zero_zero : opHat k n 0 0 = 0 := by simp [opHat]
lemma opBar_zero_left (b : ℤ[X]) : opBar k n 0 b = b := by simp [opBar]

lemma Pset_pos_of_bar {g : RF} (hg : Valid k n g) (hr : restr k n g) (hn : 1 ≤ n)
    (hb : barR k n g) : 1 ≤ (Pset n g).card := by
  obtain ⟨r, hrm⟩ := exists_maxRoot hg hn
  exact card_pos.2 ⟨r, maxRoot_mem_Pset hr hb hrm⟩

lemma GB_succ (hn : 1 ≤ n) (hk : 1 ≤ k) : GB k (n + 1) = opBar k n (GB k n) (GH k n) := by
  unfold GB GH
  rw [split_sum (fun F => barR k (n + 1) F)
    (fun F => (X : ℤ[X]) ^ statR (n + 1) F * (1 + X) ^ (n + 1 - 1 - 2 * statR (n + 1) F)),
    sum_D_eq_T hk, sum_T, ← sum_add_distrib, opBar_sum]
  refine sum_congr rfl fun g hg => ?_
  have hgv := mem_forests.1 hg
  by_cases hr : restr k n g
  · rw [if_pos hr, if_pos hr]
    have h1 := part1_bar hgv hr hn hk (fun s => (X : ℤ[X]) ^ s * (1 + X) ^ (n + 1 - 1 - 2 * s))
    have h2 := inner_T_bar hk hgv hr hn (fun s => (X : ℤ[X]) ^ s * (1 + X) ^ (n + 1 - 1 - 2 * s))
    rw [h1, h2]
    have hc := card_Pset hgv hr.1
    set s := statR n g
    by_cases hb : barR k n g
    · have hp := Pset_pos_of_bar hgv hr hn hb
      rw [if_pos hb, if_pos hb, if_pos ⟨hr, hb⟩, if_neg (fun h => h.2 hb)]
      set m := n - 1 - 2 * s
      rw [opBar_term s m (by omega)]
      have e1 : n + 1 - 1 - 2 * s = m + 1 := by omega
      have e2 : n + 1 - 1 - 2 * (s + 1) = m - 1 := by omega
      have e3 : ((Pset n g).card : ℤ[X]) = (m : ℤ[X]) + 1 := by
        rw [show (Pset n g).card = m + 1 by omega]; push_cast; ring
      rw [e1, e2, e3]; ring
    · rw [if_neg hb, if_neg hb, if_neg (fun h => hb h.2), if_pos ⟨hr, hb⟩, opBar_zero_left]
      have e1 : n + 1 - 1 - 2 * s = n - 2 * s := by omega
      rw [e1, add_zero]
  · rw [if_neg hr, if_neg hr, if_neg (fun h => hr h.1), if_neg (fun h => hr h.1),
      opBar_zero_zero, add_zero]

lemma GH_succ (hn : 1 ≤ n) (hk : 1 ≤ k) : GH k (n + 1) = opHat k n (GB k n) (GH k n) := by
  unfold GB GH
  rw [split_sum (fun F => ¬ barR k (n + 1) F)
    (fun F => (X : ℤ[X]) ^ statR (n + 1) F * (1 + X) ^ (n + 1 - 2 * statR (n + 1) F)),
    sum_D_eq_T hk, sum_T, ← sum_add_distrib, opHat_sum]
  refine sum_congr rfl fun g hg => ?_
  have hgv := mem_forests.1 hg
  by_cases hr : restr k n g
  · rw [if_pos hr, if_pos hr]
    have h1 := part1_hat hgv hr hn hk (fun s => (X : ℤ[X]) ^ s * (1 + X) ^ (n + 1 - 2 * s))
    have h2 := inner_T_hat hk hgv hr hn (fun s => (X : ℤ[X]) ^ s * (1 + X) ^ (n + 1 - 2 * s))
    rw [h1, h2]
    have hc := card_Pset hgv hr.1
    set s := statR n g
    by_cases hb : barR k n g
    · have hp := Pset_pos_of_bar hgv hr hn hb
      rw [if_pos hb, if_pos hb, if_pos ⟨hr, hb⟩, if_neg (fun h => h.2 hb), opHat_term_zero]
      have e2 : n + 1 - 2 * (s + 1) = n - 1 - 2 * s := by omega
      rw [e2, add_zero]
    · rw [if_neg hb, if_neg hb, if_neg (fun h => hb h.2), if_pos ⟨hr, hb⟩]
      set m := n - 2 * s
      rw [opHat_term s m (by omega)]
      have e1 : n + 1 - 2 * s = m + 1 := by omega
      have e2 : n + 1 - 2 * (s + 1) = m - 1 := by omega
      have e3 : ((Pset n g).card : ℤ[X]) = (m : ℤ[X]) := by
        rw [show (Pset n g).card = m by omega]
      rw [e1, e2, e3]; ring
  · rw [if_neg hr, if_neg hr, if_neg (fun h => hr h.1), if_neg (fun h => hr h.1),
      opHat_zero_zero, add_zero]

lemma GB_one (k : ℕ) : GB k 1 = 1 ∧ GH k 1 = 0 := by
  have hb : barR k 1 (fun _ => none) := by
    intro r hr w j hw; simp at hw
  have hr : restr k 1 (fun _ => none) := by
    refine ⟨fun u w w' hw => ?_, fun r w _ _ hm => ?_⟩
    · obtain ⟨j, hj⟩ := hw; simp at hj
    · obtain ⟨j, hj⟩ := hm.1; simp at hj
  have hs : statR 1 (fun _ => none) = 0 := by simp [statR]
  unfold GB GH
  rw [forests_one, sum_singleton, sum_singleton, if_pos ⟨hr, hb⟩, if_neg (fun h => h.2 hb), hs]
  simp

lemma GB_eq (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) : GB k n = BS k n ∧ GH k n = HS k n := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨h1, h2⟩ := GB_one k
    obtain ⟨h3, h4⟩ := BS_one k
    exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
  | succ n hn ih =>
    rw [GB_succ hn hk, GH_succ hn hk, BS_succ hn hk, HS_succ hn hk, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

end OMA.P2501

namespace OMA.P2501
open Polynomial Finset OMA.S_arxiv_2501_12055_c2
open Classical

variable {k n : ℕ}

lemma reflect_finsum {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → ℤ[X]) :
    reflect N (∑ i ∈ s, f i) = ∑ i ∈ s, reflect N (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [reflect_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, reflect_add, ih]

lemma natDegree_one_add_X_pow (m : ℕ) : ((1 + X : ℤ[X]) ^ m).natDegree ≤ m := by
  have h : (1 + X : ℤ[X]).natDegree ≤ 1 := by
    rw [add_comm, ← C_1]; exact (natDegree_X_add_C (1 : ℤ)).le
  simpa using natDegree_pow_le_of_le m h

lemma reflect_one_add_X_pow (m : ℕ) : reflect m ((1 + X : ℤ[X]) ^ m) = (1 + X) ^ m := by
  induction m with
  | zero => simp [reflect_one]
  | succ m ih =>
    have h1 : (1 + X : ℤ[X]).natDegree ≤ 1 := by
      rw [add_comm, ← C_1]; exact (natDegree_X_add_C (1 : ℤ)).le
    have hX : reflect 1 (X : ℤ[X]) = 1 := by
      have := reflect_monomial (R := ℤ) 1 1
      rw [pow_one, revAt_le (le_refl 1)] at this; simpa using this
    rw [pow_succ, reflect_mul _ _ (natDegree_one_add_X_pow m) h1, ih, reflect_add, reflect_one, hX]
    ring

lemma reflect_term_bar (i m : ℕ) :
    reflect (2 * i + m) ((X : ℤ[X]) ^ i * (1 + X) ^ m) = X ^ i * (1 + X) ^ m := by
  rw [reflect_mul _ _ (by rw [natDegree_X_pow]; omega) (natDegree_one_add_X_pow m),
    reflect_monomial, revAt_le (by omega), reflect_one_add_X_pow]
  congr 2; omega

lemma reflect_term_hat (i m : ℕ) (hi : 1 ≤ i) :
    X * reflect (2 * i + m - 1) ((X : ℤ[X]) ^ i * (1 + X) ^ m) = X ^ i * (1 + X) ^ m := by
  rw [show 2 * i + m - 1 = (2 * i - 1) + m by omega,
    reflect_mul _ _ (by rw [natDegree_X_pow]; omega) (natDegree_one_add_X_pow m),
    reflect_monomial, revAt_le (by omega), reflect_one_add_X_pow, ← mul_assoc, ← pow_succ']
  congr 2; omega

lemma hat_stat_pos {f : RF} (hf : Valid k n f) (hn : 1 ≤ n) (hb : ¬ barR k n f) :
    1 ≤ statR n f := by
  obtain ⟨r, hr⟩ := exists_maxRoot hf hn
  rw [barR_iff_of_maxRoot hr] at hb
  unfold allLast at hb; push_neg at hb
  obtain ⟨w, c, hw, -⟩ := hb
  set S := (range n).filter fun x => f x ≠ none
  have hwS : w ∈ S := mem_filter.2 ⟨mem_range.2 (gcR_lt' hf ⟨c, hw⟩).2, by simp [hw]⟩
  set m := S.max' ⟨w, hwS⟩
  have hmS : m ∈ S := max'_mem S _
  rw [statR_eq_card]
  refine card_pos.2 ⟨m, mem_filter.2 ⟨(mem_filter.1 hmS).1, (mem_filter.1 hmS).2, fun x hx => ?_⟩⟩
  have hxS : x ∈ S := mem_filter.2 ⟨mem_range.2 (gcR_lt' hf hx).2, by
    obtain ⟨c', hc'⟩ := hx; simp [hc']⟩
  have h1 := le_max' S x hxS
  have h2 := (gcR_lt' hf hx).1
  omega

lemma reflect_GB (hk : 1 ≤ k) (hn : 1 ≤ n) : reflect (n - 1) (GB k n) = GB k n := by
  unfold GB
  rw [reflect_finsum]
  refine sum_congr rfl fun f hf => ?_
  split_ifs with h
  · have hfv := mem_forests.1 hf
    have hc := card_Pset hfv h.1.1
    have hp := Pset_pos_of_bar hfv h.1 hn h.2
    set m := n - 1 - 2 * statR n f
    have := reflect_term_bar (statR n f) m
    rw [show 2 * statR n f + m = n - 1 by omega] at this
    exact this
  · exact reflect_zero

lemma X_reflect_GH (hk : 1 ≤ k) (hn : 1 ≤ n) : X * reflect (n - 1) (GH k n) = GH k n := by
  unfold GH
  rw [reflect_finsum, mul_sum]
  refine sum_congr rfl fun f hf => ?_
  split_ifs with h
  · have hfv := mem_forests.1 hf
    have hc := card_Pset hfv h.1.1
    have hp := hat_stat_pos hfv hn h.2
    set m := n - 2 * statR n f
    have := reflect_term_hat (statR n f) m hp
    rw [show 2 * statR n f + m - 1 = n - 1 by omega] at this
    exact this
  · rw [reflect_zero, mul_zero]

lemma sum_by_value {α : Type*} [Fintype α] (c : α → Prop) [DecidablePred c] (o : α → ℕ) (w : ℕ → ℤ[X])
    (S : Finset ℕ) (hS : ∀ a, c a → o a ∈ S) :
    ∑ a : α, (if c a then w (o a) else 0) =
      ∑ i ∈ S, ((Nat.card {a // c a ∧ o a = i} : ℕ) : ℤ[X]) * w i := by
  have hpt : ∀ a, (if c a then w (o a) else 0) = ∑ i ∈ S, (if c a ∧ o a = i then w i else 0) := by
    intro a
    by_cases h : c a
    · rw [if_pos h]
      simp only [h, true_and]
      rw [sum_ite_eq S (o a), if_pos (hS a h)]
    · rw [if_neg h]; simp [h]
  rw [sum_congr rfl (fun a _ => hpt a), sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma GB_gamma (hk : 1 ≤ k) (hn : 1 ≤ n) :
    GB k n = ∑ i ∈ range ((n - 1) / 2 + 1),
      (gammaBar k n i : ℤ[X]) * X ^ i * (1 + X) ^ (n - 1 - 2 * i) := by
  unfold GB
  rw [← sum_transport (fun f => if restr k n f ∧ barR k n f then
    (X : ℤ[X]) ^ statR n f * (1 + X) ^ (n - 1 - 2 * statR n f) else 0)]
  have hpt : ∀ F : Forest k n, (if restr k n (toRF F) ∧ barR k n (toRF F) then
      (X : ℤ[X]) ^ statR n (toRF F) * (1 + X) ^ (n - 1 - 2 * statR n (toRF F)) else 0) =
      if InBar F ∧ Plain F then
        (fun i => (X : ℤ[X]) ^ i * (1 + X) ^ (n - 1 - 2 * i)) (oldLeaves F) else 0 := by
    intro F
    by_cases h : restr k n (toRF F) ∧ barR k n (toRF F)
    · rw [if_pos h, if_pos ⟨(inBar_iff F).2 h.2, (plain_iff F).2 h.1⟩, OL_eq,
        OLR_eq_stat h.1.1]
    · rw [if_neg h, if_neg (fun h' => h ⟨(plain_iff F).1 h'.2, (inBar_iff F).1 h'.1⟩)]
  rw [sum_congr rfl (fun F _ => hpt F), sum_by_value (fun F => InBar F ∧ Plain F) oldLeaves
    (fun i => (X : ℤ[X]) ^ i * (1 + X) ^ (n - 1 - 2 * i)) (range ((n - 1) / 2 + 1)) (fun F h => ?_)]
  · refine sum_congr rfl fun i _ => ?_
    unfold gammaBar
    rw [show (Nat.card {F : Forest k n // (InBar F ∧ Plain F) ∧ oldLeaves F = i}) =
      Nat.card {F : Forest k n // InBar F ∧ Plain F ∧ oldLeaves F = i} from
      Nat.card_congr (Equiv.subtypeEquivRight fun F => and_assoc)]
    ring
  · have hr := (plain_iff F).1 h.2
    have hb := (inBar_iff F).1 h.1
    have hc := card_Pset (toRF_valid F) hr.1
    have hp := Pset_pos_of_bar (toRF_valid F) hr hn hb
    rw [OL_eq, OLR_eq_stat hr.1, mem_range]
    have : statR n (toRF F) ≤ (n - 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]; omega
    omega

lemma GH_gamma (hk : 1 ≤ k) (hn : 1 ≤ n) :
    GH k n = ∑ i ∈ Icc 1 (n / 2), (gammaHat k n i : ℤ[X]) * X ^ i * (1 + X) ^ (n - 2 * i) := by
  unfold GH
  rw [← sum_transport (fun f => if restr k n f ∧ ¬ barR k n f then
    (X : ℤ[X]) ^ statR n f * (1 + X) ^ (n - 2 * statR n f) else 0)]
  have hpt : ∀ F : Forest k n, (if restr k n (toRF F) ∧ ¬ barR k n (toRF F) then
      (X : ℤ[X]) ^ statR n (toRF F) * (1 + X) ^ (n - 2 * statR n (toRF F)) else 0) =
      if ¬ InBar F ∧ Plain F then
        (fun i => (X : ℤ[X]) ^ i * (1 + X) ^ (n - 2 * i)) (oldLeaves F) else 0 := by
    intro F
    by_cases h : restr k n (toRF F) ∧ ¬ barR k n (toRF F)
    · rw [if_pos h, if_pos ⟨fun h' => h.2 ((inBar_iff F).1 h'), (plain_iff F).2 h.1⟩, OL_eq,
        OLR_eq_stat h.1.1]
    · rw [if_neg h, if_neg (fun h' => h ⟨(plain_iff F).1 h'.2,
        fun h'' => h'.1 ((inBar_iff F).2 h'')⟩)]
  rw [sum_congr rfl (fun F _ => hpt F), sum_by_value (fun F => ¬ InBar F ∧ Plain F) oldLeaves
    (fun i => (X : ℤ[X]) ^ i * (1 + X) ^ (n - 2 * i)) (Icc 1 (n / 2)) (fun F h => ?_)]
  · refine sum_congr rfl fun i _ => ?_
    unfold gammaHat
    rw [show (Nat.card {F : Forest k n // (¬ InBar F ∧ Plain F) ∧ oldLeaves F = i}) =
      Nat.card {F : Forest k n // ¬ InBar F ∧ Plain F ∧ oldLeaves F = i} from
      Nat.card_congr (Equiv.subtypeEquivRight fun F => and_assoc)]
    ring
  · have hr := (plain_iff F).1 h.2
    have hb : ¬ barR k n (toRF F) := fun h' => h.1 ((inBar_iff F).2 h')
    have hc := card_Pset (toRF_valid F) hr.1
    have hp := hat_stat_pos (toRF_valid F) hn hb
    rw [OL_eq, OLR_eq_stat hr.1, mem_Icc]
    refine ⟨hp, ?_⟩
    rw [Nat.le_div_iff_mul_le (by norm_num)]; omega

theorem final (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ((1 - X) * sumBar k n = eulerian k n - X * reflect (n - 1) (eulerian k n) ∧
      (1 - X) * sumHat k n = X * (reflect (n - 1) (eulerian k n) - eulerian k n)) ∧
    sumBar k n = ∑ i ∈ range ((n - 1) / 2 + 1),
      (gammaBar k n i : ℤ[X]) * X ^ i * (1 + X) ^ (n - 1 - 2 * i) ∧
    sumHat k n = ∑ i ∈ Icc 1 (n / 2),
      (gammaHat k n i : ℤ[X]) * X ^ i * (1 + X) ^ (n - 2 * i) := by
  obtain ⟨e1, e2⟩ := GB_eq k n hk hn
  have hB : sumBar k n = GB k n := (sumBar_eq k n).trans e1.symm
  have hH : sumHat k n = GH k n := (sumHat_eq k n).trans e2.symm
  have hA : eulerian k n = GB k n + GH k n := by
    rw [← BS_add_HS k n hk hn, e1, e2]
  have r1 := reflect_GB hk hn
  have r2 := X_reflect_GH hk hn
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hB, hA, reflect_add, r1]; linear_combination r2
  · rw [hH, hA, reflect_add, r1]; linear_combination (-1 : ℤ[X]) * r2
  · rw [hB, GB_gamma hk hn]
  · rw [hH, GH_gamma hk hn]

end OMA.P2501

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_12055_c2.main :=
  fun k n hk hn => OMA.P2501.final k n hk hn
