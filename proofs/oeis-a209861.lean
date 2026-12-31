import OMAStatements.S_oeis_a209861

/-! Rank reversal for binary tree codes. The leading ones record Hamming weight.
At fixed weight, the remaining blocks compare in reverse input order. -/

namespace RowReflection
open OMA.S_oeis_a209861

-- Peel off the first zero after the initial run of ones. This makes the
-- remaining block map directly order reversing on words of equal length.
def rest : List Bool → List Bool
  | [] => []
  | true :: s => false :: rest s
  | false :: s => true :: false :: rest s

theorem fold_code (w s : List Bool) :
    w.foldl putBit s ++ [false] =
      List.replicate (w.count true) true ++ s ++ false :: rest w := by
  induction w generalizing s with
  | nil => simp [rest]
  | cons b w ih =>
    cases b <;> simp [List.foldl, ih, putBit, rest, List.replicate_succ', List.append_assoc]

theorem rest_order (u v : List Bool) (h : u.length = v.length) :
    rest u < rest v ↔ v < u := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons b u ih =>
    cases v with
    | nil => simp at h
    | cons c v =>
      have he := ih v (by simpa using h)
      cases b <;> cases c <;> simp [rest,List.cons_lt_cons_iff,he]

theorem prefix_order (i j : ℕ) (s t : List Bool) :
    List.replicate i true ++ false :: s < List.replicate j true ++ false :: t ↔
      i < j ∨ i = j ∧ s < t := by
  induction i generalizing j with
  | zero => cases j <;> simp [List.replicate_succ, List.cons_lt_cons_iff]
  | succ i ih =>
    cases j with
    | zero => simp [List.replicate_succ, List.cons_lt_cons_iff]
    | succ j => simpa [List.replicate_succ, List.cons_lt_cons_iff] using ih j

theorem tree_order (u v : List Bool) (h : u.length = v.length) :
    treeCode u < treeCode v ↔
      u.count true < v.count true ∨ u.count true = v.count true ∧ v < u := by
  simp [treeCode,fold_code,List.cons_lt_cons_iff,prefix_order,rest_order u v h]

theorem neg_count (w : List Bool) :
    (w.map Bool.not).count true + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp_all <;> omega

theorem neg_order (u v : List Bool) (h : u.length = v.length) :
    u.map Bool.not < v.map Bool.not ↔ v < u := by
  induction u generalizing v with
  | nil => have : v = [] := List.length_eq_zero_iff.mp h.symm; subst v; simp
  | cons b u ih =>
    cases v with
    | nil => simp at h
    | cons c v =>
      have he := ih v (by simpa using h)
      cases b <;> cases c <;> simp_all [List.cons_lt_cons_iff]

theorem reverse_codes (u v : List Bool) (h : u.length = v.length) :
    treeCode (u.map Bool.not) < treeCode (v.map Bool.not) ↔ treeCode v < treeCode u := by
  rw [tree_order (u.map Bool.not) (v.map Bool.not) (by simpa using h),
    tree_order v u h.symm, neg_order v u h.symm]
  have hu := neg_count u
  have hv := neg_count v
  exact or_congr (by omega) (and_congr (by omega) Iff.rfl)

def code {k : ℕ} (f : Fin k → Bool) := treeCode (List.ofFn f)

theorem code_injective {k : ℕ} : Function.Injective (@code k) := by
  intro f g h
  apply List.ofFn_injective
  have len : (List.ofFn f).length = (List.ofFn g).length := by simp
  have a := tree_order _ _ len
  have b := tree_order _ _ len.symm
  unfold code at h
  rw [h] at a b
  simp only [lt_self_iff_false,false_iff,not_or] at a b
  have w := le_antisymm (le_of_not_gt b.1) (le_of_not_gt a.1)
  exact le_antisymm (le_of_not_gt fun h => a.2 ⟨w,h⟩) (le_of_not_gt fun h => b.2 ⟨w.symm,h⟩)

def flip {k : ℕ} : (Fin k → Bool) ≃ (Fin k → Bool) where
  toFun f i := !(f i)
  invFun f i := !(f i)
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp

theorem flip_order {k : ℕ} (f g : Fin k → Bool) :
    code (flip f) < code (flip g) ↔ code g < code f := by
  simpa [code, List.map_ofFn, flip, Function.comp_def] using
    reverse_codes (List.ofFn f) (List.ofFn g) (by simp)

theorem rank_sum {k : ℕ} (f : Fin k → Bool) :
    rowRank f + rowRank (flip f) + 1 = 2 ^ k := by
  classical
  let s := Finset.univ.filter (fun g : Fin k → Bool => code g < code f)
  have he : Finset.univ.filter (fun g : Fin k → Bool => ¬ code f < code g) = insert f s := by
    ext g
    simp [s,le_iff_eq_or_lt,code_injective.eq_iff]
  have hc : (Finset.univ.filter (fun g : Fin k → Bool => code f < code g)).card = rowRank (flip f) :=
    Finset.card_equiv flip fun i => by
      change _ ↔ flip i ∈ Finset.univ.filter (fun g : Fin k → Bool => code g < code (flip f))
      simp [flip_order]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun g : Fin k → Bool => code f < code g)
  rw [hc,he,Finset.card_insert_of_notMem (by simp [s])] at h
  change s.card + rowRank (flip f) + 1 = 2 ^ k
  simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at h
  omega

end RowReflection

open OMA.S_oeis_a209861 in
theorem OMA.solution : type_of% @OMA.S_oeis_a209861.main := by
  intro k x
  have hf : bits (reversed x) = RowReflection.flip (bits x) := by
    funext i
    simpa [reversed, bits, RowReflection.flip, i.isLt] using
      Nat.testBit_two_pow_sub_succ x.isLt i.val
  have h := RowReflection.rank_sum (bits x)
  simp only [output, hf, pow_succ]
  omega
